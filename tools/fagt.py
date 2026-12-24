"""fagt: the prover's only way to touch git and GitHub.

    fagt next | claim <id> | submit | giveup <reason> | status | refresh | review <pr>

Exit codes: 0 ok, 2 nothing to do, 1 error. Every attempt is logged to
$FAGT_LOG (default ~/fagt-logs/attempts.jsonl): start, submit, review, giveup,
with turns and tokens read from the pi session file ($PI_SESSION_FILE).
"""
import glob
import json
import os
import shutil
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from items import PRIVATE, dep_graph, load_items, topo_order  # noqa: E402
from issues import theorem_name  # noqa: E402

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORKTREES = os.environ.get("FAGT_WORKTREES", REPO + ".worktrees")
LOG = os.environ.get("FAGT_LOG", os.path.expanduser("~/fagt-logs/attempts.jsonl"))
# one state file per session (agent-deck instance id, stable across restarts), so
# two sessions in one checkout never share their current item
SESSION = os.environ.get("FAGT_SESSION") or os.environ.get("AGENTDECK_INSTANCE_ID") or ""
STATE_DIR = os.path.expanduser("~/fagt-logs")
STATE = os.environ.get("FAGT_STATE", os.path.join(
    STATE_DIR, f"current-{SESSION}.json" if SESSION else "current.json"))
CLAIMS = os.environ.get("FAGT_CLAIMS", os.path.join(STATE_DIR, "claims"))
LIVE_S = 2 * 3600  # a worktree touched within this long is somebody's work
MAIL_TO = os.environ.get("FAGT_MAIL_TO", "rsoeldner")
MAIL_FROM = os.environ.get("FAGT_MAIL_FROM", "fagt-prover")
MARK = re.compile(r"^fagt-id: (\S+)$", re.M)


def run(cmd, cwd=None):
    # stdin closed: a child that reads it (pi -p does) must not wait on ours
    p = subprocess.run(cmd, cwd=cwd or REPO, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd[:4])}: {(p.stderr or p.stdout).strip()[-2000:]}")
    return p.stdout


def log(path, rec):
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    rec = {"ts": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), **rec}
    with open(path, "a") as f:
        f.write(json.dumps(rec) + "\n")


def save_state(path, st):
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, "w") as f:
        json.dump(st, f)


def load_state(path):
    with open(path) as f:
        return json.load(f)


def mail(subject, body):
    subprocess.run(["agent-mail", "send", "--from", MAIL_FROM, "--to", MAIL_TO, "--subject", subject, "-"],
                   input=body, text=True, capture_output=True)


# --- pi session usage ------------------------------------------------------

def _assistant_msgs(path):
    out = []
    if not path or not os.path.exists(path):
        return out
    for l in open(path):
        try:
            d = json.loads(l)
        except ValueError:
            continue
        m = d.get("message") or {}
        if d.get("type") == "message" and m.get("role") == "assistant":
            out.append(m)
    return out


def session_entries(path):
    """Number of assistant messages so far (the start marker of an attempt)."""
    return len(_assistant_msgs(path))


def usage_since(path, start):
    msgs = _assistant_msgs(path)[start:]
    u = {"turns": len(msgs), "tokens_in": 0, "tokens_out": 0, "tokens_cache": 0, "model": None}
    for m in msgs:
        us = m.get("usage") or {}
        u["tokens_in"] += us.get("input", 0)
        u["tokens_out"] += us.get("output", 0)
        u["tokens_cache"] += us.get("cacheRead", 0)
        if m.get("model"):
            u["model"] = f"{m.get('provider')}/{m['model']}"
    return u


# --- GitHub state ------------------------------------------------------------

def gh_items(run, state="open"):
    out = run(["gh", "issue", "list", "--state", state, "--limit", "3000",
               "--json", "number,body,labels,title,state"])
    res = {}
    for i in json.loads(out or "[]"):
        m = MARK.search(i.get("body") or "")
        if m:
            res[m.group(1)] = {"number": i["number"], "title": i["title"], "state": i.get("state"),
                               "labels": {l["name"] for l in i["labels"]}, "body": i["body"]}
    return res


def default_order():
    g, _ = dep_graph(load_items())
    return topo_order(g)


def refresh():
    import publish
    return publish.refresh_ready(load_items())


def check_pending(run):
    """Open PRs whose CI failed: close them, put their issue back to ready."""
    out = run(["gh", "pr", "list", "--state", "open", "--json", "number,body,statusCheckRollup"])
    failed = []
    for pr in json.loads(out or "[]"):
        checks = pr.get("statusCheckRollup") or []
        if any((c.get("conclusion") or "") in ("FAILURE", "CANCELLED", "TIMED_OUT") for c in checks):
            m = re.search(r"Closes #(\d+)", pr.get("body") or "")
            run(["gh", "pr", "close", str(pr["number"]), "--comment", "CI failed; item back to ready."])
            if m:
                run(["gh", "issue", "edit", m.group(1), "--remove-label", "in-progress"])
            failed.append(pr["number"])
    return failed


def _worktree_live(run, wt):
    """A worktree with uncommitted or untracked files, or edited in the last 2 hours,
    holds somebody's work: never remove it, never release its item."""
    if not os.path.isdir(wt):
        return False
    try:
        if run(["git", "status", "--porcelain"], cwd=wt).strip():
            return True
    except RuntimeError:
        return True  # cannot tell: do not touch it
    newest = 0
    for root, dirs, files in os.walk(wt):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        for f in files:
            if f.endswith((".sml", ".json", ".toml")):
                try:
                    newest = max(newest, os.path.getmtime(os.path.join(root, f)))
                except OSError:
                    pass
    return time.time() - newest < LIVE_S


def claim(item, issue, run, dry=False, claims=None):
    """Mark an item as taken: label in-progress and a claims/<id> file naming the session.
    Both fagt_next and manual starts (`fagt claim <id>`) use it. False: held by another session."""
    claims = claims or CLAIMS
    path = os.path.join(claims, item)
    me = SESSION or "unknown"
    try:
        owner = open(path).read().strip()
    except OSError:
        owner = ""
    wt = os.path.join(WORKTREES, item)
    if owner and owner != me and _worktree_live(run, wt):
        return False
    if not dry:
        os.makedirs(claims, exist_ok=True)
        with open(path, "w") as f:
            f.write(me)
        run(["gh", "issue", "edit", str(issue), "--add-label", "in-progress"])
        if _human_mode():
            run(["gh", "issue", "edit", str(issue), "--remove-label", "needs-human"])
            with open(_tried_path(), "a") as f:  # a later giveup is not offered again
                f.write(item + "\n")
    return True


def _claim_held(item, claims=None):
    return os.path.exists(os.path.join(claims or CLAIMS, item))


def _unclaim(item, claims=None):
    try:
        os.remove(os.path.join(claims or CLAIMS, item))
    except OSError:
        pass


def cmd_claim(item, run=run):
    it = gh_items(run).get(item)
    if not it:
        return 1, f"no issue for item {item}"
    if not claim(item, it["number"], run):
        return 1, f"{item} is held by another session whose worktree is in use"
    return 0, f"{item} claimed (issue #{it['number']}, in-progress)"


def _human_mode():
    """Opus mode: FAGT_OFFER_NEEDS_HUMAN=1 offers needs-human items too, in FAGT_RANK order
    (comma-separated ids first, rest in book order), never those in FAGT_SKIP."""
    return os.environ.get("FAGT_OFFER_NEEDS_HUMAN") == "1" or os.path.exists(_mode_path("human"))


def _mode_path(name):
    return os.path.join(STATE_DIR, f"{name}-mode-{SESSION or 'unknown'}")


def _tried_path():
    return os.path.join(STATE_DIR, f"human-tried-{SESSION or 'unknown'}")


def _tried():
    try:
        return set(open(_tried_path()).read().split())
    except OSError:
        return set()


def _rank(order):
    def ids(env, name):  # the file `<name>-mode-<session>` replaces the env var set at launch
        try:
            txt = open(_mode_path(name)).read()
        except OSError:
            txt = os.environ.get(env, "")
        return txt.replace(",", " ").split()
    first = ids("FAGT_RANK", "rank")
    skip = set(ids("FAGT_SKIP", "skip")) | _tried()
    return [k for k in first + [k for k in order if k not in first] if k not in skip]


def _rank_by_dependants(order, items):
    """Stable sort: items that hold up the most open items come first (roots before leaves)."""
    try:
        g, _ = dep_graph(load_items())
    except Exception:
        return order
    users = {}
    for k, ds in g.items():
        for d in ds:
            users.setdefault(d, []).append(k)

    def count(k):
        seen, stack = set(), [k]
        while stack:
            for u in users.get(stack.pop(), []):
                if u not in seen and u in items:
                    seen.add(u)
                    stack.append(u)
        return len(seen)
    cnt = {k: count(k) for k in order if k in items}
    return sorted(order, key=lambda k: -cnt.get(k, 0))


def _rank_by_dependants_keep_first(order, items):
    """Opus mode: the explicit rank list keeps its place, the rest is ranked by dependants."""
    first = [k for k in order if k in set(_rank_ids())]
    rest = [k for k in order if k not in set(first)]
    return first + _rank_by_dependants(rest, items)


def _rank_ids():
    try:
        return open(_mode_path("rank")).read().replace(",", " ").split()
    except OSError:
        return []


def cmd_next(run=run, order=None, log=LOG, dry=False, state_path=STATE,
             sleep=time.sleep, max_wait_s=3600):
    fixed_order = order
    order = order or default_order()
    block = {"in-progress", "blocked-deps"} | (set() if _human_mode() else {"needs-human"})
    if _human_mode():
        order = _rank(order)
    resumed = _resumable(run, state_path)
    if resumed:
        return 0, _item_text(resumed, run, dry, resumed=True)
    _release_orphans(run, state_path)
    if not dry:
        refresh()  # a merge may have unblocked items since the last look
    waited = 0
    while True:
        items = gh_items(run)
        if fixed_order is None and waited:  # items added while we waited must be seen
            order = default_order()
            if _human_mode():
                order = _rank(order)
        if os.environ.get("FAGT_NO_DEP_RANK") != "1":
            order = _rank_by_dependants(order, items) if not _human_mode() else _rank_by_dependants_keep_first(order, items)
        pick = next((k for k in order if k in items and "ready" in items[k]["labels"]
                     and not items[k]["labels"] & block
                     and not _worktree_live(run, os.path.join(WORKTREES, k))), None)
        pending = [k for k, it in items.items() if "in-progress" in it["labels"]]
        if pick is not None or not pending:
            break
        # merges of earlier items are still waiting for CI: wait, then look again
        if waited >= max_wait_s:
            return 2, f"nothing ready after waiting {waited} s for pending merges: {' '.join(pending)}"
        sleep(60)
        waited += 60
        check_pending(run)
        refresh()
    if pick is None:
        return 2, "nothing ready: no open issue is labelled ready"
    it = items[pick]
    wt = os.path.join(WORKTREES, pick)
    attempt = 1
    if os.path.exists(log):
        attempt += sum(1 for l in open(log) if f'"id": "{pick}"' in l and '"event": "start"' in l)
    if not dry:
        if not claim(pick, it["number"], run):
            return 2, f"{pick} is held by another session; try again"
        run(["git", "fetch", "-q", "origin", "main"])
        if os.path.exists(wt):
            if _worktree_live(run, wt):  # never wipe uncommitted work
                return 2, f"{pick}: its worktree {wt} has uncommitted or recent work; not touching it"
            run(["git", "worktree", "remove", "--force", wt])
        run(["git", "worktree", "add", "-B", f"item/{pick}", wt, "origin/main"])
    sess = os.environ.get("PI_SESSION_FILE")
    st = {"id": pick, "issue": it["number"], "worktree": wt, "attempt": attempt,
          "session_file": sess, "start_entries": session_entries(sess), "t0": time.time()}
    save_state(state_path, st)
    st = {**st, "_body": it["body"]}
    __import__("fagt").log(log, {"event": "start", "id": pick, "issue": it["number"], "attempt": attempt,
                                "session_file": sess})
    return 0, _item_text(st, run, dry)


def _resumable(run, state_path):
    """The item this prover started and has not submitted: still in-progress, no open PR."""
    try:
        st = load_state(state_path)
    except (OSError, ValueError):
        return None
    if not st.get("id") or not os.path.isdir(st.get("worktree", "")):
        return None
    if _human_mode() and st["id"] in _tried() and "in-progress" not in gh_items(run).get(st["id"], {}).get("labels", set()):
        return None
    it = gh_items(run).get(st["id"])
    if not it or "in-progress" not in it["labels"] or ("needs-human" in it["labels"] and not _human_mode()):
        return None
    if _open_pr(run, st["id"]):
        return None
    return st


def _owned_elsewhere(state_path):
    """Item ids that another session's state file holds: not orphans."""
    mine = os.path.abspath(state_path)
    ids = set()
    for f in glob.glob(os.path.join(os.path.dirname(mine), "current*.json")):
        if os.path.abspath(f) == mine:
            continue
        try:
            st = load_state(f)
        except (OSError, ValueError):
            continue
        if st.get("id") and os.path.isdir(st.get("worktree", "")):
            ids.add(st["id"])
    return ids


def _release_orphans(run, state_path):
    """In-progress items with no open PR that cannot be resumed (called after
    _resumable): an earlier run of this session left them, back to ready. Items
    that another session's state file holds stay in-progress."""
    other = _owned_elsewhere(state_path)
    for k, it in gh_items(run).items():
        if k in other:
            continue
        if "in-progress" in it["labels"] and not _open_pr(run, k):
            if _worktree_live(run, os.path.join(WORKTREES, k)):
                continue  # uncommitted or recently edited work: not an orphan
            run(["gh", "issue", "edit", str(it["number"]), "--remove-label", "in-progress"])
            _unclaim(k)


def _open_pr(run, pick):
    out = run(["gh", "pr", "list", "--state", "open", "--head", f"item/{pick}", "--json", "number,url"])
    prs = json.loads(out or "[]")
    return prs[0] if prs else None


def _theory_files(wt):
    out = []
    for root, dirs, files in os.walk(wt):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        out += [os.path.relpath(os.path.join(root, f), wt) for f in files if f.endswith("Script.sml")]
    return sorted(out)


def _item_text(st, run, dry, resumed=False):
    pick, wt = st["id"], st["worktree"]
    it = gh_items(run).get(pick, {}) if resumed else None
    body = (it or {}).get("body") if resumed else st.get("_body")
    priv = load_items().get(pick, {}) if not dry else {}
    out = [f"item {pick} (issue #{st['issue']}, attempt {st.get('attempt', 1)})"
           + (" resumed: your earlier work is in the worktree" if resumed else ""),
           f"worktree: {wt}",
           f"theorem/definition name: {theorem_name(pick)}",
           "theory scripts in the worktree (there are no others): "
           + (" ".join(_theory_files(wt)) or "none"), "",
           "=== issue ===", body or ""]
    if priv.get("proof_latex"):
        out += ["=== the book's proof (private; never copy into files) ===", priv["proof_latex"]]
    return "\n".join(out)


def _hol_targets(wt):
    out = []
    for root, _, files in os.walk(wt):
        if ".holbuild" in root or ".git" in root:
            continue
        out += [f[:-len("Script.sml")] + "Theory" for f in files if f.endswith("Script.sml")]
    return sorted(out)


def cmd_submit(run=run, log_path=LOG, state_path=STATE):
    st = load_state(state_path)
    wt, pick, n = st["worktree"], st["id"], st["issue"]
    nix = ["nix", "develop", REPO, "-c"]
    try:
        # same step limit as CI (build.yml): the 2.5 s default fails merged theories under load
        run(nix + ["holbuild", "build", "--tactic-timeout", "12.5"], cwd=wt)
        run(nix + ["holbuild", "check"] + _hol_targets(wt), cwd=wt)
        run(["python3", os.path.join(REPO, "tools", "check_theories.py")], cwd=wt)
    except RuntimeError as e:
        log(log_path, {"event": "submit-failed", "id": pick, "issue": n,
                       **usage_since(st.get("session_file"), st.get("start_entries", 0)),
                       "error": str(e)[-500:]})
        return 1, f"not submitted, fix and retry:\n{e}"
    title = gh_items(run).get(pick, {}).get("title", pick)
    run(["git", "add", "-A"], cwd=wt)
    if run(["git", "status", "--porcelain"], cwd=wt).strip():
        run(["git", "commit", "-q", "-m", f"feat({pick}): {title}", "-m", f"Closes #{n}"], cwd=wt)
    run(["git", "push", "-q", "-f", "origin", f"item/{pick}"], cwd=wt)
    # a resubmit (after a hang or a restart) reviews the PR that is already open
    open_pr = _open_pr(run, pick)
    url = open_pr["url"] if open_pr else run(
        ["gh", "pr", "create", "--head", f"item/{pick}", "--title", f"{title}",
         "--body", f"Closes #{n}\n\nAttempt {st.get('attempt', 1)} by the prover session."]).strip()
    pr = url.rsplit("/", 1)[-1]
    u = usage_since(st.get("session_file"), st.get("start_entries", 0))
    wall = round(time.time() - st.get("t0", time.time()))
    run(["gh", "issue", "comment", str(n), "--body",
         f"attempt {st.get('attempt', 1)}: PR #{pr}, {u['turns']} turns, "
         f"{u['tokens_in']}/{u['tokens_out']} tokens in/out, {wall} s, {u['model']}"])
    log(log_path, {"event": "submit", "id": pick, "issue": n, "pr": int(pr), "wall_s": wall, **u})
    rc, out = cmd_review(pr, run=run, log_path=log_path, state=st)
    return rc, f"PR {url}\n{out}"


def cmd_review(pr, run=run, log_path=LOG, state=None):
    import review
    return review.review(str(pr), run=run, log_path=log_path, state=state)


def _drop_worktree(run, st, log):
    """A given-up item leaves nothing behind: its changed files are copied next to the
    log, then worktree and branch go, so a reopened item never blocks itself."""
    wt = st.get("worktree", "")
    if not os.path.isdir(wt):
        return
    try:
        changed = [l[3:] for l in run(["git", "status", "--porcelain"], cwd=wt).splitlines()]
    except RuntimeError:
        changed = []
    keep = os.path.join(os.path.dirname(os.path.abspath(log)), "giveups", st["id"])
    for f in changed:
        src = os.path.join(wt, f.strip('"'))
        if os.path.isfile(src):
            os.makedirs(os.path.join(keep, os.path.dirname(f)), exist_ok=True)
            shutil.copy2(src, os.path.join(keep, f))
    try:
        run(["git", "worktree", "remove", "--force", wt])
        run(["git", "branch", "-D", f"item/{st['id']}"])
    except RuntimeError:
        pass


MIN_GIVEUP_TURNS = 12


def cmd_giveup(reason, run=run, log=LOG, state_path=STATE):
    st = load_state(state_path)
    if _human_mode() and not reason.startswith("SPLIT:"):
        turns = usage_since(st.get("session_file"), st.get("start_entries", 0))["turns"]
        if turns < MIN_GIVEUP_TURNS:
            return 1, (f"giveup refused: only {turns} turns on {st['id']}. Make a real attempt first: write the "
                       f"first lemma and run hol_build. If the item is too large, give up with a reason that "
                       f"starts with 'SPLIT:' and names the parts; the supervisor splits it.")
    pr = _open_pr(run, st["id"])
    if pr:
        run(["gh", "pr", "close", str(pr["number"]), "--comment", f"given up: {reason}"])
    run(["gh", "issue", "edit", str(st["issue"]), "--add-label", "needs-human",
         "--remove-label", "in-progress"])
    _unclaim(st["id"])
    _drop_worktree(run, st, log)
    try:
        os.remove(state_path)  # a given-up item is never "resumed"
    except OSError:
        pass
    __import__("fagt").log(log, {"event": "giveup", "id": st["id"], "issue": st["issue"], "reason": reason,
                                **usage_since(st.get("session_file"), st.get("start_entries", 0))})
    mail(f"fagt {st['id']} needs human",
         f"Item {st['id']} (https://github.com/rsoeldner/fagt-hol/issues/{st['issue']})\n"
         f"Reason: {reason}\nWorktree: {st['worktree']}\n")
    return 0, f"{st['id']} marked needs-human; Robert is mailed. Take the next item."


def cmd_status(run=run):
    items = gh_items(run, state="all")
    counts = {}
    for k, it in items.items():
        s = "done" if it["state"] == "CLOSED" else next(
            (l for l in ("in-progress", "needs-human", "ready", "blocked-deps") if l in it["labels"]), "open")
        counts[s] = counts.get(s, 0) + 1
    return 0, " ".join(f"{k}={v}" for k, v in sorted(counts.items()))


def cmd_refresh():
    import publish
    return 0, "ready: " + " ".join(publish.refresh_ready(load_items()))


def main(argv):
    cmd = argv[1] if len(argv) > 1 else ""
    try:
        if cmd == "next":
            rc, out = cmd_next(log=LOG)
        elif cmd == "claim":
            rc, out = cmd_claim(argv[2])
        elif cmd == "submit":
            rc, out = cmd_submit()
        elif cmd == "giveup":
            rc, out = cmd_giveup(" ".join(argv[2:]) or "no reason given")
        elif cmd == "status":
            rc, out = cmd_status()
        elif cmd == "refresh":
            rc, out = cmd_refresh()
        elif cmd == "review":
            rc, out = cmd_review(argv[2])
        else:
            rc, out = 1, __doc__
    except RuntimeError as e:
        rc, out = 1, str(e)
    print(out)
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv))
