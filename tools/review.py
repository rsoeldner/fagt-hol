"""Independent statement review of one PR by a fresh Flash session.

Runs while the prover waits inside `fagt submit` (one Baudwell stream: never
two requests at once). PASS -> auto-merge once CI is green. FAIL -> a comment
on the PR, which stays open: the fix is force-pushed to the same branch. No
verdict (an empty answer) is asked again, and never counts against the item.
"""
import json
import os
import re
import subprocess
import tempfile
import time

NO_VERDICT_TRIES = 8
THINKING = os.environ.get("FAGT_REVIEW_THINKING", "minimal")  # low and up sometimes spend all 16384 output tokens thinking and write no text
BACKOFF_S = 20  # after a try that hit a 429: wait this long, doubling, at most 5 minutes
MODEL = os.environ.get("FAGT_MODEL", "baudwell/deepseek-v4.1-flash-1214")
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def verdict(text):
    lines = [l.strip() for l in str(text).strip().splitlines() if l.strip()]
    # the model may wrap the last line: **PASS**, `FAIL: x`, "- PASS.", "Verdict: PASS"
    last = (lines[-1] if lines else "")
    last = re.sub(r"^[\s>*_`#\-]+|[\s*_`.]+$", "", last)
    last = re.sub(r"^(final\s+)?verdict\s*[:\-]\s*[*_`]*", "", last, flags=re.I).strip("*_` ")
    if last == "PASS":
        return "PASS", ""
    m = re.match(r"^FAIL:\s*(.*)$", last)
    if m:
        return "FAIL", m.group(1).strip("*_` ")
    return "FAIL", "no verdict line from reviewer"


def statements_from_diff(diff):
    """Added Theorem/Definition/Datatype headers and statements, without proofs."""
    out, keep = [], False
    for l in diff.splitlines():
        if not l.startswith("+") or l.startswith("+++"):
            continue
        s = l[1:]
        if re.match(r"^(Theorem|Definition|Datatype|Inductive|\(\* (Def|Thm|Lem|Fact|Constr|Assum|Claim) )", s):
            keep = True
        if re.match(r"^(Proof|Termination)\b", s):
            keep = False
            continue
        if keep:
            out.append(s)
        if re.match(r"^(End|QED)\b", s):
            keep = False
    return "\n".join(out)


def pi_argv(prompt):
    # --no-tools: a --skill would be a name the reviewer cannot open, so pass its body
    body = open(os.path.join(REPO, "docs", "skills", "fagt-review", "SKILL.md")).read()
    body = body.split("---", 2)[2].strip() if body.startswith("---") else body
    return ["pi", "-p", "--mode", "json", "--no-session", "--model", MODEL, "--thinking", THINKING, "--no-tools",
            "--no-extensions", "--no-context-files", "--append-system-prompt", body, prompt]


def run_pi(prompt):
    """One-shot review session; returns (text, usage)."""
    # the prompt goes in a file: Linux refuses a single argument over 128 KiB
    with tempfile.TemporaryDirectory(prefix="fagt-review-") as d:
        path = os.path.join(d, "prompt.md")
        with open(path, "w", encoding="utf-8") as f:
            f.write(prompt)
        p = subprocess.run(
            pi_argv("@" + path), stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=1800)
    text, u = "", {"turns": 0, "tokens_in": 0, "tokens_out": 0, "tokens_cache": 0, "retries_429": 0}
    for l in p.stdout.splitlines():
        try:
            d = json.loads(l)
        except ValueError:
            continue
        if d.get("type") != "turn_end":
            continue
        m = d.get("message") or {}
        if m.get("stopReason") == "error" and "429" in str(m.get("errorMessage")):
            u["retries_429"] += 1
            continue
        us = m.get("usage") or {}
        u["turns"] += 1
        u["tokens_in"] += us.get("input", 0)
        u["tokens_out"] += us.get("output", 0)
        u["tokens_cache"] += us.get("cacheRead", 0)
        text = "".join(c.get("text", "") for c in m.get("content") or [] if c.get("type") == "text") or text
    return text, u


def docs_only(paths):
    """Paths a docs-only issue may change: docs/**, but not ENCODING.md or STYLE.md."""
    return all(p.startswith("docs/") and p not in ("docs/ENCODING.md", "docs/STYLE.md")
               for p in paths)


def review_docs(pr, run, log_path, item, n):
    """Issue fagt-id 'docs-*': no book statement; only the files changed are checked."""
    import fagt
    paths = [p for p in run(["gh", "pr", "diff", pr, "--name-only"]).split("\n") if p]
    ok = bool(paths) and docs_only(paths)
    why = "" if ok else "a docs-only PR may change only docs/** (not ENCODING.md or STYLE.md): " + ", ".join(
        p for p in paths if not docs_only([p]))
    fagt.log(log_path, {"event": "review", "id": item, "issue": n, "pr": int(pr),
                        "verdict": "PASS" if ok else "FAIL", "reason": why, "model": "docs-only"})
    if not ok:
        run(["gh", "pr", "comment", pr, "--body", f"docs-only review: FAIL: {why}"])
        return 1, f"review FAIL: {why}"
    try:
        run(["gh", "pr", "merge", pr, "--auto", "--squash", "--delete-branch"])
    except RuntimeError as e:
        if "clean status" not in str(e):
            raise
        run(["gh", "pr", "merge", pr, "--squash", "--delete-branch"])
    return 0, f"docs-only review PASS: PR #{pr} merges when CI is green."


def _save_raw(item, pr, attempt, text):
    """Keep what the reviewer said when it gave no verdict (for diagnosis)."""
    d = os.path.join(os.path.dirname(os.path.abspath(os.environ.get("FAGT_LOG", os.path.expanduser(
        "~/fagt-logs/attempts.jsonl")))), "review-raw")
    try:
        os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, f"{item}-pr{pr}-try{attempt}.txt"), "w") as f:
            f.write(str(text))
    except OSError:
        pass


def review(pr, run, log_path, state=None, pi=run_pi, sleep=time.sleep):
    import fagt
    info = json.loads(run(["gh", "pr", "view", pr, "--json", "number,body,headRefName"]))
    n = int(re.search(r"Closes #(\d+)", info["body"]).group(1))
    issue = json.loads(run(["gh", "issue", "view", str(n), "--json", "body"]))["body"]
    item = re.search(r"^fagt-id: (\S+)$", issue, re.M).group(1)
    if item.startswith("docs-"):
        return review_docs(pr, run, log_path, item, n)
    diff = run(["gh", "pr", "diff", pr])
    enc = open(os.path.join(REPO, "docs", "ENCODING.md")).read()
    prompt = ("Review this pull request's statements against its book item.\n\n"
              f"=== issue #{n} ===\n{issue}\n\n=== HOL statements added ===\n"
              f"{statements_from_diff(diff)}\n\n=== docs/ENCODING.md ===\n{enc}\n"
              "=== how to answer ===\nYou have NO tools and cannot open files: everything you need is above. "
              "Do not plan to inspect anything; judge now. Keep the reasoning short. "
              "Write the findings, then the last line exactly PASS or FAIL: <reason>.\n")
    # Flash sometimes ends with thinking only and no text: that is no verdict, ask again
    for attempt in range(1, NO_VERDICT_TRIES + 1):
        text, u = pi(prompt)
        v, why = verdict(text)
        none = v == "FAIL" and why.startswith("no verdict")
        if none:
            _save_raw(item, pr, attempt, text)
        # "NONE": the reviewer gave no answer; it is not a FAIL of the statement
        fagt.log(log_path, {"event": "review", "id": item, "issue": n, "pr": int(pr),
                            "verdict": "NONE" if none else v,
                            "reason": why, "model": MODEL, "try": attempt, **u})
        if not none:
            break
        if attempt < NO_VERDICT_TRIES and u.get("retries_429"):
            sleep(min(BACKOFF_S * 2 ** (attempt - 1), 300))
    if v == "PASS":
        try:
            run(["gh", "pr", "merge", pr, "--auto", "--squash", "--delete-branch"])
        except RuntimeError as e:
            # CI already green: GitHub refuses auto-merge, merge now
            if "clean status" not in str(e):
                raise
            run(["gh", "pr", "merge", pr, "--squash", "--delete-branch"])
        # in-progress stays until the merge closes the issue (fagt next waits for it)
        return 0, f"review PASS: PR #{pr} merges when CI is green. Take the next item."
    if why.startswith("no verdict"):
        # the reviewer failed, not the statement: PR and item stay as they are
        return 1, (f"review gave no verdict after {NO_VERDICT_TRIES} tries (a reviewer problem, not "
                   f"your statement). PR #{pr} stays open; call fagt_submit again, or fagt_giveup.")
    # The PR stays open: the fix is a force push to the same branch (fagt_submit again)
    run(["gh", "pr", "comment", pr, "--body", f"statement review: FAIL: {why}"])
    return 1, (f"review FAIL: {why}\nThe statement must match the book (docs/ENCODING.md allowed "
               f"differences only). Fix it in the worktree and fagt_submit again (same PR), or fagt_giveup.")
