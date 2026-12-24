import json
import fagt


def write_session(path, msgs):
    with open(path, "w") as f:
        f.write(json.dumps({"type": "session", "id": "s"}) + "\n")
        for m in msgs:
            f.write(json.dumps({"type": "message", "message": m}) + "\n")


def asst(i, o, cr=0, model="deepseek-v4.1-flash-1214"):
    return {"role": "assistant", "provider": "baudwell", "model": model,
            "usage": {"input": i, "output": o, "cacheRead": cr, "cacheWrite": 0}}


def test_usage_from_session_file(tmp_path):
    p = tmp_path / "s.jsonl"
    write_session(p, [{"role": "user"}, asst(100, 10)])
    start = fagt.session_entries(str(p))
    write_session(p, [{"role": "user"}, asst(100, 10), {"role": "user"}, asst(200, 20, 50), asst(300, 30)])
    u = fagt.usage_since(str(p), start)
    assert u == {"turns": 2, "tokens_in": 500, "tokens_out": 50, "tokens_cache": 50,
                 "model": "baudwell/deepseek-v4.1-flash-1214"}


class Gh:
    """Fake gh/git runner: records calls, answers issue lists."""
    def __init__(self, issues):
        self.issues = issues
        self.calls = []

    def __call__(self, cmd, cwd=None):
        self.calls.append(cmd)
        if cmd[:3] == ["gh", "issue", "list"]:
            return json.dumps(self.issues)
        return ""


def issue(n, id, labels):
    return {"number": n, "body": f"fagt-id: {id}\n", "labels": [{"name": l} for l in labels],
            "title": id, "state": "OPEN"}


ORDER = ["2.1", "2.4", "3.1"]


def test_next_exits_2_when_nothing_ready(tmp_path, monkeypatch):
    gh = Gh([issue(1, "2.1", ["blocked-deps"]), issue(2, "2.4", ["needs-human", "ready"])])
    rc, out = fagt.cmd_next(run=gh, order=ORDER, log=str(tmp_path / "l"), dry=True)
    assert rc == 2 and "nothing ready" in out


def test_next_picks_book_order(tmp_path):
    gh = Gh([issue(9, "3.1", ["ready"]), issue(4, "2.4", ["ready"])])
    rc, out = fagt.cmd_next(run=gh, order=ORDER, log=str(tmp_path / "l"), dry=True)
    assert rc == 0 and "2.4" in out.splitlines()[0]


def test_next_skips_in_progress(tmp_path):
    gh = Gh([issue(4, "2.4", ["ready", "in-progress"]), issue(9, "3.1", ["ready"])])
    rc, out = fagt.cmd_next(run=gh, order=ORDER, log=str(tmp_path / "l"), dry=True)
    assert "3.1" in out.splitlines()[0]


def test_giveup_never_comments_on_github(tmp_path, monkeypatch):
    sent = []
    monkeypatch.setattr(fagt, "mail", lambda subj, body: sent.append(subj))
    gh = Gh([])
    state = {"id": "2.4", "issue": 4, "worktree": str(tmp_path)}
    fagt.save_state(str(tmp_path / "st.json"), state)
    rc, _ = fagt.cmd_giveup("statement not expressible", run=gh, log=str(tmp_path / "l"),
                            state_path=str(tmp_path / "st.json"))
    assert rc == 0
    assert not any(c[:3] == ["gh", "issue", "comment"] for c in gh.calls)
    assert any("--add-label" in c and "needs-human" in c for c in gh.calls)
    assert sent and "2.4" in sent[0]


def test_log_lines_are_json(tmp_path):
    p = tmp_path / "l"
    fagt.log(str(p), {"event": "start", "id": "2.1"})
    fagt.log(str(p), {"event": "giveup", "id": "2.1"})
    rows = [json.loads(l) for l in open(p)]
    assert [r["event"] for r in rows] == ["start", "giveup"] and all("ts" in r for r in rows)


def test_logsummary_counts_outcomes():
    import logsummary
    rows = [{"event": "start", "id": "2.1"}, {"event": "submit", "id": "2.1", "turns": 3, "tokens_in": 10,
            "tokens_out": 2, "model": "baudwell/x"}, {"event": "review", "id": "2.1", "verdict": "PASS", "turns": 1},
            {"event": "start", "id": "2.4"}, {"event": "giveup", "id": "2.4", "turns": 5}]
    per = logsummary.summarise(rows)
    assert per["2.1"]["outcome"] == "merged" and per["2.1"]["turns"] == 4
    assert per["2.4"]["outcome"] == "gave-up"


def test_next_waits_for_pending_merge_then_picks(tmp_path, monkeypatch):
    # 2.1 is in-progress (PR waiting for CI); 2.4 becomes ready after the merge
    states = [
        [issue(1, "2.1", ["ready", "in-progress"]), issue(2, "2.4", ["blocked-deps"])],
        [issue(2, "2.4", ["ready"])],
    ]
    gh = Gh(states[0])
    sleeps = []

    def fake_sleep(s):
        sleeps.append(s)
        gh.issues = states[1]

    monkeypatch.setattr(fagt, "refresh", lambda: [])
    monkeypatch.setattr(fagt, "check_pending", lambda run: [])
    rc, out = fagt.cmd_next(run=gh, order=ORDER, log=str(tmp_path / "l"), dry=True, sleep=fake_sleep)
    assert rc == 0 and "2.4" in out.splitlines()[0] and sleeps


def test_next_gives_up_waiting(tmp_path, monkeypatch):
    gh = Gh([issue(1, "2.1", ["ready", "in-progress"])])
    monkeypatch.setattr(fagt, "refresh", lambda: [])
    monkeypatch.setattr(fagt, "check_pending", lambda run: [])
    rc, out = fagt.cmd_next(run=gh, order=ORDER, log=str(tmp_path / "l"), dry=True,
                            sleep=lambda s: None, max_wait_s=120)
    assert rc == 2 and "waiting" in out


def test_review_pass_keeps_in_progress(tmp_path):
    import json as j, review
    calls = []

    def run(cmd, cwd=None):
        calls.append(cmd)
        if cmd[:3] == ["gh", "pr", "view"]:
            return j.dumps({"number": 5, "body": "Closes #3\n", "headRefName": "item/2.4"})
        if cmd[:3] == ["gh", "issue", "view"]:
            return j.dumps({"body": "fagt-id: 2.4\n"})
        return ""

    rc, _ = review.review("5", run=run, log_path=str(tmp_path / "l"), pi=lambda p: ("PASS", {}))
    assert rc == 0
    assert not any("--remove-label" in c and "in-progress" in c for c in calls)


def test_run_never_inherits_stdin(monkeypatch):
    # pi -p reads stdin before it starts: an inherited open stdin hangs it forever
    seen = {}

    class P:
        returncode, stdout, stderr = 0, "", ""

    def fake_run(cmd, **kw):
        seen.update(kw)
        return P()

    import subprocess
    import review
    monkeypatch.setattr(subprocess, "run", fake_run)
    fagt.run(["true"])
    assert seen.get("stdin") is subprocess.DEVNULL
    seen.clear()
    review.run_pi("prompt")
    assert seen.get("stdin") is subprocess.DEVNULL


def test_next_resumes_own_unsubmitted_item(tmp_path):
    # the session restarted while 2.1 was in progress and had no PR: take it up again
    st = tmp_path / "st.json"
    wt = tmp_path / "wt"
    wt.mkdir()
    fagt.save_state(str(st), {"id": "2.1", "issue": 1, "worktree": str(wt), "attempt": 1})
    gh = Gh([issue(1, "2.1", ["ready", "in-progress"]), issue(2, "2.4", ["ready"])])
    rc, out = fagt.cmd_next(run=gh, order=ORDER, log=str(tmp_path / "l"), state_path=str(st), dry=True)
    assert rc == 0 and out.splitlines()[0].startswith("item 2.1") and "resumed" in out
    assert not any(c[:3] == ["git", "worktree", "remove"] for c in gh.calls)


def test_next_lists_worktree_theories(tmp_path):
    wt = tmp_path / "wt"
    (wt / "cat").mkdir(parents=True)
    (wt / "cat" / "fagtCoreScript.sml").write_text("Theory fagtCore\n")
    st = tmp_path / "st.json"
    fagt.save_state(str(st), {"id": "2.1", "issue": 1, "worktree": str(wt), "attempt": 1})
    gh = Gh([issue(1, "2.1", ["ready", "in-progress"])])
    rc, out = fagt.cmd_next(run=gh, order=ORDER, log=str(tmp_path / "l"), state_path=str(st), dry=True)
    assert "cat/fagtCoreScript.sml" in out


def test_submit_reuses_open_pr(tmp_path, monkeypatch):
    st = tmp_path / "st.json"
    fagt.save_state(str(st), {"id": "2.10", "issue": 10, "worktree": str(tmp_path), "attempt": 1})
    calls = []

    def run(cmd, cwd=None):
        calls.append(cmd)
        if cmd[:3] == ["gh", "pr", "list"]:
            return json.dumps([{"number": 501, "url": "https://x/pull/501"}])
        if cmd[:3] == ["gh", "issue", "list"]:
            return "[]"
        return ""

    monkeypatch.setattr(fagt, "cmd_review", lambda pr, **kw: (0, f"review of {pr}"))
    rc, out = fagt.cmd_submit(run=run, log_path=str(tmp_path / "l"), state_path=str(st))
    assert rc == 0 and "review of 501" in out
    assert not any(c[:3] == ["gh", "pr", "create"] for c in calls)


def test_next_releases_orphaned_in_progress(tmp_path):
    # 2.1 is in-progress with no PR and is not this prover's current item: back to ready, taken now
    st = tmp_path / "st.json"
    fagt.save_state(str(st), {"id": "2.10", "issue": 10, "worktree": str(tmp_path / "gone"), "attempt": 1})

    class G(Gh):
        def __call__(self, cmd, cwd=None):
            out = super().__call__(cmd, cwd)
            if cmd[:4] == ["gh", "issue", "edit", "1"] and "--remove-label" in cmd:
                self.issues = [issue(1, "2.1", ["ready"])]
            if cmd[:3] == ["gh", "pr", "list"]:
                return "[]"
            return out

    gh = G([issue(1, "2.1", ["ready", "in-progress"])])
    rc, out = fagt.cmd_next(run=gh, order=ORDER, log=str(tmp_path / "l"), dry=True, state_path=str(st),
                            sleep=lambda s: None, max_wait_s=0)
    assert ["gh", "issue", "edit", "1", "--remove-label", "in-progress"] in gh.calls
    assert rc == 0 and out.splitlines()[0].startswith("item 2.1")


def test_giveup_closes_the_items_open_pr(tmp_path, monkeypatch):
    monkeypatch.setattr(fagt, "mail", lambda subj, body: None)
    calls = []

    def run(cmd, cwd=None):
        calls.append(cmd)
        if cmd[:3] == ["gh", "pr", "list"]:
            return json.dumps([{"number": 502, "url": "https://x/pull/502"}])
        return ""

    fagt.save_state(str(tmp_path / "st.json"), {"id": "2.10", "issue": 10, "worktree": str(tmp_path)})
    fagt.cmd_giveup("reviewer broken", run=run, log=str(tmp_path / "l"), state_path=str(tmp_path / "st.json"))
    assert any(c[:4] == ["gh", "pr", "close", "502"] for c in calls)


def test_next_keeps_item_held_by_another_sessions_state(tmp_path):
    # 2.1 is in-progress, no PR, but another session's state file holds it: not an orphan
    other = tmp_path / "current-b.json"
    wt = tmp_path / "wt"
    wt.mkdir()
    fagt.save_state(str(other), {"id": "2.1", "issue": 1, "worktree": str(wt), "attempt": 1})
    mine = tmp_path / "current-a.json"

    class G(Gh):
        def __call__(self, cmd, cwd=None):
            out = super().__call__(cmd, cwd)
            if cmd[:3] == ["gh", "pr", "list"]:
                return "[]"
            return out

    gh = G([issue(1, "2.1", ["ready", "in-progress"]), issue(2, "2.2", ["ready"])])
    rc, out = fagt.cmd_next(run=gh, order=["2.1", "2.2"], log=str(tmp_path / "l"), dry=True,
                            state_path=str(mine), sleep=lambda s: None, max_wait_s=0)
    assert ["gh", "issue", "edit", "1", "--remove-label", "in-progress"] not in gh.calls
    assert rc == 0 and out.splitlines()[0].startswith("item 2.2")


def test_state_file_is_per_session(monkeypatch):
    import importlib
    monkeypatch.delenv("FAGT_STATE", raising=False)
    monkeypatch.setenv("AGENTDECK_INSTANCE_ID", "abc-1")
    monkeypatch.delenv("FAGT_SESSION", raising=False)
    importlib.reload(fagt)
    assert fagt.STATE.endswith("current-abc-1.json")
    monkeypatch.delenv("AGENTDECK_INSTANCE_ID")
    importlib.reload(fagt)
    assert fagt.STATE.endswith("current.json")


class DirtyGh(Gh):
    """gh fake whose `git status --porcelain` reports uncommitted files."""
    def __call__(self, cmd, cwd=None):
        out = super().__call__(cmd, cwd)
        if cmd[:3] == ["git", "status", "--porcelain"]:
            return " M x\n?? y\n"
        if cmd[:3] == ["gh", "pr", "list"]:
            return "[]"
        return out


def test_orphan_with_uncommitted_worktree_is_not_released(tmp_path, monkeypatch):
    monkeypatch.setattr(fagt, "WORKTREES", str(tmp_path / "wts"))
    (tmp_path / "wts" / "2.1").mkdir(parents=True)
    gh = DirtyGh([issue(1, "2.1", ["ready", "in-progress"])])
    fagt._release_orphans(gh, str(tmp_path / "me.json"))
    assert ["gh", "issue", "edit", "1", "--remove-label", "in-progress"] not in gh.calls


def test_next_never_removes_a_worktree_with_work(tmp_path, monkeypatch):
    monkeypatch.setattr(fagt, "WORKTREES", str(tmp_path / "wts"))
    monkeypatch.setattr(fagt, "CLAIMS", str(tmp_path / "claims"))
    monkeypatch.setattr(fagt, "load_items", lambda: {})  # the private book file is not in CI
    monkeypatch.setattr(fagt, "refresh", lambda: [])
    (tmp_path / "wts" / "2.1").mkdir(parents=True)
    gh = DirtyGh([issue(1, "2.1", ["ready"]), issue(2, "2.4", ["ready"])])
    rc, out = fagt.cmd_next(run=gh, order=["2.1", "2.4"], log=str(tmp_path / "l"),
                            state_path=str(tmp_path / "me.json"), sleep=lambda s: None, max_wait_s=0)
    assert not any(c[:3] == ["git", "worktree", "remove"] for c in gh.calls)
    assert "2.1" not in out.splitlines()[0]  # the item with the live worktree is skipped


def test_claim_writes_label_and_file_and_refuses_a_live_foreign_claim(tmp_path, monkeypatch):
    monkeypatch.setattr(fagt, "WORKTREES", str(tmp_path / "wts"))
    monkeypatch.setattr(fagt, "SESSION", "me")
    claims = tmp_path / "claims"
    gh = Gh([])
    assert fagt.claim("A.1", 7, gh, claims=str(claims))
    assert (claims / "A.1").read_text() == "me"
    assert ["gh", "issue", "edit", "7", "--add-label", "in-progress"] in gh.calls
    (claims / "A.2").parent.mkdir(exist_ok=True)
    (claims / "A.2").write_text("other")
    (tmp_path / "wts" / "A.2").mkdir(parents=True)
    assert not fagt.claim("A.2", 8, DirtyGh([]), claims=str(claims))
    assert (claims / "A.2").read_text() == "other"


def test_giveup_removes_worktree_and_keeps_its_files(tmp_path, monkeypatch):
    monkeypatch.setattr(fagt, "mail", lambda subj, body: None)
    wt = tmp_path / "wt"
    wt.mkdir()
    (wt / "a.sml").write_text("cheat")
    calls = []

    def run(cmd, cwd=None):
        calls.append(cmd)
        return "?? a.sml\n" if cmd[:2] == ["git", "status"] else ""

    fagt.save_state(str(tmp_path / "st.json"), {"id": "2.10", "issue": 10, "worktree": str(wt)})
    fagt.cmd_giveup("x", run=run, log=str(tmp_path / "l"), state_path=str(tmp_path / "st.json"))
    assert ["git", "worktree", "remove", "--force", str(wt)] in calls
    assert ["git", "branch", "-D", "item/2.10"] in calls
    assert (tmp_path / "giveups" / "2.10" / "a.sml").read_text() == "cheat"


def test_next_refreshes_labels_first(tmp_path, monkeypatch):
    gh = Gh([issue(1, "2.1", ["ready"])])
    calls = []
    monkeypatch.setattr(fagt, "refresh", lambda: calls.append(1) or [])
    monkeypatch.setattr(fagt, "check_pending", lambda run: [])
    monkeypatch.setattr(fagt, "_resumable", lambda run, sp: None)
    monkeypatch.setattr(fagt, "_release_orphans", lambda run, sp: None)
    monkeypatch.setattr(fagt, "_item_text", lambda *a, **k: "x")
    monkeypatch.setattr(fagt, "claim", lambda *a, **k: True)
    fagt.cmd_next(run=gh, order=ORDER, log=str(tmp_path / "l"), sleep=lambda s: None,
                  state_path=str(tmp_path / "s"))
    assert calls


def test_human_mode_ranks_and_skips(monkeypatch, tmp_path):
    monkeypatch.setattr(fagt, "STATE_DIR", str(tmp_path))
    monkeypatch.setenv("FAGT_OFFER_NEEDS_HUMAN", "1")
    monkeypatch.setenv("FAGT_RANK", "B,C")
    monkeypatch.setenv("FAGT_SKIP", "C")
    monkeypatch.setattr(fagt, "_tried", lambda: set())
    assert fagt._human_mode()
    assert fagt._rank(["A", "B", "C", "D"]) == ["B", "A", "D"]


def test_giveup_in_human_mode_needs_a_real_attempt(tmp_path, monkeypatch):
    monkeypatch.setattr(fagt, "mail", lambda subj, body: None)
    monkeypatch.setattr(fagt, "_human_mode", lambda: True)
    monkeypatch.setattr(fagt, "usage_since", lambda p, s: {"turns": 2})
    fagt.save_state(str(tmp_path / "st.json"), {"id": "2.4", "issue": 4, "worktree": str(tmp_path)})
    rc, out = fagt.cmd_giveup("too large", run=Gh([]), log=str(tmp_path / "l"), state_path=str(tmp_path / "st.json"))
    assert rc == 1 and "SPLIT:" in out
    rc, _ = fagt.cmd_giveup("SPLIT: parts a, b", run=Gh([]), log=str(tmp_path / "l"), state_path=str(tmp_path / "st.json"))
    assert rc == 0


def test_next_prefers_the_item_with_most_dependants(tmp_path, monkeypatch):
    monkeypatch.setattr(fagt, "load_items", lambda: {})
    monkeypatch.setattr(fagt, "dep_graph", lambda its: ({"a": [], "b": [], "c": ["b"], "d": ["c"]}, []))
    items = {k: {} for k in "abcd"}
    assert fagt._rank_by_dependants(["a", "b", "c", "d"], items)[0] == "b"


def test_queue_file_replaces_launch_env(monkeypatch, tmp_path):
    monkeypatch.setattr(fagt, "STATE_DIR", str(tmp_path))
    monkeypatch.setattr(fagt, "SESSION", "s1")
    monkeypatch.setenv("FAGT_RANK", "D")
    monkeypatch.setenv("FAGT_SKIP", "C")
    (tmp_path / "rank-mode-s1").write_text("C B\n")
    (tmp_path / "skip-mode-s1").write_text("A\n")
    assert fagt._rank(["A", "B", "C", "D"]) == ["C", "B", "D"]
