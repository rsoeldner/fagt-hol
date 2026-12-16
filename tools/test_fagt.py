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
