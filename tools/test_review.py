import json
import os
import review


def test_verdict_pass():
    assert review.verdict("findings...\nPASS") == ("PASS", "")


def test_verdict_fail():
    assert review.verdict("x\nFAIL: extra hypothesis k IN M\n") == ("FAIL", "extra hypothesis k IN M")


def test_verdict_garbage_is_fail():
    v, why = review.verdict("I think it is fine")
    assert v == "FAIL" and "no verdict" in why


def test_verdict_pass_must_be_last_line():
    assert review.verdict("PASS\nbut wait, FAIL: wrong class")[0] == "FAIL"


def test_new_statements_from_diff():
    diff = """+++ b/graph/graph2_1Script.sml
+(* Def 2.1 p21 l24 | deps: - | proof: book *)
+Definition fagt_2_1_def:
+  wf_graph G <=> T
+End
+Theorem fagt_2_5:
+  !f. P f
+Proof
+  simp[]
+QED
"""
    s = review.statements_from_diff(diff)
    assert "Definition fagt_2_1_def:" in s and "wf_graph G <=> T" in s
    assert "Theorem fagt_2_5:" in s and "!f. P f" in s
    assert "simp[]" not in s


def test_review_fail_logs(tmp_path):
    import json as j
    calls = []

    def run(cmd, cwd=None):
        calls.append(cmd)
        if cmd[:3] == ["gh", "pr", "view"]:
            return j.dumps({"number": 5, "body": "Closes #3\n", "headRefName": "item/2.4"})
        if cmd[:3] == ["gh", "issue", "view"]:
            return j.dumps({"body": "stmt\nfagt-id: 2.4\n"})
        if cmd[:3] == ["gh", "pr", "diff"]:
            return "+Theorem fagt_2_4:\n+  T\n+Proof\n"
        return ""

    rc, out = review.review("5", run=run, log_path=str(tmp_path / "l"),
                            pi=lambda p: ("FAIL: extra hypothesis", {"turns": 1, "retries_429": 2}))
    assert rc == 1 and "extra hypothesis" in out
    assert not any(c[:3] == ["gh", "pr", "merge"] for c in calls)
    rec = j.loads(open(tmp_path / "l").read())
    assert rec["event"] == "review" and rec["verdict"] == "FAIL" and rec["retries_429"] == 2


def _fake_run(calls):
    import json as j

    def run(cmd, cwd=None):
        calls.append(cmd)
        if cmd[:3] == ["gh", "pr", "view"]:
            return j.dumps({"number": 5, "body": "Closes #3\n", "headRefName": "item/2.4"})
        if cmd[:3] == ["gh", "issue", "view"]:
            return j.dumps({"body": "stmt\nfagt-id: 2.4\n"})
        if cmd[:3] == ["gh", "pr", "diff"]:
            return "+Theorem fagt_2_4:\n+  T\n+Proof\n"
        return ""
    return run


def test_verdict_tolerates_markdown():
    assert review.verdict("ok\n**PASS**")[0] == "PASS"
    assert review.verdict("ok\n`FAIL: wrong class`") == ("FAIL", "wrong class")


def test_no_verdict_retries_then_keeps_pr_open(tmp_path):
    calls, asked = [], []
    rc, out = review.review("5", run=_fake_run(calls), log_path=str(tmp_path / "l"),
                            pi=lambda p: (asked.append(p) or "thinking only", {"turns": 1}))
    assert rc == 1 and "no verdict" in out
    assert len(asked) == review.NO_VERDICT_TRIES
    assert not any(c[:3] == ["gh", "pr", "close"] for c in calls)
    assert not any("--remove-label" in c and "in-progress" in c for c in calls)


def test_no_verdict_then_pass_merges(tmp_path):
    calls, answers = [], iter(["", "fine\nPASS"])
    rc, _ = review.review("5", run=_fake_run(calls), log_path=str(tmp_path / "l"),
                          pi=lambda p: (next(answers), {"turns": 1}))
    assert rc == 0 and any(c[:3] == ["gh", "pr", "merge"] for c in calls)


def test_fail_keeps_pr_open_for_a_force_push(tmp_path):
    calls = []
    rc, out = review.review("5", run=_fake_run(calls), log_path=str(tmp_path / "l"),
                            pi=lambda p: ("FAIL: extra hypothesis", {"turns": 1}))
    assert rc == 1 and "extra hypothesis" in out
    assert not any(c[:3] == ["gh", "pr", "close"] for c in calls)
    assert any(c[:3] == ["gh", "pr", "comment"] for c in calls)
    assert not any(c[:3] == ["gh", "pr", "merge"] for c in calls)


def test_reviewer_gets_skill_body_not_just_its_name():
    # --no-tools: the reviewer cannot read a --skill file, so the body goes in the system prompt
    import review
    argv = review.pi_argv("p")
    assert "--skill" not in argv
    body = argv[argv.index("--append-system-prompt") + 1]
    assert "PASS" in body and "name: fagt-review" not in body


def test_pass_on_green_pr_merges_now(tmp_path):
    # GitHub refuses --auto when CI is already green ("clean status"): merge directly
    calls, inner = [], _fake_run([])

    def run(cmd, cwd=None):
        calls.append(cmd)
        if cmd[:3] == ["gh", "pr", "merge"] and "--auto" in cmd:
            raise RuntimeError("gh pr merge 5: GraphQL: Pull request Pull request is in clean status")
        return inner(cmd, cwd)
    rc, _ = review.review("5", run=run, log_path=str(tmp_path / "l"),
                          pi=lambda p: ("ok\nPASS", {"turns": 1}))
    assert rc == 0
    assert any(c[:3] == ["gh", "pr", "merge"] and "--auto" not in c for c in calls)


def test_docs_only_paths():
    assert review.docs_only(["docs/MISPRINTS.md", "docs/skills/x/SKILL.md"])
    assert not review.docs_only(["docs/MISPRINTS.md", "tools/review.py"])
    assert not review.docs_only(["docs/ENCODING.md"])
    assert not review.docs_only(["graph/graph2_1Script.sml"])


def _docs_run(names, calls):
    import json as j

    def run(cmd, cwd=None):
        calls.append(cmd)
        if cmd[:3] == ["gh", "pr", "view"]:
            return j.dumps({"number": 7, "body": "Closes #8\n", "headRefName": "docs/x"})
        if cmd[:3] == ["gh", "issue", "view"]:
            return j.dumps({"body": "x\nfagt-id: docs-misprints\n"})
        if cmd[:4] == ["gh", "pr", "diff", "7"]:
            return names
        return ""
    return run


def test_review_docs_only_pass_merges(tmp_path):
    calls = []
    rc, out = review.review("7", _docs_run("docs/MISPRINTS.md\n", calls), str(tmp_path / "l.jsonl"))
    assert rc == 0 and "PASS" in out
    assert any(c[:3] == ["gh", "pr", "merge"] for c in calls)


def test_review_docs_only_fail_on_tools(tmp_path):
    calls = []
    rc, out = review.review("7", _docs_run("docs/a.md\ntools/fagt.py\n", calls), str(tmp_path / "l.jsonl"))
    assert rc == 1 and "tools/fagt.py" in out
    assert not any(c[:3] == ["gh", "pr", "merge"] for c in calls)


def test_verdict_accepts_more_wrappers():
    assert review.verdict("ok\n- PASS.")[0] == "PASS"
    assert review.verdict("ok\nVerdict: **PASS**")[0] == "PASS"
    assert review.verdict("ok\n> `PASS`\n\n")[0] == "PASS"
    assert review.verdict("ok\n**FAIL: extra hypothesis**") == ("FAIL", "extra hypothesis")
    assert review.verdict("PASS but not sure")[1].startswith("no verdict")


def test_no_verdict_is_logged_as_none_and_backs_off_on_429(tmp_path):
    waits, log = [], tmp_path / "l"
    rc, _ = review.review("5", run=_fake_run([]), log_path=str(log),
                          pi=lambda p: ("", {"turns": 1, "retries_429": 1}), sleep=waits.append)
    rows = [json.loads(l) for l in open(log)]
    assert rc == 1 and all(r["verdict"] == "NONE" for r in rows)
    assert len(rows) == review.NO_VERDICT_TRIES
    assert waits[:3] == [20, 40, 80] and len(waits) == review.NO_VERDICT_TRIES - 1


def test_reviewer_runs_with_low_thinking_and_says_it_has_no_tools():
    argv = review.pi_argv("p")
    assert argv[argv.index("--thinking") + 1] == review.THINKING == "minimal"


def test_no_verdict_raw_answer_is_kept(tmp_path, monkeypatch):
    monkeypatch.setenv("FAGT_LOG", str(tmp_path / "attempts.jsonl"))
    review.review("5", run=_fake_run([]), log_path=str(tmp_path / "l"),
                  pi=lambda p: ("only thinking", {"turns": 1}), sleep=lambda s: None)
    saved = sorted((tmp_path / "review-raw").iterdir())
    assert len(saved) == review.NO_VERDICT_TRIES and saved[0].read_text() == "only thinking"


def test_prompt_tells_the_reviewer_it_has_no_tools():
    prompts = []
    review.review("5", run=_fake_run([]), log_path="/dev/null", pi=lambda p: (prompts.append(p) or "PASS", {}))
    assert "NO tools" in prompts[0]


def test_long_prompt_goes_in_a_file_not_in_argv(monkeypatch):
    # Linux refuses a single argument over 128 KiB (E2BIG): 10.20-c1 had 24 theories
    seen = {}

    class P:
        returncode, stdout, stderr = 0, "", ""

    def fake_run(cmd, **kw):
        seen["cmd"] = cmd
        seen["file"] = cmd[-1][1:]
        seen["text"] = open(cmd[-1][1:], encoding="utf-8").read()
        return P()

    monkeypatch.setattr(review.subprocess, "run", fake_run)
    prompt = "é" * 200000 + "END"
    review.run_pi(prompt)
    assert seen["cmd"][-1].startswith("@") and seen["text"] == prompt
    assert max(len(a.encode()) for a in seen["cmd"]) < 131072
    assert not os.path.exists(seen["file"])
