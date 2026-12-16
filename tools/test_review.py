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


def test_review_fail_closes_pr_and_logs(tmp_path):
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
    assert ["gh", "pr", "close", "5", "--comment", "statement review: FAIL: extra hypothesis"] in calls
    assert not any(c[:3] == ["gh", "pr", "merge"] for c in calls)
    rec = j.loads(open(tmp_path / "l").read())
    assert rec["event"] == "review" and rec["verdict"] == "FAIL" and rec["retries_429"] == 2
