import json
from check_theories import check_script, check_timings, COMMENT

GOOD = """Theory graph2_1
Ancestors pred_set

(* Def 2.1 p21 l24 | deps: - | proof: book *)
Definition fagt_2_1_def:
  wf_graph G <=> T
End

(* Fact 2.5 p22 l10 | deps: Def 2.4 | proof: book *)
Theorem fagt_2_5:
  T
Proof
  (* 1 *) simp[]
QED
"""


def test_good_script_passes():
    assert check_script("graph/graph2_1Script.sml", GOOD) == []


def test_cheat_rejected():
    errs = check_script("x.sml", GOOD.replace("simp[]", "cheat"))
    assert any("cheat" in e for e in errs)


def test_axiom_and_mk_thm_rejected():
    for bad in ["new_axiom", "mk_thm", "Unsafe"]:
        assert check_script("x.sml", GOOD + f"\nval _ = {bad};\n")


def test_long_file_rejected():
    errs = check_script("x.sml", GOOD + "\n" * 1500)
    assert any("1500" in e for e in errs)


def test_missing_comment_rejected():
    s = GOOD.replace("(* Fact 2.5 p22 l10 | deps: Def 2.4 | proof: book *)\n", "")
    errs = check_script("x.sml", s)
    assert any("fagt_2_5" in e for e in errs)


def test_aux_lemma_needs_no_item_comment():
    s = GOOD + "\n(* aux for 2.5 *)\nTheorem fagt_2_5_aux_1:\n  T\nProof\n  simp[]\nQED\n"
    assert check_script("x.sml", s) == []


def test_comment_regex():
    assert COMMENT.match("(* Thm 4.26(1) p96 l41 | deps: Def 4.9, Fact 4.27 | proof: book *)")
    assert COMMENT.match("(* Claim 2.12-c1 p26 l3 | deps: - | proof: own *)")
    assert not COMMENT.match("(* Theorem 4.26 *)")


def test_slow_theory_rejected():
    events = [
        {"event": "node_started", "target": "graph2_1Theory", "_t": 0.0},
        {"event": "node_finished", "target": "graph2_1Theory", "outcome": "built", "_t": 121.0},
    ]
    errs = check_timings(events)
    assert any("graph2_1Theory" in e and "121" in e for e in errs)


def test_cached_theory_not_timed():
    events = [
        {"event": "node_started", "target": "a", "_t": 0.0},
        {"event": "node_finished", "target": "a", "outcome": "from_cache", "_t": 100.0},
    ]
    assert check_timings(events) == []
