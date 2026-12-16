from issues import body_for, labels_for, title_for, LABELS, theorem_name


def thm(**kw):
    r = {
        "id": "4.26", "kind": "Theorem", "title": "properties of (weak) adhesive HLR categories",
        "book_page": 96, "book_lines": "p96 l41 – p97 l25", "proof_kind": "full",
        "proof_latex": "SECRET PROOF TEXT",
        "diagrams": [{"label": "(1)", "tikzcd": "\\begin{tikzcd}A \\arrow[r] & B\\end{tikzcd}",
                      "facts": ["(1) is a pushout", "k \\in M"]}],
        "verify": {
            "statement_public": "Given a (weak) adhesive HLR category $(C, M)$ ...",
            "proof_outline": ["1. Use cube (4).", "2. GAP: the book omits this."],
            "deps": ["Def 4.9"],
            "formalisation_notes": "Note.",
            "uncertain_resolved": [{"note": "n", "resolution": "book-misprint", "detail": "id_c means id_C"}],
        },
    }
    r.update(kw)
    return r


def test_body_has_marker():
    assert "fagt-id: 4.26" in body_for(thm(), {})


def test_body_never_contains_proof_latex():
    body = body_for(thm(), {})
    assert "SECRET" not in body


def test_body_links_deps():
    body = body_for(thm(), {"4.9": 12})
    assert "- [ ] #12 Def 4.9" in body


def test_body_marks_gap_steps():
    assert "**GAP:**" in body_for(thm(), {})


def test_body_lists_misprints():
    assert "id_c means id_C" in body_for(thm(), {})


def test_labels_4_26():
    ls = labels_for(thm())
    for l in ["kind:thm", "ch:04", "part:II", "proof:book", "book-misprint", "blocked-deps"]:
        assert l in ls
    assert all(l in LABELS for l in ls)


def test_labels_claim_appendix():
    r = thm(id="A.6-c1", kind="Claim", proof_kind=None)
    ls = labels_for(r)
    assert "kind:claim" in ls and "ch:A" in ls and "part:A" in ls


def test_title_length():
    t = title_for(thm(title="x" * 300))
    assert len(t) <= 120 and t.startswith("Thm 4.26: ")


def test_body_escapes():
    r = thm()
    r["verify"]["statement_public"] = "a | b < c"
    body = body_for(r, {})
    # inside a fenced latex block, so no Markdown table or HTML is formed
    i = body.index("a | b < c")
    assert body.rfind("```latex", 0, i) > body.rfind("```\n", 0, i)


def test_theorem_name():
    assert theorem_name("4.26") == "fagt_4_26"
    assert theorem_name("6.29-u1") == "fagt_6_29_u1"
    assert theorem_name("A.17") == "fagt_A_17"


def test_uncertain_as_plain_strings():
    r = thm()
    r["verify"]["uncertain_resolved"] = ["fine: nothing to fix"]
    assert "book-misprint" not in labels_for(r)
    assert "## Book misprints" not in body_for(r, {})
