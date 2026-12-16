"""Issue titles, bodies and labels for book items.

Public text only: statement_public, diagrams (tikz-cd + facts), our own proof
outline, deps, formalisation notes, misprint details. Never proof_latex.
"""
from items import normalise_dep

KIND_LABEL = {"Definition": "def", "Theorem": "thm", "Lemma": "lemma", "Fact": "fact",
              "Construction": "construction", "Assumption": "assumption", "Claim": "claim"}
KIND_SHORT = {"Definition": "Def", "Theorem": "Thm", "Lemma": "Lem", "Fact": "Fact",
              "Construction": "Constr", "Assumption": "Assum", "Claim": "Claim"}
CHAPTERS = [f"{n:02d}" for n in range(2, 14)] + ["A", "B", "C"]
PARTS = {"02": "I", "03": "I", "04": "II", "05": "II", "06": "II", "07": "II",
         "08": "III", "09": "III", "10": "III", "11": "III", "12": "III", "13": "IV",
         "A": "A", "B": "B", "C": "C"}

LABELS = {}
for k in KIND_LABEL.values():
    LABELS[f"kind:{k}"] = ("5319e7", f"Book item kind: {k}")
for c in CHAPTERS:
    LABELS[f"ch:{c}"] = ("bfd4f2", f"Chapter {c.lstrip('0')}" if c.isdigit() else f"Appendix {c}")
for p in sorted(set(PARTS.values())):
    LABELS[f"part:{p}"] = ("c5def5", f"Book part {p}" if p in "IIIV" else f"Appendix {p}")
for p, d in [("book", "book gives a full proof"), ("sketch", "book gives a sketch"),
             ("idea", "book gives a proof idea"), ("elsewhere", "proved elsewhere in the book"),
             ("none", "book gives no proof")]:
    LABELS[f"proof:{p}"] = ("fef2c0", d)
LABELS.update({
    "blocked-deps": ("e4e669", "Waits for items it depends on"),
    "ready": ("0e8a16", "All dependencies done; the prover may take it"),
    "in-progress": ("fbca04", "The prover is working on it"),
    "needs-human": ("d93f0b", "Prover gave up; Robert decides"),
    "review-failed": ("b60205", "Statement review rejected the last attempt"),
    "book-misprint": ("cccccc", "The book has a misprint in this item (see body)"),
})


def chapter(id):
    ch = id.split(".", 1)[0].replace("proof-", "")
    return f"{int(ch):02d}" if ch.isdigit() else ch


def proof_label(item):
    if item["kind"] in ("Definition", "Construction", "Assumption"):
        return None
    pk = str(item.get("proof_kind") or "none")
    if pk.startswith("elsewhere"):
        return "proof:elsewhere"
    return {"full": "proof:book", "sketch": "proof:sketch", "idea": "proof:idea"}.get(pk, "proof:none")


def _v(item):
    return item.get("verify") or {}


def _misprints(item):
    return [u for u in _v(item).get("uncertain_resolved") or []
            if isinstance(u, dict) and u.get("resolution") == "book-misprint"]


def labels_for(item):
    ls = [f"kind:{KIND_LABEL[item['kind']]}", f"ch:{chapter(item['id'])}",
          f"part:{PARTS[chapter(item['id'])]}"]
    p = proof_label(item)
    if p:
        ls.append(p)
    if _misprints(item):
        ls.append("book-misprint")
    ls.append("blocked-deps")
    return ls


def title_for(item):
    head = f"{KIND_SHORT[item['kind']]} {item['id']}: "
    text = item.get("title") or (_v(item).get("statement_public") or "")[:80]
    text = " ".join(str(text).split())
    return (head + text)[:120]


def theorem_name(id):
    return "fagt_" + id.replace(".", "_").replace("-", "_")


def _fence(lang, text):
    text = str(text).strip()
    ticks = "```"
    while ticks in text:
        ticks += "`"
    return f"{ticks}{lang}\n{text}\n{ticks}"


def body_for(item, numbers):
    v = _v(item)
    ids = set(numbers) | {item["id"]}
    out = ["## Source", "",
           f"Ehrig, Ehrig, Prange, Taentzer, *Fundamentals of Algebraic Graph Transformation* "
           f"(Springer 2006), {item['kind']} {item['id']}"
           + (f" ({item['title']})" if item.get("title") else "")
           + f", {item.get('book_lines') or 'p' + str(item.get('book_page'))}.", "",
           f"fagt-id: {item['id']}", "",
           "## Statement", "", _fence("latex", v.get("statement_public") or item.get("statement_latex") or "")]
    for d in item.get("diagrams") or []:
        if d.get("tikzcd"):
            out += ["", f"Diagram {d.get('label') or ''}".rstrip() + ":", "", _fence("latex", d["tikzcd"])]
        for f in d.get("facts") or []:
            out.append(f"- {_fence('', f) if '`' in f else '`' + f + '`'}")
    outline = v.get("proof_outline") or []
    if outline:
        out += ["", "## Proof outline (our summary of the book's proof)", ""]
        for s in outline:
            s = str(s)
            out.append(s.replace("GAP:", "**GAP:**", 1))
    deps = v.get("deps") or []
    if deps:
        out += ["", "## Depends on", ""]
        for d in deps:
            t = normalise_dep(d, ids | set(numbers))
            out.append(f"- [ ] #{numbers[t]} {d}" if t in numbers else f"- {d}")
    if v.get("formalisation_notes"):
        out += ["", "## Formalisation notes", "", str(v["formalisation_notes"])]
    mis = _misprints(item)
    if mis:
        out += ["", "## Book misprints", ""] + [f"- {u.get('detail') or u.get('note')}" for u in mis]
    name = theorem_name(item["id"])
    kind = "definition" if item["kind"] in ("Definition", "Construction", "Assumption") else "theorem"
    out += ["", "## Done when", "",
            f"- [ ] {kind} `{name}` exists and matches the statement above",
            "- [ ] one-line comment as in `docs/STYLE.md` (item, page, line, deps, proof)",
            "- [ ] `holbuild check` clean (no cheat, oracle or axiom)",
            "- [ ] statement review passed"]
    return "\n".join(out) + "\n"
