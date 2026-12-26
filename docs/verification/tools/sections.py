"""Front sections of the verification document that are produced from records.

Each function returns LaTeX. front.tex names them by placeholders @SEC:<name>@;
gen.py fills them in. No number in these sections is typed by hand.
"""
import collections
import json
import os
import re
import subprocess

import gen
from gen import esc, holname, label

KINDS = ["Definition", "Construction", "Assumption", "Theorem", "Lemma", "Fact", "Claim", "Example",
         "Counterexample", "Remark", "Proof"]


def tex_table(cols, rows, spec=None, small=True):
    spec = spec or ("l" + "r" * (len(cols) - 1))
    out = [r"{\small" if small else "{", r"\begin{longtable}{" + spec + "}", r"\toprule",
           " & ".join(cols) + r"\\", r"\midrule", r"\endhead"]
    for r in rows:
        if r == "---":
            out.append(r"\midrule")
            continue
        out.append((r if isinstance(r, str) else " & ".join(str(c) for c in r)) + r"\\")
    out += [r"\bottomrule", r"\end{longtable}}"]
    return "\n".join(out)


def item_ref(doc, iid):
    if iid in doc.included:
        return r"\hyperref[item:" + label(iid) + "]{" + esc(iid) + "}"
    return esc(iid)


# ---------------------------------------------------------------- coverage

def coverage(doc):
    d = doc.d
    a = doc.decls
    chs = gen.CH_ORDER
    rows = []
    tot = collections.Counter()
    for ch in chs:
        ent = [k for k in d.items if gen.chap(k) == ch]
        iss = [k for k in d.issues if gen.chap(k) == ch]
        closed = [k for k in iss if d.issues[k]["state"] == "CLOSED"]
        hol = [k for k in iss if k in a]
        pr = [k for k in iss if any(p.get("mergedAt") for p in d.closes.get(d.issues[k]["number"], []))]
        rev = {x["id"] for x in d.attempts if x["event"] == "review" and x.get("verdict") == "PASS"}
        rv = [k for k in iss if k in rev]
        decl = sum(len(a.get(k, [])) for k in iss)
        c = dict(ent=len(ent), noiss=len([k for k in ent if k not in d.issues]), iss=len(iss), closed=len(closed),
                 hol=len(hol), decl=decl, pr=len(pr), rev=len(rv))
        tot.update(c)
        rows.append([esc(gen.CH_TITLE[ch].split(":")[0]) if not ch.isdigit() else ch] +
                    [c[k] for k in ("ent", "noiss", "iss", "closed", "hol", "decl", "pr", "rev")])
    rows.append("---")
    rows.append(["total"] + [tot[k] for k in ("ent", "noiss", "iss", "closed", "hol", "decl", "pr", "rev")])
    t1 = tex_table(["chapter", "entries", "no issue", "items", "closed", "with HOL", "HOL decls",
                    "merged PR", "review PASS"], rows)
    # by kind
    krows = []
    kt = collections.Counter()
    for k in KINDS:
        ent = [i for i in d.items if d.items[i]["kind"] == k]
        if not ent:
            continue
        iss = [i for i in ent if i in d.issues]
        hol = [i for i in iss if i in a]
        krows.append([k, len(ent), len(ent) - len(iss), len(iss), len(hol)])
        kt.update(dict(e=len(ent), n=len(ent) - len(iss), i=len(iss), h=len(hol)))
    krows.append("---")
    krows.append(["total", kt["e"], kt["n"], kt["i"], kt["h"]])
    t2 = tex_table(["book kind", "entries", "no issue", "items", "with HOL"], krows)
    # issues without a transcribed entry, items without HOL
    extra = sorted(k for k in d.issues if k not in d.items)
    tool = [k for k in extra if not gen._ID.match(k)]
    split = [k for k in extra if gen._ID.match(k)]
    nohol = sorted((k for k in d.items if k in d.issues and k not in a), key=gen.book_key)
    opened = [k for k in d.issues if d.issues[k]["state"] != "CLOSED"]
    # theorem and definition counts from the kernel dump
    rows_ = [r for r in d.thm.values() if r["kind"] in ("T", "D")]
    nth = sum(1 for r in rows_ if r["kind"] == "T")
    nde = sum(1 for r in rows_ if r["kind"] == "D")
    bad = [r for r in rows_ if r["nhyp"] or [t for t in r["tags"] if t != "DISK_THM"]]
    ax = [r for r in d.thm.values() if r["kind"] == "A"]
    s = []
    s.append(r"\section{Counts}")
    s.append(
        f"The book transcription has {kt['e']} entries (every numbered definition, theorem, example, remark and "
        "so on, and the unnumbered claims, constructions and usages inside them, which the transcription numbers "
        r"\texttt{-cN} and \texttt{-uN}). "
        f"{len(d.issues) - len(tool) - len(split)} of them became an item with a GitHub issue (items split off "
        "later, such as 3.6-u1 or 4.3-c3, were added to the transcription as entries of their own). "
        + (f"{len(split)} items have no transcribed entry: {', '.join(esc(k) for k in sorted(split, key=gen.book_key))}. "
           if split else "") +
        f"{len(tool)} further issues are about the tools and are not counted here. "
        f"{kt['n']} entries have no issue of their own; Appendix~\\ref{{ch:noitem}} lists each with the reason.")
    s.append(
        f"At origin/main {esc(d.rev[:8])} the project has {len(d.thys)} theories with {nth} theorems and {nde} "
        f"definitions (including the theorems HOL derives for datatypes and records). "
        f"Of these, {len(bad)} have a hypothesis or a tag other than \\texttt{{DISK\\_THM}}, and {len(ax)} axioms "
        "are declared. " + (f"{len(opened)} issues are open: " + ", ".join(esc(k) for k in opened) + "."
                            if opened else "No item issue is open."))
    if nohol:
        s.append("Items with an issue but no HOL declaration: " + ", ".join(
            item_ref(doc, k) + " (\\#" + str(d.issues[k]["number"]) + ", closed as "
            + (d.issues[k].get("stateReason") or d.issues[k]["state"]).lower().replace("_", " ") + ")"
            for k in nohol) + "; Section~\\ref{sec:open} gives the reasons.")
    s.append(r"\section{By chapter}")
    s.append("Columns: transcribed entries; entries without an issue; items (issues, including split-off items); "
             "closed issues; items with at least one HOL declaration on origin/main; number of those declarations; "
             "items with a merged PR that closes the issue; items with a statement review PASS in the log.")
    s.append(t1)
    s.append(r"\section{By book kind}")
    s.append("Kinds as the transcription gives them; split-off items are not counted here.")
    s.append(t2)
    return "\n\n".join(s)


# ---------------------------------------------------------------- misprints

# Classified by the document author after reading every note (issue section "Book misprints"
# and MISPRINTS.md row). REFUTED: the printed form is false and these HOL theorems show it.
# FALSE: false, incomplete or ill-formed as printed, by a paper argument only.
REFUTED = {
    "4.11-c4": ["fagt_4_20_aux_12", "fagt_4_20_aux_13"],
    "4.20": ["fagt_4_20_aux_12", "fagt_4_20_aux_13"],
    "10.16-c2": ["fagt_10_16_c2_aux_noid", "fagt_10_16_c2_aux_uniq"],
    "10.20-c1": ["fagt_10_20_c1_aux_c1r"],
    "13.13": ["fagt_13_13_aux_cex2"],
    "A.31-c6": ["fagt_A_31_c6"],
}
FALSE = {
    "4.3-c2": "the printed pair m', g' has different codomains, so ``jointly surjective'' is ill-formed",
    "7.23": "a needed hypothesis (atomic constraints PC(a) with a in M) is missing",
    "9.6-u1": "noOfPars = n-1 is not a term of the data signature",
    "12.10-c2": "the list of quotients is incomplete for M'_2",
    "A.39": "the power set functor does not preserve all pullbacks",
}

# Items whose printed form the document author found wrong although the issue has no book-misprint label.
UNLABELLED = {
    "3.17-c3": ("other", [], "The book prints $G_5$ as the target of the step via setTurn1; it is $G_2$ (issue note)."),
    "3.35-c2": ("refuted", ["fagt_3_35_c2_aux_nlc"],
                "All critical pairs of MutualExclusion are strictly confluent, hence the system is locally confluent "
                "(p. 62). False on all typed graphs; true on the graphs reachable from S (DECISIONS.md, row of 2026-12-24)."),
    "3.48-c2": ("false", [], "The equivalence with the conjunction over all $i \\in I$. False for a non-injective "
                "$x_i$ (paper argument of the supervisor, given at the item); the issue restricts to injective "
                "$x_i$, and Fact 7.9 prints the corrected $I'$."),    "6.21-c1": ("false", [], "``We then have the following five critical pairs (up to isomorphism)'' (p. 141). "
                "Read as a complete list, wrong: three parallel edges give a further critical pair (issue NOTES, "
                "checked on paper)."),
    "10.4-c3": ("other", [], "The drawing on p. 210 labels the left foot $AG_2$ and draws Method and Class there; "
                "the transformation starts at $AG_1$ (issue NOTES). The statement uses $AG_1$."),
}


def misprints(doc):
    d = doc.d
    mrows = {}
    for l in open(os.path.join(gen.SRC, "docs", "MISPRINTS.md"), encoding="utf-8"):
        m = re.match(r"^\| #(\d+) \| ([^|]+) \| (.*) \| (.*) \|\s*$", l)
        if m:
            mrows[int(m.group(1))] = (m.group(2).strip(), m.group(3).strip(), m.group(4).strip())
    lab = [x for x in d.issue_by_num.values() if any(l["name"] == "book-misprint" for l in x["labels"])]
    rev = {x["number"]: k for k, x in d.issues.items()}
    out = []
    groups = {"refuted": [], "false": [], "other": []}
    for x in sorted(lab, key=lambda x: gen.book_key(rev.get(x["number"], "zz"))):
        iid = rev.get(x["number"], "?")
        r = d.items.get(iid) or {}
        body = x["body"] or ""
        m = re.search(r"## Book misprints\n\n(.*?)(\n## |\Z)", body, re.S)
        note = m.group(1).strip() if m else ""
        row = mrows.get(x["number"])
        if iid in REFUTED:
            g, cex = "refuted", REFUTED[iid]
        elif iid in FALSE:
            g, cex = "false", []
        else:
            g, cex = "other", []
        for n in cex:
            doc.check_name(n, "misprint " + iid)
        groups[g].append((iid, x, r, row, note, cex))
    for iid, (g, cex, txt) in UNLABELLED.items():
        x = d.issues[iid]
        if any(l["name"] == "book-misprint" for l in x["labels"]):
            doc.errs.append(f"misprint classification: {iid} is listed as unlabelled but has the label")
        for n in cex:
            doc.check_name(n, "misprint " + iid)
        groups[g].append((iid, x, d.items.get(iid) or {}, None, "UNLABELLED:" + txt, cex))
    for k in list(REFUTED) + list(FALSE):
        if k not in rev.values() or not any(rev.get(x["number"]) == k for x in lab):
            doc.errs.append(f"misprint classification names {k}, which has no book-misprint issue")
    heads = {
        "refuted": ("Printed statements refuted in HOL",
                    "The printed form is false, and a HOL theorem on origin/main proves that (named in the last "
                    "column). The item's theorem states the corrected claim."),
        "false": ("Printed statements judged false, incomplete or ill-formed, not refuted in HOL",
                  "The printed form is judged wrong in the issue, by a paper argument (given in the issue); no HOL "
                  "theorem refutes it. The item's theorem states the corrected claim."),
        "other": ("Misprints that do not change what is claimed",
                  "Wrong letters, indices, references and spelling, or errors in the book's proof text only. "
                  "The statement the HOL proves is the evident intended one; the item says so where it matters."),
    }
    out.append(
        f"{len(lab)} issues carry the label \\texttt{{book-misprint}}. "
        f"{len([x for x in lab if x['number'] in mrows])} of them have a row in MISPRINTS.md, which the tables "
        "quote (what the book prints; what we prove or use instead). For the "
        f"{len([x for x in lab if x['number'] not in mrows])} without a row, the tables quote the issue's section "
        "``Book misprints''. The document author read every note and sorted them into the three groups below; "
        "the HOL theorems named in the first group exist at origin/main (the generator checks the names). "
        "Several notes concern only the book's proof text; they are listed so that the record is complete. "
        f"The tables also list {len(UNLABELLED)} items whose issue has no such label, but whose printed form the "
        "document author found wrong; they are marked ``no label''.")
    for g in groups:
        groups[g].sort(key=lambda t: gen.book_key(t[0]))
    for g in ("refuted", "false", "other"):
        h, intro = heads[g]
        out.append(r"\section{" + h + "}")
        out.append(intro)
        rows = []
        for iid, x, r, row, note, cex in groups[g]:
            page = esc(r.get("book_lines") or "")
            if note.startswith("UNLABELLED:"):
                printed = doc.prose_tex(note[len("UNLABELLED:"):], "misprint " + iid)
                instead = r"\emph{(no book-misprint label, no MISPRINTS.md row; see the item)}"
            elif row:
                printed, instead = esc(row[1]), esc(row[2])
            else:
                printed, instead = esc(re.sub(r"\s+", " ", note)), r"\emph{(no MISPRINTS.md row)}"
            rows.append(r"\parbox[t]{1.4cm}{" + item_ref(doc, iid) + r"\\{\footnotesize\#" + str(x["number"])
                        + (r" no label" if note.startswith("UNLABELLED:") else "") + "}}"
                        + " & " + r"\parbox[t]{1.9cm}{\raggedright\footnotesize " + page + "}"
                        + " & " + r"\parbox[t]{5.2cm}{\raggedright\footnotesize " + printed + "}"
                        + " & " + r"\parbox[t]{5.2cm}{\raggedright\footnotesize " + instead
                        + ((r"\\\emph{Refuted by} " + ", ".join(holname(c) for c in cex)) if cex else "")
                        + ((r"\\\emph{Why:} " + esc(FALSE[iid])) if g == "false" and iid in FALSE else "") + "}")
        out.append(tex_table(["item", "page", "the book prints", "we prove or use instead"], rows,
                             spec="llll", small=True))
    return "\n\n".join(out)


# ---------------------------------------------------------------- decisions

TOPICS = [
    ("split", "Splits and new items",
     r"\bsplit|New item|own items|Book-data items|not formalised: closed"),
    ("size", "Size hypotheses (allowed difference 5) and other hypotheses",
     r"INFINITE|distinct elements|FINITE P|size hypothesis|all pullbacks"),
    ("tag", "Tagged categories and morphism classes (allowed difference 10)", r"tag_cat|tagged"),
    ("enc", "Encodings of definitions", r"^(Def|`is_hom`|Blocked items)"),
    ("read", "Readings of individual statements", r"."),
]


def decisions(doc):
    rows = gen.decision_rows()
    NR = r"\emph{(not recorded)}"
    groups = collections.OrderedDict((t[0], []) for t in TOPICS)
    for r in rows:
        txt = r["decision"] + " " + (r["dev"] or "")
        for key, _, rx in TOPICS:
            if re.search(rx, r["decision"] if key == "enc" else txt):
                groups[key].append(r)
                break
    if sum(len(g) for g in groups.values()) != len(rows):
        gen.die([f"decisions: {len(rows)} rows, {sum(len(g) for g in groups.values())} printed"])
    nshort = [r for r in rows if r["short"]]
    out = [f"DECISIONS.md has {len(rows)} rows ({sum(1 for r in rows if r['date'] != 'earlier')} dated, "
           f"{sum(1 for r in rows if r['date'] == 'earlier')} dated ``earlier''). "
           + (f"{len(nshort)} rows (file lines {', '.join(str(r['line']) for r in nshort)}) have fewer cells "
              "than the table's six; their missing cells are marked ``not recorded''. " if nshort else "") + " Each is given here in full, with its date, who decided, the "
           "deviation, the items affected and the PR, grouped by topic (by script, on the words of the row; "
           "a row appears once). The column ``by'' is quoted as recorded. Only rows whose ``by'' says that Robert decided or "
           "approved (``Robert'', ``Robert, option A'', ``Robert approved'', ``approved by Robert'') count as seen by "
           "Robert in Part~II; ``Robert may reverse'', ``for Robert'' and ``needs Robert's approval'' do not; "
           "``Fable under Robert's rule'' means a Fable model decided under Robert's standing rule of "
           "2026-12-24 that unclear encoding questions go to a Fable subagent, keeping closest to the book; "
           "``supervisor'' and ``conductor-main'' are the coordinating agent sessions. "
           "The items in Part~II of this document cite these rows where they apply."]
    printed = 0
    for key, title, _ in TOPICS:
        if not groups[key]:
            continue
        out.append(r"\section{" + title + f"}} ({len(groups[key])} rows)")
        for r in sorted(groups[key], key=lambda r: r["date"]):
            def cell(k):
                return doc.prose_tex(md(r[k]), "DECISIONS", check=False) if r[k] is not None else NR
            out.append(r"\paragraph{" + esc(r["date"]) + ", " + (esc(r["by"]) if r["by"] is not None else NR) + ".}" +
                       cell("decision") +
                       (r" \emph{Deviation:} " + cell("dev") if r["dev"] != "" else "") +
                       r" \emph{Items:} " + cell("items") +
                       (r" \emph{PR:} " + (esc(r["pr"]) if r["pr"] is not None else NR) if r["pr"] != "" else "") + ".")
            printed += 1
    if printed != len(rows):
        gen.die([f"decisions: {len(rows)} rows in DECISIONS.md, {printed} printed"])
    return "\n\n".join(out)


def md(s):
    """Markdown cell -> LaTeX text: escape outside backticks; backticks stay for prose_tex."""
    parts = re.split(r"(`[^`\n]*`)", s)
    return "".join(r"\texttt{" + esc(p[1:-1]) + "}" if p.startswith("`") and len(p) > 1 and p.endswith("`")
                   else esc(p).replace("`", "'") for p in parts)


# ---------------------------------------------------------------- hypotheses across items

def hyp_lists(doc):
    d = doc.d
    out = []
    pats = [
        ("zc", r"zc \w+ = \w+", "the sort-representative hypothesis `zc s = s` (or its form for one sort)"),
        ("INFINITE", r"INFINITE", "an `INFINITE univ` hypothesis on some type"),
        ("DISJOINT", r"DISJOINT", "a `DISJOINT` hypothesis (normalised attributed type graphs, difference 12)"),
        ("pb_inj", r"pb_inj", "an injective pairing function `pb_inj` (pullback objects coded in one type)"),
        ("distinct", r"∃\w+ \w+\. \w+ ≠ \w+\)", "two distinct elements in a type"),
        ("io", r"\(∃io\.", "an injection `io` of the operation symbols into the carrier type"),
        ("allpb", r"\(∀[^()⇒]*⇒\s*∃[^.]*\.\s*is_pullback", "a statement that all pullbacks (of some category, or of a class of spans) exist; the pattern also matches where this is a conclusion"),
        ("allpo", r"\(∀[^()⇒]*⇒\s*∃[^.]*\.\s*is_pushout", "a statement that all pushouts (of some category, or of a class of spans) exist; the pattern also matches where this is a conclusion, as in Claim 7.12-c2"),
    ]
    for key, rx, what in pats:
        hits = []
        for iid, decls in sorted(doc.decls.items(), key=lambda kv: gen.book_key(kv[0])):
            if iid not in d.issues:
                pass
            for dx in decls:
                if dx["kind"] == "Definition":
                    continue
                row = doc.row(dx)
                if row and re.search(rx, row["text"]):
                    hits.append(iid)
                    break
        out.append((key, what, hits))
    return out


def hypotheses(doc):
    out = ["The script looked for the following patterns in the HOL theorem of every item (definitions "
           "excluded). It finds only these patterns: a hypothesis of another form is found only by reading the "
           "item, and the items' notes name those that the author found. Each item listed says in its notes "
           "why the hypothesis is there and whether the book states it (the book does state, for example, "
           "that D has pushouts in Fact A.37); the generator fails if the notes do not mention it."]
    for key, what, hits in hyp_lists(doc):
        by = collections.Counter(gen.chap(h) for h in hits)
        out.append(r"\paragraph{" + doc.prose_tex(what, "hyp") + f".}} {len(hits)} items"
                   + (" (" + ", ".join(f"ch.~{c}: {n}" for c, n in sorted(by.items(), key=lambda t: gen.book_key(t[0] + '.0'))) + ")"
                      if hits else "") + ": " + ", ".join(item_ref(doc, h) for h in hits) + ".")
    return "\n\n".join(out)


# ---------------------------------------------------------------- findings from prose

def findings(doc):
    # findings with the same text at several items are one bullet, listing the items
    by_text = collections.OrderedDict()
    for iid, p in sorted(doc.prose.items(), key=lambda kv: gen.book_key(kv[0])):
        for f in p["meta"].get("findings", []):
            by_text.setdefault(f, []).append(iid)
    out = []
    for f, iids in by_text.items():
        out.append(r"\item " + ", ".join(item_ref(doc, i) for i in iids) + ": "
                   + doc.prose_tex(f, "finding " + iids[0]))
    if not out:
        return "None so far."
    return "\\begin{itemize}\n" + "\n".join(out) + "\n\\end{itemize}"


def needs_human(doc):
    d = doc.d
    rev = {x["number"]: k for k, x in d.issues.items()}
    out = []
    for x in sorted(d.issue_by_num.values(), key=lambda x: gen.book_key(rev.get(x["number"], "zz"))):
        ls = [l["name"] for l in x["labels"]]
        if "needs-human" in ls or "wontfix" in ls or x.get("stateReason") == "NOT_PLANNED":
            iid = rev.get(x["number"], "?")
            out.append(r"\item " + item_ref(doc, iid) + f" (\\#{x['number']}, {esc(x['state'].lower())}"
                       + (", " + esc(x.get('stateReason', '').lower().replace('_', ' ')) if x.get("stateReason") else "")
                       + "; labels " + ", ".join(esc(l) for l in ls if l in ("needs-human", "wontfix", "book-misprint"))
                       + ").")
    return "\\begin{itemize}\n" + "\n".join(out) + "\n\\end{itemize}"


# ---------------------------------------------------------------- timeline

def short_model(m):
    m = (m or "").split("/")[-1]
    return {"": "(no model name)", "auto": "pool router (no answer)",
            "docs-only": "docs-only check (no model)"}.get(m, m)


def utc(ts):
    """ISO time with any offset -> 'YYYY-MM-DD HH:MM:SS' in UTC."""
    import datetime
    t = datetime.datetime.fromisoformat(ts.replace("Z", "+00:00"))
    if t.tzinfo is None:
        gen.die([f"timeline: time without zone: {ts}"])
    return t.astimezone(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S")


def timeline(doc):
    d = doc.d
    A = d.attempts
    out = []
    first = {}
    for a in A:
        if a["event"] == "submit":
            m = short_model(a.get("model"))
            first.setdefault(m, a["ts"])
    commits = subprocess.run(["git", "-C", gen.REPO, "log", "origin/main", "--reverse", "--format=%aI"],
                             capture_output=True, text=True).stdout.split()
    merged = sorted(p["mergedAt"] for p in d.prs if p.get("mergedAt"))
    out.append(r"\section{Milestones}")
    ms = [("first commit on main (design and setup plan)", commits[0] if commits else "?"),
          ("first item started (2.1)", next(a["ts"] for a in A if a["event"] == "start")),
          ("first PR merged", merged[0] if merged else "?")]
    for m, ts in sorted(first.items(), key=lambda t: t[1]):
        if m == "(no model name)":
            continue
        ms.append((f"first submit by {m}", ts))
    ms.append(("last PR merged in this count", merged[-1] if merged else "?"))
    ms.append(("last commit on main in this count", commits[-1] if commits else "?"))
    out.append(tex_table(["event", "time (UTC)"], [[esc(a), esc(utc(b))] for a, b in ms], spec="ll"))
    # per day
    days = sorted({utc(a["ts"])[:10] for a in A} | {utc(m)[:10] for m in merged})
    models = [m for m, _ in sorted(first.items(), key=lambda t: t[1])]
    cnt = collections.defaultdict(collections.Counter)
    for a in A:
        day = utc(a["ts"])[:10]
        cnt[day][a["event"]] += 1
        if a["event"] == "submit":
            cnt[day]["s:" + short_model(a.get("model"))] += 1
        if a["event"] == "review":
            cnt[day]["r:" + a.get("verdict", "?")] += 1
    for m in merged:
        cnt[utc(m)[:10]]["merged"] += 1
    for x in d.issue_by_num.values():
        if x.get("closedAt"):
            cnt[utc(x["closedAt"])[:10]]["closed"] += 1
    abbrev = {m: m.replace("claude-", "").replace("deepseek-v4.1-flash-1214", "deepseek")
              .replace("(no model name)", "no model") for m in models}
    rows = []
    for day in days:
        c = cnt[day]
        rows.append([day[5:], c["start"]] + [c["s:" + m] for m in models] +
                    [c["giveup"], c["r:PASS"], c["r:FAIL"], c["merged"], c["closed"]])
    tot = ["total", sum(r[1] for r in rows)] + [sum(r[2 + i] for r in rows) for i in range(len(models))] + \
          [sum(r[2 + len(models) + i] for r in rows) for i in range(5)]
    rows += ["---", tot]
    out.append(r"\section{Activity by day}")
    out.append("From attempts.jsonl (start, submit, giveup, review), the PR list (merged) and the issue list "
               "(closed); days in UTC. A start opens one attempt on one item; a submit is an attempt that "
               "built and opened a PR; a giveup ends an attempt without one. ``submit'' columns are by model.")
    out.append(tex_table(["day", "starts"] + [r"\rotatebox{90}{submit " + esc(abbrev[m]) + "}" for m in models]
                         + ["giveups", "rev.\\ PASS", "rev.\\ FAIL", "PRs merged", "issues closed"], rows))
    # what the log does not show
    nomodel = sum(1 for a in A if a["event"] == "submit" and not a.get("model"))
    out.append(r"\section{What the log does not show}")
    out.append(
        "Start records carry no model name, so the table cannot say which model began an attempt; only "
        f"submits, giveups and reviews name one. {nomodel} submits have no model name. The log has no record "
        "of workers being added or removed; the first submit of each model is the earliest evidence that it "
        "worked on items. Statement reviews before the review tool logged a model are missing or carry an "
        "unspecific name. Work done outside the item loop (encoding changes, splits, the supervisor's and "
        "Robert's decisions) appears in git and in DECISIONS.md, not in this log. All times here are in UTC; git "
        "records the committer's offset (+01:00), which is converted.")
    return "\n\n".join(out)


# ---------------------------------------------------------------- cost

PRICE_OPUS = (4, 20, 0.2, 8)


def cost(doc):
    script = os.path.expanduser("~/fagt-logs/fagt-cost.py")
    cache = os.path.join(gen.CACHE, "cost.txt")
    if not os.path.exists(cache):
        r = subprocess.run(["python3", "-I", script], capture_output=True, text=True, cwd="/tmp", timeout=1200)
        open(cache, "w").write(r.stdout)
    txt = open(cache).read()
    date = open(cache + ".date").read().strip() if os.path.exists(cache + ".date") else "?"
    rows = []
    tot = collections.Counter()
    est_rows = []
    for l in txt.splitlines():
        m = re.match(r"^(\S+/\S+) (\S+) (\S+) (\{.*\})$", l)
        if not m:
            continue
        model = m.group(1)
        v = json.loads(m.group(4).replace("'", '"'))
        name = model.split("/")[-1]
        if name == "default":
            name = "(no model name)"
        if v["cost"] == 0 and "deepseek" not in model:
            est = (v["inp"] * PRICE_OPUS[0] + v["out"] * PRICE_OPUS[1] + v["cr"] * PRICE_OPUS[2]
                   + v["cw"] * PRICE_OPUS[3]) / 1e6
            c = f"{est:,.2f} est."
            tot["est"] += est
        elif "deepseek" in model:
            c = "flat fee"
        else:
            c = f"{v['cost']:,.2f}"
            tot["cost"] += v["cost"]
        prov = "Baudwell" if "baudwell" in model else "Claude"
        rows.append([esc(name.replace("claude-", "").replace("-1214", "")), m.group(2)[5:] + "--" + m.group(3)[5:],
                     f"{v['calls']:,}", f"{v['inp']:,}",
                     f"{v['cw']:,}", f"{v['cr']:,}", f"{v['out']:,}", c])
        for k in ("calls", "inp", "cw", "cr", "out"):
            tot[k] += v[k]
    rows.append("---")
    rows.append(["total", "", f"{tot['calls']:,}", f"{tot['inp']:,}", f"{tot['cw']:,}", f"{tot['cr']:,}",
                 f"{tot['out']:,}", f"{tot['cost']:,.2f} + {tot['est']:,.2f}"])
    # review tokens from attempts.jsonl
    rv = collections.defaultdict(collections.Counter)
    for a in doc.d.attempts:
        if a["event"] == "review":
            m = short_model(a.get("model"))
            rv[m]["n"] += 1
            for k in ("tokens_in", "tokens_cache", "tokens_out"):
                rv[m][k] += a.get(k) or 0
    rrows = [[esc(m), c["n"], f"{c['tokens_in']:,}", f"{c['tokens_cache']:,}", f"{c['tokens_out']:,}"]
             for m, c in sorted(rv.items(), key=lambda t: -t[1]["n"])]
    out = []
    out.append(
        f"Counted on {esc(date)} with the project's cost script, which reads the saved transcripts of the agent "
        "sessions and adds up the tokens of every model call. Columns: calls, input tokens, cache writes, cache "
        "reads, output tokens, and the cost in USD at API list prices.")
    out.append(r"{\footnotesize\setlength{\tabcolsep}{3pt}" + tex_table(
        ["model", "days", "calls", "input", "cache wr.", "cache read", "output", "USD"],
        rows, spec="llrrrrrr", small=False) + "}")
    out.append(
        r"\begin{itemize}"
        r"\item The Claude figure is a reference at API list prices, not money paid: the work ran on a Max "
        r"subscription. Baudwell (deepseek-v4.1-flash) is a flat 25 USD per month; its tokens are shown, its "
        r"cost is not."
        r"\item Calls with no recorded price (claude-opus-5-6, and calls without a model name) are an estimate at "
        r"Opus 5.5 prices: 4 / 20 / 0.2 / 8 USD per million tokens for input / output / cache read / one-hour "
        r"cache write. The total shows the priced part and the estimate separately."
        r"\item Not included: the statement reviews, which ran without a saved transcript (their tokens, as the "
        r"review tool logged them, are in the second table); and work on the laptop, such as transcribing the "
        r"book."
        r"\item Sessions were picked by whether they mention the project, so a few calls may be wrongly included "
        r"or missed."
        r"\end{itemize}")
    out.append("Statement reviews, from attempts.jsonl (input, cached and output tokens as logged per review):")
    out.append(tex_table(["model", "reviews", "input", "cached", "output"], rrows))
    out.append("``pool router (no answer)'' are review tries on 2026-12-17 where the router returned nothing; "
               "they count as FAIL with zero tokens. ``docs-only check'' is the scripted check for PRs that "
               "change only documentation; no model is called.")
    return "\n\n".join(out)


# ---------------------------------------------------------------- entries without an item

def noitem(doc):
    d = doc.d
    a = doc.decls
    out = []
    no = sorted([k for k in d.items if k not in d.issues], key=gen.book_key)
    groups = collections.OrderedDict([("hol", []), ("parts", []), ("notformal", []), ("proof", []), ("other", [])])
    for k in no:
        r = d.items[k]
        v = r.get("verify") or {}
        parts = sorted([p for p in d.issues if re.match(re.escape(k) + r"-[cu]\d+$", p)], key=gen.book_key)
        allparts = sorted([p for p in d.items if re.match(re.escape(k) + r"-[cu]\d+$", p)], key=gen.book_key)
        if k in a:
            groups["hol"].append((k, parts))
        elif k.startswith("proof-"):
            groups["proof"].append((k, parts))
        elif v.get("formalisable") == "no":
            groups["notformal"].append((k, v.get("formalisation_notes") or v.get("why_not") or ""))
        elif parts:
            groups["parts"].append((k, parts, [p for p in allparts if p not in parts]))
        else:
            groups["other"].append((k, parts))
    reason = doc.prose
    out.append(f"{len(no)} transcribed entries have no issue of their own. They fall into five groups.")
    out.append(r"\section{Entries with a HOL statement but no issue}")
    out.append("These entries are stated in HOL directly (their comment line names them), as part of the work "
               "on their parts:")
    out.append(r"\begin{itemize}" + "".join(
        r"\item " + esc(k) + " (" + esc(d.items[k]["kind"]) + ", " + esc(d.items[k].get("book_lines") or "")
        + "): " + ", ".join(holname(x["name"]) for x in a[k]) + "; parts with issues: "
        + ", ".join(item_ref(doc, p) for p in parts) + "." for k, parts in groups["hol"]) + r"\end{itemize}")
    out.append(r"\section{Entries covered by their parts}")
    out.append(
        "The transcription numbers the claims and constructions inside an example or remark as "
        r"\texttt{-cN} and \texttt{-uN}; each of those became an item. The entry itself (the frame text of "
        "the example or remark) has no further statement. Whether the parts together cover all that the "
        "entry asserts is judged at the parts: the notes of the parts say where a sentence of the entry is "
        "not formalised. Parts without an issue are marked; they are in the next group.")
    rows = []
    for k, parts, missing in groups["parts"]:
        rows.append(r"\parbox[t]{1.3cm}{" + esc(k) + "} & " + r"\parbox[t]{2.2cm}{\raggedright\footnotesize "
                    + esc(d.items[k]["kind"]) + ", " + esc(d.items[k].get("book_lines") or "") + "} & "
                    + r"\parbox[t]{11cm}{\raggedright\footnotesize " + ", ".join(item_ref(doc, p) for p in parts)
                    + ("; \\textbf{without issue:} " + ", ".join(esc(p) for p in missing) if missing else "") + "}")
    out.append(tex_table(["entry", "kind, lines", "parts with an issue"], rows, spec="lll"))
    out.append(r"\section{Claims judged not formalisable}")
    out.append("The transcription's verification pass marked these claims as not formalisable; no issue was "
               "opened. The reason is the transcription's note, quoted, or the document author's where it "
               "gives none.")
    out.append(r"\begin{itemize}" + "".join(
        r"\item " + esc(k) + " (" + esc(d.items[k].get("book_lines") or "") + "). \\emph{Book:} "
        + gen.book_tex(d.items[k]["statement_latex"]) + " \\emph{Why not:} "
        + (esc(why) if why else doc.prose_tex((reason.get(k) or {}).get("text", "") or "(no note)", k))
        for k, why in groups["notformal"]) + r"\end{itemize}")
    out.append(r"\section{Proofs in Appendix C}")
    out.append("Appendix C of the book holds proofs of statements stated earlier; the statements are items "
               "of their own chapters. Two parts of C have issues of their own: "
               + ", ".join(item_ref(doc, k) for k in sorted(d.issues, key=gen.book_key) if gen.chap(k) == "C")
               + ".")
    out.append(r"\begin{itemize}" + "".join(
        r"\item " + esc(k) + " (" + esc(d.items[k].get("title") or "") + ", " + esc(d.items[k].get("book_lines") or "")
        + "): the proof of " + item_ref(doc, k.replace("proof-", "")) + "." for k, _ in groups["proof"]) + r"\end{itemize}")
    out.append(r"\section{Other entries}")
    out.append("Remarks with no statement of their own (notation, or explanation). The reason is the document "
               "author's.")
    items = []
    for k, _ in groups["other"]:
        p = reason.get(k)
        if not p or not p["text"]:
            doc.errs.append(f"appendix: entry {k} without an issue needs prose (## {k}) giving the reason")
            continue
        items.append(r"\item " + esc(k) + " (" + esc(d.items[k]["kind"]) + ", " + esc(d.items[k].get("book_lines") or "")
                     + "): " + doc.prose_tex(p["text"], k))
    out.append(r"\begin{itemize}" + "".join(items) + r"\end{itemize}")
    return "\n\n".join(out)


def noissue_count(doc):
    return str(sum(1 for k in doc.d.items if k not in doc.d.issues))


SECTIONS = dict(noissue_count=noissue_count, coverage=coverage, misprints=misprints, decisions=decisions, hypotheses=hypotheses,
                findings=findings, needs_human=needs_human, timeline=timeline, cost=cost, noitem=noitem)


def fill(doc, text):
    def rep(m):
        return SECTIONS[m.group(1)](doc)
    return re.sub(r"@SEC:(\w+)@", rep, text)
