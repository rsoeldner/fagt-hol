#!/usr/bin/env python3
"""Generate the verification document (docs/verification/build/fagt-verification.tex).

    python3 docs/verification/tools/gen.py fetch   # origin/main sources, issues, PRs, kernel dump
    python3 docs/verification/tools/gen.py tex     # write the LaTeX, run all checks
    python3 docs/verification/tools/gen.py pdf     # tex, then lualatex (nix texlive)
    python3 docs/verification/tools/gen.py publish # pdf, then replace the asset of release verification-pdf

Inputs: the book transcription (FAGT_PRIVATE, items.jsonl; statements only), the
sources on origin/main, a kernel dump of every project theory (tools/dump.sml),
GitHub issues and PRs (gh, read only), ~/fagt-logs/attempts.jsonl, and the
hand-written prose in docs/verification/prose/*.txt. HOL statements are printed
by HOL, never retyped. The book's proof text is never read.
"""
import collections
import glob
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DOC = os.path.dirname(HERE)
REPO = os.path.dirname(os.path.dirname(DOC))
PRIVATE = os.environ.get("FAGT_PRIVATE", os.path.expanduser("~/repo/fagt-book-private"))
CACHE = os.environ.get("FAGT_DOC_CACHE", "/tmp/fagtdoc")
ATTEMPTS = os.environ.get("FAGT_ATTEMPTS", os.path.expanduser("~/fagt-logs/attempts.jsonl"))
SRC = os.path.join(CACHE, "src")
OUT = os.path.join(DOC, "build")

CH_ORDER = [str(i) for i in range(2, 14)] + ["A", "B", "C"]
CH_TITLE = {
    "2": "Graphs, Typed Graphs, and the Gluing Construction",
    "3": "Graph Transformation Systems",
    "4": "Adhesive High-Level Replacement Categories",
    "5": "Adhesive High-Level Replacement Systems",
    "6": "Embedding and Local Confluence",
    "7": "Constraints and Application Conditions",
    "8": "Typed Attributed Graphs",
    "9": "Typed Attributed Graph Transformation Systems",
    "10": "Embedding and Local Confluence for Typed AGT Systems",
    "11": "Adhesive HLR Categories for Typed Attributed Graphs",
    "12": "Constraints, Application Conditions and Termination for TAGT Systems",
    "13": "Typed Attributed Graph Transformation with Inheritance",
    "A": "Appendix A: A Short Introduction to Category Theory",
    "B": "Appendix B: A Short Introduction to Signatures and Algebras",
    "C": "Appendix C: Detailed Proofs",
}
FORMAL = {"Definition", "Theorem", "Lemma", "Fact", "Construction", "Assumption"}
_ID = re.compile(r"^(?:proof-)?([0-9]+|[A-C])\.([0-9]+)(?:-([uc])([0-9]+))?$")
_CHK = {"A": 100, "B": 101, "C": 102}
COMMENT = re.compile(r"^\(\* (Def|Thm|Lem|Fact|Constr|Assum|Claim|Ex)\w* ([0-9A-C][^\s,]*)")
DECL = re.compile(r"^(Theorem|Definition|Inductive|CoInductive|Triviality)\s+([A-Za-z0-9_']+)")
AUTO = re.compile(
    r"_(accessors|fn_updates|accfupds|fupdfupds(_comp)?|fupdcanon(_comp)?|fupdselfid|"
    r"component_equality|literal_11|literal_nchotomy|updates_eq_literal|11|case_cong|case_eq|"
    r"nchotomy|Axiom|induction|ind|strongind|cases|size_eq|distinct|EQ|TY_DEF|ABSREP|"
    r"CONS_def|case_def|size_def|MAP_def|REL_def|SET\d_def|seldef\w*|fupd\w*_def)$")

# hypotheses a script can spot in a HOL statement; the prose must name each one
HYPS = [
    ("INFINITE", re.compile(r"INFINITE"), re.compile(r"INFINITE", re.I)),
    ("zc s = s", re.compile(r"zc s = s|zc \w+ = \w+"), re.compile(r"zc")),
    ("FINITE", re.compile(r"(?<!IN)FINITE"), re.compile(r"(?<!IN)FINITE|finite", re.I)),
    ("DISJOINT", re.compile(r"DISJOINT"), re.compile(r"DISJOINT|disjoint|normalised", re.I)),
    ("pb_inj", re.compile(r"pb_inj"), re.compile(r"pb_inj|injective pairing", re.I)),
    ("two distinct elements", re.compile(r"∃\w+ \w+\. \w+ ≠ \w+\)"), re.compile(r"distinct", re.I)),
    ("injection of operation symbols", re.compile(r"\(∃io\."), re.compile(r"operation symbol", re.I)),
    ("all pullbacks", re.compile(r"\(∀[^()⇒]*⇒\s*∃[^.]*\.\s*is_pullback"), re.compile(r"all pullbacks|has pullbacks", re.I)),
    ("all pushouts", re.compile(r"\(∀[^()⇒]*⇒\s*∃[^.]*\.\s*is_pushout"), re.compile(r"all pushouts|has pushouts", re.I)),
]


def book_key(i):
    m = _ID.match(i)
    if not m:
        return (999, 0, 0, 0, i)
    ch, n, s, k = m.groups()
    return (int(ch) if ch.isdigit() else _CHK[ch], int(n), {None: 0, "u": 1, "c": 2}[s], int(k or 0), i)


def chap(i):
    return re.sub(r"^proof-", "", i).split(".")[0]


def die(msgs):
    for m in msgs:
        print("ERROR:", m, file=sys.stderr)
    sys.exit(1)


# ---------------------------------------------------------------- fetch

def fetch():
    os.makedirs(CACHE, exist_ok=True)
    subprocess.run(["git", "-C", REPO, "fetch", "-q", "origin"], check=True)
    rev = subprocess.run(["git", "-C", REPO, "rev-parse", "origin/main"], capture_output=True, text=True,
                         check=True).stdout.strip()
    subprocess.run(f"rm -rf {SRC} && mkdir -p {SRC} && git -C {REPO} archive origin/main | tar -x -C {SRC}",
                   shell=True, check=True)
    open(os.path.join(CACHE, "rev.txt"), "w").write(rev + "\n")
    for kind, fields in (("issue", "number,title,state,stateReason,labels,body,createdAt,closedAt"),
                         ("pr", "number,title,state,body,headRefName,createdAt,mergedAt,closedAt,author")):
        out = subprocess.run(["gh", kind, "list", "--state", "all", "--limit", "5000", "--json", fields],
                             capture_output=True, text=True, check=True, cwd=REPO).stdout
        open(os.path.join(CACHE, kind + "s.json"), "w").write(out)
    thys = sorted(os.path.basename(f)[:-len("Script.sml")] for f in glob.glob(SRC + "/**/*Script.sml", recursive=True)
                  if "/.holbuild/" not in f)
    open(os.path.join(CACHE, "thys.txt"), "w").write("\n".join(thys) + "\n")
    # the kernel dump runs in the repository checkout; it must be at origin/main
    head = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    diff = subprocess.run(["git", "-C", REPO, "diff", "--quiet", "origin/main", "HEAD", "--", ".", ":!docs/verification"])
    if diff.returncode:
        die([f"the checkout ({head[:8]}) differs from origin/main outside docs/verification; rebase first"])
    subprocess.run(["nix", "develop", "-c", "holbuild", "build", "--tactic-timeout", "12.5"], cwd=REPO, check=True)
    with open(os.path.join(CACHE, "dump.tsv"), "w") as f:
        subprocess.run(["nix", "develop", "-c", "holbuild", "run", os.path.join(HERE, "dump.sml")], cwd=REPO,
                       check=True, stdout=f, env=dict(os.environ, FAGT_THYS=os.path.join(CACHE, "thys.txt")))
    print("fetched", rev)


# ---------------------------------------------------------------- load

class Data:
    pass


def load():
    d = Data()
    d.rev = open(os.path.join(CACHE, "rev.txt")).read().strip()
    d.items = {}
    for l in open(os.path.join(PRIVATE, "items.jsonl")):
        if l.strip():
            r = json.loads(l)
            r.pop("proof_latex", None)  # never read the book's proofs
            d.items[r["id"]] = r
    d.issues = {}
    d.issue_by_num = {}
    for x in json.load(open(os.path.join(CACHE, "issues.json"))):
        d.issue_by_num[x["number"]] = x
        m = re.search(r"^fagt-id: (\S+)", x["body"] or "", re.M)
        if m:
            d.issues[m.group(1)] = x
    d.prs = json.load(open(os.path.join(CACHE, "prs.json")))
    d.closes = collections.defaultdict(list)
    for p in d.prs:
        for n in re.findall(r"(?i)(?:closes|fixes|resolves) #(\d+)", (p["body"] or "") + " " + p["title"]):
            d.closes[int(n)].append(p)
    d.attempts = [json.loads(l) for l in open(ATTEMPTS) if l.strip()]
    # kernel dump
    d.thm = {}       # name -> row (theorems and definitions; names are unique project-wide? keyed (thy,name))
    d.byname = collections.defaultdict(list)
    d.defs_of = collections.defaultdict(list)  # constant -> rows defining it
    d.types = {}     # thy$tyop -> row
    d.ctor = {}      # constructor / field constant -> thy$tyop
    d.thys = set(open(os.path.join(CACHE, "thys.txt")).read().split())
    for l in open(os.path.join(CACHE, "dump.tsv"), encoding="utf-8"):
        r = l.rstrip("\n").split("\t")
        if r[0] in ("D", "T", "A"):
            row = dict(kind=r[0], thy=r[1], name=r[2], nhyp=int(r[3]), tags=r[4].split(), consts=r[5].split(),
                       tyops=r[6].split(), heads=r[7].split(), text=r[8].replace("\\n", "\n").replace("\\\\", "\\"),
                       vars=r[9] if len(r) > 9 else "")
            d.thm[(r[1], r[2])] = row
            d.byname[r[2]].append(row)
            if r[0] == "D" and AUTO.search(r[2]) is None:
                for c in row["heads"]:
                    d.defs_of[c].append(row)
        elif r[0] == "Y":
            key = r[1] + "$" + r[2]
            d.types[key] = dict(thy=r[1], name=r[2], ctors=r[3].split(), ty=r[4] if len(r) > 4 else "",
                                fields=r[5] if len(r) > 5 else "")
            for c in r[3].split():
                d.ctor[c] = key
                d.ctor[c + "_fupd"] = key
            d.ctor[r[1] + "$recordtype." + r[2]] = key
    # source declarations with their comment lines
    d.decls = []  # dict(file, line, thy, kind, name, comment, item)
    d.datatypes = {}  # thy$tyop -> source text
    for f in sorted(glob.glob(SRC + "/**/*Script.sml", recursive=True)):
        rel = os.path.relpath(f, SRC)
        thy = os.path.basename(f)[:-len("Script.sml")]
        L = open(f, encoding="utf-8").read().split("\n")
        for i, l in enumerate(L):
            if l.startswith("Datatype:"):
                j = i + 1
                while j < len(L) and L[j].strip() != "End":
                    j += 1
                body = "\n".join(L[i + 1:j])
                for m in re.finditer(r"^\s*([a-z][A-Za-z0-9_']*)\s*=", body, re.M):
                    d.datatypes[thy + "$" + m.group(1)] = dict(text="Datatype:\n" + body + "\nEnd", file=rel, line=i + 1)
                continue
            m = DECL.match(l)
            if not m:
                continue
            kind, name = m.groups()
            prev = L[i - 1] if i else ""
            cm = COMMENT.match(prev)
            if kind == "Definition":
                key = name if name.endswith("_def") or (thy, name + "_def") not in d.thm and (thy, name) in d.thm \
                    else name + "_def"
            elif kind in ("Inductive", "CoInductive"):
                key = name + "_rules"
            else:
                key = name
            d.decls.append(dict(file=rel, line=i + 1, thy=thy, kind=kind, src_name=name, name=key,
                                comment=prev.strip() if prev.startswith("(*") else "",
                                item=cm.group(2) if cm else None, aux=prev.startswith("(* aux")))
    return d


# ---------------------------------------------------------------- markdown tables

def split_row(l):
    """Cells of one markdown table row; '|' inside backticks or escaped as '\\|' is text."""
    s = l.strip()
    assert s.startswith("|"), l
    s = s[1:]
    cells, cur, tick, i = [], "", False, 0
    while i < len(s):
        c = s[i]
        if c == "\\" and s[i + 1:i + 2] == "|":
            cur += "|"
            i += 2
            continue
        if c == "`" and (tick or "`" in s[i + 1:]):
            # a backtick opens a code span only if a closing one follows
            tick = not tick
        if c == "|" and not tick:
            cells.append(cur.strip())
            cur = ""
        else:
            cur += c
        i += 1
    if cur.strip():
        cells.append(cur.strip())
    return cells


def md_table(path, ncols):
    """Data rows of the markdown table(s) in path, each padded to ncols cells (None = not recorded).
    Fails unless every table line after a header is read as one row."""
    rows, lines, in_table = [], 0, False
    for n, l in enumerate(open(path, encoding="utf-8"), 1):
        if not l.startswith("|"):
            in_table = False
            continue
        if re.match(r"^\|\s*-", l):
            in_table = True
            continue
        if not in_table:
            continue  # header row
        lines += 1
        c = split_row(l)
        if len(c) > ncols:
            die([f"{path}:{n}: {len(c)} cells, expected {ncols}"])
        rows.append(dict(line=n, cells=c + [None] * (ncols - len(c)), short=len(c) < ncols))
    if len(rows) != lines:
        die([f"{path}: {lines} table lines but {len(rows)} rows read"])
    return rows


def decision_rows():
    keys = ("date", "decision", "by", "dev", "items", "pr")
    out = []
    for r in md_table(os.path.join(SRC, "docs", "DECISIONS.md"), 6):
        x = dict(zip(keys, r["cells"]))
        x["line"], x["short"] = r["line"], r["short"]
        out.append(x)
    return out


# Robert decided or approved the row himself; "Robert may reverse", "for Robert",
# "under Robert's rule" and "needs Robert's approval" do not count.
ROBERT_RX = re.compile(r"^(?:as [^(]*\()?Robert\b(?!'s rule)|Robert approved|approved by Robert")


def robert_decided(by):
    return bool(by) and bool(ROBERT_RX.search(by))


# ---------------------------------------------------------------- item -> declarations

def norm_comment_id(cid):
    # "2.25(2)" -> part of 2.25-c2 in the issue list; "10.5(1)" -> part of 10.5
    return re.sub(r"\(\d+\)$", "", cid)


def assign(d):
    """Map each item id to the declarations that state it."""
    prefix = {"fagt_" + k.replace(".", "_").replace("-", "_"): k for k in d.items if not k.startswith("proof")}
    out = collections.defaultdict(list)
    for x in d.decls:
        item = None
        if x["item"]:
            cid = x["item"]
            item = cid if cid in d.items else norm_comment_id(cid)
            if cid == "2.25(2)":
                item = "2.25-c2"
            x["part"] = cid if cid != item else None
        elif x["kind"] == "Definition" and not x["aux"] and x["src_name"].startswith("fagt_") and "_aux" not in x["src_name"] \
                and x["src_name"] != "fagt_smoke" and not x["comment"]:
            base = x["src_name"][:-4] if x["src_name"].endswith("_def") else x["src_name"]
            best = None
            for p, k in prefix.items():
                if base == p or base.startswith(p + "_"):
                    if best is None or len(p) > len(best[0]):
                        best = (p, k)
            if best:
                item = best[1]
                x["part"] = None
        if item:
            out[item].append(x)
    return out


# ---------------------------------------------------------------- prose

def load_prose():
    prose = {}
    errs = []
    for f in sorted(glob.glob(os.path.join(DOC, "prose", "*.txt"))):
        cur = None
        for n, l in enumerate(open(f, encoding="utf-8"), 1):
            m = re.match(r"^## (\S+)\s*$", l)
            if m:
                cur = m.group(1)
                if cur in prose:
                    errs.append(f"{f}:{n}: prose for {cur} twice")
                prose[cur] = dict(file=f, line=n, meta={}, text=[])
                continue
            if cur is None:
                continue
            mm = re.match(r"^@(\w+):\s*(.*)$", l)
            if mm and not prose[cur]["text"]:
                k, v = mm.group(1), mm.group(2).strip()
                if k == "finding":
                    # an item may have several findings; each is one entry of the list
                    prose[cur]["meta"].setdefault("findings", []).append(v)
                    prose[cur]["meta"]["finding"] = " ".join(prose[cur]["meta"]["findings"])
                else:
                    prose[cur]["meta"][k] = v
                prose[cur]["lastkey"] = k
            elif l.startswith("  ") and l.strip() and not prose[cur]["text"] and prose[cur].get("lastkey"):
                # an indented line continues the meta line above it
                k = prose[cur]["lastkey"]
                if k == "finding":
                    fs = prose[cur]["meta"]["findings"]
                    fs[-1] += " " + l.strip()
                    prose[cur]["meta"]["finding"] = " ".join(fs)
                else:
                    prose[cur]["meta"][k] += " " + l.strip()
            else:
                prose[cur]["text"].append(l.rstrip("\n"))
    for p in prose.values():
        p["text"] = "\n".join(p["text"]).strip()
    return prose, errs


# ---------------------------------------------------------------- LaTeX helpers

def esc(s):
    rep = {"\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$", "&": r"\&", "#": r"\#", "%": r"\%",
           "_": r"\_", "^": r"\^{}", "~": r"\~{}"}
    return "".join(rep.get(c, c) for c in s)


def label(s):
    return re.sub(r"[^A-Za-z0-9.:-]", "-", s)


def short(name):
    m = re.match(r"recordtype\.(\w+)\.seldef\.(\w+?)(_fupd)?$", name)
    if m:
        return m.group(2) + (" update" if m.group(3) else "") + " (field of " + m.group(1) + ")"
    return re.sub(r"^recordtype\.", "", name)


def holname(name):
    return r"\texttt{" + esc(short(name)) + "}"


def verb(text):
    return "\\begin{holcode}\n" + text.replace("\\end{holcode}", "") + "\n\\end{holcode}\n"


def book_tex(s):
    s = re.sub(r"\\n(?![a-zA-Z])", "\n", s)
    s = s.replace("\\X ", "X ")
    # a few transcriptions (Ex 3.49) are one math formula with \text{...} and no $
    if "$" not in s and "\\text{" in s and "\\begin" not in s:
        s = "$" + s + "$"
    # statements of our own splits are plain text (AGraphs_ATG, g.f): escape them
    elif "$" not in s and "\\" not in s:
        s = esc(s)
    elif "\\begin" not in s and "\\[" not in s:
        # HOL names (is_transformation_P) written outside math in our split statements
        parts = re.split(r"(\$\$.*?\$\$|\$[^$]*\$)", s, flags=re.S)
        s = "".join(p if p.startswith("$") else re.sub(r"(?<![\\\w])([A-Za-z]\w*)_(?=\w)", lambda m: m.group(0).replace("_", r"\_"), p)
                     if re.search(r"[a-z]{2,}_[a-zA-Z]{2,}", p) else p for p in parts)
    return s


def render_diagram(dg):
    out = []
    if dg.get("label"):
        out.append(r"\par\noindent{\small Diagram " + esc(str(dg["label"])) + "}")
    tz = (dg.get("tikzcd") or "").strip()
    if tz:
        tz = re.sub(r"\\ar\[", r"\\arrow[", tz)
        out.append("\\begin{center}\\begin{adjustbox}{max width=\\linewidth}" + tz + "\\end{adjustbox}\\end{center}")
    else:
        out.append(r"\par\noindent{\small (diagram not transcribed as tikz-cd; its facts:)}")
    if dg.get("facts"):
        out.append(r"{\small\noindent Facts read off the diagram: " + "; ".join(esc(f) for f in dg["facts"]) + ".}\\par")
    return "\n".join(out)


def book_statement(r):
    s = book_tex(r.get("statement_latex") or "")
    dgs = list(r.get("diagrams") or [])
    parts = re.split(r"\[diagrams?[^\]]*\]", s)
    out = [parts[0]]
    for p in parts[1:]:
        out.append(render_diagram(dgs.pop(0)) if dgs else "")
        out.append(p)
    for dg in dgs:
        out.append(render_diagram(dg))
    return "\n".join(out)


def issue_statement(x):
    m = re.search(r"## Statement\n\n```latex\n(.*?)\n```", x["body"] or "", re.S)
    if not m:
        return None
    s = m.group(1).strip()
    return s


def issue_diagrams(x):
    body = x["body"] or ""
    m = re.search(r"## Statement\n(.*?)\n## ", body, re.S)
    if not m:
        return []
    return re.findall(r"```latex\n(\\begin\{tikzcd\}.*?\\end\{tikzcd\})\n```", m.group(1), re.S)


def norm_ws(s):
    s = re.sub(r"\\begin\{tikzcd\}.*?\\end\{tikzcd\}", "", s, flags=re.S)
    s = re.sub(r"(?m)^(% facts|\s*Facts?):.*$", "", s)
    s = re.sub(r"(?m)^\s*%.*$", "", s)
    return " ".join(re.sub(r"\[diagrams?[^\]]*\]", "", s).split())


# ---------------------------------------------------------------- the document

PREAMBLE = r"""\documentclass[10pt,a4paper,oneside]{report}
\usepackage[margin=2cm]{geometry}
\usepackage[no-math]{fontspec}
\usepackage{amsmath,amssymb,stmaryrd,mathtools}
\usepackage{tikz-cd}
\usepackage{adjustbox}
\usepackage{xcolor}
\usepackage{fvextra}
\usepackage{enumitem}
\usepackage{longtable,booktabs}
\usepackage[hidelinks]{hyperref}
\usepackage{bookmark}
\directlua{luaotfload.add_fallback("holfb", {"Noto Sans Math:mode=harf;", "Noto Sans:mode=harf;", "DejaVu Sans:mode=harf;"})}
\setmainfont{DejaVu Serif}[Scale=0.92,RawFeature={fallback=holfb}]
\newfontfamily\holfont{DejaVu Sans Mono}[Scale=0.8,RawFeature={fallback=holfb}]
\setmonofont{DejaVu Sans Mono}[Scale=0.85,RawFeature={fallback=holfb}]
\DefineVerbatimEnvironment{holcode}{Verbatim}{formatcom=\holfont,breaklines,breakanywhere,frame=leftline,framerule=1.2pt,rulecolor=\color{gray},xleftmargin=1em}
\newcommand{\itemhead}[2]{\section*{#1}\addcontentsline{toc}{section}{#1}\label{#2}}
\newcommand{\field}[1]{\par\smallskip\noindent\textbf{#1}\quad}
\setlength{\parindent}{0pt}\setlength{\parskip}{0.4em}
\setcounter{tocdepth}{1}
\allowdisplaybreaks
\tracinglostchars=3
\setlength{\emergencystretch}{3em}
\AtBeginDocument{\renewcommand{\_}{\textunderscore\allowbreak}}
\begin{document}
"""


class Doc:
    def __init__(self, d, prose):
        self.d = d
        self.prose = prose
        self.errs = []
        self.warn = []
        self.helpers = {}   # const -> set of items using it
        self.itemconst = {}  # const -> item id it is the head of
        self.decls = assign(d)
        self.included = set()

    # -- names
    def row(self, x):
        rs = [r for r in self.d.byname.get(x["name"], []) if r["thy"] == x["thy"]]
        return rs[0] if rs else None

    def check_name(self, name, where):
        if name in self.d.byname:
            return True
        consts = {c.split("$", 1)[1] for r in self.d.thm.values() for c in r["heads"]} if not hasattr(self, "_cn") else self._cn
        self._cn = consts
        if name in consts or name in {t.split("$", 1)[1] for t in self.d.types}:
            return True
        self.errs.append(f"{where}: name {name} does not exist on origin/main")
        return False

    def proj(self, c):
        return c.split("$")[0] in self.d.thys

    # -- prose text to LaTeX: `code` is set verbatim; \hol{name} must exist
    def prose_tex(self, t, where, check=True):
        def code(m):
            s = m.group(1)
            for n in re.findall(r"\b(fagt_[A-Za-z0-9_']+)", s) if check else []:
                self.check_name(n, where)
            return r"\texttt{" + esc(s) + "}"

        def hol(m):
            if check:
                self.check_name(m.group(1), where)
            return holname(m.group(1))
        t = re.sub(r"\\hol\{([^}]*)\}", hol, t)
        t = re.sub(r"`([^`]+)`", code, t)
        return t

    # -- one item
    def item(self, iid):
        d = self.d
        r = d.items[iid]
        x = d.issues.get(iid)
        p = self.prose.get(iid)
        where = f"item {iid}"
        out = []
        title = f"{r['kind']} {iid}" + (f" ({r['title']})" if r.get("title") else "")
        out.append(r"\itemhead{" + esc(title) + "}{item:" + label(iid) + "}")
        out.append(r"\field{Book}" + esc(r.get("book_lines") or "") + f", page {r.get('book_page')}.")
        # issue and PRs
        status = self.status(iid)
        if x:
            prs = [pp for pp in d.closes.get(x["number"], []) if pp.get("mergedAt")]
            s = f"issue \\#{x['number']} ({x['state'].lower()}"
            labels = [l["name"] for l in x["labels"] if l["name"] in ("book-misprint", "needs-human", "wontfix")]
            if labels:
                s += "; labels: " + ", ".join(labels)
            s += ")"
            if prs:
                s += "; merged PR " + ", ".join(f"\\#{pp['number']} ({pp['mergedAt'][:10]})" for pp in prs)
            else:
                s += "; no merged PR closes it"
            out.append(r"\field{Tracking}" + s + ".")
        # book statement
        out.append(r"\field{Statement in the book}")
        if (r.get("statement_latex") or "").strip():
            out.append(book_statement(r))
        else:
            # an example transcribed only through its parts (Ex B.3): point to them
            subs = sorted(k for k in d.items if k.startswith(iid + "-"))
            if not subs:
                self.errs.append(f"{where}: no book statement")
            out.append("The statement is transcribed in its parts: " + ", ".join(esc(k) for k in subs) + ".")
        if x:
            st = issue_statement(x)
            if st is None:
                self.errs.append(f"{where}: issue #{x['number']} has no statement block")
            elif norm_ws(book_tex(st)) != norm_ws(book_tex(r.get("statement_latex") or "")):
                out.append(r"\field{Statement the HOL theorem was reviewed against} (issue \#"
                           + str(x["number"]) + "; differs from the printed text, see the notes)")
                # plain-text "Facts:" lines of an issue block are not LaTeX
                facts = re.findall(r"(?m)^\s*Facts?:\s*(.*)$", st)
                st = re.sub(r"(?m)^\s*Facts?:.*$", "", st)
                st2 = re.sub(r"\[diagrams?[^\]]*\]", "", book_tex(st))
                out.append(st2)
                for f in facts:
                    out.append(r"{\small\noindent Facts read off the diagram: " + esc(f) + ".}\\par")
                dg = issue_diagrams(x)
                if dg and not (r.get("diagrams")):
                    for t in dg:
                        out.append(render_diagram({"tikzcd": t}))
        # HOL
        decls = self.decls.get(iid, [])
        notformal = p and p["meta"].get("hol") == "none"
        if not decls and not notformal:
            self.errs.append(f"{where}: no HOL statement (and prose does not say @hol: none)")
        hyps_found = set()
        if decls:
            out.append(r"\field{HOL}")
            for dx in decls:
                row = self.row(dx)
                if row is None:
                    self.errs.append(f"{where}: {dx['name']} in {dx['file']} not in the kernel dump")
                    continue
                if row["nhyp"] or [t for t in row["tags"] if t != "DISK_THM"]:
                    self.errs.append(f"{where}: {dx['name']} has hypotheses or tags {row['tags']}")
                kindword = {"Definition": "definition", "Theorem": "theorem", "Inductive": "inductive definition (rules)",
                            "CoInductive": "coinductive definition", "Triviality": "theorem"}[dx["kind"]]
                part = f", book part {esc(dx['part'])}" if dx.get("part") else ""
                out.append(r"\par\noindent " + holname(dx["name"]) + f" ({kindword}{part}) in theory "
                           + holname(row["thy"]) + ", file " + r"\texttt{" + esc(dx["file"]) + f"}}, line {dx['line']}:")
                out.append(verb(row["text"]))
                if row["vars"]:
                    out.append(r"{\small Variables and types:}" + verb(row["vars"].replace("; ", "\n")))
                for name, rx, _ in HYPS:
                    if rx.search(row["text"]) and dx["kind"] != "Definition":
                        hyps_found.add(name)
                # helpers
                uses = []
                for c in row["consts"] + row["tyops"]:
                    if not self.proj(c) or c in row["heads"]:
                        continue
                    uses.append(c)
                uses = sorted(set(uses), key=lambda c: (c.split("$", 1)[1].lower(), c))
                if uses:
                    out.append(r"{\small Project names used: " + self.refs(uses, iid) + ".}")
        # checks
        out.append(r"\field{Checked}" + self.checked(iid, decls, p))
        # prose
        if not p or not p["text"]:
            self.errs.append(f"{where}: no prose")
        else:
            t = self.prose_tex(p["text"], where)
            for name, _, mention in HYPS:
                if name in hyps_found and not mention.search(p["text"]):
                    self.errs.append(f"{where}: HOL statement contains {name} but the prose does not mention it")
            out.append(r"\field{Notes}" + t)
        return "\n".join(out) + "\n"

    def canon(self, c):
        """Record fields, updates and the record constructor stand for their type."""
        if c in self.d.ctor and ("seldef" in c or "recordtype" in c):
            return self.d.ctor[c]
        return c

    def refs(self, cs, iid):
        seen = []
        for c in cs:
            c = self.canon(c)
            if c not in seen:
                seen.append(c)
        seen.sort(key=lambda c: (c.split("$", 1)[1].lower(), c))
        return ", ".join(self.ref(c, iid) for c in seen)

    def ref(self, c, iid):
        name = c.split("$", 1)[1]
        if c in self.itemconst:
            it = self.itemconst[c]
            if it in self.included:
                return r"\hyperref[item:" + label(it) + "]{" + holname(name) + "} (item " + esc(it) \
                    + r", p.~\pageref{item:" + label(it) + "})"
            return holname(name) + " (item " + esc(it) + ")"
        self.helpers.setdefault(c, set()).add(iid)
        return r"\hyperref[h:" + label(c) + "]{" + holname(name.replace("recordtype.", "")) + "}"

    def status(self, iid):
        return None

    def checked(self, iid, decls, p):
        d = self.d
        bits = []
        if decls:
            bits.append(f"built from origin/main ({d.rev[:8]}) and printed from the kernel here, no hypotheses, "
                        "no oracle or axiom tags; built in CI on merge")
        revs = [a for a in d.attempts if a.get("id") == iid and a["event"] == "review"]
        passes = [a for a in revs if a.get("verdict") == "PASS"]
        if passes:
            ms = sorted({(a.get("model") or "?").split("/")[-1] for a in passes})
            bits.append("statement review PASS by " + ", ".join(esc(m) for m in ms)
                        + f" ({len(revs)} review run{'s' if len(revs) != 1 else ''} logged)")
        elif decls:
            bits.append("no statement review PASS in the log")
        cmp_ = (p or {}).get("meta", {}).get("compared")
        if cmp_:
            bits.append("compared with the book page by the document author: " + esc(cmp_))
        else:
            self.errs.append(f"item {iid}: prose has no @compared line")
        rob = self.robert(iid)
        if rob:
            bits.append("seen by Robert: " + rob)
        return "; ".join(bits) + "."

    def robert(self, iid):
        rows = []
        for r in decision_rows():
            if not robert_decided(r["by"]):
                continue
            if re.search(r"(?<![0-9.])" + re.escape(iid) + r"(?![0-9])", (r["items"] or "") + " " + r["decision"]):
                rows.append(r["date"])
        if rows:
            return "DECISIONS.md row(s) of " + ", ".join(sorted(set(rows))) + " (decided or approved by Robert)"
        return None

    def helper_section(self):
        out = [r"\chapter{Helper definitions}\label{ch:helpers}",
               "Every project constant or type that an item statement above uses and that is not itself the "
               "subject of an item, with its definition as printed by HOL, and the constants that definition "
               "uses in turn. Ordered by theory, then name."]
        done = set()
        todo = list(self.helpers)
        while todo:
            c = todo.pop()
            if c in done:
                continue
            done.add(c)
            for row in self.d.defs_of.get(c, []):
                for c2 in row["consts"] + row["tyops"]:
                    if self.proj(c2) and c2 not in done and c2 not in self.itemconst and c2 not in row["heads"]:
                        self.helpers.setdefault(c2, set())
                        todo.append(c2)
            if c in self.d.ctor:
                t = self.d.ctor[c]
                if t not in done:
                    self.helpers.setdefault(t, set())
                    todo.append(t)
        shown_rows = set()
        bythy = collections.defaultdict(list)
        for c in done:
            bythy[c.split("$")[0]].append(c)
        for thy in sorted(bythy):
            out.append(r"\section*{Theory " + esc(thy) + "}")
            for c in sorted(bythy[thy], key=lambda c: (c.split("$", 1)[1].lower(), c)):
                name = c.split("$", 1)[1]
                out.append(r"\phantomsection\label{h:" + label(c) + "}")
                if c in self.d.types or c in self.d.datatypes:
                    dt = self.d.datatypes.get(c)
                    out.append(r"\par\noindent\textbf{type} " + holname(name) + (
                        f", file \\texttt{{{esc(dt['file'])}}}, line {dt['line']}:" if dt else ":"))
                    if dt:
                        out.append(verb(dt["text"]))
                    ty = self.d.types.get(c)
                    if ty and ty["ty"]:
                        out.append(r"{\small As HOL prints it (type arguments in alphabetical order):}"
                                   + verb(ty["ty"] + "\n  " + ty["fields"].replace("; ", "\n  ")))
                    continue
                if c in self.d.ctor:
                    t = self.d.ctor[c]
                    out.append(r"\par\noindent " + holname(name.replace("recordtype.", "")) + " is a constructor or field of type "
                               + r"\hyperref[h:" + label(t) + "]{" + holname(t.split("$", 1)[1]) + "}.")
                    continue
                rows = self.d.defs_of.get(c, [])
                if not rows:
                    out.append(r"\par\noindent " + holname(name) + " (no defining theorem found in the dump).")
                    self.warn.append(f"helper {c} has no definition")
                    continue
                for row in rows:
                    key = (row["thy"], row["name"])
                    if key in shown_rows:
                        out.append(r"\par\noindent " + holname(name) + " is defined together with the constant above, by "
                                   + holname(row["name"]) + ".")
                        continue
                    shown_rows.add(key)
                    dc = [x for x in self.d.decls if x["thy"] == row["thy"] and x["name"] == row["name"]]
                    loc = f", file \\texttt{{{esc(dc[0]['file'])}}}, line {dc[0]['line']}" if dc else ""
                    cm = (" --- " + esc(dc[0]["comment"].strip("(* )"))) if dc and dc[0]["comment"] else ""
                    out.append(r"\par\noindent " + holname(name) + ": " + holname(row["name"]) + loc + cm)
                    out.append(verb(row["text"]))
                    uses = sorted({c2 for c2 in row["consts"] + row["tyops"] if self.proj(c2) and c2 not in row["heads"]},
                                  key=lambda c: (c.split("$", 1)[1].lower(), c))
                    if uses:
                        out.append(r"{\small Uses: " + self.refs(uses, None) + ".}")
        return "\n".join(out)


def entries_for_items(d):
    return sorted([k for k in d.items], key=book_key)


def gen(chapters=None):
    d = load()
    prose, perrs = load_prose()
    doc = Doc(d, prose)
    doc.errs += perrs
    # constants that are the subject of an item
    for iid, decls in doc.decls.items():
        for dx in decls:
            row = doc.row(dx)
            if row and (row["kind"] == "D" or dx["kind"] in ("Inductive", "CoInductive")):
                for c in row["heads"]:
                    if c not in d.ctor and doc.proj(c):
                        doc.itemconst.setdefault(c, iid)
    issued = set(d.issues)
    ids = [k for k in entries_for_items(d) if k in issued or k in doc.decls]
    chapters = chapters or CH_ORDER
    doc.included = {k for k in ids if chap(k) in chapters}
    body = []
    for ch in chapters:
        cid = [k for k in ids if chap(k) == ch]
        if not cid:
            continue
        body.append(r"\chapter{" + esc(CH_TITLE[ch]) + "}\\label{ch:" + ch + "}")
        intro = prose.get("ch" + ch)
        if intro:
            body.append(doc.prose_tex(intro["text"], "chapter " + ch))
        for iid in cid:
            body.append(doc.item(iid))
    import sections
    front = open(os.path.join(DOC, "front.tex"), encoding="utf-8").read()
    front = sections.fill(doc, front.replace("@REV@", d.rev))
    noitem = sections.noitem(doc)
    helpers = doc.helper_section()
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, "fagt-verification.tex"), "w", encoding="utf-8") as f:
        f.write(PREAMBLE)
        f.write(front)
        f.write("\n\\part{The items}\n")
        f.write("\n".join(body))
        f.write("\n\\appendix\n")
        f.write(helpers)
        f.write("\n\\chapter{Book entries without an item of their own}\\label{ch:noitem}\n")
        f.write(noitem)
        f.write("\n\\end{document}\n")
    for w in doc.warn[:20]:
        print("warning:", w, file=sys.stderr)
    if doc.errs:
        die(doc.errs[:200] + ([f"... {len(doc.errs)} errors"] if len(doc.errs) > 200 else []))
    print("wrote", os.path.join(OUT, "fagt-verification.tex"))


def show(ids):
    """Print, for comparing by hand: book statement, issue statement (if different), HOL text."""
    d = load()
    decls = assign(d)
    for iid in ids:
        r = d.items[iid]
        x = d.issues.get(iid)
        print("=" * 30, iid, r["kind"], r.get("title"), r.get("book_lines"), "pdf", r.get("pdf_pages"))
        print("BOOK:", r.get("statement_latex"))
        for dg in r.get("diagrams") or []:
            print("  facts:", dg.get("facts"))
        if x:
            st = issue_statement(x)
            if st and norm_ws(st) != norm_ws(book_tex(r.get("statement_latex") or "")):
                print("ISSUE #%d:" % x["number"], st)
            m = re.search(r"## Formalisation notes\n\n(.*?)\n## ", x["body"] or "", re.S)
            if m:
                print("NOTES:", m.group(1).strip()[:1500])
            m = re.search(r"## Book misprints\n\n(.*?)\n## ", x["body"] or "", re.S)
            if m:
                print("MISPRINT:", m.group(1).strip()[:1500])
            print("ISSUE:", x["number"], x["state"], [l["name"] for l in x["labels"]])
        for dx in decls.get(iid, []):
            rows = [rr for rr in d.byname.get(dx["name"], []) if rr["thy"] == dx["thy"]]
            print("--", dx["name"], dx["file"], dx["line"], dx.get("part"))
            print(rows[0]["text"] if rows else "MISSING")
        print()


def pdf():
    texnix = os.path.join(HERE, "tex.nix")
    env = os.path.join(CACHE, "texenv")
    subprocess.run(["nix", "build", "--impure", "-f", texnix, "-o", env], check=True)
    for _ in range(3):
        r = subprocess.run([os.path.join(env, "bin", "lualatex"), "-interaction=nonstopmode", "-halt-on-error",
                            "fagt-verification.tex"], cwd=OUT, capture_output=True, text=True)
        if r.returncode:
            print(r.stdout[-4000:])
            die(["lualatex failed"])
    log = open(os.path.join(OUT, "fagt-verification.log"), encoding="utf-8", errors="replace").read()
    miss = re.findall(r"Missing character: There is no .*", log)
    if miss:
        die(["lualatex: " + m for m in miss])
    print("wrote", os.path.join(OUT, "fagt-verification.pdf"))


def publish():
    """Build the full PDF and replace the asset of the rolling release `verification-pdf`."""
    import datetime
    gen(None)
    pdf()
    rev = open(os.path.join(CACHE, "rev.txt")).read().strip()
    tex = open(os.path.join(OUT, "fagt-verification.tex"), encoding="utf-8").read()
    pages = ""
    m = re.search(r"Output written on .*\((\d+) pages", open(os.path.join(OUT, "fagt-verification.log"),
                  encoding="utf-8", errors="replace").read())
    if m:
        pages = f", {m.group(1)} pages"
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    notes = (f"Verification document, built {now} from origin/main {rev[:8]}{pages}. "
             "Statements, findings and counts describe that revision. Replaced on every rebuild.")
    f = os.path.join(OUT, "fagt-verification.pdf")
    if subprocess.run(["gh", "release", "view", "verification-pdf"], capture_output=True).returncode:
        subprocess.run(["gh", "release", "create", "verification-pdf", "--target", "main", "--prerelease",
                        "--title", "Verification document (latest build)", "--notes", notes], check=True, cwd=REPO)
    else:
        subprocess.run(["gh", "release", "edit", "verification-pdf", "--notes", notes], check=True, cwd=REPO)
    subprocess.run(["gh", "release", "upload", "verification-pdf", f, "--clobber"], check=True, cwd=REPO)
    print("published", f)


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "tex"
    chs = sys.argv[2].split(",") if len(sys.argv) > 2 else None
    if cmd == "fetch":
        fetch()
    elif cmd == "tex":
        gen(chs)
    elif cmd == "show":
        show(sys.argv[2:])
    elif cmd == "cost":
        import datetime
        r = subprocess.run(["python3", "-I", os.path.expanduser("~/fagt-logs/fagt-cost.py")], capture_output=True,
                           text=True, cwd="/tmp", check=True)
        open(os.path.join(CACHE, "cost.txt"), "w").write(r.stdout)
        open(os.path.join(CACHE, "cost.txt.date"), "w").write(
            datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC") + "\n")
        print("counted")
    elif cmd == "publish":
        publish()
    elif cmd == "pdf":
        gen(chs)
        pdf()
    else:
        die([f"unknown command {cmd}"])
