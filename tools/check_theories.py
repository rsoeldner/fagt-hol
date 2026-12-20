"""CI checks on theory scripts and build timings (docs/STYLE.md).

    python3 tools/check_theories.py [build.jsonl]

Scripts: no forbidden words, at most 1500 lines, and every `fagt_<id>`
theorem/definition has the one-line item comment directly above it.
Timings: from `holbuild --json build` events (each line stamped by
tools/stamp.py with `_t`), a theory that was built must take at most 120 s.
"""
import glob
import json
import re
import sys

MAX_LINES = 1500
MAX_SECONDS = 120
FORBIDDEN = re.compile(r"\b(cheat|mk_thm|new_axiom|Unsafe|mk_oracle_thm)\b")
COMMENT = re.compile(
    r"^\(\* (Def|Thm|Lem|Fact|Constr|Assum|Claim) [0-9A-C]+\.[0-9]+(-[uc][0-9]+)?(\([^)]*\))?"
    r" p[0-9]+ l[0-9]+ \| deps: .+ \| proof: (book|own|elsewhere) \*\)$")
ITEM = re.compile(r"^(Theorem|Definition)\s+(fagt_[0-9A-C]+_[0-9]+(?:_[uc][0-9]+)?(?:_[0-9]+)?(?:_def)?)\b")


def check_script(path, text):
    errs = []
    lines = text.split("\n")
    if len(lines) > MAX_LINES:
        errs.append(f"{path}: {len(lines)} lines > {MAX_LINES}")
    for i, l in enumerate(lines, 1):
        m = FORBIDDEN.search(re.sub(r"\(\*.*?\*\)", "", l))
        if m:
            errs.append(f"{path}:{i}: forbidden '{m.group(1)}'")
        im = ITEM.match(l)
        if im and "_aux_" not in l:
            prev = lines[i - 2].strip() if i >= 2 else ""
            if not COMMENT.match(prev):
                errs.append(f"{path}:{i}: {im.group(2)} lacks the item comment line above it")
    return errs


def check_timings(events):
    started, errs = {}, []
    for e in events:
        if e.get("event") == "node_started":
            started[e["target"]] = e["_t"]
        elif e.get("event") == "node_finished" and e.get("outcome") == "built":
            t = e["_t"] - started.get(e["target"], e["_t"])
            if t > MAX_SECONDS:
                errs.append(f"{e['target']}: built in {t:.0f} s > {MAX_SECONDS} s")
    return errs


def main(argv):
    errs = []
    for p in sorted(glob.glob("**/*Script.sml", recursive=True)):
        if p.startswith((".holbuild", ".git")):
            continue
        errs += check_script(p, open(p).read())
    if len(argv) > 1:
        events = [json.loads(l) for l in open(argv[1]) if l.strip().startswith("{")]
        errs += check_timings(events)
    for e in errs:
        print(e)
    print(f"check_theories: {len(errs)} problem(s)")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
