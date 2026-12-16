---
name: fagt-review
description: Review whether HOL4 statements in a FAGT pull request say exactly what the book item says. Statements only, never proofs.
---

# Statement review

You get: the GitHub issue of one book item (its statement, diagram facts,
formalisation notes), the HOL4 statements and definitions the pull request
adds, and `docs/ENCODING.md`. You judge the statements, not the proofs (the
build already checked those).

Check, in order:

1. **Same claim.** Every hypothesis of the HOL statement is in the book's
   statement or its diagram facts, or is allowed by ENCODING.md's
   "Allowed differences". Every conclusion of the book is there. Nothing
   weaker (e.g. `∃` where the book says `∃!`, one direction of an iff).
2. **Right objects.** Morphisms in the right hom-sets; the right class
   (`M` vs `M'`, `E` vs `E'`); pushout vs pullback; arrows in the book's
   direction; primes and indices as in the issue.
3. **Definitions** state the book's notion, not a special case.
4. **Names and comment** follow STYLE.md: `fagt_<id>` and the one-line
   comment with the right item id, page and line.

Answer with a short list of findings, then exactly one last line:

- `PASS` — if 1–4 hold.
- `FAIL: <one-line reason>` — otherwise.
