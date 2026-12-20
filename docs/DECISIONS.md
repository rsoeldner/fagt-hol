# Decisions and deliberate deviations

Every deliberate deviation from the book, or from an earlier rule, gets one row here,
and the PR that makes it names the row.

| Date | Decision | By | Deviation from the book or from an earlier rule | Items affected | PR |
|---|---|---|---|---|---|
| 2026-12-19 | `is_hom` (Def B.8) is `ARB` off the carriers | Robert | The book is silent off the carriers; we follow ENCODING.md point 2, as for graph morphisms | A.3-c6, A.32-c2, B.11-c1, 8.11-c1 (mono part); later B.10-c1/c2 | #758 |
| earlier | `INFINITE univ(:'a)` hypotheses allowed where the book builds fresh elements | Robert | ENCODING.md allowed difference 5; list in NEEDS-INFINITE.md | see NEEDS-INFINITE.md | n/a |
| earlier | Book misprints corrected in `statement_public` | Robert | Statements otherwise transcribed faithfully; list in MISPRINTS.md | see MISPRINTS.md | n/a |
| 2026-12-19 | Def 8.10 `is_M_attr_mor`: `BIJ` on all `SIG.sorts`, not only on `Sd` | Robert | The book's `f_D` is an isomorphism (bijective on every sort); `BIJ` on `Sd` only made 8.11-c1 false for sorts outside `Sd`. Chosen over `Sd = SIG.sorts` because that would change Def 8.4 and every item using it | 8.11-c1, 8.11-c2 | this PR |
| 2026-12-19 | Thm 4.26 split into 4.26-c1..c23 (c1..c5 helpers, c6..c23 per part) | Robert | Too large for one attempt (blocked 152 items); the split is ours, see docs/splits/4.26.md. c17 (book gap, back right face) and c22 are the risks | 4.26 and its 152 dependants | #763 |
| 2026-12-20 | Def 9.1 production: the algebra is a PARAMETER `Alg` shared by L, K, R (the term algebra T_DSIG(X) is not built inside the definition); the algebra parts of l and r are stated as the identity on `Alg` (explicit equation, as `ARB` off the carriers) | Robert, option A | The book fixes T_DSIG(X); a concrete term datatype (option B) and bare `l,r IN M` (option C, forces only isomorphisms) are rejected. Reuses Defs 8.7, 8.8, 8.10 | 9.1, 9.2, 9.3-c1..c3, 9.4, 9.5-c1, 9.6-u1 | n/a |
| 2026-12-20 | The HOL statements of the Thm 4.26 cube lemmas (c10..c13, and the helper cubes behind c14..c23) are the supervisor's design: objects and morphisms of the cube are named in the issue text, pullback/pushout argument order as in Defs 2.16 and 2.22 | fagt-supervisor, approved by conductor-main | The book gives the cubes as pictures; the HOL form is ours. A mismatch with the book shows up as a false or unprovable cube statement | 4.26-c10..c23 | n/a |
