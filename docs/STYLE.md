# Style

## Files

| directory | book part | theory per |
|---|---|---|
| `cat/` | Appendix A | section (A.1 … A.6) |
| `alg/` | Appendix B | section |
| `graph/` | ch 2–3 | section (2.1 … 3.5) |
| `hlr/` | ch 4–7 | section |
| `agraph/` | ch 8–12 | section |
| `casestudy/` | ch 13 | section |
| `claims/` | remarks/examples | chapter (`claims02Script.sml` …) |

Theory names: `<dir><section>`, e.g. `graph2_3` for section 2.3 (file
`graph/graph2_3Script.sml`). An Appendix A item used in chapter 2 goes in
`cat/`, not next to its first use.

One script per item: a new item gets its own script named after it
(`cat/catA_36Script.sml`, theory `catA_36`), so parallel PRs touch disjoint
files. A helper shared by several items lives in its own small theory.
The "theory per" column above names the grouping for existing scripts.

Limits (CI): a script ≤ 1500 lines; a theory builds in ≤ 60 s. Over either,
split the section into `<name>a`, `<name>b`.

## Names

- Theorem for item `4.26`: `fagt_4_26`; parts of one item: `fagt_4_26_1` …
- Definition for item `2.1`: `fagt_2_1_def` (the constant itself gets a
  readable name, e.g. `is_pushout`; the definition theorem carries the id).
- Unnumbered items keep their suffix: `fagt_6_29_u1`, `fagt_2_12_c1`.
- Helper lemmas not in the book: `<item>_aux_<n>`, e.g. `fagt_2_17_aux_1`,
  placed right before the item.

## Comments

One line per item, directly above it, nothing else:

```sml
(* Thm 4.26(1) p96 l41 | deps: Def 4.9, Fact 4.27 | proof: book *)
```

Format: `(* <Kind> <id>[(<part>)] p<page> l<line> | deps: <ids or -> | proof: book|own|elsewhere *)`.
Kinds: `Def Thm Lem Fact Constr Assum Claim`. `proof: book` follows the
issue's outline; `own` deviates (say why in the PR, not in the file);
`elsewhere` is an instance of a later general result.

Inside proofs only step markers matching the outline: `(* 3 *)`. No prose.
Helper lemmas get `(* aux for <id> *)`.

## Proofs

- Follow the outline's steps and order. A `GAP:` step is ours to fill.
- `Theorem … Proof … QED` syntax; no `store_thm`, no `prove` outside tools.
- Forbidden anywhere: `cheat`, `mk_thm`, `new_axiom`, `Unsafe`, oracle tags.
  `holbuild check` must say `clean`.
- No statement edits to merged items. A merged item that is wrong is
  Robert's call.

## Encoding

See [ENCODING.md](ENCODING.md). Its "allowed differences" list is the only
licence to differ from the book's statement.
