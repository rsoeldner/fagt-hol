# fagt-hol: agent notes

HOL4 formalisation of Ehrig et al., *Fundamentals of Algebraic Graph
Transformation*. One GitHub issue per book item; work in `docs/ORDER.md` order.

- Style, names, one-line comments: `docs/STYLE.md`.
- How book notions are encoded, and the only allowed differences from the
  book: `docs/ENCODING.md`. Do not change it.
- Prover: skill `docs/skills/fagt-prove`. Reviewer: `docs/skills/fagt-review`.
- Build: `nix develop -c holbuild build`; check: `nix develop -c holbuild check <Theory>`.
- Forbidden: `cheat`, `mk_thm`, `new_axiom`, `Unsafe`, oracle tags.
- Never copy the book's proof text into the repository; issues carry our own
  outlines only.
- Problems go to Robert by agent-mail (`fagt_giveup`), never as GitHub prose.
- Proving with the holbuild MCP (background search, `hol_check`): skill `docs/skills/fagt-mcp`.
