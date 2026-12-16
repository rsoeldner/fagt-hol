# fagt-hol

A HOL4 formalisation of H. Ehrig, K. Ehrig, U. Prange, G. Taentzer,
*Fundamentals of Algebraic Graph Transformation* (Springer 2006,
ISBN 3-540-31188-2): every definition, lemma, theorem and fact of the book,
proved, following the book's own proofs where it gives them.

Status: [open items](https://github.com/rsoeldner/fagt-hol/issues) ·
[book order](docs/ORDER.md)

## Build

```sh
nix develop -c holbuild build
nix develop -c holbuild check <SomeTheory>   # no cheats, oracles or axioms
```

holbuild comes from a pinned fork with the `holbuild mcp` server
(see `flake.nix`).

## How the work is organised

- One GitHub issue per book item (definition, theorem, lemma, fact,
  construction, assumption, and each formal claim made in a remark or
  example), with labels `kind:*`, `ch:*`, `part:*`, `proof:*` and a state
  label (`blocked-deps`, `ready`, `in-progress`, `needs-human`).
- Issues are linked by GitHub's *blocked by*; the order is book order,
  constrained by dependencies ([docs/ORDER.md](docs/ORDER.md)).
- Code style, naming and comment format: [docs/STYLE.md](docs/STYLE.md).
- Every proof attempt is made by an automated prover session and logged
  (model, turns, tokens, outcome).

Issues quote the book's statements with page and line references. Proof
outlines in the issues are our own summaries; the book's text is not
reproduced here.

## Prover

On mega: `tools/prover` starts a pi session (DeepSeek V4.1 Flash via Baudwell, the
only model) whose only tools are `read`/`edit`/`write` inside the repository,
`fagt_next`/`fagt_submit`/`fagt_giveup`/`fagt_status` and the `holbuild mcp`
tools (`.mcp.json`). In it, start `/sisyphus-direct` with the text of
`docs/PROVER-GOAL.md`. Each submit opens a PR, runs an independent statement
review in a fresh Flash session and, on PASS, auto-merges when CI is green.
Attempts are logged to `~/fagt-logs/attempts.jsonl`
(`python3 tools/logsummary.py`).

## License

MIT (the formalisation). The book is © Springer-Verlag Berlin Heidelberg 2006.
