---
name: fagt-prove
description: Formalise one FAGT book item in HOL4 from its GitHub issue, using only the holbuild MCP tools and the fagt tools. Use in the fagt prover session for every item.
---

# Formalise one book item

You work through the book *Fundamentals of Algebraic Graph Transformation*
one item at a time. Your tools: `fagt_next`, `fagt_submit`, `fagt_giveup`,
`fagt_status`, the `hol_*` tools, and `read`/`edit`/`write` inside the
worktree `fagt_next` names. Nothing else exists for you: no shell, no git.

## The loop

1. `fagt_next`. Exit code 2 means nothing is ready: stop and report.
   Otherwise it prints the worktree path, the issue (statement, outline,
   deps, notes) and the book's own proof text (private: never copy it into
   a file).
2. Read `docs/STYLE.md` and `docs/ENCODING.md` once per session. Read the
   theories that hold the item's dependencies (`hol_search`, `hol_lookup`).
3. Write the item into the theory its section belongs to (STYLE.md table;
   create the script with `Theory <name>` and `Ancestors` if missing, and
   add the directory to `holproject.toml` members if new). Above it, the
   one comment line from STYLE.md.
   - Definition / construction / assumption: a HOL `Definition` (or
     `Datatype`) that states exactly the book's notion, plus the
     well-formedness lemmas the issue's "Done when" needs. Name per STYLE.
   - Theorem / lemma / fact / claim: the statement as a `Theorem` with the
     proof body `cheat` first, then replace it.
4. Prove it: build first (step 5: a session starts from the theory's
   build checkpoint), then `hol_open_session` on the script's absolute path
   in the worktree, `hol_goal` for the theorem,
   then `hol_apply_tactic` step by step along the outline (mark steps
   `(* n *)`). `hol_applicable` and `hol_search` find lemmas. When the
   state is closed, `hol_write_proof` writes the verified proof.
5. `hol_build` with `directory` = the worktree (without it the build runs in
   the main checkout and cannot see your files), then `hol_wait`. The reply's
   `tail` holds the build's own error. It must be `proved`, and
   `mode: "check"` must say `clean`: no `cheat` left anywhere.
6. `fagt_submit`. It checks, commits, opens the PR and logs the attempt.
   Then go to 1.

## Rules

- The statement is the book's. Allowed differences: only the list at the
  end of ENCODING.md. Never add a hypothesis to make a proof go through.
- Never change ENCODING.md, STYLE.md, another item's statement, or a merged
  definition.
- Follow the outline. If you prove it differently, the comment says
  `proof: own`. `GAP:` steps are yours to fill.
- Helper lemmas: `<item>_aux_<n>`, directly above the item.
- Three failed `hol_build`s on one item, or a statement you believe is
  false or not expressible under ENCODING.md: `fagt_giveup` with one line
  saying why. Then go to 1.
- Keep the session lean: release HOL sessions you no longer need
  (`hol_release`).
- A misprint item records its correction in the issue (section "Book misprints") and in `docs/MISPRINTS.md`.
