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

Call `fagt_status` at most once per item, never in a loop: it does not change
and 59% of one long session's calls were wasted on it. A `worker_lost` error
from a `hol_*` check is a dying worker, not your proof: run it once more, then
use `holbuild_hol_build` on the file.

1. `fagt_next`. Exit code 2 means nothing is ready: stop and report.
   Otherwise it prints the worktree path, the issue (statement, outline,
   deps, notes) and the book's own proof text (private: never copy it into
   a file).
2. Read `docs/STYLE.md` and `docs/ENCODING.md` once per session. Read the
   theories that hold the item's dependencies (`hol_search`, `hol_lookup`).
3. Write the item into its own new script, named after the item (for
   example `cat/catA_36Script.sml` with `Theory catA_36`). Do
   not append to a section's shared script: parallel items then collide.
   Append to an existing script only to extend that same item. Start it
   with `Theory <name>` and an `Ancestors` line listing the theories whose
   lemmas it uses, and add the directory to `holproject.toml` members if
   new. Keep the item's theorem name (`fagt_<id>`) unchanged. A helper
   that more than one item needs goes first into its own small theory
   file; never define it in two items. Above the item, the one comment
   line from STYLE.md.
   - Definition / construction / assumption: a HOL `Definition` (or
     `Datatype`) that states exactly the book's notion, plus the
     well-formedness lemmas the issue's "Done when" needs. Name per STYLE.
   - Theorem / lemma / fact / claim: the statement as a `Theorem` with the
     proof body `cheat` first, then replace it. Right after writing it,
     call `hol_search_gaps` on the script and read `hol_file_status`
     BEFORE your first proof attempt: the automatic discharge (closers,
     applicable, holyHammer) then runs in the background while you work.
     Write one line of what the two calls returned (searching, closed by
     which tactic, open, or an error) in your item note: the last message
     before `fagt_submit`. If `hol_search_gaps` or `hol_check` answers
     "the worker did not start", retry it once at most, then go on by hand
     (no mail, no giveup) and say so in that note.
4. Prove it, following `docs/skills/fagt-mcp`:
   - `hol_file_status` at the start of each attempt and after each failed
     `hol_check`: the background may have closed the gap. If it did, write
     that proof and let `hol_build` judge it.
   - Write a whole proof along the outline (mark steps `(* n *)`), then
     `hol_check` once. On failure, `hol_try` alternatives at the failing
     step. `hol_applicable` and `hol_search` find lemmas.
   - Sessions (`hol_open_session`, `hol_goal`, `hol_apply_tactic`) are the
     fallback, only when `hol_check` and `hol_try` do not show what is
     wrong. Build first (step 5), the session starts from the checkpoint.
   - When you make progress of your own, release the background job for
     that gap.
   - Retry the background after real changes: after about every three
     edits to the proof, after a new helper lemma, or when the goals have
     changed shape, call `hol_search_gaps` again (a job is keyed to the
     file's text, so a changed file gets a fresh attempt), then read
     `hol_file_status`.
   - The background starts only on `hol_search_gaps`, `hol_check` or a
     failed build, never on a file write. After an edit the old job stays
     until you release it; the new call starts a new one.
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
- `get_goal` does not exist for you: `docs/PROVER-GOAL.md` is your objective.
- Read `hol_file_status` at the start of each attempt and after each failed
  `hol_check`. Background results count only after `hol_build` says `proved`.
