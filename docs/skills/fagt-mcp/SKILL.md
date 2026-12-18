---
name: fagt-mcp
description: Prove FAGT theorems with the holbuild MCP server (hol_check, hol_try, hol_file_status, background search). Use in the fagt prover session next to fagt-prove, for every proof step.
---

# Proving with the holbuild MCP in fagt

`fagt-prove` is the loop (next item, write, build, submit). This skill is how
you prove inside step 4. Tool names carry the prefix `holbuild_` in pi
(`holbuild_hol_check`, ...).

## Setup (already done in the repo; do not change it)

- `.mcp.json` starts `holbuild mcp serve` in `nix develop`, with the
  `background.provers` paths of eprover, vampire and z3 taken from the dev
  shell (`pkgs.eprover pkgs.vampire pkgs.z3` in `flake.nix`).
- `holproject.toml` `[mcp]` has `tools = [file, search, build, session,
  background, slow]` and `[mcp.background]` has `enabled = true`,
  `when = "open"`, `holyhammer = true`. Check with
  `holbuild mcp config`: `tools` must list `background` and `slow`, and
  `background.enabled` and `background.holyhammer` must be `true`.
- If a call answers `tool_disabled: <group> is off`, do not retry: use the
  groups that are listed, and tell Robert by `fagt_giveup` if `background`
  or `slow` is off.

## Tools

- file: `hol_project_status`, `hol_outline`, `hol_check`, `hol_write_proof`,
  `hol_sync`, `hol_state_at`, `hol_try`, `hol_file_status`.
- search: `hol_search`, `hol_lookup`, `hol_related`, `hol_applicable`.
- build: `hol_build` (with `directory` = the worktree), `hol_wait`.
- background: `hol_search_gaps`; slow: `hol_slow_steps`.
- session: `hol_open_session`, `hol_goal`, `hol_apply_tactic`, `hol_prove`,
  `hol_release` for step-by-step work.

## Rules

1. The automatic discharge (closers, project closers, applicable, then
   holyHammer with eprover, vampire, z3) runs in the background while you
   work. Read `hol_file_status` at the start of each attempt and after each
   failed `hol_check`.
2. If you make progress of your own (fewer or simpler goals), stop and
   release the background job for that gap.
3. If the background finds a proof, use it only after `hol_build` says
   `proved`. A suggestion is never a proof.
4. Read the outline and the neighbouring theorems, and search before writing.
5. Write a whole proof, then `hol_check` once. On failure look only at the
   failing step's goals and use `hol_try` for alternatives at that step.
6. After 2 turns without fewer or simpler goals: state the missing fact as a
   lemma of its own (`<item>_aux_<n>`), prove it separately, revert trial
   edits.
7. Never weaken a statement, never leave a `cheat`; done means `hol_build`
   says `proved` and `mode: "check"` says `clean`.
