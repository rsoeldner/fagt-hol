# FAGT setup: repo, issues, CI, prover loop — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** A public GitHub repo with one issue per book item in dependency order, a HOL4 project that builds in CI, and a pi-goal-x session on mega in which DeepSeek Flash, using only the holbuild MCP and the `fagt` CLI, works the issues in book order.

**Architecture:** Python 3 tooling in `tools/` (issue generator, `fagt` CLI, log summariser) reads the private `items.jsonl`; GitHub holds issues/labels/`blocked-by` links; holbuild (Robert's fork, branch `mcp`) builds the theories and serves `hol_*` MCP tools; a pi extension restricts the prover session's tools; mega's dotfiles declare the session.

**Tech Stack:** HOL4 via holbuild (fork `rsoeldner/holbuild@eadcd1b0f324bcc9def6a2e7fae9cb11e8dd10cb`), HOL `07f506c1fe2ddbc1f76473a7262cfdca5d9f21e3` (the fork's `vendor/hol/REV`), Nix flake, Python 3 stdlib + pytest, `gh` ≥ 2.106 (blocked-by support), GitHub Actions, pi + pi-goal-x + pi-mcp-adapter, Baudwell `deepseek-v4.1-flash-1214`.

**Spec:** `docs/superpowers/specs/2026-12-16-fagt-hol4-design.md`

## Global Constraints

- Repo `rsoeldner/Fundamentals-of-Algebraic-Graph-Transformation`, public, all actions under Robert's own GitHub account (no bot).
- Never publish: verbatim proof text, page images, `items.jsonl`, transcription. Public text per item = `statement_public` + diagrams + `proof_outline` + `deps` + `formalisation_notes` only.
- Private data lives in `~/repo/fagt-book-private` (laptop) and the same path on mega; tools take it via `FAGT_PRIVATE` (default `~/repo/fagt-book-private`).
- Prover model: `baudwell/deepseek-v4.1-flash-1214` only, for proving, definitions and statement review. No other model in the loop.
- Prover tools: `hol_*` (holbuild MCP), `read`/`edit`/`write` inside its worktree, `fagt` subcommands. No shell, no git, no gh.
- Forbidden in merged code: `cheat`, `mk_thm`, `new_axiom`, `Unsafe`, oracle tags other than `DISK_THM`.
- Theory ≤ 1500 lines; theory build ≤ 60 s in CI.
- Comment per item, one line: `(* <Kind> <id> p<page> l<line> | deps: <ids> | proof: book|own *)`.
- Escalation: `needs-human` label + agent-mail to Robert; never prose on GitHub.
- Book order: chapters 2…13, then A, B, C; within a chapter by number, `-u` before `-c`.

## Review Focus

1. Issue generation run twice (crash halfway, rerun) must not create duplicates — dedupe by the `fagt-id:` marker in the body.
2. A dependency on an item without an issue (Remark/Example, `formalisable: no`) must be dropped and listed in `docs/ORDER.md`, not crash or invent a link.
3. `fagt next` with nothing ready must say so and exit 2, so the goal session stops instead of looping.
4. A theorem that holbuild proves with an oracle tag (e.g. `cheat`) must fail CI even though the build succeeds.
5. Statement text with `|`, `<`, `$` inside tikz-cd must render in GitHub Markdown (body escapes tested).

---

### Task 1: Repo skeleton, flake, public GitHub repo

**Files:**
- Create: `flake.nix`, `holproject.toml`, `.gitignore`, `README.md`, `LICENSE` (MIT), `.envrc` (`use flake`)
- Create: `cat/fagtCoreScript.sml` (smoke theory)
- Move in: `docs/superpowers/specs/…`, `docs/superpowers/plans/…` (already present)

**Interfaces:**
- Produces: `nix develop -c holbuild build` works; `nix develop -c holbuild mcp serve` is the MCP command; flake output `packages.<sys>.holbuild`.

- [ ] **Step 1:** `git init -b main`; write `.gitignore` = gp2-hol's first 13 lines plus `__pycache__/`, `.pytest_cache/`, `*.aux`, `*.log`.
- [ ] **Step 2:** `flake.nix`: systems `aarch64-darwin`, `x86_64-linux`; holbuild built from source `github:rsoeldner/holbuild/eadcd1b0f324bcc9def6a2e7fae9cb11e8dd10cb` with `make` (needs `polyml`, `gmp`, `stdenv.cc`, `pkg-config`; set `POLYC=${polyml}/bin/polyc`); devShell adds `polyml gmp pkg-config holbuild python3 python3Packages.pytest gh` and `texlive.combine { scheme-small tikz-cd standalone }`.
- [ ] **Step 3:** `holproject.toml`: schema 2, `minimum_version = "0.15.64"`, project `fagt`, `[dependencies.hol] rev = "07f506c1fe2ddbc1f76473a7262cfdca5d9f21e3"`, `[build] members = ["cat"]`, `[mcp] max_workers = 2, max_heap_mb = 4096, max_wall_ms = 300000`.
- [ ] **Step 4:** `cat/fagtCoreScript.sml`: `new_theory "fagtCore"`, one trivial `Theorem fagt_smoke: T` proved by `simp[]`.
- [ ] **Step 5:** Run `nix develop -c holbuild build fagtCoreTheory` → exit 0; `nix develop -c holbuild check fagtCoreTheory` → exit 0.
- [ ] **Step 6:** `README.md`: one paragraph (what, book ref, status link to issues), "Build" (`nix develop -c holbuild build`), "How work is organised" (labels, link to `docs/STYLE.md`), note that proof outlines are our own words and the book is not reproduced.
- [ ] **Step 7:** Commit `chore: skeleton with holbuild fork and smoke theory`; `gh repo create rsoeldner/Fundamentals-of-Algebraic-Graph-Transformation --public --source . --push`.

### Task 2: Item index and dependency order (`tools/items.py`)

**Files:**
- Create: `tools/items.py`, `tools/test_items.py`, `docs/ORDER.md` (generated)

**Interfaces:**
- Produces:
  - `load_items(path: str) -> dict[str, dict]` — reads `items.jsonl`.
  - `issue_items(items) -> list[str]` — ids that get an issue: kind in {Definition, Theorem, Lemma, Fact, Construction, Assumption} plus Claims with `verify.formalisable == "yes"`; `proof-*` records are folded into their item (not issues).
  - `book_key(id: str) -> tuple` — sort key (chapter 2…13 < A < B < C, number, `u` < `c`, suffix number).
  - `normalise_dep(dep: str, ids: set[str]) -> str | None` — `"Def 2.1"`, `"Lemma 6.25"`, `"6.29-u1"` → id; unknown → None.
  - `dep_graph(items) -> tuple[dict[str, list[str]], list[tuple[str,str,str]]]` — edges between issue items only, plus dropped edges `(from, to, reason)`.
  - Cycle rule: (1) item with `proof_kind` starting `elsewhere:` keeps its edge to the proving item; the reverse edge is dropped (`reason="proved-elsewhere"`); (2) remaining cycles: drop the edge whose target is later in `book_key` (`reason="book-order"`); (3) deps on non-issue items dropped (`reason="no-issue"`).
  - `topo_order(graph) -> list[str]` — Kahn's algorithm, ties by `book_key`.
  - CLI: `python3 tools/items.py order > docs/ORDER.md`.

- [ ] **Step 1: Write failing tests** in `tools/test_items.py`:
  - `test_book_key_orders_chapters`: `sorted(["A.1","10.2","2.10","2.9","2.9-c1","2.9-u1"], key=book_key) == ["2.9","2.9-u1","2.9-c1","2.10","10.2","A.1"]`.
  - `test_normalise_dep`: `"Def 2.1"→"2.1"`, `"Lemma 6.25"→"6.25"`, `"6.29-u1"→"6.29-u1"`, `"[EM85]"→None`.
  - `test_elsewhere_cycle`: items 9.14 (`proof_kind "elsewhere:Thm 11.14"`, deps 11.14) and 11.14 (deps 9.14) → graph keeps `9.14→11.14`, drops `11.14→9.14` with reason `proved-elsewhere`.
  - `test_no_issue_dep_dropped`: dep on an Example id → dropped with reason `no-issue`.
  - `test_topo_real_data` (skipped if `FAGT_PRIVATE` absent): on the real file, `topo_order` contains every `issue_items` id once and every kept edge goes backwards in the order.
- [ ] **Step 2:** `nix develop -c pytest tools/test_items.py -q` → FAIL (import error).
- [ ] **Step 3:** Implement `tools/items.py` per Interfaces.
- [ ] **Step 4:** Tests pass; run `python3 tools/items.py order > docs/ORDER.md` (table: position, id, kind, title, deps; then "Dropped edges" table). Expect ≈563 rows.
- [ ] **Step 5:** Commit `feat(tools): item index and book/dependency order`.

### Task 3: Issue bodies and labels (`tools/issues.py`)

**Files:**
- Create: `tools/issues.py`, `tools/test_issues.py`

**Interfaces:**
- Consumes: Task 2.
- Produces:
  - `labels_for(item) -> list[str]`: `kind:{def,thm,lemma,fact,construction,assumption,claim}`, `ch:{02..13,A,B,C}`, `part:{I,II,III,IV,A,B,C}` (ch 2–3 I, 4–7 II, 8–12 III, 13 IV), `proof:{book,sketch,idea,elsewhere,none}`, `book-misprint` if any `uncertain_resolved` is `book-misprint`, state `blocked-deps` (initial, all).
  - `title_for(item) -> str`: `"<Kind> <id>: <title>"`, ≤ 120 chars (claims: `"Claim <id>: " + first 80 chars of statement_public`).
  - `body_for(item, dep_issue_numbers: dict[str,int]) -> str`, sections in order: `## Source` (book, page, lines, `fagt-id: <id>` on its own line), `## Statement` (`statement_public` in a `$$`/LaTeX block; each diagram as a ` ```latex ` tikz-cd block + `facts` bullet list), `## Proof outline` (numbered, `GAP:` steps bold), `## Depends on` (`- [ ] #N <id>`), `## Formalisation notes`, `## Book misprints` (if any, `detail` only), `## Done when` (fixed checklist: definition/theorem named `fagt_<id with . and - → _>`; one-line comment per STYLE; `holbuild check` clean; statement review passed).
  - `LABELS: dict[name, (color, description)]` — all labels above plus `ready`, `in-progress`, `needs-human`, `review-failed`.
- [ ] **Step 1: Failing tests:** `test_body_has_marker` (`"fagt-id: 4.26" in body`), `test_body_never_contains_proof_latex` (body of an item whose `proof_latex` is `"SECRET"` does not contain `SECRET`), `test_labels_4_26` (contains `kind:thm`, `ch:04`, `part:II`, `proof:book`, `book-misprint`), `test_title_length`, `test_body_escapes` (statement containing `|` and `<` renders inside a fenced block, not as a table).
- [ ] **Step 2:** Run → FAIL.
- [ ] **Step 3:** Implement.
- [ ] **Step 4:** Run → PASS. Print `body_for` of 2.1, 4.26, 3.20, one claim to `/tmp/fagt-preview/*.md` and read them.
- [ ] **Step 5:** Commit `feat(tools): issue bodies and labels`.

### Task 4: Create labels, milestones and all issues on GitHub

**Files:**
- Create: `tools/publish.py`, `tools/test_publish.py`

**Interfaces:**
- Consumes: Tasks 2–3.
- Produces: `python3 tools/publish.py [--dry-run] [--limit N]`; state file `$FAGT_PRIVATE/issue-map.json` (`{id: number}`).
- Behaviour: ensure labels (`gh label create --force`), milestones per chapter (`Ch 02 … Ch 13, App A, App B, App C`); list existing issues once (`gh issue list --state all --limit 2000 --json number,body`) and map by `fagt-id:` marker; create missing issues in `topo_order` (so deps already have numbers) with `gh issue create --title --body-file --label … --milestone … --blocked-by <nums>`; finally relabel issues with no open dep from `blocked-deps` to `ready`. Throttle: 1 create per 1.5 s; on HTTP 403/secondary rate limit sleep 60 s and retry.
- [ ] **Step 1: Failing test** `test_dedupe_by_marker`: with a fake `gh` (monkeypatched `run_gh`) returning one existing issue with `fagt-id: 2.1`, `publish(dry_run=True)` plans creation for every id except 2.1.
- [ ] **Step 2:** Run → FAIL. **Step 3:** Implement. **Step 4:** Run → PASS.
- [ ] **Step 5:** `python3 tools/publish.py --limit 5`, check the 5 issues on GitHub by eye (statement renders, tikz block present, blocked-by shown, no proof text). Then full run. Verify: `gh issue list --limit 2000 --json number | jq length` equals `len(issue_items)`; rerun `publish.py` creates 0.
- [ ] **Step 6:** Commit `feat(tools): publish issues`; commit `docs/ORDER.md` with issue numbers.

### Task 5: Style guide, encoding notes, skills

**Files:**
- Create: `docs/STYLE.md`, `docs/ENCODING.md` (chapter 2 + Appendix A part only), `docs/skills/fagt-prove/SKILL.md`, `docs/skills/fagt-review/SKILL.md`, `AGENTS.md`

- [ ] **Step 1:** `STYLE.md`: names (`fagt_<id>` for theorems, `fagt_<id>_def` for definitions; `.`/`-` → `_`), the one-line comment format, one theory per book section (`cat/` A, `alg/` B, `graph/` ch 2–3, `hlr/` ch 4–7, `agraph/` ch 8–12, `casestudy/` ch 13, `claims/` per chapter), split rule (≤1500 lines, ≤60 s), proof steps marked only `(* n *)` with the outline's numbers, forbidden list, encoding policy (spec §5b, verbatim).
- [ ] **Step 2:** `ENCODING.md` for chapter 2 + Appendix A items used there (Opus writes, Robert reviews): category as record (`obj : 'o set; mor : 'm set; dom cod : 'm -> 'o; id : 'o -> 'm; comp : 'm -> 'm -> 'm`) with an `is_category` predicate; graph as record (`V : 'v set; E : 'e set; s t : 'e -> 'v`) with `wf_graph`; morphisms as pairs of functions restricted to carriers; pushout/pullback as predicates on squares in a category; `Graphs` as a category instance. Each choice one paragraph with the book item it serves.
- [ ] **Step 3:** `fagt-prove/SKILL.md` (for Flash): the loop — `fagt next`, read issue + private proof, write statement/definition into the right theory with the comment line, prove with `hol_*` following the outline (`hol_open_session`, `hol_goal`, `hol_apply_tactic`, `hol_write_proof`, `hol_build`), never `cheat`, then `fagt submit`; after 3 failed `hol_build`s on one item, `fagt giveup "<one line>"`. Rules: never edit another item's statement; never change ENCODING choices; mark `proof: own` when deviating from the outline.
- [ ] **Step 4:** `fagt-review/SKILL.md` (for the review session): compare HOL statement with the issue's statement and facts; check: no extra hypotheses beyond the encoding policy, right morphism classes, names, comment line; answer `PASS` or `FAIL: <reasons>` as the last line.
- [ ] **Step 5:** `AGENTS.md`: points to STYLE, ENCODING, the two skills; the forbidden list.
- [ ] **Step 6:** Show `ENCODING.md` to Robert; apply his changes. Commit `docs: style, encoding (ch2), prover and review skills`.

### Task 6: CI (GitHub Actions)

**Files:**
- Create: `.github/workflows/build.yml`, `tools/check_theories.py`, `tools/test_check_theories.py`

**Interfaces:**
- Produces: required check `build` on PRs and `main`.
- `check_theories.py`: fails if any `*Script.sml` > 1500 lines, contains `cheat`/`mk_thm`/`new_axiom`/`Unsafe`, or a theorem comment line is missing/malformed (regex from STYLE); reads holbuild `--json` build events and fails a theory over 60 s.

- [ ] **Step 1: Failing tests:** `test_cheat_rejected`, `test_long_file_rejected`, `test_missing_comment_rejected`, `test_slow_theory_rejected` (fixture JSON event with 61000 ms).
- [ ] **Step 2–4:** FAIL → implement → PASS.
- [ ] **Step 3b:** `build.yml`, modelled on verifereum's `holbuild.yml`: on `pull_request` and `push: main`; `runs-on: ubuntu-latest` (self-hosted runner decided later with Robert); `cachix/install-nix-action`; cache `~/.cache/holbuild` keyed on `holproject.toml` + `flake.lock`; `nix develop -c holbuild --json build | tee build.jsonl`; `nix develop -c holbuild check <all theories>`; `python3 tools/check_theories.py build.jsonl`; `pytest tools`.
- [ ] **Step 5:** Push a branch with a `cheat` → CI red; remove → green. Set branch protection on `main`: required check `build`, no required approvals (PRs are Robert's own), squash merge only, auto-merge allowed.
- [ ] **Step 6:** Commit `ci: holbuild build, check, budgets`.

### Task 7: `fagt` CLI and attempt log

**Files:**
- Create: `tools/fagt.py` (entry `tools/fagt`), `tools/test_fagt.py`, `tools/logsummary.py`

**Interfaces:**
- Consumes: Tasks 2–4 (`issue-map.json`).
- Produces subcommands (all print plain text, exit 0 ok / 2 nothing to do / 1 error):
  - `fagt next` — first `ready` issue in `topo_order` not `in-progress`/`needs-human`; label `in-progress`; `git worktree add ../fagt.worktrees/<id> -b item/<id> origin/main`; print issue body + private `proof_latex` + `diagrams`; append log `{"event":"start","id","issue","ts","session_file","entry_count"}`.
  - `fagt submit` — in the item's worktree: `holbuild build`, `holbuild check` (fail → print errors, exit 1, no commit); `python3 tools/check_theories.py`; commit `feat(<id>): <title>`, push, `gh pr create --title … --body "Closes #N"` (no auto-merge yet); comment on the issue one line `attempt <k>: PR #M, <turns> turns, <in>/<out> tokens, <model>`; append log `{"event":"submit",…,"turns","tokens_in","tokens_out","tokens_cache","model","pr"}` computed from the pi session file entries since `start`.
  - `fagt giveup <reason>` — label `needs-human`, remove `in-progress`; `agent-mail send` to `rsoeldner` subject `fagt <id> needs human` body = reason + issue URL; log `{"event":"giveup",…}`.
  - `fagt status` — counts per state label and per chapter.
  - `fagt refresh` — relabel `blocked-deps` → `ready` where all blocked-by issues are closed (run after merges).
- Log file: `~/fagt-logs/attempts.jsonl` (env `FAGT_LOG`). Session file: env `PI_SESSION_FILE` set by the extension (Task 8).
- `logsummary.py`: table per item (attempts, outcome, turns, tokens, wall time) and totals.

- [ ] **Step 1: Failing tests** with a fake `gh`/`git` runner: `test_next_exits_2_when_nothing_ready`, `test_next_picks_book_order` (ready 3.1 and 2.4 → picks 2.4), `test_usage_from_session_file` (fixture pi session JSONL with two assistant messages carrying `usage` → sums tokens and counts turns since the start entry), `test_giveup_never_comments_on_github` (fake gh records no `issue comment` call).
- [ ] **Step 2–4:** FAIL → implement → PASS.
- [ ] **Step 5:** Commit `feat(tools): fagt CLI and attempt log`.

### Task 8: pi prover setup (extension + config)

**Files:**
- Create: `.pi/extensions/fagt-tools.ts`, `.pi/mcp.json`, `.pi/settings.json`, `.pi/agents/` (none; no subagents)

**Interfaces:**
- `.pi/mcp.json`: server `holbuild` = `{"command":"nix","args":["develop","-c","holbuild","mcp","serve"]}`.
- `fagt-tools.ts` registers tools `fagt_next`, `fagt_submit`, `fagt_giveup`, `fagt_status` (each runs `tools/fagt <sub>` with env `PI_SESSION_FILE=ctx.sessionManager.getSessionFile()`), and on `tool_call` blocks `bash` and any `read/edit/write` path outside the repo/worktrees (returns an error text).
- `.pi/settings.json`: model `baudwell/deepseek-v4.1-flash-1214`; skills `docs/skills/fagt-prove`.
- Start command (documented in README "Prover"): `pi --model baudwell/deepseek-v4.1-flash-1214 --tools read,edit,write,fagt_*,mcp__holbuild__* --skill docs/skills/fagt-prove --approve`.

- [ ] **Step 1:** Write the extension and configs.
- [ ] **Step 2:** On the laptop, dry run against issue for Def 2.1 with `FAGT_DRY=1` (fagt prints instead of pushing): start pi with the command above, prompt "run fagt_next and do the item"; verify in the session that only the allowed tools exist (`bash` call is blocked) and `hol_open_session` works.
- [ ] **Step 3:** Commit `feat(pi): prover session tools and MCP config`.

### Task 9: Statement review job

**Files:**
- Create: `tools/review.py`, `.github/workflows/review.yml` (disabled until runner is decided) — runs on mega for now via `fagt review <pr>`.

**Interfaces:**
- `fagt review <pr>`: checks out the PR, extracts the new theorem/definition statements (`holbuild mcp outline`), runs `pi -p --mode json --model baudwell/deepseek-v4.1-flash-1214 --no-session --tools read --skill docs/skills/fagt-review "<issue body + statements>"`, parses last line `PASS`/`FAIL: …`; PASS → `gh pr merge --auto --squash` (merges once CI is green; no approval rule, since all PRs are Robert's own); FAIL → label issue `review-failed`, close PR, relabel `ready`, log `{"event":"review",…,"verdict","turns","tokens_in","tokens_out"}` (usage from the `--mode json` stream).
- `fagt submit` calls `fagt review` after CI is green (polls `gh pr checks --watch`).

- [ ] **Step 1: Failing test** `test_review_parses_last_line` (PASS, `FAIL: extra hypothesis`, garbage → FAIL).
- [ ] **Step 2–4:** FAIL → implement → PASS.
- [ ] **Step 5:** Commit `feat(tools): independent statement review`.

### Task 10: mega via dotfiles

**Files (dotfiles repo):**
- Modify: `~/repo/dotfiles-rsoeldner/nix/home/mega.nix` — clone/update of the project and private data paths, `~/fagt-logs/` dir, agent-deck session definition `fagt-prover` (tool pi, path the repo, command from Task 8).
- Modify: `~/repo/dotfiles-rsoeldner/pi/goal-settings.json` (project override for the fagt repo: auditor disabled).

- [ ] **Step 1:** rsync `~/repo/fagt-book-private` to mega (same path); clone the repo on mega.
- [ ] **Step 2:** Add the agent-deck session and log dir to `mega.nix`; `home-manager switch` on mega; `agent-deck list` shows `fagt-prover`.
- [ ] **Step 3:** Commit in dotfiles `mega: fagt prover session`.

### Task 11: First chapter run

- [ ] **Step 1:** In the `fagt-prover` session on mega: `/sisyphus-direct` with objective: "Formalise FAGT in book order. Repeat: fagt_next; do the item per docs/skills/fagt-prove; fagt_submit; on exit code 2 stop. Tasks = chapters 2,3,…,13,A,B,C; a chapter is done when `fagt_status` shows no open issue in it." (auditor off).
- [ ] **Step 2:** Watch the first 5 items: PRs open, CI runs, review runs, merges happen, `~/fagt-logs/attempts.jsonl` has start/submit/review lines with tokens.
- [ ] **Step 3:** `python3 tools/logsummary.py` → table; send it to Robert.
