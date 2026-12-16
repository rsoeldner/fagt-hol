# FAGT in HOL4 — design

Date: 2026-12-16. Owner: Robert Söldner. Status: draft for approval.

## 1. Intent

Formalise the whole of Ehrig, Ehrig, Prange, Taentzer, *Fundamentals of Algebraic
Graph Transformation* (Springer 2006, ISBN 3-540-31188-2) in HOL4: every definition,
lemma, theorem and fact, each proved, following the book's own proof where it gives one.
The project is public on GitHub and organised by issues and labels, in the style of
[jwiegley/category-theory](https://github.com/jwiegley/category-theory) (one item per
issue, e.g. #2244). Planning and issue writing use strong models (Opus 5.5, Fable 5.2);
**all proving** is done by DeepSeek V4.1 Flash (Baudwell, one stream) on mega,
unattended, from issues. Every attempt is logged so we can later see how it went.

## 2. Goals, non-goals, anti-goals

Goals
- One HOL4 theorem/definition per book item, named and documented with page/line and deps.
- Book's proof replicated where given (same steps, same lemmas).
- Fully automatic loop: issue → proof → PR → CI → independent statement review → merge.
- Complete logs of every attempt (turns, tokens in/out, model, outcome), failed ones too.
- Bounded file size and build time.

Non-goals
- A paper (logs only). Parts I chapter 1 prose. Tool support/case study prose (Part IV) beyond
  its formal claims. Generalising beyond the book.

Anti-goals (failure even if it "works")
- Any `cheat`, `mk_thm`, `new_axiom`, oracle tag, or `Unsafe` in merged code.
- A HOL statement that is provable but not the book's (weakened, extra hypotheses, wrong class).
- Large verbatim book text (proofs, prose) in the public repo.
- Escalations or model chatter posted to GitHub.
- Proving work on the laptop.

## 3. Source material (private; transcription done, verification running 2026-12-16)

The Fable pass and the merge into `items.jsonl` are phase 0 of the plan; the plan
starts from their output, whose format is given in `fagt-book-private/VERIFY.md`.

Private workspace `~/repo/fagt-book-private/` (laptop now, copied to mega; never public):
- `book.pdf`, `pages/p-NNN.png` (130 dpi) + `p-NNN.txt`, `inventory.json`.
- `out/*.jsonl`: Opus 5.5 transcription from page images: 721 records — 393 numbered items
  (125 Def, 37 Thm, 27 Lem, 45 Fact, 66 Rem, 83 Ex, 2 Counterex), plus 46 unnumbered
  definitions (`<parent>-uN`), 19 constructions, 7 general assumptions, 256 formal claims from
  remarks/examples (`<num>-cN`). Each with LaTeX statement, diagrams as `tikz-cd` + explicit
  facts, verbatim proof, cites, page/line.
- `verify/*.jsonl`: Fable 5.2 check of the 308 formal items against page images: corrections,
  resolution of 218 `uncertain` notes (book misprint / misread / fine), **public statement**,
  **own-words proof outline** (≤12 steps, each citing what it uses, book's order), deps,
  formalisation notes.
- `items.jsonl`: merge of both, keyed by id; the single source for issue generation.

Model choice was tested (8 hard pages): Sonnet 5.5 changed a prime and invented diagram marks;
Opus 5.5 did not. Opus transcribes, Fable verifies.

## 4. Publication policy (Robert: option B)

Public (issues, docs): statement + diagrams verbatim (short quotes with page/line), our own
numbered proof outline, deps, formalisation notes. Private (mega only): verbatim proof text,
page images, transcription. The prover reads the private proof text locally.

## 5. Repository

`github.com/rsoeldner/fagt-hol` (public; name is builder's call), local
`~/repo/Fundamentals-of-Algebraic-Graph-Transformation`.

- `flake.nix`: like gp2-hol (Poly/ML, holbuild pinned release, gmp, pkg-config) plus a TeX
  env with `tikz-cd` for diagram docs.
- holbuild from Robert's fork `rsoeldner/holbuild`, branch `mcp`, pinned commit (the MCP
  server is not released yet); swap to a release once it is.
- `holproject.toml` schema 2, HOL pinned by commit. **No dependency on HOL's
  `examples/category`**: its morphisms carry dom/cod records, awkward for concrete categories.
  Own small category library following Appendix A, read as inspiration only.
- Layout, one directory per book part, one theory per book section, split when >1500 lines or
  >60 s build:
  ```
  cat/        Appendix A   (cat_A1Script.sml … )
  alg/        Appendix B
  hlr/        ch 4–7       (adhesive HLR categories and systems, general results)
  graph/      ch 2–3       (graphs, typed graphs; instances of hlr/)
  agraph/     ch 8–12      (attributed graphs, AGSIG, instances)
  casestudy/  ch 13 formal claims
  claims/     checkable claims from remarks/examples (small, per chapter)
  tools/      ML libs (tactics), no theorems
  docs/       style guide, skills, generated item index
  ```
- Build order (Robert: start at the beginning of the book, building the foundation as the
  book does): chapter 2 first, then 3, 4, … 13, in book order. An Appendix A/B item is
  formalised when the main text first uses it (e.g. A.1 category with section 2.2), not as
  a separate phase. A result the book proves only later (e.g. Thm 3.20 via Ch. 5, Ch. 8–10
  via Thm 11.14) gets its statement in book order and its proof issue `blocked-deps` until
  the later chapter is merged.

## 5a. Encoding choices, chapter by chapter

- Foundation, in book order: before each chapter's proofs start, Opus writes that
  chapter's encoding choices into `docs/ENCODING.md` (ch 2: graphs, typed graphs,
  categories, pushouts/pullbacks; ch 4: M-classes, adhesive HLR; ch 8/11: signatures,
  algebras, attributed graphs/AGSIG) and Robert reviews them.
- Definitions are formalised by Flash in the loop like every other item (a HOL statement
  cannot be written before the definitions it uses exist). Opus/Fable write the issues only.
- A definition change after merge is a human-decided event: label every dependent issue
  `blocked-deps` again and re-open.

## 5b. Encoding policy (my call; to review with Robert in ENCODING.md)

Allowed differences from the book, and only these: universes as HOL type variables
("for all categories whose objects/morphisms have types 'a/'b"); sets as `'a set` with
explicit carriers; finiteness only where the book states it; choice via HOL's `@`.
Everything else counts as an extra hypothesis. The reviewer and the style guide cite
this list; an item that needs anything more goes `needs-human`.

## 6. Code style (guide in `docs/STYLE.md`, plus a pi skill)

- Every item: `Theorem fagt_4_26_1:` / `Definition fagt_def_2_1:`-style stable names
  (exact scheme: builder's call, must encode item id; unnumbered `-uN`/`-cN` too).
- **Comments are one line**: `(* Thm 4.26(1) p96 l12 | deps: Def 4.9, Fact A.27 | proof: book *)`.
  No prose. `proof: book` = follows the book's outline; `proof: own` = book gives none /
  `GAP` step; then the issue says why.
- Proofs structured by the outline's step numbers (`(* 3 *)` markers, nothing more).
- Hard limits checked by CI: theory ≤1500 lines, per-theory build ≤60 s on CI hardware,
  whole build budget recorded per PR.
- Forbidden: `cheat`, `mk_thm`, `new_axiom`, `Unsafe`, oracle tags, `export_rewrites` of
  unproved things. CI greps and checks `Theory.tag`s of the exported theorems.

## 7. Issues and labels

One issue per formal item (308) and per checkable claim (256, `kind:claim`; created later, low
priority). Body template (jwiegley style):
`Source` (book ref, page/line) · `Statement` (LaTeX + tikz-cd) · `Proof outline` · `Depends on`
(issue links) · `Formalisation notes` · `Done when` (theorem name, no cheats, comment format).

Dependency order: `verify.deps`, with cycles broken: an `elsewhere:` item depends on the
item that proves it (reverse edge dropped); remaining cycles broken by book order; every
dropped edge listed in `docs/ORDER.md`. Claims get an issue only if Fable marks them
`formalisable: yes` (`verify-claims/`).

Labels: `kind:{def,thm,lemma,fact,construction,assumption,claim}`, `part:{I..IV,A,B,C}`,
`ch:NN`, `proof:{book,sketch,elsewhere,none}`, state `{ready,blocked-deps,in-progress,
needs-human,done}`, `book-misprint`. Milestones per chapter. `ready` = all deps merged
(computed by the loop, not by hand).

## 8. Proving loop on mega (Robert: pi-goal-x)

One pi session on mega, model `baudwell/deepseek-v4.1-flash-1214` only, running a
pi-goal-x goal: "formalise the book, issue by issue, in book order". Its task tree is the
chapters (2 … 13, A, B, C: under the 50-task limit); GitHub issues are the real work list.
Goal auditor off (or Flash), so no other model enters the loop.

Tools of that session, and no others: the holbuild MCP (`hol_*`), read/edit/write inside
the repo, and one small CLI `fagt` (in `tools/`), which is the only way to touch git/GitHub:
- `fagt next` → the next `ready` issue in book order, labels it `in-progress`, makes the
  worktree, prints issue body + private proof text; writes a start marker to the log.
- `fagt submit` → build, commit, push, PR `Closes #N`, one-line issue comment, end marker
  with tokens/turns read from the pi session file since the start marker.
- `fagt status`, `fagt giveup <reason>` (→ `needs-human`, mail to Robert).
CI, statement review and auto-merge run outside the session (Actions + a review job).

The steps below are what `fagt` and CI do around one issue:
1. Pick the lowest-id `ready` issue (deps done), label `in-progress`.
2. git worktree, headless `pi` with model `baudwell/deepseek-v4.1-flash-1214`, skill
   `fagt-prove` (from `docs/skills/`), inputs: issue body + private verbatim proof text.
3. Builds with holbuild locally; opens PR `Closes #N` under Robert's own GitHub account
   (no bot), comments a one-line attempt summary on
   the issue.
4. CI (GitHub Actions on mega's runner, verifereum-style holbuild + cache): build, cheat/axiom
   scan, size/time budgets.
5. On green: independent **statement review** (Robert: "review of the theorem, not the
   proof"; whether the book's proof was followed is logged from the `proof:` tag, not
   enforced) by a fresh Flash session with its own prompt and no view of the attempt: HOL
   statement vs issue statement vs page image; no extra hypotheses, right classes, names,
   comment format. Pass → auto-merge (squash). Fail → back to step 2 with the review.
6. After N failed attempts (builder proposes N, e.g. 3) or a statement that seems wrong:
   label `needs-human`, skip it, **mail Robert via agent-mail** (never a GitHub comment beyond
   the label). Robert decides case by case (e.g. rerun with a bigger model).

## 9. Logging

Append-only JSONL on mega (`~/fagt-logs/attempts.jsonl`, also backed up): per attempt
issue, item id, model, provider, turns, input/output/cache tokens, wall time, build time,
outcome (merged / ci-fail / review-fail / gave-up), PR, commit. Plus per-review records.
From pi session files; a small summariser produces a table. No paper work.

## 10. Decided later, together with Robert
Spending caps, CI runner policy
for the public repo.

## 11. Left to the builder
Repo name; theorem naming scheme; exact CI cache setup; N attempts; how the prover gets the
private proof text (path on mega); dashboard format.
