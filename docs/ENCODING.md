# Encoding choices

How book notions become HOL4. Fixed per chapter before its items are proved;
changed only by Robert. The prover never changes these; it uses them.
Allowed differences from the book are listed at the end; anything else is
an extra hypothesis.

## Chapter 2 and the Appendix A items it uses

### Categories (Def 2.10 = A.1, 2.11-u1)

The book: a class of objects, a *set* `Mor(A,B)` per pair of objects, and
composition indexed by the triple `(A,B,C)`. Hom-sets need not be disjoint,
so a morphism alone does not know its domain.

We follow that literally, which is also what concrete categories need (a
graph morphism is a pair of functions and carries no endpoints):

```sml
Datatype:
  cat = <| obj  : 'o set ;
           hom  : 'o -> 'o -> 'm set ;
           id   : 'o -> 'm ;
           comp : 'o -> 'o -> 'o -> 'm -> 'm -> 'm |>   (* comp A B C g f = g ∘ f *)
End
```

`is_category C` states the book's conditions: `id A ∈ hom A A`; `comp`
maps `hom B C × hom A B` into `hom A C`; associativity and the identity laws
for morphisms in the right hom-sets. Nothing is said about `hom A B` for
`A ∉ obj`.

Notation in statements: `f ∈ C.hom A B` for `f : A → B`. Every statement
about morphisms names their objects (`∀A B. ∀f. f ∈ C.hom A B ⇒ …`), as the
book's diagrams do.

### Mono, epi, iso (Def 2.13 = A.12, A.13-u)

Predicates `mono C B C' m`, `epi C A B e`, `iso C A B f` with the objects
as arguments, quantifying over all objects and parallel pairs of the
category, exactly as the book.

### Pushouts and pullbacks (Def 2.16 = A.17, Def 2.22 = A.22)

`is_pushout C (A,B,Cc,D) (f,g) (f',g')` — the square with `f : A → B`,
`g : A → Cc`, `f' : Cc → D`, `g' : B → D` — is the book's commuting condition
plus the universal property with `∃!x`. A pushout is the triple; existence is
never built in. Pullbacks dually. Name order follows the book: `f'` is
opposite `f`, `g'` opposite `g`.

### Graphs (Def 2.1, 2.4) and the category Graphs (Ex 2.12)

```sml
Datatype: graph = <| V : 'v set ; E : 'e set ; s : 'e -> 'v ; t : 'e -> 'v |>
End
Datatype: gmor = <| fV : 'v1 -> 'v2 ; fE : 'e1 -> 'e2 |>
End
```

`wf_graph G`: `s` and `t` map `E` into `V`. A graph morphism `f : G1 → G2`
(`is_gmor G1 G2 f`) maps carriers into carriers and preserves `s`, `t` on
`E1`. HOL functions are total, so morphisms are kept **extensional**:
`fV`, `fE` are `ARB` outside `V1`, `E1` (helper `restrict`). Then equality
of morphisms is HOL equality, which the hom-set and uniqueness statements
need.

`Graphs : (('v,'e) graph, ('v,'e) gmor) cat` for fixed node/edge types
`'v`, `'e`. All graphs of one statement share those types; this is the
"universe as type variable" allowance below.

A book statement "for all graphs G" (resp. typed graphs) ranges over the
objects of the category: `wf_graph G`, resp. `GG IN (GraphsTG TG).obj`. A
`graph` record that is not `wf_graph` stands for no book graph; a definition
or theorem that quantifies over a source graph states this condition wherever
it is not already implied (by a pushout, a hom-set or an iso in the category).

### Typed graphs (Def 2.6) and labelled graphs (Def 2.8)

A typed graph is a pair `(G, type)` with `is_gmor G TG type`; a typed graph
morphism is a graph morphism with `type2 ∘ f = type1` on carriers. `TG` is a
parameter of the category `GraphsTG TG`. Labelled graphs: a graph plus
total label functions on `V` and `E` into fixed alphabets.

### Sets (Ex 2.12-c1)

`Sets : ('a set, 'a -> 'a) cat` over one element type `'a`; morphisms
extensional on their domain as above.

## Allowed differences from the book

1. Size: "for all categories" becomes "for all categories whose objects and
   morphisms have HOL types `'o`, `'m`"; "the category of all sets" becomes
   "the sets of one HOL type".
2. Sets are `'a set` with explicit carriers; functions are total HOL
   functions kept extensional on their carriers.
3. Finiteness only where the book states it.
4. Choice through HOL's `@` / `CHOICE` where the book chooses.

5. Fresh elements: the book builds new nodes, edges or set elements
   (copies, disjoint unions, products) without comment. Node, edge and
   element types are fixed HOL types, so a statement that needs such a
   construction may assume `INFINITE univ(:'v)` and `INFINITE univ(:'e)`
   (resp. `INFINITE univ(:'a)`), or a weaker size condition such as two
   distinct elements. The hypothesis is the weakest that works, goes only on
   the theorem or direction that needs it, and the PR names it.
   Pushouts in Alg(Sigma) (A.19-c2, and the items that use them) may also
   assume that the declared operation symbols `sig_ops SIG` map one-to-one
   into the carrier type `'a`: the pushout object contains a copy of them.
   Pushouts in AGraphs and AGraphs_ATG compared with the componentwise
   construction of Fact 8.12 (Lem 13.13 and the items that use it) may assume
   `INFINITE univ` on the graph element types `'vg`, `'eg`, `'ena`, `'eea`;
   Robert approved this on 2026-12-23 for Fact 10.7 (initial pushouts in
   AGraphs / AGraphs_ATG, where the proof needs it) and Lem 12.22 (where
   the statement is false without it; this rests on a paper counterexample
   in `docs/DECISIONS.md`, not formalised).
   General pullbacks in AGraphs and AGraphs_ATG (not those along M, which
   Fact 8.14 builds without new data elements): the data part of such a
   pullback is a sortwise pullback of carriers, whose elements are pairs
   coded in the data element type (`'vd`; in AGraphs_ATG this is the sort
   type `'s`). Claim 4.11-c10 (pushouts along M are VK squares) may
   therefore assume `INFINITE univ(:'s)`, in addition to the four graph
   element types; so may the items that use it (4.11-c5). Without it the
   claim is false for `'s = bool` (paper counterexample in
   `docs/DECISIONS.md`, not formalised). Thm 11.3, Thm 11.11 and Lem 11.15
   as merged carry the same hypothesis. Decided by Fable under Robert's
   rule of 2026-12-24.
   A statement that quantifies over all pushouts of Graphs or GraphsTG, such
   as the initiality part of an initial pushout (Def 6.1; Claims 6.2-c1 and
   6.2-c2), may assume `INFINITE univ` on the node and edge types, on that
   part only: over a small type there are pushouts that are not
   componentwise. Approved by Robert on 2026-12-25.
6. Graph representatives: a book graph has `s, t : E -> V` and no values
   off `E`; a HOL `graph` has total `s`, `t`, so records that differ only off
   `E` stand for the same book graph (isomorphic in Graphs by identity maps).
   Where the book states an isomorphism of categories (Def A.44) involving
   Graphs or a category built from graphs, the statement may be given on the
   full subcategory of extensional representatives (`s`, `t` are `ARB` off
   `E`, as difference 2 does for morphisms), provided the same theorem also
   states: (a) that subcategory has the hom-sets, identities and composition
   of the full category; (b) every object of the full category is isomorphic
   in it, by the identity maps, to an extensional one; (c) the equivalence
   (Def A.47) for the full category. All other statements stay about all
   `wf_graph` graphs.
7. Finitely many productions in nondeletion layers (Lem 12.25, Thm 12.26):
   `fagt_12_25` may assume `FINITE P`, and `fagt_12_26` may assume
   `FINITE {p | p IN P /\ ~del (pl p)}`, which is the same hypothesis when
   every layer is nondeleting. Nothing is assumed about the number of
   productions in deletion layers. The book does not state it, but its
   bound for a nondeletion layer sums over the productions of that layer,
   and without it both statements are false (a paper counterexample in
   `docs/DECISIONS.md`, not formalised: productions `p_i` creating `i+1`
   nodes under a NAC, in one nondeletion layer). Decided by Fable under
   Robert's rule of 2026-12-24; these two items only.
8. Reading of "in addition" in Claim 12.16-c2 (ii): the hypotheses of part
   (i) carry over to part (ii). For each production, its data algebra is a
   copy of `T_DSIG(X)` for a finite variable family `X` of its own (not
   shared between productions), and `A_s` is finite wherever `X_s` is not
   empty, with `A` the data algebra of the start graph. `fagt_12_16_c2` does
   not assume `FINITE P`; the proof does not use it, so the theorem is
   stronger without it. Decided by Fable under Robert's rule of 2026-12-24;
   this claim only.

9. Existence of general pullbacks in Thm 4.15, non-weak cases of parts
   2-4: `fagt_4_15` may assume that the base category has all pullbacks
   for the coslice category (part 2) and for the functor category (part 3),
   and that `A` and `B` have all pullbacks for the comma category (part 4).
   The slice category, the product and all weak cases assume nothing. The
   book's proof takes the general pullbacks of a Def 4.1 cube componentwise
   (Fact A.37, Fact A.43), which holds only where the componentwise
   pullbacks exist; Def 4.9 gives pullbacks along M only, and Claims
   A.37-c2 and A.43-c2 as merged carry the same existence hypotheses. Not
   shown false without them (no counterexample known). Decided by Fable
   under Robert's rule of 2026-12-24; this theorem only.

10. Tagged categories for morphism classes: Def 4.9 takes M as one set of
   morphisms, but a morphism of Graphs, GraphsTG or HyperGraphs (maps
   extended by `ARB` off their domain) lies in many hom-sets, so "all
   injective morphisms" can contain a morphism that is not mono in another
   hom-set and Def 4.9 (1) fails (`fagt_4_17_aux_26`). A statement that a
   category with its injective morphisms is (weak) adhesive HLR may then be
   made for `tag_cat C` (each morphism carries its domain and codomain) with
   M the tagged injective morphisms, as Thm 11.11, Thm 3.20 and Claim
   6.17-c2 already do. The plain category keeps its other statements
   (e.g. adhesive, Def 4.5). The same holds for Sets, and for any statement
   about such a pair (C, M) that uses M as a class of the category:
   coproducts compatible with M (Def 5.14; Claim 5.15-c1, as Lem 11.15 part 1
   already does) and the instances of the Chapter 5 theorems at it (Thm
   3.24). Such a statement names the tagged class (`sets_M`, `trg_M`,
   `trgtg_M TG`). It must not quantify over a set M with
   `f IN M <=> gmor_inj A B f` (resp. `INJ f A B`) for all hom-sets of the
   plain category: no such set exists for Sets and Graphs over an infinite
   type, nor (paper argument) for GraphsTG when TG has a node, so the
   statement would be vacuous. Decided by Fable under Robert's rule of
   2026-12-24.

11. Book errors: where a book statement is false as printed, the issue's
   statement carries the corrected claim (label `book-misprint`, a row in
   `docs/MISPRINTS.md`, the full note in the issue's section "Book
   misprints"), and the HOL statement is reviewed against that corrected
   claim. The correction is the strongest true statement closest to the
   book's wording. Where the printed claim is refuted in HOL, the
   refutation is a conjunct of the same theorem or an `aux` theorem named
   in the MISPRINTS row. Fact 4.20 and Claim 4.11-c4: (ElemNets, M) is a
   weak adhesive HLR category (Def 4.13) and not an adhesive HLR category
   (Def 4.9); `fagt_4_20` states both, for `tag_cat ElemNets` with the
   tagged injective morphisms (difference 10), the weak part under
   `INFINITE univ` on the place and transition types (difference 5), the
   negative part for every place type with four distinct elements. The
   error is that of Lem A.39 (#340): the power set functor preserves
   pullbacks only along injective maps, so only the weak case of Thm 4.15
   part 4 applies. Decided by Fable under Robert's rule of 2026-12-24.

12. Normalised attributed type graphs: Thm 11.3 and the items stated through
   its signature and functors (11.3-c0 to c6, Constr 11.3-u1, Claim 11.6-c1,
   the AGraphs_ATG parts of Thm 11.11, Lem 11.15 and Lem 11.17, and items
   that inherit their hypotheses, on main 9.5-c1, 10.14 and 10.15-c1) take `TG : ('s,'s,'s,'s,'s) egraph` over
   the sort type `'s` of DSIG and may assume
   `DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA)` and
   that `TG.VG`, `TG.EG`, `TG.ENA`, `TG.EEA` are pairwise disjoint. The
   first is a convention the book itself makes in the proof of Thm 11.3; the
   others are the disjoint unions of Constr 11.3-u1, read at one HOL type.
   They do not exclude shared sorts: `TG.VD` = S'_D lies in both parts
   (`fagt_11_3_c0`). The differences from the book: that any type graph can
   be renamed to such a one is not formalised, so these statements are about
   normalised type graphs only; and sorts and all graph elements share the
   type `'s`, because the sorts of AGSIG(ATG) form one set and a graph of
   the slice AGraphs_ATG has the element types of TG. Decided by Fable under
   Robert's rule of 2026-12-24. The hypothesis `zc s = s` on the sorts,
   which the same items carry, is covered by the DECISIONS row of 2026-12-23
   on Def 8.7/8.8, not by this difference.

Nothing else. A statement that needs more (another hypothesis, a weaker
conclusion, a different object) goes to `needs-human`.

## Later chapters

Added before each chapter starts: ch 4 (morphism classes `M`, adhesive and
adhesive HLR categories, van Kampen squares), ch 8/11 and Appendix B
(signatures, algebras, attributed graphs, AGSIG).

Every deliberate deviation from the book gets a row in `docs/DECISIONS.md`, and the PR must name it.
