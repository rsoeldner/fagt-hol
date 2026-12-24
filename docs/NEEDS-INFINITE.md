# Items that need the INFINITE hypothesis (ENCODING.md, allowed difference 5)

The book builds fresh nodes, edges or elements without comment. Our node,
edge and element types are fixed HOL types, so such statements are false
for finite types. Add `INFINITE univ(:'v)` / `INFINITE univ(:'e)` /
`INFINITE univ(:'a)` only on the direction that needs it, and name it in
the PR. Check every new item for this before proving.

| item | where | status |
|---|---|---|
| 2.15 | epi => surjective in Graphs, GraphsTG (counterexample: unit types, empty graph -> one node) | done: INFINITE univ(:'v), INFINITE univ(:'e) on the epi parts only; epi in Sets needs two distinct elements |
| 2.17 | pushouts in Sets/Graphs (disjoint union in one type) | suspected, unchecked |
| 3.18 | the componentwise pushout properties (Fact 2.17) are read off the constructed pushout, which needs fresh copies | done: INFINITE univ(:'v), INFINITE univ(:'e) on all four parts |
| 2.23 | pullbacks in Sets/Graphs (pairs in one type) | suspected, unchecked |
| later | gluing, constructions with copies/disjoint unions (ch 2-3, 4+) | check each |
| 9.1 | productions: the term algebra T_DSIG(X) with variables is infinite in general | decided 2026-12-20 (option A): add `INFINITE univ(:'a)` only on the direction that needs it, named in the PR |
| A.19-c2 | pushouts in Alg(Sigma) (term classes coded into one carrier type) | decided 2026-12-22: INFINITE univ(:'a) and an injection of `sig_ops SIG` into 'a; counterexample in cat/catA_19c2cexScript.sml |
| 13.13 | a pushout in AGraphs is a set pushout on each graph component (needs fresh copies for the test graph) | done 2026-12-22: INFINITE univ on 'vg, 'eg, 'ena, 'eea, both parts |
| 4.11-c9 | pushouts along M in AGraphs_ATG exist, and M is closed under them (uses the construction of Fact 8.12) | done 2026-12-23: INFINITE univ on 'vg, 'eg, 'ena, 'eea, pushout parts only; pullback parts need nothing |
| 11.15 | binary coproducts in AGSIG-Alg (quotient term algebra of A.19-c2) and, through Thm 11.3, in AGraphs_ATG | done 2026-12-23: INFINITE univ on the carrier type and an injection of the operation symbols into it, both parts |
| 9.3-c2 | f in M (closure of M under pushouts, 4.11-c9) and the construction of H' with D's algebra (Fact 8.12) | done 2026-12-23: INFINITE univ on 'vg, 'eg, 'ena, 'eea |
| 13.22 | uses Lem 13.20 items 2 and 3 (pushouts in AGraphs as set pushouts, Lem 13.13) | done 2026-12-23: INFINITE univ on 'vg, 'eg, 'ena, 'eea, inherited from 13.20 |
| 13.19-c1 | uses Lem 13.20 item 3 (type_H induced on pushout (2), Lem 13.13) | done 2026-12-23: INFINITE univ on 'vg, 'eg, 'ena, 'eea, inherited from 13.20 |
| 12.22 | a pushout in AGraphs_ATG along M is read off the componentwise construction of Fact 8.12, which needs fresh copies; false for a one-element node type | done 2026-12-23: INFINITE univ on 'vg, 'eg, 'ena, 'eea |
| 13.25-c1 | uses Thm 13.24 (u_ATG step transfer, aux 25), which rests on Lem 13.20 / Lem 13.13 | done 2026-12-24: INFINITE univ on 'vg, 'eg, 'ena, 'eea, inherited from 13.24 |
| 13.25-c2 | uses Thm 13.24 and the step transfer of 13.24 (aux 25), which rest on Lem 13.20 / Lem 13.13 | done 2026-12-24: INFINITE univ on 'vg, 'eg, 'ena, 'eea, inherited from 13.24 |
| 12.16-c2 | part (ii) reads the items of a derived graph off `fagt_12_22_aux_6` (pushout along M compared with Fact 8.12): the context D of a step is finite because D -> G is injective on items | done 2026-12-24: INFINITE univ on 'vg, 'eg, 'ena, 'eea, inherited from 12.22; removal tried and not achieved (D -> G need not be injective without fresh elements, and M is closed under pushouts only with them, see DECISIONS.md); kept under ENCODING.md difference 5, decided by Fable under Robert's rule of 2026-12-24 |
| 3.11 | "pushout exists ==> gluing condition" and uniqueness of the context graph compare the given pushout with the constructed one (`fagt_3_18_aux_gpo`); both are false at nodes `bool`, edges `unit`: `fagt_3_11_aux_cex_ident`, `fagt_3_11_aux_cex_uniq`, typed `fagt_3_11_aux_cex_tident`, `fagt_3_11_aux_cex_tuniq` (graph/graph3_11cexScript.sml, DECISIONS.md) | done 2026-12-24: INFINITE univ(:'v), INFINITE univ(:'e) on these two directions of both parts; none on "gluing condition ==> pushout exists" |
| 4.24 | positive part only: pushouts and pullbacks of Sig exist and are read elementwise only with fresh sorts and operation symbols (`fagt_4_19_aux_15` .. `fagt_4_19_aux_18`, `fagt_4_19_aux_21`) | done 2026-12-24: INFINITE univ on 's, 'o, inherited from Fact 4.19; the negative part assumes nothing |
