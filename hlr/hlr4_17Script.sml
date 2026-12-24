Theory hlr4_17

Ancestors hlr4_6 hlr4_4 catA_1 pred_set list

(* aux for 4.17: the category HyperGraphs of hypergraphs and hypergraph morphisms *)
Definition HyperGraphs_def:
  HyperGraphs =
    <| obj := {G | wf_hgraph G} ;
       hom := \G1 G2. {f | is_hmor G1 G2 f} ;
       id := \G. <| fV := (\v. if v IN G.V then v else ARB) ;
                    fE := (\e. if e IN G.E then e else ARB) |> ;
       comp := \G1 G2 G3 g f.
                 <| fV := (\v. if v IN G1.V then g.fV (f.fV v) else ARB) ;
                    fE := (\e. if e IN G1.E then g.fE (f.fE e) else ARB) |> |>
End

(* aux for 4.17: the class M of injective hypergraph morphisms *)
Definition hgraphs_M_def:
  hgraphs_M = {f | ?G1 G2. wf_hgraph G1 /\ wf_hgraph G2 /\ inj_hmor G1 G2 f}
End

(* Fact 4.17 p90 l17 | deps: Def 4.17-u1, Def 4.9, Thm 4.15, Lem A.38, Def A.41, Thm 4.6, Claim 4.11-c1, Def A.44 | proof: own *)
Theorem fagt_4_17:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  is_adhesive_hlr_category
    (HyperGraphs : (('v,'v,'e,'e) hmor, ('v,'e) hgraph) cat) hgraphs_M
Proof
  cheat
QED
