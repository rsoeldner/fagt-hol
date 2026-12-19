Theory graph3_22

Ancestors hlr5_16 hlr5_2 hlr5_1 graph3_1 graph2_2 graph2_1 catA_1 pred_set

(* aux for 3.22: M = injective graph morphisms *)
Definition gr322_M_def:
  gr322_M = {f | ?A B. gmor_inj (A : ('v,'e) graph) (B : ('v,'e) graph) f}
End

(* Def 3.22 p52 l29 | deps: Def 3.1, Def 3.2, Def 5.16 | proof: book *)
Definition fagt_3_22_def:
  is_parallel_graph_production p1 p2 pp c1 c2 c3 <=>
    is_parallel_production Graphs gr322_M p1 p2 pp c1 c2 c3
End

(* Def 3.22 p52 l29 | deps: Def 3.2, Def 5.16 | proof: book *)
Definition fagt_3_22_typed_def:
  is_parallel_typed_graph_production TG p1 p2 pp c1 c2 c3 <=>
    is_parallel_production (GraphsTG TG) gr322_M p1 p2 pp c1 c2 c3
End

(* Def 3.22 p52 l37 | deps: Def 3.22, Def 5.16 | proof: book *)
Definition fagt_3_22_trans_def:
  is_parallel_direct_graph_trans p1 p2 pp c1 c2 c3 G D H d <=>
    is_parallel_direct_trans Graphs gr322_M p1 p2 pp c1 c2 c3 G D H d
End

(* Def 3.22 p52 l37 | deps: Def 3.22, Def 5.16 | proof: book *)
Definition fagt_3_22_typed_trans_def:
  is_parallel_direct_typed_graph_trans TG p1 p2 pp c1 c2 c3 G D H d <=>
    is_parallel_direct_trans (GraphsTG TG) gr322_M p1 p2 pp c1 c2 c3 G D H d
End
