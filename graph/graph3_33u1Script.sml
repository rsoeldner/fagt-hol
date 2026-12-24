Theory graph3_33u1

Ancestors graph3_22 graph3_2 hlr6_26 graph2_2 catA_1 pred_set

(* aux for 3.33-u1: the class E' of jointly surjective pairs of graph morphisms into one graph (for plain and typed graphs, the underlying graph morphisms) *)
Definition gcrit_E_def:
  gcrit_E =
    {(e1,e2) | ?(A1 : ('v,'e) graph) (A2 : ('v,'e) graph) (X : ('v,'e) graph).
       X.V = IMAGE e1.fV A1.V UNION IMAGE e2.fV A2.V /\
       X.E = IMAGE e1.fE A1.E UNION IMAGE e2.fE A2.E}
End

(* aux for 3.33-u1: the same on typed graphs, whose morphisms are those of Graphs on the graph part *)
Definition tgcrit_E_def:
  tgcrit_E =
    {(e1,e2) | ?(A1 : ('v,'e) graph) (A2 : ('v,'e) graph) (X : ('v,'e) graph).
       X.V = IMAGE e1.fV A1.V UNION IMAGE e2.fV A2.V /\
       X.E = IMAGE e1.fE A1.E UNION IMAGE e2.fE A2.E}
End

(* Def 3.33-u1 p60 l50 | deps: Def 3.30-u1, Def 3.32-u1, Lem 3.33, Def 6.26 | proof: book *)
Definition fagt_3_33_u1_def:
  strictly_confluent_graph_pair P p1 p2 (K,D1,P1) d1 (D2,P2) d2 <=>
    is_strictly_confluent_pair Graphs gr322_M P gcrit_E gr322_M
      p1 p2 (K,D1,P1) d1 (D2,P2) d2
End

(* Def 3.33-u1 p60 l50 | deps: Def 3.30-u1, Def 3.32-u1, Lem 3.33, Def 6.26 | proof: book *)
Definition fagt_3_33_u1_typed_def:
  strictly_confluent_typed_graph_pair TG P p1 p2 (K,D1,P1) d1 (D2,P2) d2 <=>
    is_strictly_confluent_pair (GraphsTG TG) gr322_M P tgcrit_E gr322_M
      p1 p2 (K,D1,P1) d1 (D2,P2) d2
End
