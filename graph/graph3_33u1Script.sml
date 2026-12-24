Theory graph3_33u1

Ancestors graph3_33 graph3_33t graph3_20 agraph11_11 hlr6_26 graph3_2 graph2_2 catA_1 pred_set

(* aux for 3.33-u1: the class E' of tagged jointly surjective pairs of graph morphisms, as in Lem 3.33 *)
Definition gcrit_E_def:
  gcrit_E =
    {(h1,h2) | ?(A1 : ('v,'e) graph) A2 K e1 e2.
       h1 = (A1,(e1,K)) /\ h2 = (A2,(e2,K)) /\ gjs A1 A2 K e1 e2}
End

(* aux for 3.33-u1: the same for typed graphs, as in Lem 3.33 *)
Definition tgcrit_E_def:
  tgcrit_E =
    {(h1,h2) | ?(A1 : ('v,'e) graph # ('v,'vt,'e,'et) gmor) A2 K e1 e2.
       h1 = (A1,(e1,K)) /\ h2 = (A2,(e2,K)) /\ tgjs A1 A2 K e1 e2}
End

(* Def 3.33-u1 p60 l50 | deps: Def 3.30-u1, Def 3.32-u1, Lem 3.33, Def 6.26 | proof: book *)
Definition fagt_3_33_u1_def:
  strictly_confluent_graph_pair P p1 p2 (K,D1,P1) d1 (D2,P2) d2 <=>
    is_strictly_confluent_pair (tag_cat Graphs) (tag_mono Graphs) P gcrit_E
      (tag_mono Graphs) p1 p2 (K,D1,P1) d1 (D2,P2) d2
End

(* Def 3.33-u1 p60 l50 | deps: Def 3.30-u1, Def 3.32-u1, Lem 3.33, Def 6.26 | proof: book *)
Definition fagt_3_33_u1_typed_def:
  strictly_confluent_typed_graph_pair TG P p1 p2 (K,D1,P1) d1 (D2,P2) d2 <=>
    is_strictly_confluent_pair (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG)) P
      tgcrit_E (tag_mono (GraphsTG TG)) p1 p2 (K,D1,P1) d1 (D2,P2) d2
End
