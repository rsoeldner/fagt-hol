Theory hlr6_26

Ancestors hlr6_20 hlr6_24 hlr6_9 hlr5_4 hlr5_2 hlr5_1 hlr6_19u1 hlr5_25 hlr5_10u1 hlr5_9 catA_1b catA_1 hlr4_13 hlr4_4 hlr4_1 graph2_2 pred_set list

(* Def 6.26 p145 l11 | deps: Def 6.20, Def 6.24, Def 6.9, Def 5.2, Def A.22, Def 4.9 | proof: book *)
Definition fagt_6_26_def:
  is_strictly_confluent_pair C M P E' M'
      p1 p2 (K,D1,P1) (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2) <=>
    is_critical_pair C M P E' M' p1 p2 (K,D1,P1)
      (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2) /\
    is_confluent_pair C M P K P1 P2 /\
    (?K' ts1 ts2 N3 N4 v3 w3 v4 w4 N z1 z2 z3 z4.
       K' IN C.obj /\
       is_transformation_P C M P P1 K' /\
       is_transformation_P C M P P2 K' /\
       derived_span C M ts1 P1 N3 K' v3 w3 /\
       derived_span C M ts2 P2 N4 K' v4 w4 /\
       (!x. MEM x ts1 ==> FST x IN P) /\
       (!x. MEM x ts2 ==> FST x IN P) /\
       is_pullback C (N,D1,D2,K) (f2,f1) (z1,z2) /\
       z3 IN C.hom N N3 /\ z4 IN C.hom N N4 /\
       C.comp N D1 P1 g1 z1 = C.comp N N3 P1 v3 z3 /\
       C.comp N D2 P2 g2 z2 = C.comp N N4 P2 v4 z4 /\
       C.comp N N3 K' w3 z3 = C.comp N N4 K' w4 z4)
End
