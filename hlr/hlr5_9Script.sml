Theory hlr5_9

Ancestors hlr5_2 hlr5_1 catA_1 pred_set

(* Def 5.9 p109 l19 | deps: Def 5.1, Def 5.2 | proof: book *)
Definition fagt_5_9_par_def:
  is_parallel_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) <=>
    is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1) /\
    is_direct_trans C M (L2,K2,R2,l2,r2) (G,D2,H2) (m2,k2,n2,f2,g2) /\
    (?i j. i IN C.hom L1 D2 /\ j IN C.hom L2 D1 /\
           C.comp L1 D2 G f2 i = m1 /\ C.comp L2 D1 G f1 j = m2)
End

(* Def 5.9 p109 l31 | deps: Def 5.1, Def 5.2 | proof: book *)
Definition fagt_5_9_def:
  is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) <=>
    is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H) (m1,k1,n1,f1,g1) /\
    is_direct_trans C M (L2,K2,R2,l2,r2) (H,D2,G') (m2,k2,n2,f2,g2) /\
    (?i j. i IN C.hom R1 D2 /\ j IN C.hom L2 D1 /\
           C.comp R1 D2 H f2 i = n1 /\ C.comp L2 D1 H g1 j = m2)
End
