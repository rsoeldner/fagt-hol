Theory hlr5_21

Ancestors hlr5_20 hlr5_2 hlr5_1 catA_1b catA_1 pred_set

(* Def 5.21 p118 l13 | deps: Def 5.20, Def 5.1, Def 5.2, Def A.17, Def A.22, Def 4.9, Def 4.13, Thm 4.26 | proof: book *)
Definition fagt_5_21_def:
  is_E_concurrent_production C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      E e1 e2 (L,K,R,l,r) <=>
    is_E_dependency C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 /\
    ?C1 C2 s1 s2 ef1 ef2 k1 k2 lC rC q1 q2.
      C1 IN C.obj /\ C2 IN C.obj /\
      s1 IN C.hom K1 C1 /\ ef1 IN C.hom C1 E /\
      s2 IN C.hom K2 C2 /\ ef2 IN C.hom C2 E /\
      is_pushout C (K1,R1,C1,E) (r1,s1) (ef1,e1) /\
      is_pushout C (K2,L2,C2,E) (l2,s2) (ef2,e2) /\
      L IN C.obj /\ K IN C.obj /\ R IN C.obj /\
      lC IN C.hom C1 L /\ q1 IN C.hom L1 L /\
      rC IN C.hom C2 R /\ q2 IN C.hom R2 R /\
      is_pushout C (K1,L1,C1,L) (l1,s1) (lC,q1) /\
      is_pushout C (K2,R2,C2,R) (r2,s2) (rC,q2) /\
      k1 IN C.hom K C1 /\ k2 IN C.hom K C2 /\
      is_pullback C (K,C1,C2,E) (ef2,ef1) (k1,k2) /\
      l = C.comp K C1 L lC k1 /\
      r = C.comp K C2 R rC k2 /\
      is_production C M L K R l r
End

(* Def 5.21 p118 l30 | deps: Def 5.20, Def 5.1, Def 5.2, Def A.17, Def A.22, Def 4.9, Def 4.13, Thm 4.26 | proof: book *)
Definition fagt_5_21_related_def:
  is_E_related C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      E e1 e2
      (G,D1,H1) (m1,k1,n1,f1,g1)
      (D2,G') (m2,k2,n2,f2,g2) <=>
    is_E_dependency C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 /\
    is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1)
      (m1,k1,n1,f1,g1) /\
    is_direct_trans C M (L2,K2,R2,l2,r2) (H1,D2,G')
      (m2,k2,n2,f2,g2) /\
    ?C1 C2 s1 s2 ef1 ef2 c1 c2 h.
      C1 IN C.obj /\ C2 IN C.obj /\
      s1 IN C.hom K1 C1 /\ ef1 IN C.hom C1 E /\
      s2 IN C.hom K2 C2 /\ ef2 IN C.hom C2 E /\
      is_pushout C (K1,R1,C1,E) (r1,s1) (ef1,e1) /\
      is_pushout C (K2,L2,C2,E) (l2,s2) (ef2,e2) /\
      h IN C.hom E H1 /\
      C.comp R1 E H1 h e1 = n1 /\
      C.comp L2 E H1 h e2 = m2 /\
      c1 IN C.hom C1 D1 /\ c2 IN C.hom C2 D2 /\
      C.comp K1 C1 D1 c1 s1 = k1 /\
      C.comp K2 C2 D2 c2 s2 = k2 /\
      is_pushout C (C1,E,D1,H1) (ef1,c1) (g1,h) /\
      is_pushout C (C2,E,D2,H1) (ef2,c2) (f2,h)
End
