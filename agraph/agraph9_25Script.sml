Theory agraph9_25

Ancestors agraph9_24 agraph9_20 agraph9_19u1 hlr5_21 hlr5_20 catA_1b

(* Def 9.25 p202 l31 | deps: Def 9.24, Def 9.1, Def 9.2, Def 5.21, Def A.17, Def A.22, Fact 8.12, Fact 8.14 | proof: book *)
Definition fagt_9_25_def:
  is_E_concurrent_production_AGraphs_ATG SIG Sd zc TG E'
    (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 (L,K,R,l,r) <=>
    is_E_concurrent_production (AGraphs_ATG SIG Sd zc TG) (ag919_M SIG Sd zc TG)
      E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 (L,K,R,l,r)
End

(* Def 9.25 p203 l1 | deps: Def 9.24, Def 9.2, Def 5.21, Def A.17, Def A.22 | proof: book *)
Definition fagt_9_25_related_def:
  is_E_related_AGraphs_ATG SIG Sd zc TG E'
    (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
    (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) <=>
    is_E_related (AGraphs_ATG SIG Sd zc TG) (ag919_M SIG Sd zc TG)
      E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
End
