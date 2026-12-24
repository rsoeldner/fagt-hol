Theory agraph9_24

Ancestors agraph9_20 agraph9_1 hlr5_20 hlr5_25 catA_1b

(* Def 9.24 p202 l15 | deps: Def 9.1, Def 9.20, Def 5.20, Def A.17, Thm 4.26 | proof: book *)
Definition fagt_9_24_def:
  is_E_dependency_AGraphs_ATG SIG Sd zc TG E'
    (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 <=>
    is_E_dependency (AGraphs_ATG SIG Sd zc TG) (ag919_M SIG Sd zc TG)
      E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
End
