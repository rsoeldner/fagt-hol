Theory hlr5_10c1

Ancestors hlr5_9 hlr5_4 hlr5_2 hlr5_1 hlr4_13 hlr4_4 catA_1 pred_set

(* Claim 5.10-c1 p109 l41 | deps: Def 5.9, Def 5.1, Def 5.2, Rem 5.3 | proof: book *)
Theorem fagt_5_10_c1:
  (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
  is_direct_trans C M (L1,K1,R1,l1,r1) (G1,D1,G2) (m1,k1,n1,f1,g1) /\
  is_direct_trans C M (L2,K2,R2,l2,r2) (G2,D2,G3) (m2,k2,n2,f2,g2) ==>
  (is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
     (G1,D1,G2) (m1,k1,n1,f1,g1) (D2,G3) (m2,k2,n2,f2,g2) <=>
   is_parallel_independent C M (R1,K1,L1,r1,l1) (L2,K2,R2,l2,r2)
     (G2,D1,G1) (n1,k1,m1,g1,f1) (D2,G3) (m2,k2,n2,f2,g2))
Proof
  rw[fagt_5_9_def, fagt_5_9_par_def, EQ_IMP_THM] >>
  fs[fagt_5_2_def, fagt_5_1_def] >> metis_tac[]
QED
