Theory hlr5_3c1

Ancestors hlr5_2 hlr5_1 catA_1 pred_set

(* Claim 5.3-c1 p102 l36 | deps: Def 5.1, Def 5.2, Fact 3.3 | proof: own *)
Theorem fagt_5_3_c1:
  is_direct_trans C M (L,K,R,l,r) (G,D,H) (m,k,n,f,g) ==>
  is_direct_trans C M (inv_production (L,K,R,l,r)) (H,D,G) (n,k,m,g,f)
Proof
  rw[fagt_5_2_def, fagt_5_1_def, fagt_5_1_inv_def] >> metis_tac[]
QED
