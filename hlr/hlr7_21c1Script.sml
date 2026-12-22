Theory hlr7_21c1

Ancestors hlr7_17 hlr7_17c5 hlr7_16 hlr7_6 hlr6_29u1 hlr5_2 hlr5_1 hlr4_13

(* aux for 7.21-c1: a direct transformation via p is one via p^-1, read backwards *)
Theorem fagt_7_21_c1_aux_1:
  !(C : ('o,'m) cat) M L K' R l r G D H m k n f g.
    is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) ==>
    is_direct_trans C M (R,K',L,r,l) (H,D,G) (n,k,m,g,f)
Proof
  rw[fagt_5_2_def, fagt_5_1_def]
QED

(* Claim 7.21-c1 p164 l4 | deps: Thm 7.17, Def 7.16, Def 7.6 | proof: book *)
Theorem fagt_7_21_c1:
  !(C : ('o,'m) cat) M Mp L K' R l r (acc : ('m,'o,'i) acon).
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    mprime_pushpull_closed_along_M C M Mp /\ mprime_po_pb_decomp C M Mp /\
    is_production C M L K' R l r /\ acon_over C L acc ==>
    acon_over C R (lp_acon C M Mp R K' L r l acc) /\
    !G D H m k n f g.
      is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) ==>
      (acon_sat C Mp R H n (lp_acon C M Mp R K' L r l acc) <=>
       acon_sat C Mp L G m acc)
Proof
  rpt gen_tac >> strip_tac >>
  `is_production C M R K' L r l` by fs[fagt_5_1_def] >>
  qspecl_then [`C`,`M`,`Mp`,`R`,`K'`,`L`,`r`,`l`,`acc`] mp_tac fagt_7_17 >>
  simp[] >> metis_tac[fagt_7_21_c1_aux_1]
QED
