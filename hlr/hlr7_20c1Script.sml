Theory hlr7_20c1

Ancestors hlr7_17 hlr7_17c5 hlr7_16 hlr7_6 hlr6_29u1 hlr5_2 hlr5_1 hlr4_13

(* Claim 7.20-c1 p163 l41 | deps: Thm 7.17, Def 7.16, Assum 6.29-u1 | proof: own *)
Theorem fagt_7_20_c1:
  !(C : ('o,'m) cat) M Mp L K' R l r (acc : ('m,'o,'i) acon).
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    mprime_pushpull_closed_along_M C M Mp /\ mprime_po_pb_decomp C M Mp /\
    is_production C M L K' R l r /\ acon_over C R acc ==>
    acon_over C L (lp_acon C M Mp L K' R l r acc) /\
    !G D H m k n f g.
      is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) /\
      m IN Mp /\ n IN Mp ==>
      (acon_sat C Mp L G m (lp_acon C M Mp L K' R l r acc) <=>
       acon_sat C Mp R H n acc)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`C`,`M`,`Mp`,`L`,`K'`,`R`,`l`,`r`,`acc`] mp_tac fagt_7_17 >>
  simp[] >> metis_tac[]
QED
