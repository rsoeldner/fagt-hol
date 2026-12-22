Theory hlr7_17

Ancestors hlr7_17c5 hlr7_16 hlr7_6 hlr6_29u1 hlr6_4 hlr5_2 hlr5_1 hlr4_13

(* Thm 7.17 p161 l20 | deps: Def 7.16, Thm 6.18, Rem 6.19, Def 5.27, Thm 4.26, Def 5.1, Def 5.2, Rem 5.3, Def 7.6, Def 7.8, Fact 7.9, Def 7.10, Def A.17, Def A.20, Def A.22, 6.29-u1, Claim 7.17-c5 | proof: own *)
Theorem fagt_7_17:
  !(C : ('o,'m) cat) M Mp L K' R l r (acc : ('m,'o,'i) acon).
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    mprime_pushpull_closed_along_M C M Mp /\ mprime_po_pb_decomp C M Mp /\
    is_production C M L K' R l r /\ acon_over C R acc ==>
    acon_over C L (lp_acon C M Mp L K' R l r acc) /\
    !G D H m k n f g.
      is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) ==>
      (acon_sat C Mp L G m (lp_acon C M Mp L K' R l r acc) <=>
       acon_sat C Mp R H n acc)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`C`,`M`,`Mp`,`L`,`K'`,`R`,`l`,`r`] mp_tac
    (INST_TYPE [gamma |-> ``:'i``] fagt_7_17_c5) >>
  simp[] >> metis_tac[]
QED
