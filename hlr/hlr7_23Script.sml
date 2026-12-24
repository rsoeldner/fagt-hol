Theory hlr7_23

Ancestors hlr7_22 hlr7_21u1 hlr7_17 hlr7_13 hlr7_11 hlr7_17c5 hlr7_16 hlr7_10 hlr7_6 hlr7_2 hlr6_29u1 hlr5_2 hlr5_1 hlr4_4 catA_1 pred_set

(* aux for 7.23: A(c) = L_p(Acc_R(c)), the guaranteeing left condition *)
Definition guar_acon_def:
  guar_acon C M Mp L K' R l r c =
    lp_acon C M Mp L K' R l r (acc_of_con C M Mp R c)
End

(* aux for 7.23: A'(c) = not Acc_L(c) or L_p(Acc_R(c)), the preserving left condition *)
Definition pres_acon_def:
  pres_acon C M Mp L K' R l r c =
    acon_disj {INL ARB; INR ARB}
      (\j. if ISL j then acon_neg (acc_of_con C M Mp L c)
           else guar_acon C M Mp L K' R l r c)
End

(* Thm 7.23 p164 l36 | deps: Thm 7.13, Thm 7.17, Def 7.11, Def 7.16, Def 7.22, 7.21-u1, Def 7.10, Def 7.6, Def 7.2, 6.29-u1 | proof: book *)
Theorem fagt_7_23:
  !(C : ('o,'m) cat) M Mp L K' R l r (c : ('m,'o,'i) constraint).
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    has_binary_coproducts C /\ has_weak_epi_mprime_factorization C Mp /\
    mprime_comp_decomp_closed C Mp /\
    mprime_pushpull_closed_along_M C M Mp /\ mprime_po_pb_decomp C M Mp /\
    is_production C M L K' R l r /\ con_in_M C M c ==>
    acon_over C L (guar_acon C M Mp L K' R l r c) /\
    acon_over C L (pres_acon C M Mp L K' R l r c) /\
    c_guaranteeing C M Mp (L,K',R,l,r) (guar_acon C M Mp L K' R l r c, (acon_true : ('m,'o,'i + 'm # 'o # 'o) acon)) c /\
    c_preserving C M Mp (L,K',R,l,r) (pres_acon C M Mp L K' R l r c, (acon_true : ('m,'o,'i + 'm # 'o # 'o) acon)) c
Proof
  rpt gen_tac >> strip_tac >>
  `L IN C.obj /\ R IN C.obj` by fs[fagt_5_1_def] >>
  `acon_over C R (acc_of_con C M Mp R c) /\
   (!H n. H IN C.obj /\ n IN C.hom R H ==>
          (acon_sat C Mp R H n (acc_of_con C M Mp R c) <=> con_sat C Mp H c))`
    by metis_tac[fagt_7_13] >>
  `acon_over C L (acc_of_con C M Mp L c) /\
   (!G m. G IN C.obj /\ m IN C.hom L G ==>
          (acon_sat C Mp L G m (acc_of_con C M Mp L c) <=> con_sat C Mp G c))`
    by metis_tac[fagt_7_13] >>
  `acon_over C L (lp_acon C M Mp L K' R l r (acc_of_con C M Mp R c)) /\
   !G D H m k n f g.
     is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) ==>
     (acon_sat C Mp L G m (lp_acon C M Mp L K' R l r (acc_of_con C M Mp R c)) <=>
      acon_sat C Mp R H n (acc_of_con C M Mp R c))`
    by (irule fagt_7_17 >> metis_tac[]) >>
  `acon_over C L (guar_acon C M Mp L K' R l r c)` by simp[guar_acon_def] >>
  `acon_over C L (pres_acon C M Mp L K' R l r c)` by
    (simp[pres_acon_def, acon_over_def] >> rw[] >> fs[acon_over_def]) >>
  `c_guaranteeing C M Mp (L,K',R,l,r) (guar_acon C M Mp L K' R l r c, (acon_true : ('m,'o,'i + 'm # 'o # 'o) acon)) c` by
    (simp[fagt_7_22_def, pairTheory.FORALL_PROD, fagt_7_21_u1_def,
          fagt_7_10_def, guar_acon_def] >>
     rpt strip_tac >> rfs[fagt_5_2_def] >> metis_tac[]) >>
  `c_preserving C M Mp (L,K',R,l,r) (pres_acon C M Mp L K' R l r c, (acon_true : ('m,'o,'i + 'm # 'o # 'o) acon)) c` by
    (simp[fagt_7_22_preserving_def, pairTheory.FORALL_PROD, fagt_7_21_u1_def,
          fagt_7_10_def, pres_acon_def, fagt_7_6_def, guar_acon_def] >>
     rpt strip_tac >> rfs[fagt_5_2_def] >> gvs[fagt_7_6_def] >>
     qpat_x_assum `!G D H m k n f g. _`
       (qspecl_then [`G`,`D`,`H`,`p_1`,`p_1'`,`p_1''`,`p_1'''`,`p_2`] mp_tac) >>
     simp[]) >>
  simp[]
QED
