Theory hlr7_17c5

Ancestors hlr6_19c1 hlr7_17c4 hlr7_17c3 hlr7_17c2 hlr7_17c1 hlr7_16 hlr7_6 hlr6_29u1 hlr6_4 hlr5_2 hlr5_1 hlr4_13 catA_1b catA_1 graph2_2 pred_set

(* aux for 7.17-c5: acc is an application condition over the object P (Def 7.6) *)
Definition acon_over_def:
  (acon_over (C : ('o,'m) cat) P acon_true <=> T) /\
  (acon_over C P (acon_atom I X x Cf xif) <=>
     X IN C.obj /\ x IN C.hom P X /\
     !i. i IN I ==> Cf i IN C.obj /\ xif i IN C.hom X (Cf i)) /\
  (acon_over C P (acon_neg c) <=> acon_over C P c) /\
  (acon_over C P (acon_conj I k) <=> !i. i IN I ==> acon_over C P (k i)) /\
  (acon_over C P (acon_disj I k) <=> !i. i IN I ==> acon_over C P (k i))
Termination
  WF_REL_TAC `inv_image acon_sub (\(C,P,c). c)` >>
  rw[acon_sub_wf, relationTheory.inv_image_thm, acon_sub_def] >> metis_tac[]
End

(* aux for 7.17-c5: L_p commutes with true, negation, conjunction, disjunction *)
Theorem fagt_7_17_c5_aux_comm:
  !(C : ('o,'m) cat) M Mp L K' R l r.
    lp_acon C M Mp L K' R l r acon_true = acon_true /\
    (!c. lp_acon C M Mp L K' R l r (acon_neg c) =
         acon_neg (lp_acon C M Mp L K' R l r c)) /\
    (!(I : 'i set) k. lp_acon C M Mp L K' R l r (acon_conj I k) =
         acon_conj I (\i. lp_acon C M Mp L K' R l r (k i))) /\
    (!(I : 'i set) k. lp_acon C M Mp L K' R l r (acon_disj I k) =
         acon_disj I (\i. lp_acon C M Mp L K' R l r (k i)))
Proof
  simp[fagt_7_16_def]
QED

(* aux for 7.17-c5: L_p of an atom over R is an atom over L *)
Theorem fagt_7_17_c5_aux_atom:
  !(C : ('o,'m) cat) M Mp L K' R l r (Is : 'i set) X x Cf xif.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_production C M L K' R l r /\
    X IN C.obj /\ x IN C.hom R X /\
    (!i. i IN Is ==> Cf i IN C.obj /\ xif i IN C.hom X (Cf i)) ==>
    acon_over C L (lp_acon C M Mp L K' R l r (acon_atom Is X x Cf xif))
Proof
  rpt strip_tac >>
  Cases_on `lp_pc_ex C K' R X r x` >> simp[fagt_7_16_def, acon_over_def] >>
  qabbrev_tac `Z = lp_pc_Z C K' R X r x` >>
  qabbrev_tac `m0 = lp_pc_m C K' R X r x` >>
  qabbrev_tac `rs = lp_pc_g C K' R X r x` >>
  `is_pushout C (K',R,Z,X) (r,m0) (rs,x)` by
    (unabbrev_all_tac >> metis_tac[fagt_7_17_c3_aux_pc]) >>
  `L IN C.obj /\ K' IN C.obj /\ l IN C.hom K' L /\ l IN M /\ r IN M` by
    fs[fagt_5_1_def] >>
  `Z IN C.obj /\ m0 IN C.hom K' Z /\ rs IN C.hom Z X` by fs[fagt_2_16_def] >>
  `?D0 a b. is_pushout C (K',L,Z,D0) (l,m0) (a,b)` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     disch_then (qspecl_then [`K'`,`L`,`Z`,`l`,`m0`] mp_tac) >> simp[]) >>
  qabbrev_tac `Y = lp_po2_Y C K' L Z l m0` >>
  qabbrev_tac `ls = lp_po2_lstar C K' L Z l m0` >>
  qabbrev_tac `y = lp_po2_y C K' L Z l m0` >>
  `is_pushout C (K',L,Z,Y) (l,m0) (ls,y)` by
    (unabbrev_all_tac >> metis_tac[fagt_7_17_c3_aux_po]) >>
  `Y IN C.obj /\ y IN C.hom L Y /\ ls IN C.hom Z Y` by fs[fagt_2_16_def] >>
  `ls IN M` by metis_tac[fagt_6_19_c1_aux_po_M] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `Zi = lp_ipc_Zi C Z X (Cf i) rs (xif i)` >>
  qabbrev_tac `zi = lp_ipc_zi C Z X (Cf i) rs (xif i)` >>
  `?ziC. is_pushout C (Z,X,Zi,Cf i) (rs,zi) (ziC,xif i)` by
    (unabbrev_all_tac >> metis_tac[fagt_7_17_c3_aux_ipcpo]) >>
  `Zi IN C.obj /\ zi IN C.hom Z Zi` by fs[fagt_2_16_def] >>
  `?D1 a1 b1. is_pushout C (Z,Y,Zi,D1) (ls,zi) (a1,b1)` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     disch_then (qspecl_then [`Z`,`Y`,`Zi`,`ls`,`zi`] mp_tac) >> simp[]) >>
  `?zD. is_pushout C (Z,Y,Zi,lp_po4_D C Z Y Zi ls zi) (ls,zi)
          (zD,lp_po4_yi C Z Y Zi ls zi)` by
    metis_tac[fagt_7_17_c3_aux_po] >>
  fs[fagt_2_16_def]
QED

(* aux for 7.17-c5: L_p of a condition over R is a condition over L *)
Theorem fagt_7_17_c5_aux_over:
  !(C : ('o,'m) cat) M Mp L K' R l r.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_production C M L K' R l r ==>
    !acc. acon_over C R acc ==>
          acon_over C L (lp_acon C M Mp L K' R l r acc)
Proof
  rpt gen_tac >> strip_tac >>
  ho_match_mp_tac (DB.fetch "hlr7_6" "acon_induction") >>
  simp[fagt_7_17_c5_aux_comm, acon_over_def] >> rpt strip_tac
  >- (irule fagt_7_17_c5_aux_atom >> simp[])
  >> metis_tac[]
QED

(* aux for 7.17-c5: m satisfies L_p(acc) iff n satisfies acc *)
Theorem fagt_7_17_c5_aux_sat:
  !(C : ('o,'m) cat) M Mp L K' R l r G D H m k n f g.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    mprime_pushpull_closed_along_M C M Mp /\ mprime_po_pb_decomp C M Mp /\
    is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) ==>
    !acc. acon_over C R acc ==>
          (acon_sat C Mp L G m (lp_acon C M Mp L K' R l r acc) <=>
           acon_sat C Mp R H n acc)
Proof
  rpt gen_tac >>
  `(is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) <=>
   is_weak_adhesive_hlr_category C M` by metis_tac[fagt_6_4_aux_adh_weak] >>
  pop_assum SUBST1_TAC >> strip_tac >>
  `L IN C.obj /\ G IN C.obj /\ m IN C.hom L G /\
   R IN C.obj /\ H IN C.obj /\ n IN C.hom R H` by
    fs[fagt_5_2_def, fagt_5_1_def] >>
  `has_M_Mprime_po_pb_decomp C M Mp` by fs[fagt_6_29_u1_popb_def] >>
  ho_match_mp_tac (DB.fetch "hlr7_6" "acon_induction") >>
  simp[fagt_7_17_c5_aux_comm, acon_over_def, fagt_7_6_def] >> rpt strip_tac
  >- (rename1 `acon_atom Is X x Cf xif` >>
      Cases_on `lp_pc_ex C K' R X r x`
      >- (Cases_on `Is = {}`
          >- (gvs[] >>
              qspecl_then [`C`,`M`,`Mp`,`L`,`K'`,`R`,`l`,`r`,`G`,`D`,`H`,`m`,
                           `k`,`n`,`f`,`g`,`X`,`x`,`Cf`,`xif`]
                mp_tac fagt_7_17_c2 >> simp[fagt_7_6_def])
          >> eq_tac
          >- (strip_tac >>
              qspecl_then [`C`,`M`,`Mp`,`L`,`K'`,`R`,`l`,`r`,`G`,`D`,`H`,`m`,
                           `k`,`n`,`f`,`g`,`Is`,`X`,`x`,`Cf`,`xif`]
                mp_tac fagt_7_17_c3 >> simp[fagt_7_6_def])
          >> strip_tac >>
          qspecl_then [`C`,`M`,`Mp`,`L`,`K'`,`R`,`l`,`r`,`G`,`D`,`H`,`m`,
                       `k`,`n`,`f`,`g`,`Is`,`X`,`x`,`Cf`,`xif`]
            mp_tac fagt_7_17_c4 >> simp[fagt_7_6_def])
      >> qspecl_then [`C`,`M`,`Mp`,`L`,`K'`,`R`,`l`,`r`,`Is`,`X`,`x`,`Cf`,
                      `xif`] mp_tac fagt_7_17_c1 >>
      simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`G`,`D`,`H`,`m`,`k`,`n`,`f`,`g`] mp_tac) >>
      gvs[fagt_7_6_def])
  >> fs[PULL_EXISTS] >>
  eq_tac >> rpt strip_tac >> res_tac >> fs[] >>
  TRY (qexists_tac `i` >> res_tac >> fs[] >> NO_TAC) >>
  metis_tac[]
QED

(* Claim 7.17-c5 p161 l20 | deps: Def 7.16, Def 7.6, Def 5.27, Thm 6.18, Rem 6.19, Thm 4.26, Claim 7.17-c1, Claim 7.17-c2, Claim 7.17-c3, Claim 7.17-c4 | proof: own *)
Theorem fagt_7_17_c5:
  !(C : ('o,'m) cat) M Mp L K' R l r.
    (lp_acon C M Mp L K' R l r acon_true = acon_true /\
     (!c. lp_acon C M Mp L K' R l r (acon_neg c) =
          acon_neg (lp_acon C M Mp L K' R l r c)) /\
     (!(I : 'i set) k. lp_acon C M Mp L K' R l r (acon_conj I k) =
          acon_conj I (\i. lp_acon C M Mp L K' R l r (k i))) /\
     (!(I : 'i set) k. lp_acon C M Mp L K' R l r (acon_disj I k) =
          acon_disj I (\i. lp_acon C M Mp L K' R l r (k i)))) /\
    (is_category C /\
     (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
     mprime_pushpull_closed_along_M C M Mp /\ mprime_po_pb_decomp C M Mp /\
     is_production C M L K' R l r ==>
     !acc. acon_over C R acc ==>
           acon_over C L (lp_acon C M Mp L K' R l r acc) /\
           !G D H m k n f g.
             is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) ==>
             (acon_sat C Mp L G m (lp_acon C M Mp L K' R l r acc) <=>
              acon_sat C Mp R H n acc))
Proof
  rpt gen_tac >> conj_tac >- simp[fagt_7_17_c5_aux_comm] >>
  `(is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) <=>
   is_weak_adhesive_hlr_category C M` by metis_tac[fagt_6_4_aux_adh_weak] >>
  pop_assum SUBST1_TAC >> rpt strip_tac
  >- (irule fagt_7_17_c5_aux_over >> simp[])
  >> irule (SIMP_RULE bool_ss [AND_IMP_INTRO, PULL_FORALL]
               fagt_7_17_c5_aux_sat) >>
  simp[] >> metis_tac[]
QED
