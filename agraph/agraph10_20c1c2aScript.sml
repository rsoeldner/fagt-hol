Theory agraph10_20c1c2a

Ancestors agraph10_20c1c3a agraph10_20c1a agraph10_16c2b agraph10_16c2j agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c9 agraph4_11c8 algB_16 algB_15 algB_14 algB_11c1 algB_8 algB_7 algB_1 catA_1b catA_1 pred_set list pair

(* aux for 10.20-c1: the algebra over DSIG with the carriers and operations of an algebra over mm_sig *)
Definition c1020c_un_def:
  c1020c_un (B : ('a, dsig_op, mm_el) alg) =
    (<| carrier := (\s. B.carrier (MM_sort s)); opfn := B.opfn |> : ('a, dsig_op, dsig_sort) alg)
End

(* aux for 10.20-c1: c1020c_un gives an algebra over DSIG *)
Theorem fagt_10_20_c1_aux_c2_un:
  !B. is_alg mm_sig B ==> is_alg dsig (c1020c_un B)
Proof
  rpt strip_tac >> qpat_x_assum `is_alg _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
  simp[fagt_B_7_def, c1020c_un_def] >> rpt conj_tac
  >- (rpt strip_tac >> first_x_assum irule >> simp[mm_sig_def])
  >- (rpt strip_tac >> first_x_assum irule >> qexists_tac `MAP MM_sort w` >>
      simp[fagt_9_6_u1_aux_ops, EL_MAP])
  >> rpt strip_tac >> first_x_assum irule >> rpt gen_tac >> strip_tac >>
  drule (CONJUNCT2 fagt_9_6_u1_aux_ops) >> strip_tac >> gvs[] >>
  first_x_assum drule >> strip_tac >> gvs[] >>
  Cases_on `LENGTH args = LENGTH w0` >> gvs[] >> qexists_tac `i` >> gvs[EL_MAP]
QED

(* aux for 10.20-c1: a homomorphism from the terms to c1020c_un B is one from mm_T to B *)
Theorem fagt_10_20_c1_aux_c2_lift:
  !B h. is_alg mm_sig B /\ is_hom dsig (term_alg dsig mm_X) (c1020c_un B) h ==>
        is_hom mm_sig mm_T B
          (\s x. if x IN mm_T.carrier s then h (term_sort (mm_untm x)) (mm_untm x) else ARB)
Proof
  rpt strip_tac >>
  `!s x. x IN mm_T.carrier (MM_sort s) <=>
         ?t. x = MM_tm t /\ t IN (term_alg dsig mm_X).carrier s /\ term_sort t = s` by
    (rpt gen_tac >> simp[fagt_9_6_u1_aux_car, fagt_B_15_def, fagt_B_13_def] >> metis_tac[]) >>
  `!s x. x IN mm_T.carrier s ==> ?s0. s = MM_sort s0` by
    metis_tac[fagt_9_6_u1_aux_car, NOT_IN_EMPTY] >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  simp[fagt_B_8_def, fagt_9_6_u1_aux_alg] >> conj_tac
  >- (rpt strip_tac >> res_tac >> gvs[mm_untm_def] >> fs[c1020c_un_def]) >>
  rpt gen_tac >> strip_tac >>
  drule (CONJUNCT2 fagt_9_6_u1_aux_ops) >> strip_tac >> gvs[] >>
  `?ts. args = MAP MM_tm ts /\ LENGTH ts = LENGTH w0 /\
        !i. i < LENGTH w0 ==> EL i ts IN (term_alg dsig mm_X).carrier (EL i w0) /\
                              term_sort (EL i ts) = EL i w0` by
    (qexists_tac `MAP mm_untm args` >> simp[LIST_EQ_REWRITE, EL_MAP] >>
     conj_tac >> gen_tac >> strip_tac >> first_x_assum drule >> simp[EL_MAP] >>
     strip_tac >> gvs[mm_untm_def]) >>
  `mm_T.opfn op args = MM_tm ((term_alg dsig mm_X).opfn op ts)` by
    (simp[mm_T_def] >> irule fagt_10_16_c2_aux_b_op >> simp[mm_untm_def] >> metis_tac[]) >>
  `(term_alg dsig mm_X).opfn op ts IN (term_alg dsig mm_X).carrier s0` by
    (qpat_x_assum `is_alg dsig (term_alg _ _)` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
     first_x_assum irule >> qexists_tac `w0` >> simp[]) >>
  `term_sort ((term_alg dsig mm_X).opfn op ts) = s0` by
    (pop_assum mp_tac >> simp[fagt_B_15_def, fagt_B_13_def]) >>
  `h s0 ((term_alg dsig mm_X).opfn op ts) =
   (c1020c_un B).opfn op (GENLIST (\i. h (EL i w0) (EL i ts)) (LENGTH w0))` by
    (first_x_assum irule >> simp[]) >>
  simp[mm_untm_def] >>
  simp[c1020c_un_def] >> AP_TERM_TAC >>
  simp[LIST_EQ_REWRITE, EL_MAP, mm_untm_def]
QED

(* aux for 10.20-c1: homomorphisms from mm_T with the given values of n, x, y, p, k *)
Theorem fagt_10_20_c1_aux_c2_asg:
  !B dv a x y p k.
    is_hom mm_sig mm_T B (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    a IN B.carrier (MM_sort DS_nat) /\ x IN B.carrier (MM_sort DS_nat) /\
    y IN B.carrier (MM_sort DS_nat) /\ p IN B.carrier (MM_sort DS_string) /\
    k IN B.carrier (MM_sort DS_pDK) ==>
    ?dv'. is_hom mm_sig mm_T B (\s x. if x IN mm_T.carrier s then dv' x else ARB) /\
          dv' mm_vn = a /\ dv' mm_vx = x /\ dv' mm_vy = y /\ dv' mm_vp = p /\ dv' mm_vk = k
Proof
  rpt strip_tac >>
  `is_alg mm_sig B` by fs[fagt_B_8_def] >>
  `!s v. v IN mm_X s ==> dv (MM_tm (TVar s v)) IN B.carrier (MM_sort s)` by
    (rpt strip_tac >>
     `MM_tm (TVar s v) IN mm_T.carrier (MM_sort s)` by
       (simp[fagt_9_6_u1_aux_car, fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >>
        Cases_on `s` >> fs[mm_X_def, dsig_def]) >>
     qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
     first_x_assum drule >> simp[]) >>
  qabbrev_tac `asg = \s v. if s = DS_nat then
                             (if v = MV_n then a else if v = MV_x then x else y)
                           else if s = DS_string /\ v = MV_p then p
                           else if s = DS_pDK then k else dv (MM_tm (TVar s v))` >>
  `is_hom dsig (term_alg dsig mm_X) (c1020c_un B) (b16_bar dsig mm_X (c1020c_un B) asg)` by
    (irule fagt_B_16_aux_hom >> simp[fagt_10_20_c1_aux_c2_un, fagt_8_5_c2] >>
     rpt gen_tac >> strip_tac >> simp[c1020c_un_def, Abbr `asg`] >> rw[] >> gvs[]) >>
  drule_all fagt_10_20_c1_aux_c2_lift >> strip_tac >>
  qexists_tac `\x. b16_bar dsig mm_X (c1020c_un B) asg (term_sort (mm_untm x)) (mm_untm x)` >>
  conj_tac >- (pop_assum mp_tac >> simp[]) >>
  simp[mm_vn_def, mm_vx_def, mm_vy_def, mm_vp_def, mm_vk_def, mm_untm_def, term_sort_def,
       b16_bar_def, fagt_B_13_def, wf_term_def, mm_X_def, dsig_def, fagt_B_14_def, Abbr `asg`]
QED

(* aux for 10.20-c1: the value of n+1 is determined by that of n *)
Theorem fagt_10_20_c1_aux_c2_n1:
  !B dv dv'.
    is_hom mm_sig mm_T B (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    is_hom mm_sig mm_T B (\s x. if x IN mm_T.carrier s then dv' x else ARB) /\
    dv mm_vn = dv' mm_vn ==> dv mm_n1 = dv' mm_n1
Proof
  `!B dv. is_hom mm_sig mm_T B (\s x. if x IN mm_T.carrier s then dv x else ARB) ==>
     dv mm_n1 = B.opfn DS_add [dv mm_vn; B.opfn DS_succ [B.opfn DS_zero []]]`
    suffices_by metis_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  `DS_zero IN mm_sig.ops ([],MM_sort DS_nat) /\ DS_succ IN mm_sig.ops ([MM_sort DS_nat],MM_sort DS_nat) /\
   DS_add IN mm_sig.ops ([MM_sort DS_nat; MM_sort DS_nat],MM_sort DS_nat)` by
    (rpt conj_tac
     >- (qspecl_then [`[]`,`DS_nat`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def])
     >- (qspecl_then [`[DS_nat]`,`DS_nat`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def])
     >> qspecl_then [`[DS_nat;DS_nat]`,`DS_nat`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def]) >>
  strip_assume_tac fagt_10_16_c2_aux_b_opT >> strip_assume_tac fagt_9_6_u1_aux_terms >>
  `dv mm_zero = B.opfn DS_zero []` by
    (first_x_assum (qspecl_then [`[]`,`MM_sort DS_nat`,`DS_zero`,`[]`] mp_tac) >> simp[]) >>
  `dv (mm_T.opfn DS_succ [mm_zero]) = B.opfn DS_succ [B.opfn DS_zero []]` by
    (first_x_assum (qspecl_then [`[MM_sort DS_nat]`,`MM_sort DS_nat`,`DS_succ`,`[mm_zero]`] mp_tac) >>
     simp[]) >>
  first_x_assum (qspecl_then [`[MM_sort DS_nat;MM_sort DS_nat]`,`MM_sort DS_nat`,`DS_add`,
      `[mm_vn; mm_T.opfn DS_succ [mm_zero]]`] mp_tac) >>
  impl_tac >- (simp[] >> Cases >> simp[] >> Cases_on `n` >> simp[]) >>
  simp[]
QED

(* aux for 10.20-c1: the algebra part of a morphism from mm_T given by one map on the terms *)
Theorem fagt_10_20_c1_aux_c2_dv:
  !B h. is_hom mm_sig mm_T B h ==>
        ?dv. h = (\s x. if x IN mm_T.carrier s then dv x else ARB)
Proof
  rpt strip_tac >> fs[fagt_B_8_def] >>
  qexists_tac `\x. h (MM_sort (term_sort (mm_untm x))) x` >>
  simp[FUN_EQ_THM] >> rw[] >>
  `?s0. s = MM_sort s0` by metis_tac[fagt_9_6_u1_aux_car, NOT_IN_EMPTY] >>
  gvs[fagt_9_6_u1_aux_car, fagt_B_15_def, fagt_B_13_def, mm_untm_def]
QED
