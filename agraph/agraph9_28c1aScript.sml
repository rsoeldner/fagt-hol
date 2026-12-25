Theory agraph9_28c1a

Ancestors agraph9_6c1a agraph10_4c3 agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_17u1 agraph8_12 agraph8_5c2 algB_16 algB_15 algB_14 algB_11c1 algB_8 algB_7 algB_1 list pred_set

(* aux for 9.28-c1: terms over X + X written as terms over X; (v,1) is v, (v,2) is TOp s DS_a [v], other operations get a TConst marker first *)
Definition c928_enc_def:
  (c928_enc (TVar s (INL v) : (dsig_op, dsig_sort, mm_var + mm_var) sigma_term) =
     (TVar s v : (dsig_op, dsig_sort, mm_var) sigma_term)) /\
  (c928_enc (TVar s (INR v)) = TOp s DS_a [TVar s v]) /\
  (c928_enc (TConst s f) = TConst s f) /\
  (c928_enc (TOp s f ts) = TOp s f (TConst s DS_a :: MAP c928_enc ts))
End

(* aux for 9.28-c1: the encoding is injective *)
Theorem fagt_9_28_c1_aux_enc_inj:
  !t u. c928_enc t = c928_enc u ==> t = u
Proof
  ho_match_mp_tac c928_enc_ind >> rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  Cases_on `u` >> TRY (Cases_on `v`) >> rpt strip_tac >> gvs[c928_enc_def] >>
  rename1 `MAP c928_enc ts = MAP c928_enc us` >>
  qpat_x_assum `MAP _ _ = MAP _ _` mp_tac >>
  qpat_x_assum `!a. MEM a ts ==> _` mp_tac >>
  qid_spec_tac `us` >> Induct_on `ts` >> Cases_on `us` >> simp[] >> metis_tac[]
QED

(* aux for 9.28-c1: the encoding keeps the sort *)
Theorem fagt_9_28_c1_aux_enc_sort:
  !t. term_sort (c928_enc t) = term_sort t
Proof
  Cases >> TRY (rename1 `TVar s v` >> Cases_on `v`) >> simp[c928_enc_def, term_sort_def]
QED

(* aux for 9.28-c1: the decoding, left inverse of MM_tm o c928_enc *)
Definition c928_dec_def:
  c928_dec y = @t. MM_tm (c928_enc t) = y
End

(* aux for 9.28-c1: decoding undoes encoding *)
Theorem fagt_9_28_c1_aux_dec:
  !t. c928_dec (MM_tm (c928_enc t)) = t
Proof
  rw[c928_dec_def] >> SELECT_ELIM_TAC >> metis_tac[fagt_9_28_c1_aux_enc_inj]
QED

(* aux for 9.28-c1: the term algebra T_DSIG(X + X) *)
Definition c928_TT_def:
  c928_TT = term_alg dsig (varsum mm_X mm_X)
End

(* aux for 9.28-c1: the copy of T_DSIG(X + X) over mm_el, the data algebra of E, C_1 and C_2 *)
Definition c928_T_def:
  c928_T = mm_lift (\t. MM_tm (c928_enc t)) c928_dec c928_TT
End

(* aux for 9.28-c1: the carriers of c928_T *)
Theorem fagt_9_28_c1_aux_car:
  (!s. c928_T.carrier (MM_sort s) = IMAGE (\t. MM_tm (c928_enc t)) (c928_TT.carrier s)) /\
  (!x. (!s. x <> MM_sort s) ==> c928_T.carrier x = {})
Proof
  simp[c928_T_def, mm_lift_def, mm_lcar_def] >> rpt strip_tac >> Cases_on `x` >> fs[]
QED

(* aux for 9.28-c1: c928_T is an algebra over mm_sig *)
Theorem fagt_9_28_c1_aux_alg:
  is_alg mm_sig c928_T
Proof
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  simp[c928_T_def] >> irule fagt_9_6_u1_aux_lift >>
  simp[fagt_9_28_c1_aux_dec, c928_TT_def, fagt_B_16_aux_alg]
QED

(* aux for 9.28-c1: the carriers of c928_T at distinct data sorts are disjoint *)
Theorem fagt_9_28_c1_aux_disj:
  !s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (c928_T.carrier s1) (c928_T.carrier s2)
Proof
  simp[mm_SD_def, PULL_EXISTS, fagt_9_28_c1_aux_car] >>
  simp[DISJOINT_DEF, EXTENSION, PULL_EXISTS, c928_TT_def, fagt_B_15_def, fagt_B_13_def] >>
  rpt strip_tac >> CCONTR_TAC >> gvs[] >>
  imp_res_tac fagt_9_28_c1_aux_enc_inj >> gvs[]
QED

(* aux for 9.28-c1: the attribute value (ptype,1) *)
Definition c928_ptype1_def:
  c928_ptype1 = MM_tm (c928_enc (TVar DS_string (INL MV_ptype)))
End

(* aux for 9.28-c1: the attribute value (n,2) *)
Definition c928_n2_def:
  c928_n2 = MM_tm (c928_enc (TVar DS_nat (INR MV_n)))
End

(* aux for 9.28-c1: (ptype,1) and (n,2) lie in the carriers of c928_T *)
Theorem fagt_9_28_c1_aux_vals:
  c928_ptype1 IN c928_T.carrier (MM_sort DS_string) /\ c928_n2 IN c928_T.carrier (MM_sort DS_nat)
Proof
  simp[fagt_9_28_c1_aux_car, c928_ptype1_def, c928_n2_def] >> conj_tac >>
  irule_at Any EQ_REFL >>
  simp[c928_TT_def, fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def, varsum_def,
       mm_X_def, dsig_def]
QED

(* aux for 9.28-c1: the data part of e_1, terms of addClass tagged 1 *)
Definition c928_dvL_def:
  c928_dvL x = MM_tm (c928_enc (ext_asg c928_TT (\s v. TVar s (INL v)) (mm_untm x)))
End

(* aux for 9.28-c1: the data part of e_2, terms of addParameter tagged 2 *)
Definition c928_dvR_def:
  c928_dvR x = MM_tm (c928_enc (ext_asg c928_TT (\s v. TVar s (INR v)) (mm_untm x)))
End

(* aux for 9.28-c1: the tagging assignments map X into T_DSIG(X + X) *)
Theorem fagt_9_28_c1_aux_tagin:
  (!s x. x IN mm_X s ==> TVar s (INL x) IN c928_TT.carrier s) /\
  (!s x. x IN mm_X s ==> TVar s (INR x) IN c928_TT.carrier s)
Proof
  conj_tac >> Cases >> simp[mm_X_def, c928_TT_def, fagt_B_15_def, fagt_B_13_def, wf_term_def,
    term_sort_def, varsum_def, dsig_def]
QED

(* aux for 9.28-c1: the data parts of e_1 and e_2 are homomorphisms from mm_T to c928_T *)
Theorem fagt_9_28_c1_aux_dvhom:
  is_hom mm_sig mm_T c928_T (\s x. if x IN mm_T.carrier s then c928_dvL x else ARB) /\
  is_hom mm_sig mm_T c928_T (\s x. if x IN mm_T.carrier s then c928_dvR x else ARB)
Proof
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  `is_alg dsig c928_TT` by simp[c928_TT_def, fagt_B_16_aux_alg] >>
  conj_tac
  >- (qspecl_then [`MM_tm`, `mm_untm`, `\t. MM_tm (c928_enc t)`, `c928_dec`, `term_alg dsig mm_X`,
                   `c928_TT`, `b16_bar dsig mm_X c928_TT (\s v. TVar s (INL v))`, `c928_dvL`]
        mp_tac fagt_9_15_c1_aux_lifthom >>
      REWRITE_TAC[GSYM mm_T_def, GSYM c928_T_def] >> disch_then irule >>
      simp[mm_untm_def, fagt_9_28_c1_aux_dec] >> conj_tac
      >- (simp[c928_dvL_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
      >> irule fagt_B_16_aux_hom >> simp[fagt_9_28_c1_aux_tagin])
  >> qspecl_then [`MM_tm`, `mm_untm`, `\t. MM_tm (c928_enc t)`, `c928_dec`, `term_alg dsig mm_X`,
                  `c928_TT`, `b16_bar dsig mm_X c928_TT (\s v. TVar s (INR v))`, `c928_dvR`]
       mp_tac fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM c928_T_def] >> disch_then irule >>
  simp[mm_untm_def, fagt_9_28_c1_aux_dec] >> conj_tac
  >- (simp[c928_dvR_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[fagt_9_28_c1_aux_tagin]
QED

(* aux for 9.28-c1: e_1 sends ptype to (ptype,1), e_2 sends n to (n,2) *)
Theorem fagt_9_28_c1_aux_dvval:
  c928_dvL mm_vptype = c928_ptype1 /\ c928_dvR mm_vn = c928_n2
Proof
  simp[c928_dvL_def, c928_dvR_def, mm_vptype_def, mm_vn_def, mm_untm_def, fagt_B_14_def,
       c928_ptype1_def, c928_n2_def]
QED

(* aux for 9.28-c1: the assignment of m, (x,1) as by n_2 and (x,2) as by m_3 *)
Definition c928_asg_def:
  (c928_asg s (INL v) = c915_asg s v) /\
  (c928_asg s (INR v) = c96_asg 1 s v)
End

(* aux for 9.28-c1: the data part of m, evaluation in D under c928_asg *)
Definition c928_dvM_def:
  c928_dvM x = MM_val (ext_asg fagt_8_5_c2 c928_asg (c928_dec x))
End

(* aux for 9.28-c1: c928_asg maps the variables X + X into D *)
Theorem fagt_9_28_c1_aux_asgin:
  !s x. x IN varsum mm_X mm_X s ==> c928_asg s x IN fagt_8_5_c2.carrier s
Proof
  simp[varsum_def, PULL_EXISTS] >> rpt strip_tac >>
  Cases_on `s` >> fs[mm_X_def, c928_asg_def, c915_asg_def, c96_asg_def, fagt_8_5_c2_def,
    dsig_carrier_def] >> rw[] >> simp[c915_add_def, c915_nat_def]
QED

(* aux for 9.28-c1: the data part of m is a homomorphism from c928_T to mm_D *)
Theorem fagt_9_28_c1_aux_dvMhom:
  is_hom mm_sig c928_T mm_D (\s x. if x IN c928_T.carrier s then c928_dvM x else ARB)
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`\t. MM_tm (c928_enc t)`, `c928_dec`, `MM_val`, `mm_unval`, `c928_TT`,
               `fagt_8_5_c2`, `b16_bar dsig (varsum mm_X mm_X) fagt_8_5_c2 c928_asg`, `c928_dvM`]
    mp_tac fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_D_def, GSYM c928_T_def] >> disch_then irule >>
  simp[mm_unval_def, fagt_9_28_c1_aux_dec] >> conj_tac
  >- (simp[c928_dvM_def, fagt_9_28_c1_aux_dec, b16_bar_def] >> rw[] >>
      fs[c928_TT_def, fagt_B_15_def])
  >> REWRITE_TAC[c928_TT_def] >> irule fagt_B_16_aux_hom >> simp[fagt_9_28_c1_aux_asgin]
QED

(* aux for 9.28-c1: m sends (ptype,1) to Nat and (n,2) to 0 *)
Theorem fagt_9_28_c1_aux_dvMval:
  c928_dvM c928_ptype1 = MM_val c915_nat /\ c928_dvM c928_n2 = MM_val (V_nat 0)
Proof
  simp[c928_dvM_def, c928_ptype1_def, c928_n2_def, fagt_9_28_c1_aux_dec, fagt_B_14_def,
       c928_asg_def, c915_asg_def, c96_asg_def]
QED

(* aux for 9.28-c1: the tagging followed by evaluation under c928_asg is evaluation under asg *)
Theorem fagt_9_28_c1_aux_compval:
  !tag asg. (!s v. c928_asg s (tag v) = asg s v) /\
    (!s x. x IN mm_X s ==> TVar s (tag x) IN c928_TT.carrier s) /\
    (!s x. x IN mm_X s ==> asg s x IN fagt_8_5_c2.carrier s) ==>
    !s t. t IN (term_alg dsig mm_X).carrier s ==>
      ext_asg fagt_8_5_c2 c928_asg (ext_asg c928_TT (\s v. TVar s (tag v)) t) =
      ext_asg fagt_8_5_c2 asg t
Proof
  rpt gen_tac >> strip_tac >>
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  `is_alg dsig c928_TT` by simp[c928_TT_def, fagt_B_16_aux_alg] >>
  qabbrev_tac `h1 = b16_bar dsig mm_X c928_TT (\s v. TVar s (tag v))` >>
  qabbrev_tac `h2 = b16_bar dsig (varsum mm_X mm_X) fagt_8_5_c2 c928_asg` >>
  `is_hom dsig (term_alg dsig mm_X) c928_TT h1` by
    (simp[Abbr `h1`] >> irule fagt_B_16_aux_hom >> simp[]) >>
  `is_hom dsig c928_TT fagt_8_5_c2 h2` by
    (simp[Abbr `h2`, c928_TT_def] >> irule fagt_B_16_aux_hom >> simp[fagt_9_28_c1_aux_asgin]) >>
  `is_hom dsig (term_alg dsig mm_X) fagt_8_5_c2
     (\s x. if x IN (term_alg dsig mm_X).carrier s then h2 s (h1 s x) else ARB)` by
    metis_tac[fagt_B_11_c1_aux_8] >>
  `!s x. x IN mm_X s ==> TVar s x IN (term_alg dsig mm_X).carrier s` by
    (Cases >> simp[mm_X_def, fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def, dsig_def]) >>
  `(\s x. if x IN (term_alg dsig mm_X).carrier s then h2 s (h1 s x) else ARB) =
   b16_bar dsig mm_X fagt_8_5_c2 asg` by
    (`!h. is_hom dsig (term_alg dsig mm_X) fagt_8_5_c2 h /\
          (!s x. x IN mm_X s ==> h s (TVar s x) = asg s x) ==>
          h = b16_bar dsig mm_X fagt_8_5_c2 asg` by metis_tac[fagt_B_16] >>
     first_x_assum irule >> simp[] >> rpt strip_tac >>
     `h1 s (TVar s x) = TVar s (tag x)` by
       (simp[Abbr `h1`, b16_bar_def] >> fs[fagt_B_15_def, fagt_B_14_def]) >>
     simp[Abbr `h2`, b16_bar_def] >> fs[c928_TT_def, fagt_B_15_def, fagt_B_14_def]) >>
  rpt strip_tac >>
  qpat_x_assum `(\s x. _) = b16_bar _ _ _ _` (mp_tac o C AP_THM ``t : (dsig_op, dsig_sort, mm_var) sigma_term``
    o C AP_THM ``s : dsig_sort``) >>
  simp[] >>
  `h1 s t IN c928_TT.carrier s` by fs[fagt_B_8_def] >>
  fs[Abbr `h1`, Abbr `h2`, b16_bar_def, c928_TT_def, fagt_B_15_def] >> rfs[]
QED
