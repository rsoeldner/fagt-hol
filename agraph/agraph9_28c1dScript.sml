Theory agraph9_28c1d

Ancestors algB_1 algB_7 agraph9_17u1 agraph9_28c1c agraph9_28c1b agraph9_28c1a agraph10_16c3a agraph12_2c3 agraph9_23 agraph9_6c1b agraph9_6c1a agraph10_4c3a agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph8_12 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_1 agraph4_11c8 algB_16 algB_15 algB_14 algB_11c1 algB_8 catA_1 alist list pred_set

(* aux for 9.28-c1: c928_asg maps the variables X + X into D *)
Theorem fagt_9_28_c1_aux_asgin:
  !s x. x IN varsum mm_X mm_X s ==> c928_asg s x IN fagt_8_5_c2.carrier s
Proof
  Cases >> simp[varsum_def, PULL_EXISTS] >> rpt strip_tac >>
  fs[mm_X_def, c928_asg_def, c96_asg_def, c915_asg_def, fagt_8_5_c2_def, dsig_carrier_def] >>
  rw[] >> simp[c915_add_def, c915_nat_def]
QED

(* aux for 9.28-c1: renaming by tag, then evaluating under c928_asg, is evaluating under asg *)
Theorem fagt_9_28_c1_aux_compval:
  !tag asg. (!s v. c928_asg s (tag v) = asg s v) /\
    (!s x. x IN mm_X s ==> TVar s (tag x) IN (term_alg dsig (varsum mm_X mm_X)).carrier s) /\
    (!s x. x IN mm_X s ==> asg s x IN fagt_8_5_c2.carrier s) ==>
    !s t. t IN (term_alg dsig mm_X).carrier s ==>
      ext_asg fagt_8_5_c2 c928_asg
        (ext_asg (term_alg dsig (varsum mm_X mm_X)) (\s v. TVar s (tag v)) t) =
      ext_asg fagt_8_5_c2 asg t
Proof
  rpt gen_tac >> strip_tac >>
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qabbrev_tac `TT = term_alg dsig (varsum mm_X mm_X)` >>
  `is_alg dsig TT` by simp[Abbr `TT`, fagt_B_16_aux_alg] >>
  qabbrev_tac `h1 = b16_bar dsig mm_X TT (\s v. TVar s (tag v))` >>
  qabbrev_tac `h2 = b16_bar dsig (varsum mm_X mm_X) fagt_8_5_c2 c928_asg` >>
  `is_hom dsig (term_alg dsig mm_X) TT h1` by
    (simp[Abbr `h1`] >> irule fagt_B_16_aux_hom >> simp[]) >>
  `is_hom dsig TT fagt_8_5_c2 h2` by
    (simp[Abbr `h2`, Abbr `TT`] >> irule fagt_B_16_aux_hom >> simp[fagt_9_28_c1_aux_asgin]) >>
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
     simp[Abbr `h2`, b16_bar_def] >> fs[Abbr `TT`, fagt_B_15_def, fagt_B_14_def]) >>
  rpt strip_tac >>
  qpat_x_assum `(\s x. _) = b16_bar _ _ _ _`
    (mp_tac o C AP_THM ``t : (dsig_op, dsig_sort, mm_var) sigma_term`` o C AP_THM ``s : dsig_sort``) >>
  simp[] >>
  `h1 s t IN TT.carrier s` by fs[fagt_B_8_def] >>
  fs[Abbr `h1`, Abbr `h2`, b16_bar_def, Abbr `TT`, fagt_B_15_def] >> rfs[]
QED

(* aux for 9.28-c1: m after the renamings evaluates as n_2 and m_3 of Ex 9.6 do *)
Theorem fagt_9_28_c1_aux_dmdin:
  !s x. x IN mm_T.carrier s ==>
    c928_dm (c928_din INL x) = c915_dv x /\ c928_dm (c928_din INR x) = c96_dv 1 x
Proof
  rpt gen_tac >> Cases_on `?s0. s = MM_sort s0`
  >- (fs[fagt_9_6_u1_aux_car] >> rpt strip_tac >> gvs[] >>
      simp[c928_din_def, c928_dm_def, mm_untm_def, fagt_9_28_c1_aux_decenc, c915_dv_def,
           c96_dv_def] >>
      irule fagt_9_28_c1_aux_compval >> rpt conj_tac >>
      TRY (simp[c928_asg_def] >> NO_TAC) >> TRY (qexists_tac `s0` >> simp[] >> NO_TAC) >>
      Cases >> simp[mm_X_def, c96_asg_def, c915_asg_def, fagt_8_5_c2_def, dsig_carrier_def,
                    fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def, varsum_def,
                    dsig_def] >>
      rw[] >> simp[c915_add_def, c915_nat_def])
  >> fs[fagt_9_6_u1_aux_car]
QED

(* aux for 9.28-c1: the renamings map the carriers of mm_T into those of c928_T *)
Theorem fagt_9_28_c1_aux_dinin:
  !s x. x IN mm_T.carrier s ==>
    c928_din INL x IN c928_T.carrier s /\ c928_din INR x IN c928_T.carrier s
Proof
  rpt strip_tac >> assume_tac fagt_9_28_c1_aux_dinhoms >> fs[fagt_B_8_def] >>
  res_tac >> rfs[]
QED

(* aux for 9.28-c1: m o e_1 is the comatch n_2 of AG_1 => AG_2 in Ex 9.6 *)
Theorem fagt_9_28_c1_aux_me1:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((mm_addClass_R,mm_T),mm_addClass_tR) c928_E c96_AG2
    c928_m c928_e1 =
  (((mm_addClass_R,mm_T),mm_addClass_tR),
   (c1043_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) c915_dv, c96_AG2))
Proof
  PURE_REWRITE_TAC[c928_m_def, c928_e1_def] >>
  PURE_ONCE_REWRITE_TAC[GSYM pairTheory.PAIR] >> PURE_REWRITE_TAC[pairTheory.FST, pairTheory.SND] >>
  PURE_REWRITE_TAC[c928_E_def, c96_AG2_def, c1043_ob_def, fagt_4_11_c8_aux_comp] >>
  simp[fagt_8_6_def, egmor_comp_def, c1043_mor_def, FUN_EQ_THM, mm_addClass_R_def,
       mm_addClass_F_def, c928_F_def, mm_gr_def] >>
  rw[] >> metis_tac[fagt_9_28_c1_aux_dmdin, fagt_9_28_c1_aux_dinin, IN_DEF]
QED

(* aux for 9.28-c1: m o e_2 is the match m_3 of AG_2 => AG_3 in Ex 9.6 *)
Theorem fagt_9_28_c1_aux_me2:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((mm_addParameter_L,mm_T),mm_addParameter_tL) c928_E
    c96_AG2 c928_m c928_e2 =
  (((mm_addParameter_L,mm_T),mm_addParameter_tL),
   (c1043_mor mm_T mm_addParameter_L
      (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
      (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
      (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
           else if e = MM_it 8 then MM_it 10 else MM_it 11)
      (\e. MM_it 12) (c96_dv 1), c96_AG2))
Proof
  PURE_REWRITE_TAC[c928_m_def, c928_e2_def] >>
  PURE_REWRITE_TAC[c928_E_def, c96_AG2_def, c1043_ob_def, fagt_4_11_c8_aux_comp] >>
  simp[fagt_8_6_def, egmor_comp_def, c1043_mor_def, FUN_EQ_THM, mm_addParameter_L_def,
       mm_addParameter_F_def, c928_F_def, mm_gr_def] >>
  rw[] >> gvs[] >> metis_tac[fagt_9_28_c1_aux_dmdin, fagt_9_28_c1_aux_dinin, IN_DEF]
QED
