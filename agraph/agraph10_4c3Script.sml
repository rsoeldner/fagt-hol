Theory agraph10_4c3

Ancestors agraph10_4c3c agraph10_4c3b agraph10_4c3a agraph10_4c2 agraph10_2 agraph9_15c1 agraph9_14 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c8 algB_16 algB_15 algB_14 algB_8 algB_1 graph2_2 catA_1 alist list pred_set

(* aux for 10.4-c3: the string p1, characters numbered as in Ex B.10 *)
Definition c1043_p1_def:
  c1043_p1 = V_string [41; 53]
End

(* aux for 10.4-c3: the assignment of addParameter's variables: n to 0, p to p1, k to in *)
Definition c1043_asg_def:
  c1043_asg s v = if s = DS_string /\ v = MV_p then c1043_p1 else c915_asg s v
End

(* aux for 10.4-c3: evaluation of the terms of mm_T in mm_D under c1043_asg *)
Definition c1043_dv_def:
  c1043_dv x = MM_val (ext_asg fagt_8_5_c2 c1043_asg (mm_untm x))
End

(* aux for 10.4-c3: evaluation under c1043_asg is a homomorphism from mm_T to mm_D *)
Theorem fagt_10_4_c3_aux_dvhom:
  is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then c1043_dv x else ARB)
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_val`, `mm_unval`, `term_alg dsig mm_X`, `fagt_8_5_c2`,
               `b16_bar dsig mm_X fagt_8_5_c2 c1043_asg`, `c1043_dv`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM mm_D_def] >> disch_then irule >>
  simp[mm_untm_def, mm_unval_def] >> conj_tac
  >- (simp[c1043_dv_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[mm_X_def, c1043_asg_def, c915_asg_def, fagt_8_5_c2_def, dsig_carrier_def] >>
  rw[] >> simp[c915_add_def, c915_nat_def, c1043_p1_def]
QED

(* aux for 10.4-c3: the operations succ and add of D on natural numbers *)
Theorem fagt_10_4_c3_aux_ops:
  (!x. fagt_8_5_c2.opfn DS_succ [V_nat x] = V_nat (x + 1)) /\
  (!x y. fagt_8_5_c2.opfn DS_add [V_nat x; V_nat y] = V_nat (x + y))
Proof
  conj_tac >> rpt gen_tac >> simp[fagt_8_5_c2_def] >> IF_CASES_TAC
  >- simp[dsig_opfn_def]
  >- (pop_assum mp_tac >> simp[] >>
      disch_then (qspecl_then [`[DS_nat]`,`DS_nat`] mp_tac) >>
      simp[dsig_def, dsig_carrier_def])
  >- simp[dsig_opfn_def]
  >> pop_assum mp_tac >> simp[] >>
  disch_then (qspecl_then [`[DS_nat; DS_nat]`,`DS_nat`] mp_tac) >>
  simp[dsig_def, dsig_carrier_def] >> strip_tac >>
  `i = 0 \/ i = 1` by decide_tac >> fs[]
QED

(* aux for 10.4-c3: the values of addParameter's terms under c1043_dv *)
Theorem fagt_10_4_c3_aux_dvval:
  c1043_dv mm_vn = MM_val (V_nat 0) /\ c1043_dv mm_n1 = MM_val (V_nat 1) /\
  c1043_dv mm_vp = MM_val c1043_p1 /\ c1043_dv mm_vk = MM_val (V_pdk PK_in)
Proof
  simp[c1043_dv_def, mm_vn_def, mm_n1_def, mm_vp_def, mm_vk_def, mm_untm_def, fagt_B_14_def,
       c1043_asg_def, c915_asg_def, fagt_9_15_c1_aux_zero, fagt_10_4_c3_aux_ops]
QED
