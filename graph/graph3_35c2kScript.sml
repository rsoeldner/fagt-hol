Theory graph3_35c2k

Ancestors graph3_35c2i graph3_35c2h graph3_35c2g graph3_35c2f graph3_35c2d graph3_35c2c graph3_35c2b graph3_35c2a graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: the matches of setFlag into state 4 *)
Theorem fagt_3_35_c2_aux_en_4_sf:
  is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tE m ==> m = c2_m10
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, sf_L_def, sf_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 2` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 3` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fV 1 = 3` by (qpat_assum `m.fV 1 IN _` mp_tac >> qpat_assum `c2_tE.fV (m.fV 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fV 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_A_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m10_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every setFlag step from state 4 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_4_sf:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c2_A c2_tE m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tE m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_4_sf >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_5 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s10_step])]
QED

(* aux for 3.35-c2: the matches of setTurn1 into state 4 *)
Theorem fagt_3_35_c2_aux_en_4_st1:
  is_typed_gmor ME_TG st1_L st1_tL c2_A c2_tE m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st1_L_def, st1_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 2` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setTurn1 step from state 4 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_4_st1:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r c2_A c2_tE m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st1_L st1_tL c2_A c2_tE m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_4_st1 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of setTurn2 into state 4 *)
Theorem fagt_3_35_c2_aux_en_4_st2:
  is_typed_gmor ME_TG st2_L st2_tL c2_A c2_tE m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st2_L_def, st2_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setTurn2 step from state 4 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_4_st2:
  tdpo_step ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r c2_A c2_tE m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st2_L st2_tL c2_A c2_tE m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_4_st2 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of enter into state 4 *)
Theorem fagt_3_35_c2_aux_en_4_en:
  is_typed_gmor ME_TG en_L en_tL c2_A c2_tE m ==> m = c2_m3
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, en_L_def, en_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 4 = 6` by (qpat_assum `m.fE 4 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 4) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 4`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 5 = 7` by (qpat_assum `m.fE 5 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 5) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 5`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 6 = 4` by (qpat_assum `m.fE 6 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 6) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 6`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 7 = 5` by (qpat_assum `m.fE 7 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 7) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 7`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 9 = 1` by (qpat_assum `m.fE 9 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 9) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 9`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_A_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m3_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every enter step from state 4 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_4_en:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r c2_A c2_tE m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG en_L en_tL c2_A c2_tE m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_4_en >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_6 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s3_step])]
QED

(* aux for 3.35-c2: the matches of exit into state 4 *)
Theorem fagt_3_35_c2_aux_en_4_ex:
  is_typed_gmor ME_TG ex_L ex_tL c2_A c2_tE m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, ex_L_def, ex_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 2 = 0` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 8 IN _` mp_tac >> qpat_assum `c2_tE.fE (m.fE 8) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 8`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every exit step from state 4 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_4_ex:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r c2_A c2_tE m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG ex_L ex_tL c2_A c2_tE m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_4_ex >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: every step from state 4 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_4:
  tgt_direct ME_TG ME_prods (c2_A,c2_tE) HH ==> c2_st HH
Proof
  PairCases_on `HH` >>
  rw[tgt_direct_def, ME_prods_def, ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
  metis_tac[fagt_3_35_c2_aux_cl_4_sf, fagt_3_35_c2_aux_cl_4_st1, fagt_3_35_c2_aux_cl_4_st2, fagt_3_35_c2_aux_cl_4_en, fagt_3_35_c2_aux_cl_4_ex]
QED

(* aux for 3.35-c2: the matches of setFlag into state 5 *)
Theorem fagt_3_35_c2_aux_en_5_sf:
  is_typed_gmor ME_TG sf_L sf_tL c2_C c2_tC5 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, sf_L_def, sf_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setFlag step from state 5 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_5_sf:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c2_C c2_tC5 m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG sf_L sf_tL c2_C c2_tC5 m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_5_sf >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of setTurn1 into state 5 *)
Theorem fagt_3_35_c2_aux_en_5_st1:
  is_typed_gmor ME_TG st1_L st1_tL c2_C c2_tC5 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st1_L_def, st1_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setTurn1 step from state 5 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_5_st1:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r c2_C c2_tC5 m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st1_L st1_tL c2_C c2_tC5 m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_5_st1 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of setTurn2 into state 5 *)
Theorem fagt_3_35_c2_aux_en_5_st2:
  is_typed_gmor ME_TG st2_L st2_tL c2_C c2_tC5 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st2_L_def, st2_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 3` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 4` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 2 = 5` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_C_def]
QED

(* aux for 3.35-c2: every setTurn2 step from state 5 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_5_st2:
  tdpo_step ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r c2_C c2_tC5 m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st2_L st2_tL c2_C c2_tC5 m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_5_st2 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of enter into state 5 *)
Theorem fagt_3_35_c2_aux_en_5_en:
  is_typed_gmor ME_TG en_L en_tL c2_C c2_tC5 m ==> m = c2_m11
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, en_L_def, en_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 4 = 6 \/ m.fE 4 = 8` by (qpat_assum `m.fE 4 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 4) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 4`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 5 = 7 \/ m.fE 5 = 9` by (qpat_assum `m.fE 5 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 5) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 5`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 6 = 4` by (qpat_assum `m.fE 6 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 6) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 6`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 7 = 5` by (qpat_assum `m.fE 7 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 7) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 7`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 9 = 1` by (qpat_assum `m.fE 9 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 9) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 9`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_C_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m11_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every enter step from state 5 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_5_en:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r c2_C c2_tC5 m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG en_L en_tL c2_C c2_tC5 m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_5_en >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_7 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s11_step])]
QED

(* aux for 3.35-c2: the matches of exit into state 5 *)
Theorem fagt_3_35_c2_aux_en_5_ex:
  is_typed_gmor ME_TG ex_L ex_tL c2_C c2_tC5 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, ex_L_def, ex_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 2 = 0 \/ m.fE 2 = 2` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 8 IN _` mp_tac >> qpat_assum `c2_tC5.fE (m.fE 8) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 8`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every exit step from state 5 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_5_ex:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r c2_C c2_tC5 m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG ex_L ex_tL c2_C c2_tC5 m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_5_ex >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: every step from state 5 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_5:
  tgt_direct ME_TG ME_prods (c2_C,c2_tC5) HH ==> c2_st HH
Proof
  PairCases_on `HH` >>
  rw[tgt_direct_def, ME_prods_def, ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
  metis_tac[fagt_3_35_c2_aux_cl_5_sf, fagt_3_35_c2_aux_cl_5_st1, fagt_3_35_c2_aux_cl_5_st2, fagt_3_35_c2_aux_cl_5_en, fagt_3_35_c2_aux_cl_5_ex]
QED

(* aux for 3.35-c2: the matches of setFlag into state 6 *)
Theorem fagt_3_35_c2_aux_en_6_sf:
  is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tG m ==> m = c2_m12
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, sf_L_def, sf_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 2` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tG.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 3` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tG.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fV 1 = 3` by (qpat_assum `m.fV 1 IN _` mp_tac >> qpat_assum `c2_tG.fV (m.fV 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fV 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_A_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m12_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every setFlag step from state 6 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_6_sf:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c2_A c2_tG m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tG m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_6_sf >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_7 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s12_step])]
QED

(* aux for 3.35-c2: the matches of setTurn1 into state 6 *)
Theorem fagt_3_35_c2_aux_en_6_st1:
  is_typed_gmor ME_TG st1_L st1_tL c2_A c2_tG m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st1_L_def, st1_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 2` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tG.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tG.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setTurn1 step from state 6 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_6_st1:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r c2_A c2_tG m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st1_L st1_tL c2_A c2_tG m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_6_st1 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of setTurn2 into state 6 *)
Theorem fagt_3_35_c2_aux_en_6_st2:
  is_typed_gmor ME_TG st2_L st2_tL c2_A c2_tG m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st2_L_def, st2_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tG.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setTurn2 step from state 6 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_6_st2:
  tdpo_step ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r c2_A c2_tG m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st2_L st2_tL c2_A c2_tG m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_6_st2 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of enter into state 6 *)
Theorem fagt_3_35_c2_aux_en_6_en:
  is_typed_gmor ME_TG en_L en_tL c2_A c2_tG m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, en_L_def, en_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 4 IN _` mp_tac >> qpat_assum `c2_tG.fE (m.fE 4) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 4`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every enter step from state 6 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_6_en:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r c2_A c2_tG m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG en_L en_tL c2_A c2_tG m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_6_en >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of exit into state 6 *)
Theorem fagt_3_35_c2_aux_en_6_ex:
  is_typed_gmor ME_TG ex_L ex_tL c2_A c2_tG m ==> m = c2_m4
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, ex_L_def, ex_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 2 = 0` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tG.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 8 = 1` by (qpat_assum `m.fE 8 IN _` mp_tac >> qpat_assum `c2_tG.fE (m.fE 8) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 8`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 10 = 6` by (qpat_assum `m.fE 10 IN _` mp_tac >> qpat_assum `c2_tG.fE (m.fE 10) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 10`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 11 = 7` by (qpat_assum `m.fE 11 IN _` mp_tac >> qpat_assum `c2_tG.fE (m.fE 11) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 11`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_A_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m4_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every exit step from state 6 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_6_ex:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r c2_A c2_tG m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG ex_L ex_tL c2_A c2_tG m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_6_ex >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_0 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s4_step])]
QED

(* aux for 3.35-c2: every step from state 6 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_6:
  tgt_direct ME_TG ME_prods (c2_A,c2_tG) HH ==> c2_st HH
Proof
  PairCases_on `HH` >>
  rw[tgt_direct_def, ME_prods_def, ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
  metis_tac[fagt_3_35_c2_aux_cl_6_sf, fagt_3_35_c2_aux_cl_6_st1, fagt_3_35_c2_aux_cl_6_st2, fagt_3_35_c2_aux_cl_6_en, fagt_3_35_c2_aux_cl_6_ex]
QED

(* aux for 3.35-c2: the matches of setFlag into state 7 *)
Theorem fagt_3_35_c2_aux_en_7_sf:
  is_typed_gmor ME_TG sf_L sf_tL c2_C c2_tC7 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, sf_L_def, sf_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setFlag step from state 7 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_7_sf:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c2_C c2_tC7 m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG sf_L sf_tL c2_C c2_tC7 m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_7_sf >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of setTurn1 into state 7 *)
Theorem fagt_3_35_c2_aux_en_7_st1:
  is_typed_gmor ME_TG st1_L st1_tL c2_C c2_tC7 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st1_L_def, st1_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setTurn1 step from state 7 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_7_st1:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r c2_C c2_tC7 m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st1_L st1_tL c2_C c2_tC7 m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_7_st1 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of setTurn2 into state 7 *)
Theorem fagt_3_35_c2_aux_en_7_st2:
  is_typed_gmor ME_TG st2_L st2_tL c2_C c2_tC7 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st2_L_def, st2_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 3` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 4` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 2 = 5` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_C_def]
QED

(* aux for 3.35-c2: every setTurn2 step from state 7 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_7_st2:
  tdpo_step ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r c2_C c2_tC7 m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st2_L st2_tL c2_C c2_tC7 m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_7_st2 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of enter into state 7 *)
Theorem fagt_3_35_c2_aux_en_7_en:
  is_typed_gmor ME_TG en_L en_tL c2_C c2_tC7 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, en_L_def, en_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 4 = 8` by (qpat_assum `m.fE 4 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 4) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 4`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 5 = 9` by (qpat_assum `m.fE 5 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 5) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 5`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 6 = 4` by (qpat_assum `m.fE 6 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 6) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 6`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 7 = 5` by (qpat_assum `m.fE 7 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 7) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 7`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 9 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 9) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 9`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every enter step from state 7 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_7_en:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r c2_C c2_tC7 m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG en_L en_tL c2_C c2_tC7 m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_7_en >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of exit into state 7 *)
Theorem fagt_3_35_c2_aux_en_7_ex:
  is_typed_gmor ME_TG ex_L ex_tL c2_C c2_tC7 m ==> m = c2_m13
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, ex_L_def, ex_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 2 = 0 \/ m.fE 2 = 2` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 8 = 1` by (qpat_assum `m.fE 8 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 8) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 8`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 10 = 6` by (qpat_assum `m.fE 10 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 10) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 10`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 11 = 7` by (qpat_assum `m.fE 11 IN _` mp_tac >> qpat_assum `c2_tC7.fE (m.fE 11) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 11`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_C_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m13_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every exit step from state 7 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_7_ex:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r c2_C c2_tC7 m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG ex_L ex_tL c2_C c2_tC7 m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_7_ex >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_2 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s13_step])]
QED

(* aux for 3.35-c2: every step from state 7 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_7:
  tgt_direct ME_TG ME_prods (c2_C,c2_tC7) HH ==> c2_st HH
Proof
  PairCases_on `HH` >>
  rw[tgt_direct_def, ME_prods_def, ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
  metis_tac[fagt_3_35_c2_aux_cl_7_sf, fagt_3_35_c2_aux_cl_7_st1, fagt_3_35_c2_aux_cl_7_st2, fagt_3_35_c2_aux_cl_7_en, fagt_3_35_c2_aux_cl_7_ex]
QED

