Theory graph3_35c2j

Ancestors graph3_35c2i graph3_35c2h graph3_35c2g graph3_35c2f graph3_35c2d graph3_35c2c graph3_35c2b graph3_35c2a graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: the matches of setFlag into state 0 *)
Theorem fagt_3_35_c2_aux_en_0_sf:
  is_typed_gmor ME_TG sf_L sf_tL sf_S sf_tS m ==> m = c2_m1 \/ m = c2_m5
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, sf_L_def, sf_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 0 \/ m.fE 0 = 2` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `sf_tS.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[sf_S_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 1 \/ m.fE 1 = 3` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `sf_tS.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[sf_S_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fV 1 = 3` by (qpat_assum `m.fV 1 IN _` mp_tac >> qpat_assum `sf_tS.fV (m.fV 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fV 1`,`y`) >> gen_tac >> strip_tac >> simp[sf_S_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[sf_S_def] >>
  FIRST [(disj1_tac >> simp[gmor_component_equality, FUN_EQ_THM, c2_m1_def] >> rw[] >> gvs[] >> NO_TAC), (disj2_tac >> simp[gmor_component_equality, FUN_EQ_THM, c2_m5_def] >> rw[] >> gvs[] >> NO_TAC)]
QED

(* aux for 3.35-c2: every setFlag step from state 0 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_0_sf:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG sf_L sf_tL sf_S sf_tS m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_0_sf >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_1 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s1_step]), (irule fagt_3_35_c2_aux_st_2 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s5_step])]
QED

(* aux for 3.35-c2: the matches of setTurn1 into state 0 *)
Theorem fagt_3_35_c2_aux_en_0_st1:
  is_typed_gmor ME_TG st1_L st1_tL sf_S sf_tS m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st1_L_def, st1_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 0 \/ m.fE 0 = 2` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `sf_tS.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[sf_S_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `sf_tS.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[sf_S_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setTurn1 step from state 0 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_0_st1:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r sf_S sf_tS m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st1_L st1_tL sf_S sf_tS m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_0_st1 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of setTurn2 into state 0 *)
Theorem fagt_3_35_c2_aux_en_0_st2:
  is_typed_gmor ME_TG st2_L st2_tL sf_S sf_tS m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st2_L_def, st2_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `sf_tS.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[sf_S_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setTurn2 step from state 0 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_0_st2:
  tdpo_step ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r sf_S sf_tS m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st2_L st2_tL sf_S sf_tS m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_0_st2 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of enter into state 0 *)
Theorem fagt_3_35_c2_aux_en_0_en:
  is_typed_gmor ME_TG en_L en_tL sf_S sf_tS m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, en_L_def, en_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 4 IN _` mp_tac >> qpat_assum `sf_tS.fE (m.fE 4) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 4`,`y`) >> gen_tac >> strip_tac >> simp[sf_S_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every enter step from state 0 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_0_en:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r sf_S sf_tS m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG en_L en_tL sf_S sf_tS m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_0_en >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of exit into state 0 *)
Theorem fagt_3_35_c2_aux_en_0_ex:
  is_typed_gmor ME_TG ex_L ex_tL sf_S sf_tS m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, ex_L_def, ex_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `sf_tS.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[sf_S_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every exit step from state 0 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_0_ex:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r sf_S sf_tS m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG ex_L ex_tL sf_S sf_tS m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_0_ex >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: every step from state 0 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_0:
  tgt_direct ME_TG ME_prods (sf_S,sf_tS) HH ==> c2_st HH
Proof
  PairCases_on `HH` >>
  rw[tgt_direct_def, ME_prods_def, ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
  metis_tac[fagt_3_35_c2_aux_cl_0_sf, fagt_3_35_c2_aux_cl_0_st1, fagt_3_35_c2_aux_cl_0_st2, fagt_3_35_c2_aux_cl_0_en, fagt_3_35_c2_aux_cl_0_ex]
QED

(* aux for 3.35-c2: the matches of setFlag into state 1 *)
Theorem fagt_3_35_c2_aux_en_1_sf:
  is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tA m ==> m = c2_m6
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, sf_L_def, sf_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 2` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 3` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fV 1 = 3` by (qpat_assum `m.fV 1 IN _` mp_tac >> qpat_assum `c2_tA.fV (m.fV 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fV 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_A_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m6_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every setFlag step from state 1 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_1_sf:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c2_A c2_tA m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tA m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_1_sf >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_3 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s6_step])]
QED

(* aux for 3.35-c2: the matches of setTurn1 into state 1 *)
Theorem fagt_3_35_c2_aux_en_1_st1:
  is_typed_gmor ME_TG st1_L st1_tL c2_A c2_tA m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st1_L_def, st1_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 2` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 1` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 2 = 4` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 3 = 5` by (qpat_assum `m.fE 3 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 3) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 3`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_A_def]
QED

(* aux for 3.35-c2: every setTurn1 step from state 1 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_1_st1:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r c2_A c2_tA m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st1_L st1_tL c2_A c2_tA m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_1_st1 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of setTurn2 into state 1 *)
Theorem fagt_3_35_c2_aux_en_1_st2:
  is_typed_gmor ME_TG st2_L st2_tL c2_A c2_tA m ==> m = c2_m2
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st2_L_def, st2_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 1` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 4` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 2 = 5` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_A_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m2_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every setTurn2 step from state 1 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_1_st2:
  tdpo_step ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r c2_A c2_tA m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st2_L st2_tL c2_A c2_tA m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_1_st2 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_4 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s2_step])]
QED

(* aux for 3.35-c2: the matches of enter into state 1 *)
Theorem fagt_3_35_c2_aux_en_1_en:
  is_typed_gmor ME_TG en_L en_tL c2_A c2_tA m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, en_L_def, en_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 4 = 6` by (qpat_assum `m.fE 4 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 4) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 4`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 5 = 7` by (qpat_assum `m.fE 5 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 5) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 5`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 6 = 4` by (qpat_assum `m.fE 6 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 6) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 6`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 7 = 5` by (qpat_assum `m.fE 7 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 7) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 7`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 9 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 9) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 9`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every enter step from state 1 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_1_en:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r c2_A c2_tA m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG en_L en_tL c2_A c2_tA m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_1_en >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of exit into state 1 *)
Theorem fagt_3_35_c2_aux_en_1_ex:
  is_typed_gmor ME_TG ex_L ex_tL c2_A c2_tA m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, ex_L_def, ex_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 2 = 0` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 8 IN _` mp_tac >> qpat_assum `c2_tA.fE (m.fE 8) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 8`,`y`) >> gen_tac >> strip_tac >> simp[c2_A_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every exit step from state 1 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_1_ex:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r c2_A c2_tA m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG ex_L ex_tL c2_A c2_tA m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_1_ex >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: every step from state 1 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_1:
  tgt_direct ME_TG ME_prods (c2_A,c2_tA) HH ==> c2_st HH
Proof
  PairCases_on `HH` >>
  rw[tgt_direct_def, ME_prods_def, ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
  metis_tac[fagt_3_35_c2_aux_cl_1_sf, fagt_3_35_c2_aux_cl_1_st1, fagt_3_35_c2_aux_cl_1_st2, fagt_3_35_c2_aux_cl_1_en, fagt_3_35_c2_aux_cl_1_ex]
QED

(* aux for 3.35-c2: the matches of setFlag into state 2 *)
Theorem fagt_3_35_c2_aux_en_2_sf:
  is_typed_gmor ME_TG sf_L sf_tL c2_B c2_tB m ==> m = c2_m7
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, sf_L_def, sf_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 0` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 1` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fV 1 = 3` by (qpat_assum `m.fV 1 IN _` mp_tac >> qpat_assum `c2_tB.fV (m.fV 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fV 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_B_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m7_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every setFlag step from state 2 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_2_sf:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c2_B c2_tB m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG sf_L sf_tL c2_B c2_tB m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_2_sf >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_3 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s7_step])]
QED

(* aux for 3.35-c2: the matches of setTurn1 into state 2 *)
Theorem fagt_3_35_c2_aux_en_2_st1:
  is_typed_gmor ME_TG st1_L st1_tL c2_B c2_tB m ==> m = c2_m8
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st1_L_def, st1_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 0` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 3` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 2 = 4` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 3 = 5` by (qpat_assum `m.fE 3 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 3) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 3`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_B_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m8_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every setTurn1 step from state 2 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_2_st1:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r c2_B c2_tB m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st1_L st1_tL c2_B c2_tB m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_2_st1 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_4 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s8_step])]
QED

(* aux for 3.35-c2: the matches of setTurn2 into state 2 *)
Theorem fagt_3_35_c2_aux_en_2_st2:
  is_typed_gmor ME_TG st2_L st2_tL c2_B c2_tB m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st2_L_def, st2_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 3` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 4` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 2 = 5` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_B_def]
QED

(* aux for 3.35-c2: every setTurn2 step from state 2 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_2_st2:
  tdpo_step ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r c2_B c2_tB m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st2_L st2_tL c2_B c2_tB m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_2_st2 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of enter into state 2 *)
Theorem fagt_3_35_c2_aux_en_2_en:
  is_typed_gmor ME_TG en_L en_tL c2_B c2_tB m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, en_L_def, en_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 4 = 8` by (qpat_assum `m.fE 4 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 4) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 4`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 5 = 9` by (qpat_assum `m.fE 5 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 5) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 5`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 6 = 4` by (qpat_assum `m.fE 6 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 6) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 6`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 7 = 5` by (qpat_assum `m.fE 7 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 7) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 7`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 9 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 9) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 9`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every enter step from state 2 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_2_en:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r c2_B c2_tB m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG en_L en_tL c2_B c2_tB m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_2_en >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of exit into state 2 *)
Theorem fagt_3_35_c2_aux_en_2_ex:
  is_typed_gmor ME_TG ex_L ex_tL c2_B c2_tB m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, ex_L_def, ex_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 2 = 2` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 8 IN _` mp_tac >> qpat_assum `c2_tB.fE (m.fE 8) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 8`,`y`) >> gen_tac >> strip_tac >> simp[c2_B_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every exit step from state 2 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_2_ex:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r c2_B c2_tB m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG ex_L ex_tL c2_B c2_tB m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_2_ex >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: every step from state 2 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_2:
  tgt_direct ME_TG ME_prods (c2_B,c2_tB) HH ==> c2_st HH
Proof
  PairCases_on `HH` >>
  rw[tgt_direct_def, ME_prods_def, ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
  metis_tac[fagt_3_35_c2_aux_cl_2_sf, fagt_3_35_c2_aux_cl_2_st1, fagt_3_35_c2_aux_cl_2_st2, fagt_3_35_c2_aux_cl_2_en, fagt_3_35_c2_aux_cl_2_ex]
QED

(* aux for 3.35-c2: the matches of setFlag into state 3 *)
Theorem fagt_3_35_c2_aux_en_3_sf:
  is_typed_gmor ME_TG sf_L sf_tL c2_C c2_tC m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, sf_L_def, sf_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setFlag step from state 3 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_3_sf:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c2_C c2_tC m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG sf_L sf_tL c2_C c2_tC m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_3_sf >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of setTurn1 into state 3 *)
Theorem fagt_3_35_c2_aux_en_3_st1:
  is_typed_gmor ME_TG st1_L st1_tL c2_C c2_tC m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st1_L_def, st1_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every setTurn1 step from state 3 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_3_st1:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r c2_C c2_tC m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st1_L st1_tL c2_C c2_tC m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_3_st1 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of setTurn2 into state 3 *)
Theorem fagt_3_35_c2_aux_en_3_st2:
  is_typed_gmor ME_TG st2_L st2_tL c2_C c2_tC m ==> m = c2_m9
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st2_L_def, st2_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 1 \/ m.fE 0 = 3` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 1 = 4` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 2 = 5` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[c2_C_def] >>
  simp[gmor_component_equality, FUN_EQ_THM, c2_m9_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c2: every setTurn2 step from state 3 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_3_st2:
  tdpo_step ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r c2_C c2_tC m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG st2_L st2_tL c2_C c2_tC m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_3_st2 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [(irule fagt_3_35_c2_aux_st_5 >> irule fagt_3_35_c2_aux_tuniq >> metis_tac[fagt_3_35_c2_aux_s9_step])]
QED

(* aux for 3.35-c2: the matches of enter into state 3 *)
Theorem fagt_3_35_c2_aux_en_3_en:
  is_typed_gmor ME_TG en_L en_tL c2_C c2_tC m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, en_L_def, en_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 4 = 6 \/ m.fE 4 = 8` by (qpat_assum `m.fE 4 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 4) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 4`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 5 = 7 \/ m.fE 5 = 9` by (qpat_assum `m.fE 5 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 5) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 5`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 6 = 4` by (qpat_assum `m.fE 6 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 6) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 6`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 7 = 5` by (qpat_assum `m.fE 7 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 7) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 7`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 9 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 9) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 9`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every enter step from state 3 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_3_en:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r c2_C c2_tC m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG en_L en_tL c2_C c2_tC m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_3_en >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: the matches of exit into state 3 *)
Theorem fagt_3_35_c2_aux_en_3_ex:
  is_typed_gmor ME_TG ex_L ex_tL c2_C c2_tC m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, ex_L_def, ex_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 2 = 0 \/ m.fE 2 = 2` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 8 IN _` mp_tac >> qpat_assum `c2_tC.fE (m.fE 8) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 8`,`y`) >> gen_tac >> strip_tac >> simp[c2_C_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: every exit step from state 3 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_3_ex:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r c2_C c2_tC m D tD k f H tH n g ==>
  c2_st (H,tH)
Proof
  strip_tac >>
  `is_typed_gmor ME_TG ex_L ex_tL c2_C c2_tC m` by fs[tdpo_step_def, GraphsTG_def] >>
  drule fagt_3_35_c2_aux_en_3_ex >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
QED

(* aux for 3.35-c2: every step from state 3 ends in a state *)
Theorem fagt_3_35_c2_aux_cl_3:
  tgt_direct ME_TG ME_prods (c2_C,c2_tC) HH ==> c2_st HH
Proof
  PairCases_on `HH` >>
  rw[tgt_direct_def, ME_prods_def, ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
  metis_tac[fagt_3_35_c2_aux_cl_3_sf, fagt_3_35_c2_aux_cl_3_st1, fagt_3_35_c2_aux_cl_3_st2, fagt_3_35_c2_aux_cl_3_en, fagt_3_35_c2_aux_cl_3_ex]
QED

