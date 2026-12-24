Theory graph3_35c2n

Ancestors graph3_35c2m graph3_35c2a graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: the matches of setFlag into state 9 *)
Theorem fagt_3_35_c2_aux_en_9_sf:
  is_typed_gmor ME_TG sf_L sf_tL c2_H1 c2_tH1 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, sf_L_def, sf_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tH1.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_H1_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: the matches of setTurn1 into state 9 *)
Theorem fagt_3_35_c2_aux_en_9_st1:
  is_typed_gmor ME_TG st1_L st1_tL c2_H1 c2_tH1 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st1_L_def, st1_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tH1.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_H1_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: the matches of setTurn2 into state 9 *)
Theorem fagt_3_35_c2_aux_en_9_st2:
  is_typed_gmor ME_TG st2_L st2_tL c2_H1 c2_tH1 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st2_L_def, st2_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 4` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tH1.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_H1_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tH1.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_H1_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: the matches of enter into state 9 *)
Theorem fagt_3_35_c2_aux_en_9_en:
  is_typed_gmor ME_TG en_L en_tL c2_H1 c2_tH1 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, en_L_def, en_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 4 = 5` by (qpat_assum `m.fE 4 IN _` mp_tac >> qpat_assum `c2_tH1.fE (m.fE 4) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 4`,`y`) >> gen_tac >> strip_tac >> simp[c2_H1_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 5 = 6` by (qpat_assum `m.fE 5 IN _` mp_tac >> qpat_assum `c2_tH1.fE (m.fE 5) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 5`,`y`) >> gen_tac >> strip_tac >> simp[c2_H1_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 6 IN _` mp_tac >> qpat_assum `c2_tH1.fE (m.fE 6) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 6`,`y`) >> gen_tac >> strip_tac >> simp[c2_H1_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: the matches of exit into state 9 *)
Theorem fagt_3_35_c2_aux_en_9_ex:
  is_typed_gmor ME_TG ex_L ex_tL c2_H1 c2_tH1 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, ex_L_def, ex_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 2 = 3` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tH1.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_H1_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 8 IN _` mp_tac >> qpat_assum `c2_tH1.fE (m.fE 8) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 8`,`y`) >> gen_tac >> strip_tac >> simp[c2_H1_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: the matches of setFlag into state 10 *)
Theorem fagt_3_35_c2_aux_en_10_sf:
  is_typed_gmor ME_TG sf_L sf_tL c2_H2 c2_tH2 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, sf_L_def, sf_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tH2.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: the matches of setTurn1 into state 10 *)
Theorem fagt_3_35_c2_aux_en_10_st1:
  is_typed_gmor ME_TG st1_L st1_tL c2_H2 c2_tH2 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st1_L_def, st1_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `F` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tH2.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: the matches of setTurn2 into state 10 *)
Theorem fagt_3_35_c2_aux_en_10_st2:
  is_typed_gmor ME_TG st2_L st2_tL c2_H2 c2_tH2 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, st2_L_def, st2_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 0 = 4` by (qpat_assum `m.fE 0 IN _` mp_tac >> qpat_assum `c2_tH2.fE (m.fE 0) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 0`,`y`) >> gen_tac >> strip_tac >> simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 1 IN _` mp_tac >> qpat_assum `c2_tH2.fE (m.fE 1) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 1`,`y`) >> gen_tac >> strip_tac >> simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: the matches of enter into state 10 *)
Theorem fagt_3_35_c2_aux_en_10_en:
  is_typed_gmor ME_TG en_L en_tL c2_H2 c2_tH2 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, en_L_def, en_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 4 = 5` by (qpat_assum `m.fE 4 IN _` mp_tac >> qpat_assum `c2_tH2.fE (m.fE 4) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 4`,`y`) >> gen_tac >> strip_tac >> simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `m.fE 5 = 6` by (qpat_assum `m.fE 5 IN _` mp_tac >> qpat_assum `c2_tH2.fE (m.fE 5) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 5`,`y`) >> gen_tac >> strip_tac >> simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 6 IN _` mp_tac >> qpat_assum `c2_tH2.fE (m.fE 6) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 6`,`y`) >> gen_tac >> strip_tac >> simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

(* aux for 3.35-c2: the matches of exit into state 10 *)
Theorem fagt_3_35_c2_aux_en_10_ex:
  is_typed_gmor ME_TG ex_L ex_tL c2_H2 c2_tH2 m ==> F
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_2_6_mor_def, fagt_2_4_def, ex_L_def, ex_tL_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `m.fE 2 = 3` by (qpat_assum `m.fE 2 IN _` mp_tac >> qpat_assum `c2_tH2.fE (m.fE 2) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 2`,`y`) >> gen_tac >> strip_tac >> simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `F` by (qpat_assum `m.fE 8 IN _` mp_tac >> qpat_assum `c2_tH2.fE (m.fE 8) = _` mp_tac >> rpt (pop_assum kall_tac) >> qspec_tac (`m.fE 8`,`y`) >> gen_tac >> strip_tac >> simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC)
QED

