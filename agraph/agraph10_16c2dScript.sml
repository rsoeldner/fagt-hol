Theory agraph10_16c2d

Ancestors agraph10_16c2a agraph9_13c2 agraph10_13 agraph9_12 agraph9_2 agraph9_6u1 agraph9_6u1a agraph8_1 pred_set pair

(* aux for 10.16-c2: an inclusion maps a set onto itself *)
Theorem fagt_10_16_c2_aux_imid:
  !s. IMAGE (\v. if v IN s then v else ARB) s = s
Proof
  rw[EXTENSION] >> metis_tac[]
QED

(* aux for 10.16-c2: two productions have no critical pair if on each kind of item one left-hand side is empty or both delete nothing *)
Theorem fagt_10_16_c2_aux_zero:
  !A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2.
    (GL1.VG = {} \/ GL2.VG = {} \/
     GL1.VG = IMAGE (FST l1).fVG GK1.VG /\ GL2.VG = IMAGE (FST l2).fVG GK2.VG) /\
    (GL1.EG = {} \/ GL2.EG = {} \/
     GL1.EG = IMAGE (FST l1).fEG GK1.EG /\ GL2.EG = IMAGE (FST l2).fEG GK2.EG) /\
    (GL1.ENA = {} \/ GL2.ENA = {} \/
     GL1.ENA = IMAGE (FST l1).fENA GK1.ENA /\ GL2.ENA = IMAGE (FST l2).fENA GK2.ENA) /\
    (GL1.EEA = {} \/ GL2.EEA = {} \/
     GL1.EEA = IMAGE (FST l1).fEEA GK1.EEA /\ GL2.EEA = IMAGE (FST l2).fEEA GK2.EEA) ==>
    c1016_cpn (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2) 0
Proof
  rpt gen_tac >> disch_tac >>
  simp[c1016_cpn_def, c1016_lcp_def, fagt_10_13_def] >> rpt gen_tac >>
  CCONTR_TAC >> pop_assum (strip_assume_tac o SIMP_RULE bool_ss []) >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  qpat_x_assum `~attr_par_indep _ _ _ _ _ _ _ _ _` mp_tac >> simp[] >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`A1`,`GL1`,`tL1`,`GK1`,`tK1`,`GR1`,`tR1`,`l1`,`r1`,
                `A2`,`GL2`,`tL2`,`GK2`,`tK2`,`GR2`,`tR2`,`l2`,`r2`,`K0`,`a1`,`D1`,`k1`,`f1`,`P1`,`n1`,`g1`,
                `a2`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`] mp_tac (CONJUNCT1 fagt_9_13_c2) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
  rw[SUBSET_DEF] >> gvs[] >> metis_tac[]
QED

(* aux for 10.16-c2: addMethod, addClass and the pair addParameter, exchangeParameter have no critical pairs *)
Theorem fagt_10_16_c2_aux_zeros:
  (!p. p IN mm_P ==>
       c1016_cpn mm_addMethod p 0 /\ c1016_cpn p mm_addMethod 0 /\
       c1016_cpn mm_addClass p 0 /\ c1016_cpn p mm_addClass 0) /\
  c1016_cpn mm_addParameter mm_exchangeParameter 0 /\
  c1016_cpn mm_exchangeParameter mm_addParameter 0
Proof
  rw[mm_P_def] >>
  simp[mm_addMethod_def, mm_addClass_def, mm_addParameter_def, mm_exchangeParameter_def,
       mm_checkNewParameter_def] >>
  irule fagt_10_16_c2_aux_zero >>
  simp[mm_addMethod_L_def, mm_addClass_L_def, mm_addParameter_L_def, mm_exchangeParameter_L_def,
       mm_checkNewParameter_L_def, mm_addMethod_K_def, mm_addClass_K_def, mm_addParameter_K_def,
       mm_exchangeParameter_K_def, mm_checkNewParameter_K_def, mm_addMethod_k_def,
       mm_addClass_k_def, mm_addParameter_k_def, mm_exchangeParameter_k_def,
       mm_checkNewParameter_k_def, mm_inc_def, egmor_id_def, fagt_10_16_c2_aux_imid] >>
  simp[mm_addMethod_F_def, mm_addClass_F_def, mm_addParameter_F_def, mm_exchangeParameter_F_def,
       mm_checkNewParameter_F_def, mm_gr_def, fagt_10_16_c2_aux_imid]
QED
