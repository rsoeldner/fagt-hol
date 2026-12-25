Theory agraph10_20c1c2g

Ancestors agraph8_5c2 agraph10_20c1c2f agraph10_20c1c2e agraph10_20c1c2d agraph10_20c1c2c agraph10_20c1c2a agraph10_20c1c1b agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2f agraph10_16c2b agraph10_16c2a agraph10_16c2j agraph10_13 agraph9_23 agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_8 catA_1 pred_set

(* aux for 10.20-c1: a morphism out of a graph over the terms is given on the data by one map dv *)
Theorem fagt_10_20_c1_aux_c2_mrd:
  !L tL g d t m.
    (((L,mm_T),tL),(m,((g,d),t))) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((L,mm_T),tL) ((g,d),t) ==>
    ?dv. is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
         SND m = (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
         is_egmor L g (FST m) /\ L.VD = BIGUNION (IMAGE mm_T.carrier mm_SD) /\
         (!s x. s IN mm_SD /\ x IN mm_T.carrier s ==> (FST m).fVD x = dv x)
Proof
  rpt strip_tac >> drule fagt_10_16_c2_aux_b_mor >> strip_tac >>
  `f = m` by fs[] >> BasicProvers.VAR_EQ_TAC >>
  qpat_x_assum `is_hom mm_sig mm_T d _` (fn th => assume_tac th >>
    strip_assume_tac (MATCH_MP fagt_10_20_c1_aux_c2_dv th)) >>
  qexists_tac `dv` >> fs[fagt_8_4_def] >> first_assum ACCEPT_TAC
QED

(* aux for 10.20-c1: the values of the terms lie in the carriers *)
Theorem fagt_10_20_c1_aux_c2_val:
  !d dv. is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) ==>
    is_alg mm_sig d /\ dv mm_vn IN d.carrier (MM_sort DS_nat) /\ dv mm_n1 IN d.carrier (MM_sort DS_nat) /\
    dv mm_vp IN d.carrier (MM_sort DS_string) /\ dv mm_vk IN d.carrier (MM_sort DS_pDK)
Proof
  rpt gen_tac >> strip_tac >>
  `!s y. y IN mm_T.carrier s ==> dv y IN d.carrier s` by
    (qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o BETA_RULE o REWRITE_RULE[fagt_B_8_def]) >> metis_tac[]) >>
  metis_tac[fagt_9_6_u1_aux_terms, fagt_B_8_def]
QED

(* aux for 10.20-c1: a match into the graph g is the match into the join graph followed by the item maps *)
Theorem fagt_10_20_c1_aux_c2_mtc:
  !L g d V E NA EA f1 f2 f3 f4 m f dv G'.
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    SND m = (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    is_egmor L g (FST m) /\ L.VD = BIGUNION (IMAGE mm_T.carrier mm_SD) /\
    g.VD = BIGUNION (IMAGE d.carrier mm_SD) /\
    (!s x. s IN mm_SD /\ x IN mm_T.carrier s ==> (FST m).fVD x = dv x) /\
    (!x. x IN L.VG ==> f x IN V /\ f1 (f x) = (FST m).fVG x) /\
    (!x. x IN L.EG ==> f x IN E /\ f2 (f x) = (FST m).fEG x) /\
    (!x. x IN L.ENA ==> f x IN NA /\ f3 (f x) = (FST m).fENA x) /\
    (!x. x IN L.EEA ==> f x IN EA /\ f4 (f x) = (FST m).fEEA x) ==>
    (AGraphs mm_sig mm_SD).comp (L,mm_T) G' (g,d) (c1020b_m d g.VD V E NA EA f1 f2 f3 f4)
      (c1016k_mor mm_T L f dv) = m
Proof
  rpt strip_tac >>
  `!s y. y IN mm_T.carrier s ==> dv y IN d.carrier s` by
    (qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o BETA_RULE o REWRITE_RULE[fagt_B_8_def]) >> metis_tac[]) >>
  `!y. y IN L.VD ==> dv y IN g.VD /\ (FST m).fVD y = dv y` by
    (asm_rewrite_tac[] >> simp_tac (srw_ss()) [PULL_EXISTS] >> metis_tac[]) >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE[fagt_8_1_egmor_def]) >>
  qpat_x_assum `L.VD = _` kall_tac >> qpat_x_assum `g.VD = _` kall_tac >>
  Cases_on `m` >> rewrite_tac[fagt_8_6_def, c1016k_mor_def, c1020b_m_def] >>
  full_simp_tac std_ss [] >>
  simp_tac (srw_ss()) [egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  rpt conj_tac >> rpt gen_tac >> COND_CASES_TAC >> res_tac >> asm_simp_tac std_ss []
QED

(* aux for 10.20-c1: the overlap of a critical pair of case (2), read on its items *)
Theorem fagt_10_20_c1_aux_c2_ovl:
  !g d t o1 o2 dv1 dv2.
    c1016_lcp mm_addParameter mm_checkNewParameter ((g,d),t) o1 o2 /\
    (!s x. s IN mm_SD /\ x IN mm_T.carrier s ==> (FST o1).fVD x = dv1 x) /\
    (!s x. s IN mm_SD /\ x IN mm_T.carrier s ==> (FST o2).fVD x = dv2 x) ==>
    ?c f1 f2 f3 f4.
      (c = MM_it 2 \/ c = MM_it 16) /\ dv2 mm_n1 = dv1 mm_vn /\
      c1020b_rd g (FST t) (c1020b_F c (dv2 mm_vn) (dv1 mm_vn) (dv1 mm_n1) (dv2 mm_vp) (dv2 mm_vk) (dv1 mm_vp) (dv1 mm_vk))
        c1020b_ty {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8}
        {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14} f1 f2 f3 f4 /\
      f1 (MM_it 1) = (FST o1).fVG (MM_it 1) /\ f1 c = (FST o1).fVG (MM_it 2) /\
      f3 (MM_it 13) = (FST o1).fENA (MM_it 4) /\
      (!x. x IN mm_checkNewParameter_L.VG ==> f1 x = (FST o2).fVG x) /\
      (!x. x IN mm_checkNewParameter_L.EG ==> f2 x = (FST o2).fEG x) /\
      (!x. x IN mm_checkNewParameter_L.ENA ==> f3 x = (FST o2).fENA x) /\
      (!x. x IN mm_checkNewParameter_L.EEA ==> f4 x = (FST o2).fEEA x)
Proof
  rpt strip_tac >> drule fagt_10_16_c2_aux_fcpl >> strip_tac >>
  drule fagt_10_16_c2_aux_f413 >> strip_tac >>
  drule fagt_10_16_c2_aux_fit >> strip_tac >>
  drule fagt_10_16_c2_aux_fty >> strip_tac >>
  `FST (FST (SND mm_checkNewParameter)) = mm_checkNewParameter_L /\
   FST (SND (FST (SND mm_checkNewParameter))) = FST (mm_ty mm_T mm_checkNewParameter_typ mm_checkNewParameter_L) /\
   FST (FST (SND mm_addParameter)) = mm_addParameter_L /\
   mm_checkNewParameter_L.EEA = {MM_it 14} /\ mm_fn mm_checkNewParameter_typ (MM_it 14) = MM_eea T_order` by
    (rpt (pop_assum kall_tac) >>
     simp[mm_checkNewParameter_def, mm_addParameter_def, mm_checkNewParameter_tL_def] >>
     simp[mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr,
          mm_checkNewParameter_typ_def, mm_fn_def]) >>
  `(FST t).fEEA ((FST o2).fEEA (MM_it 14)) = MM_eea T_order` by
    (qpat_x_assum `egmor_comp (FST (FST (SND mm_checkNewParameter))) _ _ = _` mp_tac >>
     asm_rewrite_tac[] >> disch_then (strip_assume_tac o MATCH_MP fagt_10_16_c2_aux_fti) >>
     first_x_assum (qspec_then `MM_it 14` mp_tac) >> asm_rewrite_tac[] >> simp[]) >>
  qpat_x_assum `c1016_lcp _ _ _ _ _` kall_tac >>
  rpt (qpat_x_assum `egmor_comp _ _ _ = _` kall_tac) >>
  qpat_x_assum `f923_jsurj _ _ _ _ _` kall_tac >> qpat_x_assum `f923_jsurj _ _ _ _ _` kall_tac >>
  rpt BasicProvers.VAR_EQ_TAC >> full_simp_tac std_ss [] >>
  `MM_sort DS_nat IN mm_SD /\ MM_sort DS_string IN mm_SD /\ MM_sort DS_pDK IN mm_SD` by
    simp[mm_SD_def, dsig_SD_def] >>
  strip_assume_tac fagt_9_6_u1_aux_terms >>
  `f1.fVD mm_vn = dv1 mm_vn /\ f2.fVD mm_n1 = dv2 mm_n1 /\ f2.fVD mm_vp = dv2 mm_vp /\
   f2.fVD mm_vk = dv2 mm_vk` by metis_tac[] >>
  rpt (qpat_x_assum `!s x. s IN mm_SD /\ _ ==> _` kall_tac) >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE[fagt_8_1_egmor_def])) >>
  rpt (qpat_x_assum `!v. v NOTIN _ ==> _` kall_tac) >>
  rpt (qpat_x_assum `!v. v IN _.VD ==> _` kall_tac) >>
  qpat_x_assum `c1016_sim _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [c1016_sim_def, c16f_Q_def,
    c16f_K_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr]) >>
  TRY (qexistsl_tac [`MM_it 2`,`bV`,`bE`,`bA`,`bB`] >>
  fs[c16f_o1_def, c16f_o2_def, c16f_mor_def, mm_addParameter_L_def, mm_checkNewParameter_L_def,
     mm_addParameter_F_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr, DISJ_IMP_THM, FORALL_AND_THM,
     mm_addParameter_typ_def, mm_checkNewParameter_typ_def, mm_fn_def, c1020b_rd_def, c1020b_F_def,
     c1020b_ty_def] >>
  gvs[] >> NO_TAC) >>
  qexistsl_tac [`MM_it 16`,`bV`,`bE`,`bA`,`bB`] >>
  fs[c16f_o1_def, c16f_o2_def, c16f_mor_def, mm_addParameter_L_def, mm_checkNewParameter_L_def,
     mm_addParameter_F_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr, DISJ_IMP_THM, FORALL_AND_THM,
     mm_addParameter_typ_def, mm_checkNewParameter_typ_def, mm_fn_def, c1020b_rd_def, c1020b_F_def,
     c1020b_ty_def] >>
  gvs[]
QED
