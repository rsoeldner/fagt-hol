Theory agraph10_20c1c2

Ancestors agraph10_20c1c2h agraph10_20c1c2g agraph10_20c1c2f agraph10_20c1c2e agraph10_20c1c2c agraph10_20c1c1b agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2a agraph10_16c2j agraph10_16c3a agraph10_13 agraph9_23 agraph9_15c1 agraph9_12 agraph9_6u1 agraph9_6u1a agraph9_2 agraph8_8 agraph8_6 agraph8_4 algB_8 catA_1 pred_set

(* aux for 10.20-c1: case (2) for the pair addParameter, checkNewParameter *)
Theorem fagt_10_20_c1_aux_c2_one:
  !Q c1 c2. c1020_cp mm_addParameter mm_checkNewParameter Q c1 c2 ==>
    c1020_sj Q c1 c2 [mm_exchangeParameter; mm_checkNewParameter] [mm_addParameter]
Proof
  rpt gen_tac >>
  qspec_then `c1` strip_assume_tac fagt_10_20_c1_aux_seven >>
  qspec_then `c2` strip_assume_tac fagt_10_20_c1_aux_seven >>
  rpt BasicProvers.VAR_EQ_TAC >> strip_tac >>
  rename1 `c1020_cp _ _ Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)` >>
  `?g d t. Q = ((g,d),t)` by metis_tac[pairTheory.PAIR] >> BasicProvers.VAR_EQ_TAC >>
  `c1016_lcp mm_addParameter mm_checkNewParameter ((g,d),t) o1 o2` by
    (rewrite_tac[c1016_lcp_def] >> fs[c1020_cp_def] >> metis_tac[]) >>
  qpat_x_assum `c1020_cp _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[c1020_cp_def, mm_addParameter_def, mm_checkNewParameter_def, fagt_10_13_def]) >>
  `((g,d),t) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by metis_tac[fagt_10_20_c1_aux_legs] >>
  qpat_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ o1 _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_c2_mrd o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [fagt_9_2_def]) >>
  rename1 `SND o1 = (\s x. if x IN mm_T.carrier s then dv1 x else ARB)` >>
  qpat_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ o2 _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_c2_mrd o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [fagt_9_2_def]) >>
  rename1 `SND o2 = (\s x. if x IN mm_T.carrier s then dv2 x else ARB)` >>
  qspecl_then [`g`,`d`,`t`,`o1`,`o2`,`dv1`,`dv2`] mp_tac fagt_10_20_c1_aux_c2_ovl >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`c`,`h1`,`h2`,`h3`,`h4`] strip_assume_tac) >>
  `is_attr_graph mm_sig mm_SD g d /\ is_egmor g mm_TG (FST t) /\ g.VD = BIGUNION (IMAGE d.carrier mm_SD) /\
   (!s x. s IN mm_SD /\ x IN d.carrier s ==> (FST t).fVD x = s)` by
    (drule fagt_10_20_c1_aux_c2_tyd >> strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `c1020b_vals d c (dv2 mm_vn) (dv1 mm_vn) (dv1 mm_n1) (dv2 mm_vp) (dv2 mm_vk) (dv1 mm_vp) (dv1 mm_vk)` by
    (qspecl_then [`d`,`dv1`] mp_tac fagt_10_20_c1_aux_c2_val >>
     qspecl_then [`d`,`dv2`] mp_tac fagt_10_20_c1_aux_c2_val >>
     rewrite_tac[c1020b_vals_def] >> asm_rewrite_tac[] >> rpt strip_tac >>
     asm_rewrite_tac[] >> rewrite_tac[IN_DISJOINT] >> metis_tac[]) >>
  qspecl_then [`d`,`c`,`dv2 mm_vn`,`dv1 mm_vn`,`dv1 mm_n1`,`dv2 mm_vp`,`dv2 mm_vk`,`dv1 mm_vp`,`dv1 mm_vk`,`dv1`,`dv2`,
    `(c1020b_m d g.VD {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14} h1 h2 h3 h4)`,
    `((g,d),t)`,`o1`,`D1`,`k1`,`f1`,`P1`,`n1`,`g1`,`o2`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`]
    match_mp_tac fagt_10_20_c1_aux_c2_con >>
  (rpt conj_tac >> TRY (first_assum ACCEPT_TAC ORELSE REFL_TAC)
  >- (match_mp_tac fagt_10_20_c1_aux_c2_miso >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      irule fagt_10_20_c1_aux_c2_okQ >> first_assum ACCEPT_TAC) >>
  rewrite_tac[fagt_10_20_c1_aux_xcomp, pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ] >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac)
  >- (match_mp_tac fagt_10_20_c1_aux_c2_mtc >> rpt BasicProvers.VAR_EQ_TAC >> asm_rewrite_tac[] >>
      rpt (qpat_x_assum `c1020b_rd _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
      simp[mm_addParameter_L_def, mm_addParameter_F_def, fagt_9_15_c1_aux_gr, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM])
  >- (match_mp_tac fagt_10_20_c1_aux_c2_mtc >> rpt BasicProvers.VAR_EQ_TAC >> asm_rewrite_tac[] >>
      rpt (qpat_x_assum `c1020b_rd _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
      rpt (qpat_x_assum `!x. x IN mm_checkNewParameter_L._ ==> _` mp_tac) >>
      simp[mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM]))
QED

(* aux for 10.20-c1: the critical pairs of 10.20-c1 are symmetric in the two steps *)
Theorem fagt_10_20_c1_aux_c2_cpsym:
  !p1 p2 Q c1 c2. c1020_cp p1 p2 Q c1 c2 ==> c1020_cp p2 p1 Q c2 c1
Proof
  rpt gen_tac >> PairCases_on `p1` >> PairCases_on `p2` >>
  qspec_then `c1` strip_assume_tac fagt_10_20_c1_aux_seven >>
  qspec_then `c2` strip_assume_tac fagt_10_20_c1_aux_seven >>
  asm_rewrite_tac[c1020_cp_def, fagt_10_13_def] >> strip_tac >> asm_rewrite_tac[] >> rpt conj_tac
  >- (qpat_x_assum `~attr_par_indep _ _ _ _ _ _ _ _ _` mp_tac >> simp[fagt_9_12_def] >> metis_tac[])
  >- (qpat_x_assum `_ IN agE2p _ _ _ _` mp_tac >> simp[agE2p_def, f923_jsurj_def] >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 10.20-c1: case (2): exchangeParameter and checkNewParameter after addParameter meet addParameter after checkNewParameter *)
Theorem fagt_10_20_c1_aux_c2:
  c1020_c2
Proof
  rewrite_tac[c1020_c2_def] >> rpt strip_tac
  >- (irule fagt_10_20_c1_aux_c2_one >> first_assum ACCEPT_TAC) >>
  irule fagt_10_20_c1_aux_sjsym >> irule fagt_10_20_c1_aux_c2_one >>
  irule fagt_10_20_c1_aux_c2_cpsym >> first_assum ACCEPT_TAC
QED
