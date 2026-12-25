Theory agraph10_20c1c1

Ancestors agraph10_20c1c1d agraph10_20c1c1c agraph10_20c1c1b agraph10_20c1c1a agraph10_20c1c2a agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2e agraph10_16c2a agraph10_16c2j agraph10_13 agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_8 catA_1 pred_set

(* aux for 10.20-c1: the context D maps into all later contexts, and the inclusions commute *)
Theorem fagt_10_20_c1_aux_c1_inc:
  !d c2 a b e p1 q1 p2 q2.
    is_alg mm_sig d /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1;
      MM_it 2; c2; MM_it 4},{MM_it 6; MM_it 8},{MM_it 13; MM_it 14},{MM_it 17})) IN (AGraphs_ATG mm_sig
      mm_SD I mm_TG).hom (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {}
      {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4} {MM_it 6;
      MM_it 8} {MM_it 13; MM_it 14} {MM_it 17}) /\
    (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1;
      MM_it 2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14;
      MM_it 15; MM_it 16},{})) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c1020a_ob d (c1020a_F c2 a b e p1
      q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {} {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2)
      c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it 6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12;
      MM_it 13; MM_it 14; MM_it 15; MM_it 16} {}) /\
    (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1;
      MM_it 2; c2; MM_it 5},{MM_it 7; MM_it 9},{MM_it 15; MM_it 16},{MM_it 18})) IN (AGraphs_ATG mm_sig
      mm_SD I mm_TG).hom (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {}
      {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 5} {MM_it 7;
      MM_it 9} {MM_it 15; MM_it 16} {MM_it 18}) /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1;
      MM_it 2; c2} {} {} {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2;
      MM_it 4} {MM_it 6; MM_it 8} {MM_it 13; MM_it 14} {MM_it 17}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2
      q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4} {MM_it 6; MM_it 8} {MM_it 11; MM_it 13; MM_it 14} {MM_it
      17}) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 4},{MM_it 6;
      MM_it 8},{MM_it 13; MM_it 14},{MM_it 17}) ({MM_it 1; MM_it 2; c2; MM_it 4},{MM_it 6; MM_it 8},{MM_it
      11; MM_it 13; MM_it 14},{MM_it 17})) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1;
      MM_it 2; c2},{},{},{}) ({MM_it 1; MM_it 2; c2; MM_it 4},{MM_it 6; MM_it 8},{MM_it 13; MM_it 14},{MM_it
      17})) = (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{})
      ({MM_it 1; MM_it 2; c2; MM_it 4},{MM_it 6; MM_it 8},{MM_it 11; MM_it 13; MM_it 14},{MM_it 17})) /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1;
      MM_it 2; c2} {} {} {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2;
      MM_it 5} {MM_it 7; MM_it 9} {MM_it 15; MM_it 16} {MM_it 18}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2
      q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 5} {MM_it 7; MM_it 9} {MM_it 11; MM_it 15; MM_it 16} {MM_it
      18}) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 5},{MM_it 7;
      MM_it 9},{MM_it 15; MM_it 16},{MM_it 18}) ({MM_it 1; MM_it 2; c2; MM_it 5},{MM_it 7; MM_it 9},{MM_it
      11; MM_it 15; MM_it 16},{MM_it 18})) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1;
      MM_it 2; c2},{},{},{}) ({MM_it 1; MM_it 2; c2; MM_it 5},{MM_it 7; MM_it 9},{MM_it 15; MM_it 16},{MM_it
      18})) = (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{})
      ({MM_it 1; MM_it 2; c2; MM_it 5},{MM_it 7; MM_it 9},{MM_it 11; MM_it 15; MM_it 16},{MM_it 18})) /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1;
      MM_it 2; c2} {} {} {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2;
      MM_it 4} {MM_it 6; MM_it 8} {MM_it 13; MM_it 14} {MM_it 17}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2
      q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it 6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12;
      MM_it 13; MM_it 14; MM_it 15; MM_it 16} {MM_it 17; MM_it 20}) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2
      q2) c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 4},{MM_it 6; MM_it 8},{MM_it 13; MM_it 14},{MM_it 17})
      ({MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13;
      MM_it 14; MM_it 15; MM_it 16},{MM_it 17; MM_it 20})) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2)
      c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1; MM_it 2; c2; MM_it 4},{MM_it 6; MM_it 8},{MM_it
      13; MM_it 14},{MM_it 17})) = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp (c1020a_ob d (c1020a_F c2 a b e
      p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {} {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2)
      c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it 6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12;
      MM_it 13; MM_it 14; MM_it 15; MM_it 16} {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty
      {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it 6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13;
      MM_it 14; MM_it 15; MM_it 16} {MM_it 17; MM_it 20}) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2)
      c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12;
      MM_it 13; MM_it 14; MM_it 15; MM_it 16},{}) ({MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it
      7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16},{MM_it 17; MM_it 20}))
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1;
      MM_it 2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14;
      MM_it 15; MM_it 16},{})) /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1;
      MM_it 2; c2} {} {} {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2;
      MM_it 4; MM_it 5} {MM_it 6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it
      16} {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it
      5} {MM_it 6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16} {MM_it 18;
      MM_it 19}) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 4;
      MM_it 5},{MM_it 6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16},{})
      ({MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13;
      MM_it 14; MM_it 15; MM_it 16},{MM_it 18; MM_it 19})) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2)
      c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it
      7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16},{})) = (AGraphs_ATG mm_sig
      mm_SD I mm_TG).comp (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {}
      {} {}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 5} {MM_it
      7; MM_it 9} {MM_it 15; MM_it 16} {MM_it 18}) (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty
      {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it 6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13;
      MM_it 14; MM_it 15; MM_it 16} {MM_it 18; MM_it 19}) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2)
      c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 5},{MM_it 7; MM_it 9},{MM_it 15; MM_it 16},{MM_it 18}) ({MM_it
      1; MM_it 2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14;
      MM_it 15; MM_it 16},{MM_it 18; MM_it 19})) (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty
      ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1; MM_it 2; c2; MM_it 5},{MM_it 7; MM_it 9},{MM_it 15; MM_it
      16},{MM_it 18}))
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_10_20_c1_aux_c1_okD >> drule fagt_10_20_c1_aux_c1_okE3 >>
  drule fagt_10_20_c1_aux_c1_okE4 >> drule fagt_10_20_c1_aux_c1_okE5 >> rpt strip_tac
  >- (irule fagt_10_20_c1_aux_c1_inhom >> asm_rewrite_tac[] >> simp[])
  >- (irule fagt_10_20_c1_aux_c1_inhom >> asm_rewrite_tac[] >> simp[])
  >- (irule fagt_10_20_c1_aux_c1_inhom >> asm_rewrite_tac[] >> simp[])
  >- (irule fagt_10_20_c1_aux_c1_incomp >> simp[])
  >- (irule fagt_10_20_c1_aux_c1_incomp >> simp[])
  >- (irule EQ_TRANS >> irule_at Any fagt_10_20_c1_aux_c1_incomp >>
      irule_at Any EQ_SYM >> irule_at Any fagt_10_20_c1_aux_c1_incomp >> simp[])
  >> irule EQ_TRANS >> irule_at Any fagt_10_20_c1_aux_c1_incomp >>
  irule_at Any EQ_SYM >> irule_at Any fagt_10_20_c1_aux_c1_incomp >> simp[]
QED

(* aux for 10.20-c1: a match into Q is the match into Q' followed by the map of items *)
Theorem fagt_10_20_c1_aux_c1_mtc:
  !d o1 u v x dv f h G' G.
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    c1020a_mt o1 u v x dv /\
    (FST h).fVG (f (MM_it 1)) = u /\ (FST h).fVG (f (MM_it 2)) = v /\ (FST h).fENA (f (MM_it 4)) = x /\
    (FST h).fVD = (\y. if y IN BIGUNION (IMAGE d.carrier mm_SD) then y else ARB) /\
    SND h = (\s y. if y IN d.carrier s then y else ARB) ==>
    (AGraphs mm_sig mm_SD).comp (mm_addParameter_L,mm_T) G' G h (c1016k_mor mm_T mm_addParameter_L f dv) = o1
Proof
  rpt strip_tac >>
  `!s y. y IN mm_T.carrier s ==> dv y IN d.carrier s` by
    (qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o BETA_RULE o REWRITE_RULE[fagt_B_8_def]) >> metis_tac[]) >>
  `!y. y IN BIGUNION (IMAGE mm_T.carrier mm_SD) ==> dv y IN BIGUNION (IMAGE d.carrier mm_SD)` by
    (simp_tac (srw_ss()) [PULL_EXISTS] >> metis_tac[]) >>
  `mm_addParameter_L.VG = {MM_it 1; MM_it 2} /\ mm_addParameter_L.ENA = {MM_it 4} /\
   mm_addParameter_L.EG = {} /\ mm_addParameter_L.EEA = {} /\
   mm_addParameter_L.VD = BIGUNION (IMAGE mm_T.carrier mm_SD)` by
    (rpt (pop_assum kall_tac) >> simp[mm_addParameter_L_def, mm_addParameter_F_def, mm_gr_def]) >>
  qpat_x_assum `c1020a_mt _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[c1020a_mt_def]) >>
  qabbrev_tac `vt = BIGUNION (IMAGE mm_T.carrier mm_SD)` >> qpat_x_assum `Abbrev (vt = _)` kall_tac >>
  qabbrev_tac `vd = BIGUNION (IMAGE d.carrier mm_SD)` >> qpat_x_assum `Abbrev (vd = _)` kall_tac >>
  Cases_on `o1` >> fs[] >>
  simp[fagt_8_6_def, c1016k_mor_def, egmor_comp_def, FUN_EQ_THM] >>
  rpt conj_tac >> rpt gen_tac >> rw[] >> fs[]
QED

(* aux for 10.20-c1: the values of the terms lie in the carriers *)
Theorem fagt_10_20_c1_aux_c1_val:
  !d dv. is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) ==>
    is_alg mm_sig d /\ dv mm_vn IN d.carrier (MM_sort DS_nat) /\ dv mm_n1 IN d.carrier (MM_sort DS_nat) /\
    dv mm_vp IN d.carrier (MM_sort DS_string) /\ dv mm_vk IN d.carrier (MM_sort DS_pDK)
Proof
  rpt gen_tac >> strip_tac >>
  `!s y. y IN mm_T.carrier s ==> dv y IN d.carrier s` by
    (qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o BETA_RULE o REWRITE_RULE[fagt_B_8_def]) >> metis_tac[]) >>
  metis_tac[fagt_9_6_u1_aux_terms, fagt_B_8_def]
QED

(* aux for 10.20-c1: the overlap of a critical pair of case (1), with the values of both matches *)
Theorem fagt_10_20_c1_aux_c1_ovl:
  !Q c1 c2.
    c1020_cp mm_addParameter mm_addParameter Q c1 c2 ==>
    ?G d t u v w x dv1 dv2.
      Q = ((G,d),t) /\ Q IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
      is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv1 x else ARB) /\
      is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv2 x else ARB) /\
      c1020a_mt (FST c1) u v x dv1 /\ c1020a_mt (FST c2) u w x dv2 /\ dv2 mm_vn = dv1 mm_vn /\
      c1020a_rd G (FST t) (u,v,w,x) (dv1 mm_vn)
Proof
  rpt gen_tac >> strip_tac >>
  `?o1 D1 k1 f1 P1 n1 g1. c1 = (o1,D1,k1,f1,P1,n1,g1)` by metis_tac[fagt_10_20_c1_aux_seven] >>
  `?o2 D2 k2 f2 P2 n2 g2. c2 = (o2,D2,k2,f2,P2,n2,g2)` by metis_tac[fagt_10_20_c1_aux_seven] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `c1016_lcp mm_addParameter mm_addParameter Q o1 o2` by
    (rewrite_tac[c1016_lcp_def] >> fs[c1020_cp_def] >> metis_tac[]) >>
  drule fagt_10_16_c2_aux_pAA_ov >> strip_tac >>
  qpat_x_assum `c1020_cp _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[c1020_cp_def, mm_addParameter_def, fagt_10_13_def]) >>
  qpat_x_assum `Q = _` SUBST_ALL_TAC >>
  `((G,D),t) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by metis_tac[fagt_10_20_c1_aux_legs] >>
  `(((mm_addParameter_L,mm_T),mm_addParameter_tL),(o1,((G,D),t))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) ((G,D),t) /\
   (((mm_addParameter_L,mm_T),mm_addParameter_tL),(o2,((G,D),t))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) ((G,D),t)` by
    (rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_9_2_def])) >> asm_rewrite_tac[]) >>
  qspecl_then [`o1`,`G`,`D`,`t`] mp_tac fagt_10_20_c1_aux_c1_mt >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then (qx_choose_then `dv1` strip_assume_tac) >>
  qspecl_then [`o2`,`G`,`D`,`t`] mp_tac fagt_10_20_c1_aux_c1_mt >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then (qx_choose_then `dv2` strip_assume_tac) >>
  qspecl_then [`o1`,`G`,`D`,`t`] mp_tac fagt_10_16_c2_aux_pAA_match >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`o2`,`G`,`D`,`t`] mp_tac fagt_10_16_c2_aux_pAA_match >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qexistsl_tac [`G`,`D`,`t`,`u`,`v`,`w`,`x`,`dv1`,`dv2`] >>
  asm_rewrite_tac[pairTheory.FST, c1020a_rd_def] >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
  gvs[]
QED

(* aux for 10.20-c1: case (1): both orders of the two parameters are joined by one exchangeParameter *)
Theorem fagt_10_20_c1_aux_c1:
  c1020_c1
Proof
  rewrite_tac[c1020_c1_def] >> rpt gen_tac >> strip_tac >>
  drule fagt_10_20_c1_aux_c1_ovl >> strip_tac >>
  `?o1 D1 k1 f1 P1 n1 g1. c1 = (o1,D1,k1,f1,P1,n1,g1)` by metis_tac[fagt_10_20_c1_aux_seven] >>
  `?o2 D2 k2 f2 P2 n2 g2. c2 = (o2,D2,k2,f2,P2,n2,g2)` by metis_tac[fagt_10_20_c1_aux_seven] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  RULE_ASSUM_TAC (REWRITE_RULE[pairTheory.FST]) >>
  qpat_x_assum `c1020_cp _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[c1020_cp_def, mm_addParameter_def, fagt_10_13_def]) >>
  imp_res_tac fagt_10_20_c1_aux_c1_val >>
  `dv2 mm_n1 = dv1 mm_n1` by metis_tac[fagt_10_20_c1_aux_c2_n1] >>
  `?dv3. is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv3 x else ARB) /\
         dv3 mm_vn = dv1 mm_n1 /\ dv3 mm_vp = dv2 mm_vp /\ dv3 mm_vk = dv2 mm_vk` by
    (qspecl_then [`d`,`dv1`,`dv1 mm_n1`,`dv1 mm_n1`,`dv1 mm_n1`,`dv2 mm_vp`,`dv2 mm_vk`] mp_tac fagt_10_20_c1_aux_c2_asg >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     qexists_tac `dv'` >> asm_rewrite_tac[]) >>
  `?dv5. is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv5 x else ARB) /\
         dv5 mm_vn = dv1 mm_n1 /\ dv5 mm_vp = dv1 mm_vp /\ dv5 mm_vk = dv1 mm_vk` by
    (qspecl_then [`d`,`dv1`,`dv1 mm_n1`,`dv1 mm_n1`,`dv1 mm_n1`,`dv1 mm_vp`,`dv1 mm_vk`] mp_tac fagt_10_20_c1_aux_c2_asg >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     qexists_tac `dv'` >> asm_rewrite_tac[]) >>
  `dv5 mm_n1 = dv3 mm_n1` by metis_tac[fagt_10_20_c1_aux_c2_n1] >>
  `dv3 mm_n1 IN d.carrier (MM_sort DS_nat)` by metis_tac[fagt_10_20_c1_aux_c1_val] >>
  `?dv4. is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv4 x else ARB) /\
         dv4 mm_vx = dv1 mm_n1 /\ dv4 mm_vy = dv3 mm_n1` by
    (qspecl_then [`d`,`dv1`,`dv1 mm_n1`,`dv1 mm_n1`,`dv3 mm_n1`,`dv1 mm_vp`,`dv1 mm_vk`] mp_tac fagt_10_20_c1_aux_c2_asg >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     qexists_tac `dv'` >> asm_rewrite_tac[]) >>
  `!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)` by
    (drule fagt_10_20_c1_aux_c1_tyd >> rpt strip_tac >> rewrite_tac[IN_DISJOINT] >> metis_tac[]) >>
  `?cc. c1020a_vals d cc (dv1 mm_vn) (dv1 mm_n1) (dv3 mm_n1) (dv1 mm_vp) (dv1 mm_vk) (dv2 mm_vp) (dv2 mm_vk) /\
        (MM_it 2 = cc <=> v = w)` by
    (Cases_on `v = w` >| [qexists_tac `MM_it 2`, qexists_tac `MM_it 3`] >>
     asm_rewrite_tac[c1020a_vals_def] >> simp[]) >>
  `iso (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1020a_ob d (c1020a_F cc (dv1 mm_vn) (dv1 mm_n1) (dv3 mm_n1) (dv1 mm_vp) (dv1 mm_vk) (dv2 mm_vp) (dv2 mm_vk))
        c1020a_ty {MM_it 1; MM_it 2; cc} {} {MM_it 10} {}) ((G,d),t)
     ((c1020a_ob d (c1020a_F cc (dv1 mm_vn) (dv1 mm_n1) (dv3 mm_n1) (dv1 mm_vp) (dv1 mm_vk) (dv2 mm_vp) (dv2 mm_vk))
        c1020a_ty {MM_it 1; MM_it 2; cc} {} {MM_it 10} {}),
      (c1020a_mp d (MM_it 1,MM_it 2,cc,MM_it 10) (u,v,w,x), ((G,d),t)))` by
    (qspecl_then [`d`,`cc`,`dv1 mm_vn`,`dv1 mm_n1`,`dv3 mm_n1`,`dv1 mm_vp`,`dv1 mm_vk`,`dv2 mm_vp`,`dv2 mm_vk`] mp_tac fagt_10_20_c1_aux_c1_rdQ >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_x_assum `c1020a_ob _ _ _ _ _ _ _ = _` SUBST1_TAC >>
     irule fagt_10_20_c1_aux_c1_mpiso >> asm_rewrite_tac[] >>
     qexists_tac `dv1 mm_vn` >> asm_rewrite_tac[]) >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((mm_addParameter_L,mm_T),mm_addParameter_tL) (c1020a_ob d
     (c1020a_F cc (dv1 mm_vn) (dv1 mm_n1) (dv3 mm_n1) (dv1 mm_vp) (dv1 mm_vk) (dv2 mm_vp) (dv2 mm_vk))
     c1020a_ty {MM_it 1; MM_it 2; cc} {} {MM_it 10} {}) ((G,d),t) ((c1020a_ob d (c1020a_F cc (dv1 mm_vn) (dv1
     mm_n1) (dv3 mm_n1) (dv1 mm_vp) (dv1 mm_vk) (dv2 mm_vp) (dv2 mm_vk)) c1020a_ty {MM_it 1; MM_it 2; cc} {}
     {MM_it 10} {}), (c1020a_mp d (MM_it 1,MM_it 2,cc,MM_it 10) (u,v,w,x), ((G,d),t)))
     (((mm_addParameter_L,mm_T),mm_addParameter_tL), (c1016k_mor mm_T mm_addParameter_L (mm_fn [(MM_it 1,MM_it
     1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 4); (MM_it 4,MM_it 10); (MM_it 5,MM_it 6); (MM_it 6,MM_it 8);
     (MM_it 7,MM_it 11); (MM_it 8,MM_it 13); (MM_it 9,MM_it 14); (MM_it 10,MM_it 17)]) dv1, (c1020a_ob d
     (c1020a_F cc (dv1 mm_vn) (dv1 mm_n1) (dv3 mm_n1) (dv1 mm_vp) (dv1 mm_vk) (dv2 mm_vp) (dv2 mm_vk))
     c1020a_ty {MM_it 1; MM_it 2; cc} {} {MM_it 10} {}))) =
     (((mm_addParameter_L,mm_T),mm_addParameter_tL),(o1,((G,d),t)))` by
    (rewrite_tac[fagt_10_20_c1_aux_xcomp, pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ] >>
     match_mp_tac fagt_10_20_c1_aux_c1_mtc >>
     qexistsl_tac [`d`,`u`,`v`,`x`] >> asm_rewrite_tac[] >>
     `cc = MM_it 2 \/ cc = MM_it 3` by
       (qpat_x_assum `c1020a_vals _ _ _ _ _ _ _ _ _` mp_tac >> simp_tac bool_ss [c1020a_vals_def]) >>
     rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
     simp[c1020a_mp_def, mm_fn_def] >> rw[] >> gvs[c1020a_rd_def]) >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((mm_addParameter_L,mm_T),mm_addParameter_tL) (c1020a_ob d
     (c1020a_F cc (dv1 mm_vn) (dv1 mm_n1) (dv3 mm_n1) (dv1 mm_vp) (dv1 mm_vk) (dv2 mm_vp) (dv2 mm_vk))
     c1020a_ty {MM_it 1; MM_it 2; cc} {} {MM_it 10} {}) ((G,d),t) ((c1020a_ob d (c1020a_F cc (dv1 mm_vn) (dv1
     mm_n1) (dv3 mm_n1) (dv1 mm_vp) (dv1 mm_vk) (dv2 mm_vp) (dv2 mm_vk)) c1020a_ty {MM_it 1; MM_it 2; cc} {}
     {MM_it 10} {}), (c1020a_mp d (MM_it 1,MM_it 2,cc,MM_it 10) (u,v,w,x), ((G,d),t)))
     (((mm_addParameter_L,mm_T),mm_addParameter_tL), (c1016k_mor mm_T mm_addParameter_L (mm_fn [(MM_it 1,MM_it
     1); (MM_it 2,cc); (MM_it 3,MM_it 5); (MM_it 4,MM_it 10); (MM_it 5,MM_it 7); (MM_it 6,MM_it 9); (MM_it
     7,MM_it 11); (MM_it 8,MM_it 15); (MM_it 9,MM_it 16); (MM_it 10,MM_it 18)]) dv2, (c1020a_ob d (c1020a_F cc
     (dv1 mm_vn) (dv1 mm_n1) (dv3 mm_n1) (dv1 mm_vp) (dv1 mm_vk) (dv2 mm_vp) (dv2 mm_vk)) c1020a_ty {MM_it 1;
     MM_it 2; cc} {} {MM_it 10} {}))) = (((mm_addParameter_L,mm_T),mm_addParameter_tL),(o2,((G,d),t)))` by
    (rewrite_tac[fagt_10_20_c1_aux_xcomp, pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ] >>
     match_mp_tac fagt_10_20_c1_aux_c1_mtc >>
     qexistsl_tac [`d`,`u`,`w`,`x`] >> asm_rewrite_tac[] >>
     `cc = MM_it 2 \/ cc = MM_it 3` by
       (qpat_x_assum `c1020a_vals _ _ _ _ _ _ _ _ _` mp_tac >> simp_tac bool_ss [c1020a_vals_def]) >>
     rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
     simp[c1020a_mp_def, mm_fn_def] >> rw[] >> gvs[c1020a_rd_def]) >>
  rpt (qpat_x_assum `is_alg mm_sig mm_T` kall_tac) >>
  qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ o1 _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ o2 _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `iso _ _ _ _` mp_tac >>
  qpat_x_assum `_ = (_,(o1,_))` mp_tac >> qpat_x_assum `_ = (_,(o2,_))` mp_tac >>
  qspecl_then [`d`,`cc`,`dv1 mm_vn`,`dv1 mm_n1`,`dv3 mm_n1`,`dv1 mm_vp`,`dv1 mm_vk`,`dv2 mm_vp`,`dv2 mm_vk`,`dv1`] mp_tac fagt_10_20_c1_aux_c1_s1 >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  qspecl_then [`d`,`cc`,`dv1 mm_vn`,`dv1 mm_n1`,`dv3 mm_n1`,`dv1 mm_vp`,`dv1 mm_vk`,`dv2 mm_vp`,`dv2 mm_vk`,`dv2`] mp_tac fagt_10_20_c1_aux_c1_s2 >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  qspecl_then [`d`,`cc`,`dv1 mm_vn`,`dv1 mm_n1`,`dv3 mm_n1`,`dv1 mm_vp`,`dv1 mm_vk`,`dv2 mm_vp`,`dv2 mm_vk`,`dv3`] mp_tac fagt_10_20_c1_aux_c1_s3 >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  qspecl_then [`d`,`cc`,`dv1 mm_vn`,`dv1 mm_n1`,`dv3 mm_n1`,`dv1 mm_vp`,`dv1 mm_vk`,`dv2 mm_vp`,`dv2 mm_vk`,`dv4`] mp_tac fagt_10_20_c1_aux_c1_s4 >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  qspecl_then [`d`,`cc`,`dv1 mm_vn`,`dv1 mm_n1`,`dv3 mm_n1`,`dv1 mm_vp`,`dv1 mm_vk`,`dv2 mm_vp`,`dv2 mm_vk`,`dv5`] mp_tac fagt_10_20_c1_aux_c1_s5 >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  qspecl_then [`d`,`cc`,`dv1 mm_vn`,`dv1 mm_n1`,`dv3 mm_n1`,`dv1 mm_vp`,`dv1 mm_vk`,`dv2 mm_vp`,`dv2 mm_vk`] mp_tac fagt_10_20_c1_aux_c1_inc >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt (pop_assum kall_tac) >>
  rewrite_tac[mm_addParameter_def, mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def,
    mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def, mm_addParameter_k_def,
    mm_exchangeParameter_def, mm_exchangeParameter_L_def, mm_exchangeParameter_K_def,
    mm_exchangeParameter_R_def, mm_exchangeParameter_tL_def, mm_exchangeParameter_tK_def,
    mm_exchangeParameter_tR_def, mm_exchangeParameter_k_def] >>
  disch_then (fn inc => disch_then (fn s5 => disch_then (fn s4 => disch_then (fn s3 =>
    disch_then (fn s2 => disch_then (fn s1 => disch_then (fn m2 => disch_then (fn m1 =>
    disch_then (fn is => disch_then (fn q2 => disch_then (fn q1 =>
      ACCEPT_TAC (MATCH_MP fagt_10_20_c1_aux_c1_fin
        (LIST_CONJ ([q1,q2,is,m1,m2,s1,s2,s3,s4,s5] @ CONJUNCTS inc))))))))))))))
QED
