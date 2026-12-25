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
  Cases_on `o1` >> fs[c1020a_mt_def] >>
  qabbrev_tac `vt = BIGUNION (IMAGE mm_T.carrier mm_SD)` >>
  qabbrev_tac `vd = BIGUNION (IMAGE d.carrier mm_SD)` >>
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
  rpt gen_tac >> PairCases_on `c1` >> PairCases_on `c2` >> strip_tac >>
  qmatch_asmsub_abbrev_tac `c1020_cp _ _ Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)` >>
  `c1016_lcp mm_addParameter mm_addParameter Q o1 o2` by
    (rewrite_tac[c1016_lcp_def] >> fs[c1020_cp_def] >> metis_tac[]) >>
  drule fagt_10_16_c2_aux_pAA_ov >> strip_tac >>
  qpat_x_assum `c1020_cp _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[c1020_cp_def, mm_addParameter_def, fagt_10_13_def]) >>
  imp_res_tac fagt_10_20_c1_aux_legs >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
         (strip_assume_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [fagt_9_2_def])) >>
  qpat_x_assum `Q = _` SUBST_ALL_TAC >>
  imp_res_tac fagt_10_16_c2_aux_pAA_match >> imp_res_tac fagt_10_20_c1_aux_c1_mt >>
  rewrite_tac[pairTheory.PAIR_EQ, pairTheory.FST] >>
  ntac 3 (irule_at Any EQ_REFL) >> asm_rewrite_tac[] >>
  qexistsl_tac [`u`,`v`,`w`,`x`,`dv'`,`dv`] >> asm_rewrite_tac[c1020a_rd_def] >>
  metis_tac[]
QED
