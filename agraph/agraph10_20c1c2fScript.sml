Theory agraph10_20c1c2f

Ancestors agraph10_20c1c2e agraph10_20c1c1b agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2j agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph8_11c2 agraph8_10 agraph10_16c2 agraph10_16c2h agraph10_16c2g agraph10_16c2f agraph10_16c2b agraph10_16c2a agraph10_13 agraph10_20c1c2a agraph10_20c1c2d agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c9 agraph4_11c8 algB_11on algB_11c1 algB_8 algB_7 catA_1 pred_set

(* aux for 10.20-c1: the types of the data of a typed graph over mm_TG are the sorts *)
Theorem fagt_10_20_c1_aux_c2_tyd:
  !G d t.
    ((G,d),t) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj ==>
    is_attr_graph mm_sig mm_SD G d /\ is_egmor G mm_TG (FST t) /\
    G.VD = BIGUNION (IMAGE d.carrier mm_SD) /\
    (!s x. s IN mm_SD /\ x IN d.carrier s ==> (FST t).fVD x = s) /\
    SND t = (\s x. if x IN d.carrier s then s else ARB)
Proof
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE[fagt_B_8_def]) >>
  `!s x. x IN d.carrier s ==> SND t s x = s` by
    (rpt strip_tac >>
     `SND t s x IN (final_alg_on I mm_sig).carrier s` by metis_tac[] >>
     Cases_on `s IN mm_sig.sorts` >> fs[final_alg_on_def]) >>
  rpt conj_tac
  >- fs[fagt_8_4_def]
  >- metis_tac[]
  >> simp[FUN_EQ_THM] >> rw[]
QED

(* aux for 10.20-c1: the item maps give a morphism of graphs *)
Theorem fagt_10_20_c1_aux_c2_meg:
  !g d t Fa ty V E NA EA f1 f2 f3 f4.
    c1020b_rd g t Fa ty V E NA EA f1 f2 f3 f4 /\ mm_ok d Fa ty V E NA EA /\
    g.VD = BIGUNION (IMAGE d.carrier mm_SD) /\ wf_egraph g ==>
    is_egmor (mm_gr d Fa V E NA EA) g (FST (c1020b_m d g.VD V E NA EA f1 f2 f3 f4))
Proof
  rpt gen_tac >> PairCases_on `Fa` >> rewrite_tac[c1020b_rd_def, mm_ok_def, fagt_8_1_def] >> strip_tac >>
  rpt (qpat_x_assum `BIJ _ _ _` (strip_assume_tac o REWRITE_RULE[BIJ_DEF, INJ_DEF])) >>
  rewrite_tac[fagt_8_1_egmor_def, c1020b_m_def, mm_gr_def] >>
  qpat_x_assum `g.VD = _` (fn th => rewrite_tac[SYM th]) >> simp_tac (srw_ss()) [] >>
  rpt conj_tac >> gen_tac >> strip_tac >> res_tac >> asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 10.20-c1: a bijection stays one when it is made undefined outside its domain *)
Theorem fagt_10_20_c1_aux_c2_bij:
  !f s t. BIJ f s t ==> BIJ (\x. if x IN s then f x else ARB) s t
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 10.20-c1: the item maps keep the types *)
Theorem fagt_10_20_c1_aux_c2_mty:
  !g d t Fa ty V E NA EA f1 f2 f3 f4.
    c1020b_rd g (FST t) Fa ty V E NA EA f1 f2 f3 f4 /\
    g.VD = BIGUNION (IMAGE d.carrier mm_SD) /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    (!s x. s IN mm_SD /\ x IN d.carrier s ==> (FST t).fVD x = s) /\
    SND t = (\s x. if x IN d.carrier s then s else ARB) ==>
    (AGraphs mm_sig mm_SD).comp (mm_gr d Fa V E NA EA,d) (g,d) (mm_TG,final_alg_on I mm_sig) t
      (c1020b_m d g.VD V E NA EA f1 f2 f3 f4) = mm_ty d ty (mm_gr d Fa V E NA EA)
Proof
  rpt gen_tac >> PairCases_on `Fa` >> rewrite_tac[c1020b_rd_def] >> strip_tac >>
  `!x. x IN g.VD ==> (FST t).fVD x = @s. s IN mm_SD /\ x IN d.carrier s` by
    (rpt strip_tac >> SELECT_ELIM_TAC >> conj_tac
     >- (qpat_x_assum `x IN g.VD` mp_tac >> asm_rewrite_tac[] >> simp[] >> metis_tac[])
     >> metis_tac[]) >>
  rewrite_tac[c1020b_m_def, mm_gr_def, mm_ty_def, fagt_8_6_def] >>
  qpat_x_assum `g.VD = _` (fn th => rewrite_tac[SYM th]) >>
  simp_tac (srw_ss()) [egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  asm_simp_tac (srw_ss()) [] >>
  rpt conj_tac >> rpt gen_tac >> COND_CASES_TAC >> asm_simp_tac std_ss [] >> res_tac
QED

(* aux for 10.20-c1: the graph read on its items is isomorphic to the graph with maps Fa, by the item maps *)
Theorem fagt_10_20_c1_aux_c2_miso:
  !g d t Fa ty V E NA EA f1 f2 f3 f4.
    ((g,d),t) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\ mm_ok d Fa ty V E NA EA /\
    c1020b_rd g (FST t) Fa ty V E NA EA f1 f2 f3 f4 ==>
    iso (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1020a_ob d Fa ty V E NA EA) ((g,d),t)
      (c1020a_ob d Fa ty V E NA EA, (c1020b_m d g.VD V E NA EA f1 f2 f3 f4, ((g,d),t)))
Proof
  rpt gen_tac >> strip_tac >> drule fagt_10_20_c1_aux_c2_tyd >> strip_tac >>
  `is_alg mm_sig d /\ wf_egraph g /\
   !s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)` by
    fs[fagt_8_4_def] >>
  `(c1020a_ob d Fa ty V E NA EA) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by
    (rewrite_tac[c1020a_ob_def] >> irule fagt_9_6_u1_aux_obj >> asm_rewrite_tac[]) >>
  pop_assum (fn th => assume_tac th >> assume_tac (REWRITE_RULE [c1020a_ob_def] th)) >>
  `is_hom mm_sig d d (\s y. if y IN d.carrier s then y else ARB)` by
    (irule fagt_B_11_c1_aux_7 >> asm_rewrite_tac[]) >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `!s y. s IN mm_SD /\ y IN d.carrier s ==> y IN g.VD` by
    (asm_rewrite_tac[] >> simp[] >> metis_tac[]) >>
  `is_egmor (mm_gr d Fa V E NA EA) g (FST (c1020b_m d g.VD V E NA EA f1 f2 f3 f4))` by
    (irule fagt_10_20_c1_aux_c2_meg >> metis_tac[]) >>
  `is_attr_gmor mm_sig mm_SD (mm_gr d Fa V E NA EA) d g d
     (FST (c1020b_m d g.VD V E NA EA f1 f2 f3 f4)) (SND (c1020b_m d g.VD V E NA EA f1 f2 f3 f4))` by
    (rewrite_tac[fagt_8_4_mor_def] >> asm_rewrite_tac[] >>
     imp_res_tac fagt_10_20_c1_aux_c2_tyd >> asm_rewrite_tac[] >>
     rewrite_tac[c1020b_m_def] >> asm_simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `is_attr_type_graph mm_sig mm_SD I mm_TG` by simp[fagt_9_6_u1_aux_atg] >>
  `(AGraphs mm_sig mm_SD).comp (mm_gr d Fa V E NA EA,d) (g,d) (mm_TG,final_alg_on I mm_sig) t
      (c1020b_m d g.VD V E NA EA f1 f2 f3 f4) = mm_ty d ty (mm_gr d Fa V E NA EA)` by
    (irule fagt_10_20_c1_aux_c2_mty >> asm_rewrite_tac[] >> metis_tac[]) >>
  PairCases_on `Fa` >>
  qpat_x_assum `c1020b_rd _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[c1020b_rd_def]) >>
  imp_res_tac fagt_10_20_c1_aux_c2_bij >>
  rewrite_tac[c1020a_ob_def] >> irule (cj 2 fagt_8_11_c2) >>
  `(mm_gr d (Fa0,Fa1,Fa2,Fa3,Fa4,Fa5) V E NA EA).VG = V /\
   (mm_gr d (Fa0,Fa1,Fa2,Fa3,Fa4,Fa5) V E NA EA).EG = E /\
   (mm_gr d (Fa0,Fa1,Fa2,Fa3,Fa4,Fa5) V E NA EA).ENA = NA /\
   (mm_gr d (Fa0,Fa1,Fa2,Fa3,Fa4,Fa5) V E NA EA).EEA = EA /\
   (mm_gr d (Fa0,Fa1,Fa2,Fa3,Fa4,Fa5) V E NA EA).VD = g.VD` by
    (rewrite_tac[mm_gr_def] >> asm_simp_tac (srw_ss()) []) >>
  qpat_x_assum `g.VD = BIGUNION _` kall_tac >>
  `BIJ (\x. if x IN g.VD then x else ARB) g.VD g.VD /\
   !s. BIJ (\y. if y IN d.carrier s then y else ARB) (d.carrier s) (d.carrier s)` by
    (rpt strip_tac >> irule (SIMP_RULE std_ss [] (ISPEC ``\x. x`` fagt_10_20_c1_aux_c2_bij)) >>
     simp[BIJ_DEF, INJ_DEF, SURJ_DEF]) >>
  `is_M_attr_mor mm_sig mm_SD (mm_gr d (Fa0,Fa1,Fa2,Fa3,Fa4,Fa5) V E NA EA,d) (g,d)
     (c1020b_m d g.VD V E NA EA f1 f2 f3 f4)` by
    (rewrite_tac[fagt_8_10_def] >>
     conj_tac >- (simp[fagt_8_6_def]) >>
     rewrite_tac[pairTheory.FST, pairTheory.SND] >> asm_rewrite_tac[] >>
     rewrite_tac[c1020b_m_def] >> simp_tac (srw_ss()) [] >>
     rpt conj_tac >> TRY (first_assum MATCH_ACCEPT_TAC) >> metis_tac[BIJ_DEF]) >>
  rewrite_tac[pairTheory.FST, pairTheory.SND] >> asm_rewrite_tac[] >>
  rpt conj_tac >>
  TRY (rewrite_tac[c1020b_m_def] >> simp_tac (srw_ss()) [] >> first_assum MATCH_ACCEPT_TAC) >>
  rewrite_tac[fagt_8_10_typed_def, fagt_8_7_mor_def] >> asm_rewrite_tac[] >>
  fs[fagt_8_10_def, fagt_8_8_def, fagt_A_5_def, fagt_8_7_def]
QED
