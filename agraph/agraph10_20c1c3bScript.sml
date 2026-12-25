Theory agraph10_20c1c3b

Ancestors agraph10_20c1c3 agraph10_20c1c3a agraph10_20c1x2 agraph10_20c1x agraph10_20c1r agraph10_20c1a agraph10_16c2g agraph10_16c2f agraph10_16c2b agraph10_16c2a agraph10_16c2j agraph10_13 agraph9_15c1 agraph9_9 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_5c2 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c9 agraph4_11c8 algB_8 hlr5_23d graph3_31 graph3_32 graph2_3 catA_1b catA_1 pred_set list

(* aux for 10.20-c1: the parts of the span of addParameter used below *)
Theorem fagt_10_20_c1_aux_c3_parts:
  mm_addParameter_K.VG = {MM_it 1; MM_it 2} /\ mm_addParameter_K.EG = {} /\
  mm_addParameter_K.ENA = {} /\ mm_addParameter_K.EEA = {} /\
  mm_addParameter_L.EG = {} /\ mm_addParameter_L.ENA = {MM_it 4} /\ mm_addParameter_L.EEA = {} /\
  mm_addParameter_L.VD = mm_addParameter_K.VD /\
  mm_addParameter_K.VD = BIGUNION (IMAGE mm_T.carrier mm_SD) /\
  mm_addParameter_L.targetNA (MM_it 4) = mm_vn /\
  FST mm_addParameter_k = egmor_id mm_addParameter_K /\
  SND mm_addParameter_k = (\s x. if x IN mm_T.carrier s then x else ARB) /\
  MM_sort DS_nat IN mm_SD
Proof
  simp[mm_addParameter_K_def, mm_addParameter_L_def, mm_addParameter_F_def, mm_addParameter_k_def,
       fagt_9_15_c1_aux_gr, mm_inc_def, mm_fn_def, mm_SD_def, dsig_SD_def]
QED

(* aux for 10.20-c1: the gluing of L of addParameter depends on the data part of the match only at n *)
Theorem fagt_10_20_c1_aux_c3_apochg:
  !D a b X f' g'.
    apo (mm_addParameter_K,mm_T) (mm_addParameter_L,mm_T) D mm_addParameter_k a X f' g' /\
    (FST b).fVG = (FST a).fVG /\ (FST b).fEG = (FST a).fEG /\
    (FST b).fENA = (FST a).fENA /\ (FST b).fEEA = (FST a).fEEA /\
    (FST b).fVD mm_vn = (FST a).fVD mm_vn ==>
    ?g''. apo (mm_addParameter_K,mm_T) (mm_addParameter_L,mm_T) D mm_addParameter_k b X f' g'' /\
          (FST g'').fVG = (FST g').fVG /\ (FST g'').fEG = (FST g').fEG /\
          (FST g'').fENA = (FST g').fENA /\ (FST g'').fEEA = (FST g').fEEA /\
          (FST g'').fVD = (\v. if v IN mm_addParameter_K.VD then (FST b).fVD v else ARB) /\
          SND g'' = (\s x. if x IN mm_T.carrier s then SND b s x else ARB)
Proof
  rpt strip_tac >>
  `mm_vn IN mm_addParameter_K.VD` by
    (simp[fagt_10_20_c1_aux_c3_parts, PULL_EXISTS] >>
     metis_tac[fagt_10_20_c1_aux_c3_parts, fagt_9_6_u1_aux_terms]) >>
  qexists_tac `(FST g' with fVD := (\v. if v IN mm_addParameter_K.VD then (FST b).fVD v else ARB),
                (\s x. if x IN mm_T.carrier s then SND b s x else ARB))` >>
  qpat_x_assum `apo _ _ _ _ _ _ _ _` mp_tac >>
  simp_tac (srw_ss()) [apo_def] >> strip_tac >> asm_rewrite_tac[] >>
  `!v. v IN mm_addParameter_K.VD ==>
       set_inv mm_addParameter_K.VD mm_addParameter_L.VD (FST mm_addParameter_k).fVD v = v` by
    (`mm_addParameter_L.VD = mm_addParameter_K.VD /\
      (FST mm_addParameter_k).fVD = (\v. if v IN mm_addParameter_K.VD then v else ARB)` by
       simp[fagt_10_20_c1_aux_c3_parts, egmor_id_def] >>
     asm_rewrite_tac[fagt_9_15_c1_aux_setinv_id]) >>
  `!s x. x IN mm_T.carrier s ==> alg_inv mm_T mm_T (SND mm_addParameter_k) s x = x` by
    simp[fagt_10_20_c1_aux_c3_parts, fagt_9_15_c1_aux_alginv_id] >>
  `mm_addParameter_L.VD = mm_addParameter_K.VD` by simp[fagt_10_20_c1_aux_c3_parts] >>
  rpt conj_tac
  >- (simp[FUN_EQ_THM] >> rw[])
  >- (simp[FUN_EQ_THM] >> rw[])
  >- (gen_tac >> strip_tac >>
      `e = MM_it 4` by fs[fagt_10_20_c1_aux_c3_parts] >>
      `mm_addParameter_L.targetNA e = mm_vn` by simp[fagt_10_20_c1_aux_c3_parts] >>
      first_x_assum (qspec_then `e` mp_tac) >> simp[] >> NO_TAC)
  >> simp[fagt_10_20_c1_aux_c3_parts]
QED

(* aux for 10.20-c1: the changed comatch keeps the typing *)
Theorem fagt_10_20_c1_aux_c3_typ:
  !D tD X t3 b f' g' g''.
    (AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) D (mm_TG,final_alg_on I mm_sig) tD b = mm_addParameter_tK /\
    (AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) (mm_addParameter_L,mm_T) (mm_TG,final_alg_on I mm_sig)
      mm_addParameter_tL mm_addParameter_k = mm_addParameter_tK /\
    (AGraphs mm_sig mm_SD).comp (mm_addParameter_L,mm_T) X (mm_TG,final_alg_on I mm_sig) t3 g' = mm_addParameter_tL /\
    (AGraphs mm_sig mm_SD).comp D X (mm_TG,final_alg_on I mm_sig) t3 f' = tD /\
    (FST f').fVD = (\v. if v IN (FST D).VD then v else ARB) /\
    SND f' = (\s x. if x IN (SND D).carrier s then x else ARB) /\
    (!v. v IN mm_addParameter_K.VD ==> (FST b).fVD v IN (FST D).VD) /\
    (!s x. x IN mm_T.carrier s ==> SND b s x IN (SND D).carrier s) /\
    (FST g'').fVG = (FST g').fVG /\ (FST g'').fEG = (FST g').fEG /\
    (FST g'').fENA = (FST g').fENA /\ (FST g'').fEEA = (FST g').fEEA /\
    (FST g'').fVD = (\v. if v IN mm_addParameter_K.VD then (FST b).fVD v else ARB) /\
    SND g'' = (\s x. if x IN mm_T.carrier s then SND b s x else ARB) ==>
    (AGraphs mm_sig mm_SD).comp (mm_addParameter_L,mm_T) X (mm_TG,final_alg_on I mm_sig) t3 g'' = mm_addParameter_tL
Proof
  rpt gen_tac >> PairCases_on `tD` >>
  `?l0 l1. mm_addParameter_tL = (l0,l1)` by metis_tac[pairTheory.PAIR] >>
  `?c0 c1. mm_addParameter_tK = (c0,c1)` by metis_tac[pairTheory.PAIR] >>
  asm_rewrite_tac[] >>
  simp_tac (srw_ss()) [fagt_8_6_def, egmor_comp_def, egmor_component_equality, FUN_EQ_THM,
                       fagt_10_20_c1_aux_c3_parts, egmor_id_def] >>
  strip_tac >> rpt conj_tac >> rpt gen_tac >> metis_tac[]
QED

(* aux for 10.20-c1: pushouts of L of addParameter along two morphisms equal on K up to unused data are isomorphic *)
Theorem fagt_10_20_c1_aux_c3_chg:
  !D tD a b X1 X2 f1 m1 f2 m2.
    is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (((mm_addParameter_K,mm_T),mm_addParameter_tK), ((mm_addParameter_L,mm_T),mm_addParameter_tL), (D,tD), X1)
      ((((mm_addParameter_K,mm_T),mm_addParameter_tK),
        (mm_addParameter_k,((mm_addParameter_L,mm_T),mm_addParameter_tL))),
       (((mm_addParameter_K,mm_T),mm_addParameter_tK),(a,(D,tD)))) (f1,m1) /\
    is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (((mm_addParameter_K,mm_T),mm_addParameter_tK), ((mm_addParameter_L,mm_T),mm_addParameter_tL), (D,tD), X2)
      ((((mm_addParameter_K,mm_T),mm_addParameter_tK),
        (mm_addParameter_k,((mm_addParameter_L,mm_T),mm_addParameter_tL))),
       (((mm_addParameter_K,mm_T),mm_addParameter_tK),(b,(D,tD)))) (f2,m2) /\
    (FST b).fVG = (FST a).fVG /\
    SND b (MM_sort DS_nat) mm_vn = SND a (MM_sort DS_nat) mm_vn ==>
    ?i. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) X1 X2 i
Proof
  rpt strip_tac >>
  `INJ I mm_sig.sorts UNIV /\ INFINITE univ(:mm_el)` by simp[INJ_DEF, fagt_9_6_u1_aux_norm] >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG (mm_addParameter_K,mm_T) mm_addParameter_tK D tD a /\
   is_typed_attr_gmor mm_sig mm_SD I mm_TG (mm_addParameter_K,mm_T) mm_addParameter_tK D tD b` by
    (imp_res_tac fagt_5_23_aux_po_parts >> gvs[fagt_4_11_c8_aux_hom]) >>
  `is_M_typed_mor mm_sig mm_SD I mm_TG (mm_addParameter_K,mm_T) mm_addParameter_tK
     (mm_addParameter_L,mm_T) mm_addParameter_tL mm_addParameter_k` by
    (assume_tac fagt_9_6_u1_aux_addParameter >> fs[fagt_9_1_def]) >>
  `a IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_K,mm_T) D /\
   b IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_K,mm_T) D /\
   (AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) D (mm_TG,final_alg_on I mm_sig) tD b = mm_addParameter_tK /\
   (AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) (mm_addParameter_L,mm_T) (mm_TG,final_alg_on I mm_sig)
      mm_addParameter_tL mm_addParameter_k = mm_addParameter_tK` by
    fs[fagt_8_7_mor_def, fagt_8_10_typed_def] >>
  `(FST b).fEG = (FST a).fEG /\ (FST b).fENA = (FST a).fENA /\ (FST b).fEEA = (FST a).fEEA /\
   (FST b).fVD mm_vn = (FST a).fVD mm_vn /\
   (!v. v IN mm_addParameter_K.VD ==> (FST b).fVD v IN (FST D).VD) /\
   (!s x. x IN mm_T.carrier s ==> SND b s x IN (SND D).carrier s)` by
    (qpat_x_assum `a IN _` mp_tac >> qpat_x_assum `b IN _` mp_tac >>
     rpt (qpat_x_assum `is_pushout _ _ _ _` kall_tac) >>
     rpt (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _` kall_tac) >>
     simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_10_20_c1_aux_c3_parts, FUN_EQ_THM] >>
     rpt strip_tac >> metis_tac[fagt_9_6_u1_aux_terms, fagt_10_20_c1_aux_c3_parts, fagt_B_8_def]) >>
  `?X f' g'. apo (mm_addParameter_K,mm_T) (mm_addParameter_L,mm_T) D mm_addParameter_k a X f' g'` by
    (irule (cj 1 fagt_8_12) >> asm_rewrite_tac[] >> qexistsl_tac [`mm_sig`,`mm_SD`] >>
     fs[fagt_8_10_typed_def]) >>
  drule_then (qspec_then `b` mp_tac) fagt_10_20_c1_aux_c3_apochg >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`(mm_addParameter_K,mm_T)`,`mm_addParameter_tK`,
    `(mm_addParameter_L,mm_T)`,`mm_addParameter_tL`,`D`,`tD`,`mm_addParameter_k`,`a`,`X`,`f'`,`g'`]
    mp_tac fagt_8_12_aux_typed >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (fn th => strip_assume_tac (CONJUNCT1 (CONV_RULE EXISTS_UNIQUE_CONV (CONJUNCT1 th))) >>
                       assume_tac (CONJUNCT2 th)) >>
  first_x_assum (qspec_then `t3` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `(AGraphs mm_sig mm_SD).comp (mm_addParameter_L,mm_T) X (mm_TG,final_alg_on I mm_sig) t3 g'' =
   mm_addParameter_tL` by
    (`(FST f').fVD = (\v. if v IN (FST D).VD then v else ARB) /\
      SND f' = (\s x. if x IN (SND D).carrier s then x else ARB)` by fs[apo_def] >>
     rpt (qpat_x_assum `is_pushout _ _ _ _` kall_tac) >>
     rpt (qpat_x_assum `apo _ _ _ _ _ _ _ _` kall_tac) >>
     rpt (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _` kall_tac) >>
     rpt (qpat_x_assum `is_M_typed_mor _ _ _ _ _ _ _ _ _` kall_tac) >>
     MATCH_MP_TAC fagt_10_20_c1_aux_c3_typ >>
     qexistsl_tac [`D`,`tD`,`b`,`f'`,`g'`] >> asm_rewrite_tac[]) >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`(mm_addParameter_K,mm_T)`,`mm_addParameter_tK`,
    `(mm_addParameter_L,mm_T)`,`mm_addParameter_tL`,`D`,`tD`,`mm_addParameter_k`,`b`,`X`,`f'`,`g''`]
    mp_tac fagt_8_12_aux_typed >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspec_then `t3` mp_tac o CONJUNCT2) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `is_category (AGraphs_ATG mm_sig mm_SD I mm_TG)` by
    metis_tac[fagt_5_23_aux_po_parts, fagt_4_11_c9_aux_cat] >>
  `?i1. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) X1 (X,t3) i1` by
    (drule (cj 1 fagt_A_18_c1) >>
     disch_then (fn th => qpat_x_assum `is_pushout _ (_,_,_,X1) _ _` (fn p1 =>
       qpat_x_assum `is_pushout _ (_,_,_,(X,t3)) (_,(_,(a,_))) _` (fn p2 =>
         strip_assume_tac (CONJUNCT1 (CONV_RULE EXISTS_UNIQUE_CONV (MATCH_MP th (CONJ p1 p2))))))) >>
     metis_tac[]) >>
  `?i2. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) X2 (X,t3) i2` by
    (drule (cj 1 fagt_A_18_c1) >>
     disch_then (fn th => qpat_x_assum `is_pushout _ (_,_,_,X2) _ _` (fn p1 =>
       qpat_x_assum `is_pushout _ (_,_,_,(X,t3)) (_,(_,(b,_))) _` (fn p2 =>
         strip_assume_tac (CONJUNCT1 (CONV_RULE EXISTS_UNIQUE_CONV (MATCH_MP th (CONJ p1 p2))))))) >>
     metis_tac[]) >>
  metis_tac[fagt_3_31_aux_iso_trans, fagt_3_32_aux_iso_sym]
QED

(* aux for 10.20-c1: a match of checkNewParameter has the context Q without the images of 6, 7, 8, 11, 12, 13, 14 *)
Theorem fagt_10_20_c1_aux_c3_ctx:
  !q d t h o1. c16g_at q t o1 ==>
    ctx_ag (mm_checkNewParameter_K,mm_T) (mm_checkNewParameter_L,mm_T) (q,d)
      mm_checkNewParameter_k (o1,h) =
    (q with <| VG := q.VG DIFF {o1.fVG (MM_it 6)} ;
               EG := q.EG DIFF {o1.fEG (MM_it 7); o1.fEG (MM_it 8)} ;
               ENA := q.ENA DIFF {o1.fENA (MM_it 11); o1.fENA (MM_it 12); o1.fENA (MM_it 13)} ;
               EEA := q.EEA DIFF {o1.fEEA (MM_it 14)} |>, d)
Proof
  rpt strip_tac >>
  `o1.fVG (MM_it 6) <> o1.fVG (MM_it 1) /\ o1.fVG (MM_it 6) <> o1.fVG (MM_it 2) /\
   o1.fVG (MM_it 6) <> o1.fVG (MM_it 3) /\
   o1.fEG (MM_it 7) <> o1.fEG (MM_it 4) /\ o1.fEG (MM_it 7) <> o1.fEG (MM_it 5) /\
   o1.fEG (MM_it 8) <> o1.fEG (MM_it 4) /\ o1.fEG (MM_it 8) <> o1.fEG (MM_it 5) /\
   o1.fENA (MM_it 11) <> o1.fENA (MM_it 9) /\ o1.fENA (MM_it 11) <> o1.fENA (MM_it 10) /\
   o1.fENA (MM_it 12) <> o1.fENA (MM_it 9) /\ o1.fENA (MM_it 12) <> o1.fENA (MM_it 10) /\
   o1.fENA (MM_it 13) <> o1.fENA (MM_it 9) /\ o1.fENA (MM_it 13) <> o1.fENA (MM_it 10)` by
    (qpat_x_assum `c16g_at _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss())
       [DISJ_IMP_THM, FORALL_AND_THM, mm_checkNewParameter_typ_def, mm_fn_def, c16g_at_def]) >>
     rpt conj_tac >> strip_tac >> fs[] >> gvs[]) >>
  qpat_x_assum `c16g_at _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss())
     [DISJ_IMP_THM, FORALL_AND_THM, c16g_at_def]) >>
  simp_tac (srw_ss()) [ctx_ag_def, ctx_set_def, egraph_component_equality, fagt_10_16_c2_aux_gL,
    mm_checkNewParameter_K_def, mm_checkNewParameter_F_def, mm_checkNewParameter_k_def,
    mm_inc_def, egmor_id_def, fagt_9_15_c1_aux_gr] >>
  rpt conj_tac >> rewrite_tac[EXTENSION] >> gen_tac >> simp[PULL_EXISTS] >>
  metis_tac[]
QED

(* aux for 10.20-c1: the two matches of a critical pair agree on Method, Class and the deleted items *)
Theorem fagt_10_20_c1_aux_c3_agree:
  !q d t u f1 h1 f2 h2.
    c1016_lcp mm_checkNewParameter mm_checkNewParameter ((q,d),(t,u)) (f1,h1) (f2,h2) ==>
    ctx_ag (mm_checkNewParameter_K,mm_T) (mm_checkNewParameter_L,mm_T) (q,d) mm_checkNewParameter_k (f2,h2) =
    ctx_ag (mm_checkNewParameter_K,mm_T) (mm_checkNewParameter_L,mm_T) (q,d) mm_checkNewParameter_k (f1,h1) /\
    f2.fVG (MM_it 1) = f1.fVG (MM_it 1) /\ f2.fVG (MM_it 2) = f1.fVG (MM_it 2)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_10_16_c2_aux_invK >> strip_tac >>
  drule fagt_10_16_c2_aux_git >> strip_tac >>
  drule_then drule fagt_10_16_c2_aux_g11 >> strip_tac >>
  rpt (qpat_x_assum `c1016_lcp _ _ _ _ _` kall_tac) >> qpat_x_assum `f923_jsurj _ _ _ _ _` kall_tac >>
  fs[] >> imp_res_tac fagt_10_20_c1_aux_c3_ctx >> asm_rewrite_tac[] >>
  qspecl_then [`q`,`t`,`f1`,`f2`] mp_tac fagt_10_16_c2_aux_gall >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[]
QED

(* aux for 10.20-c1: a step with checkNewParameter: its result is the pushout of L of addParameter and the context of the match *)
Theorem fagt_10_20_c1_aux_c3_res:
  !G tG o1 D k f P n g.
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_checkNewParameter_L,mm_checkNewParameter_tL)
      (mm_checkNewParameter_K,mm_checkNewParameter_tK) (mm_checkNewParameter_R,mm_checkNewParameter_tR)
      mm_checkNewParameter_k mm_checkNewParameter_k (G,tG) o1 D k f P n g ==>
    ?X j f1 m1.
      iso (AGraphs_ATG mm_sig mm_SD I mm_TG) P X j /\
      is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
        (((mm_addParameter_K,mm_T),mm_addParameter_tK), ((mm_addParameter_L,mm_T),mm_addParameter_tL),
         c1020_D mm_sig mm_SD I mm_TG mm_T mm_checkNewParameter_L mm_checkNewParameter_K G tG
           mm_checkNewParameter_k o1, X)
        ((((mm_addParameter_K,mm_T),mm_addParameter_tK),
          (mm_addParameter_k,((mm_addParameter_L,mm_T),mm_addParameter_tL))),
         (((mm_addParameter_K,mm_T),mm_addParameter_tK),
          ((AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) (mm_checkNewParameter_K,mm_T)
             (ctx_ag (mm_checkNewParameter_K,mm_T) (mm_checkNewParameter_L,mm_T) G mm_checkNewParameter_k o1)
             (ctx_k_ag (mm_checkNewParameter_K,mm_T) mm_checkNewParameter_k o1)
             (c1016k_mor mm_T mm_addParameter_K c1020_rv (\x. x)),
           c1020_D mm_sig mm_SD I mm_TG mm_T mm_checkNewParameter_L mm_checkNewParameter_K G tG
             mm_checkNewParameter_k o1))) (f1,m1)
Proof
  rpt strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  drule_at (Pos last) fagt_10_20_c1_aux_rnf >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  qexistsl_tac [`(X,tX)`,`j`] >> asm_rewrite_tac[] >>
  qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_9_2_def]) >>
  drule_then (drule_then (drule_then drule)) fagt_10_20_c1_aux_rstep >>
  disch_then (mp_tac o MATCH_MP fagt_10_20_c1_aux_c3_undo) >>
  rewrite_tac[fagt_9_2_def, fagt_10_20_c1_aux_xcomp, c1020_rk_def, pairTheory.FST, pairTheory.SND] >>
  strip_tac >> qpat_x_assum `is_pushout _ (_,((mm_addParameter_L,_),_),_) _ _` mp_tac >>
  rewrite_tac[c1020_D_def, pairTheory.FST] >> metis_tac[]
QED

(* aux for 10.20-c1: the morphism of K of addParameter into the context: 1, 2 and n go where the match sends them *)
Theorem fagt_10_20_c1_aux_c3_val:
  !Dc a h.
    (FST ((AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) (mm_checkNewParameter_K,mm_T) Dc
       (ctx_k_ag (mm_checkNewParameter_K,mm_T) mm_checkNewParameter_k (a,h))
       (c1016k_mor mm_T mm_addParameter_K c1020_rv (\x. x)))).fVG =
      (\v. if v = MM_it 1 then a.fVG (MM_it 1) else if v = MM_it 2 then a.fVG (MM_it 2) else ARB) /\
    SND ((AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) (mm_checkNewParameter_K,mm_T) Dc
       (ctx_k_ag (mm_checkNewParameter_K,mm_T) mm_checkNewParameter_k (a,h))
       (c1016k_mor mm_T mm_addParameter_K c1020_rv (\x. x))) (MM_sort DS_nat) mm_vn =
      h (MM_sort DS_nat) mm_vn
Proof
  simp[fagt_8_6_def, egmor_comp_def, ctx_k_ag_def, c1016k_mor_def, mm_checkNewParameter_k_def,
       mm_inc_def, egmor_id_def, fagt_10_20_c1_aux_c3_parts, fagt_9_6_u1_aux_terms,
       mm_checkNewParameter_K_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr, FUN_EQ_THM] >>
  rpt gen_tac >> rw[c1020_rv_def, mm_fn_def] >> fs[]
QED

(* aux for 10.20-c1: P1 and P2 are isomorphic when both matches give n the same value *)
Theorem fagt_10_20_c1_aux_c3_iso:
  !Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2.
    c1020_cp mm_checkNewParameter mm_checkNewParameter Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) /\
    SND o1 (MM_sort DS_nat) mm_vn = SND o2 (MM_sort DS_nat) mm_vn ==>
    ?i. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) P1 P2 i
Proof
  rpt strip_tac >>
  `c1016_lcp mm_checkNewParameter mm_checkNewParameter Q o1 o2` by
    (fs[c1020_cp_def, c1016_lcp_def] >> metis_tac[]) >>
  `?q d t u. Q = ((q,d),(t,u))` by metis_tac[pairTheory.PAIR] >>
  `?a1 h1 a2 h2. o1 = (a1,h1) /\ o2 = (a2,h2)` by metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  drule fagt_10_20_c1_aux_c3_agree >> strip_tac >>
  qpat_x_assum `c1020_cp _ _ _ _ _` (strip_assume_tac o
    REWRITE_RULE [c1020_cp_def, mm_checkNewParameter_def, fagt_10_13_def]) >>
  imp_res_tac fagt_10_20_c1_aux_legs >>
  imp_res_tac fagt_10_20_c1_aux_c3_res >>
  `c1020_D mm_sig mm_SD I mm_TG mm_T mm_checkNewParameter_L mm_checkNewParameter_K (q,d) (t,u)
     mm_checkNewParameter_k (a2,h2) =
   c1020_D mm_sig mm_SD I mm_TG mm_T mm_checkNewParameter_L mm_checkNewParameter_K (q,d) (t,u)
     mm_checkNewParameter_k (a1,h1)` by asm_rewrite_tac[c1020_D_def] >>
  `?E tE. c1020_D mm_sig mm_SD I mm_TG mm_T mm_checkNewParameter_L mm_checkNewParameter_K (q,d) (t,u)
     mm_checkNewParameter_k (a1,h1) = (E,tE)` by metis_tac[pairTheory.PAIR] >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
  fs[] >>
  `?i. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) X X' i` by
    (irule fagt_10_20_c1_aux_c3_chg >>
     rpt (goal_assum (first_assum o mp_then Any mp_tac)) >>
     fs[fagt_10_20_c1_aux_c3_val]) >>
  metis_tac[fagt_3_31_aux_iso_trans, fagt_3_32_aux_iso_sym]
QED

(* aux for 10.20-c1: case (3): both steps are undone by addParameter, and P1 iso P2 for equal values of n *)
Theorem fagt_10_20_c1_aux_c3:
  c1020_c3
Proof
  rewrite_tac[c1020_c3_def] >> rpt gen_tac >> strip_tac >> conj_tac
  >- metis_tac[fagt_10_20_c1_aux_c3_sj]
  >> strip_tac >> drule_all fagt_10_20_c1_aux_c3_iso >> rewrite_tac[]
QED
