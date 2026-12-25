Theory agraph10_20c1s3

Ancestors agraph10_20c1s2 agraph10_20c1s agraph10_20c1a agraph10_16c2b agraph10_16c2a agraph10_13 agraph9_15c1 agraph9_2 agraph9_1 agraph9_6u1 agraph9_6u1a agraph8_11c1 algB_8 catA_1b catA_1 alist list pred_set pair

(* aux for 10.20-c1: every Parameter of order 4 has the parameter name w, for the values h *)
Definition c1020s_all_def:
  c1020s_all (g : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
             (t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) h w <=>
    !a b. a IN g.ENA /\ b IN g.EEA /\ t.fENA a = MM_ena T_pname /\
          g.sourceNA a = g.targetG (g.sourceEA b) /\ c1020s_nv h (g.targetEA b) = 4 ==>
          h (MM_sort DS_string) (g.targetNA a) = MM_val (V_string w)
End

(* aux for 10.20-c1: some Parameter of order 4 has the parameter name w, for the values h *)
Definition c1020s_ex_def:
  c1020s_ex (g : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
            (t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) h w <=>
    ?a b. a IN g.ENA /\ b IN g.EEA /\ t.fENA a = MM_ena T_pname /\
          g.sourceNA a = g.targetG (g.sourceEA b) /\ c1020s_nv h (g.targetEA b) = 4 /\
          h (MM_sort DS_string) (g.targetNA a) = MM_val (V_string w)
End

(* aux for 10.20-c1: the items of L, K and R of addParameter used below *)
Theorem fagt_10_20_c1_aux_s_items:
  (!x. x IN mm_addParameter_R.EEA <=> x = MM_it 10) /\
  (!x. x IN mm_addParameter_R.ENA <=> x = MM_it 7 \/ x = MM_it 8 \/ x = MM_it 9) /\
  MM_it 3 IN mm_addParameter_R.VG /\ MM_it 3 NOTIN mm_addParameter_K.VG /\
  MM_it 5 IN mm_addParameter_R.EG /\
  mm_addParameter_R.sourceEA (MM_it 10) = MM_it 5 /\ mm_addParameter_R.targetG (MM_it 5) = MM_it 3 /\
  mm_addParameter_R.sourceNA (MM_it 8) = MM_it 3 /\ mm_addParameter_R.targetEA (MM_it 10) = mm_n1 /\
  mm_addParameter_R.targetNA (MM_it 7) = mm_n1 /\
  (FST mm_addParameter_tR).fENA (MM_it 7) = MM_ena T_noOfPars /\
  (FST mm_addParameter_tR).fENA (MM_it 8) = MM_ena T_pname /\
  (FST mm_addParameter_tR).fENA (MM_it 9) = MM_ena T_kind /\
  (!x. x NOTIN mm_addParameter_K.ENA) /\ (!x. x NOTIN mm_addParameter_K.EEA) /\
  (!x. x IN mm_addParameter_L.ENA <=> x = MM_it 4) /\ (!x. x NOTIN mm_addParameter_L.EEA) /\
  mm_addParameter_L.targetNA (MM_it 4) = mm_vn /\
  (FST mm_addParameter_tL).fENA (MM_it 4) = MM_ena T_noOfPars
Proof
  simp[mm_addParameter_L_def, mm_addParameter_R_def, mm_addParameter_K_def, mm_addParameter_tL_def,
       mm_addParameter_tR_def, mm_addParameter_F_def, mm_addParameter_typ_def, mm_gr_def, mm_ty_def, mm_fn_def]
QED

(* aux for 10.20-c1: the items of H added by R of addParameter *)
Theorem fagt_10_20_c1_aux_s_R:
  !xv D dt dv H ht hv n k g.
    c1016b_st mm_addParameter_R (FST mm_addParameter_tR) xv mm_addParameter_K D dt dv H ht hv n k g ==>
    (!b. b IN H.EEA ==> (?d. d IN D.EEA /\ g.fEEA d = b) \/ b = n.fEEA (MM_it 10)) /\
    (!a. a IN H.ENA ==> (?d. d IN D.ENA /\ g.fENA d = a) \/
         a = n.fENA (MM_it 7) \/ a = n.fENA (MM_it 8) \/ a = n.fENA (MM_it 9)) /\
    n.fENA (MM_it 8) IN H.ENA /\ n.fEEA (MM_it 10) IN H.EEA /\
    ht.fENA (n.fENA (MM_it 7)) = MM_ena T_noOfPars /\ ht.fENA (n.fENA (MM_it 8)) = MM_ena T_pname /\
    ht.fENA (n.fENA (MM_it 9)) = MM_ena T_kind /\
    H.sourceNA (n.fENA (MM_it 8)) = n.fVG (MM_it 3) /\
    H.targetG (H.sourceEA (n.fEEA (MM_it 10))) = n.fVG (MM_it 3) /\
    hv (H.targetEA (n.fEEA (MM_it 10))) = xv mm_n1 /\ hv (H.targetNA (n.fENA (MM_it 7))) = xv mm_n1 /\
    (!v. v IN D.VG ==> g.fVG v <> n.fVG (MM_it 3))
Proof
  rpt gen_tac >> REWRITE_TAC[c1016b_st_def] >> strip_tac >>
  qpat_x_assum `c1016b_mor D _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `c1016b_inj _ _` kall_tac >>
  rpt (qpat_x_assum `c1016b_sp _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_sp_def])) >>
  qpat_x_assum `c1016b_mor _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_mor_def]) >>
  strip_assume_tac fagt_10_20_c1_aux_s_items >>
  rpt conj_tac >> metis_tac[]
QED

(* aux for 10.20-c1: the attribute edge deleted by addParameter, its value, and that it is not from D *)
Theorem fagt_10_20_c1_aux_s_L:
  !xv D dt dv G gt gv m k f.
    c1016b_st mm_addParameter_L (FST mm_addParameter_tL) xv mm_addParameter_K D dt dv G gt gv m k f ==>
    m.fENA (MM_it 4) IN G.ENA /\ gt.fENA (m.fENA (MM_it 4)) = MM_ena T_noOfPars /\
    gv (G.targetNA (m.fENA (MM_it 4))) = xv mm_vn /\
    (!d. d IN D.ENA ==> f.fENA d <> m.fENA (MM_it 4)) /\
    (!a. a IN G.ENA ==> (?d. d IN D.ENA /\ f.fENA d = a) \/ a = m.fENA (MM_it 4)) /\
    (!b. b IN G.EEA ==> ?d. d IN D.EEA /\ f.fEEA d = b)
Proof
  rpt gen_tac >> REWRITE_TAC[c1016b_st_def] >> strip_tac >>
  qpat_x_assum `c1016b_mor D _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `c1016b_inj _ _` kall_tac >>
  rpt (qpat_x_assum `c1016b_sp _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_sp_def])) >>
  qpat_x_assum `c1016b_mor _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_mor_def]) >>
  strip_assume_tac fagt_10_20_c1_aux_s_items >>
  rpt conj_tac >> metis_tac[]
QED

(* aux for 10.20-c1: the result of a step from the overlap with parameter name w has one Parameter, of order 4 and name w, and noOfPars is 4 *)
Theorem fagt_10_20_c1_aux_s_first:
  !w P0 P1 tP D k f n g h.
    (w = [] \/ w = [26]) /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_addParameter_L,mm_addParameter_tL)
      (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR)
      mm_addParameter_k mm_addParameter_k c1020s_K (c1020s_o w) D k f ((P0,P1),tP) n g /\
    is_hom mm_sig P1 mm_D h ==>
    c1020s_all P0 (FST tP) h w /\ c1020s_ex P0 (FST tP) h w /\
    !a. a IN P0.ENA /\ (FST tP).fENA a = MM_ena T_noOfPars ==> c1020s_nv h (P0.targetNA a) = 4
Proof
  rpt gen_tac >> REWRITE_TAC[c1020s_K_def] >> strip_tac >>
  drule_all fagt_10_20_c1_aux_s_step >> strip_tac >>
  drule fagt_10_20_c1_aux_s_rigid >> strip_tac >>
  `mm_vn IN mm_T.carrier (MM_sort DS_nat) /\ mm_vp IN mm_T.carrier (MM_sort DS_string)` by
    simp[fagt_9_6_u1_aux_terms] >>
  `SND (c1020s_o w) (MM_sort DS_nat) mm_vn = MM_val (V_nat 3) /\
   SND (c1020s_o w) (MM_sort DS_string) mm_vp = MM_val (V_string w)` by
    simp[c1020s_o_def, c915_mor_def, fagt_10_20_c1_aux_s_dvval] >>
  `hT (MM_sort DS_nat) mm_vn = MM_val (V_nat 3) /\
   hT (MM_sort DS_string) mm_vp = MM_val (V_string w)` by metis_tac[] >>
  `c1020s_nv hT mm_n1 = 4` by
    (imp_res_tac fagt_10_16_c2_aux_b_n1 >> simp[c1020s_nv_def] >> simp[c1016b_num_def]) >>
  qpat_assum `c1016b_st mm_addParameter_L _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_s_L) >>
  qpat_assum `c1016b_st mm_addParameter_R _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_s_R) >>
  `c1020s_Kg.ENA = {MM_it 4} /\ c1020s_Kg.EEA = {}` by simp[c1020s_Kg_def, c1020s_F_def, mm_gr_def] >>
  `(!d. d IN D0.ENA ==> f0.fENA d IN c1020s_Kg.ENA) /\ (!d. d IN D0.EEA ==> f0.fEEA d IN c1020s_Kg.EEA)` by
    (rpt (qpat_x_assum `c1016b_st _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [c1016b_st_def, c1016b_sp_def])) >> metis_tac[]) >>
  `(!d. d NOTIN D0.ENA) /\ !d. d NOTIN D0.EEA` by metis_tac[IN_SING, NOT_IN_EMPTY] >>
  `MM_ena T_pname <> MM_ena T_noOfPars /\ MM_ena T_pname <> MM_ena T_kind /\
   MM_ena T_noOfPars <> MM_ena T_kind` by simp[] >>
  REWRITE_TAC[c1020s_all_def, c1020s_ex_def] >> rpt conj_tac >> metis_tac[]
QED

(* aux for 10.20-c1: a further step by addParameter gives order 5, so the Parameters of order 4 stay as they are *)
Theorem fagt_10_20_c1_aux_s_second:
  !P0 P1 tP m D k f X0 X1 tX n g h.
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_addParameter_L,mm_addParameter_tL)
      (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR)
      mm_addParameter_k mm_addParameter_k ((P0,P1),tP) m D k f ((X0,X1),tX) n g /\
    is_hom mm_sig X1 mm_D h ==>
    ?hP. is_hom mm_sig P1 mm_D hP /\
      ((!a. a IN P0.ENA /\ (FST tP).fENA a = MM_ena T_noOfPars ==> c1020s_nv hP (P0.targetNA a) = 4) ==>
       !w. (c1020s_all P0 (FST tP) hP w ==> c1020s_all X0 (FST tX) h w) /\
           (c1020s_ex P0 (FST tP) hP w ==> c1020s_ex X0 (FST tX) h w))
Proof
  rpt gen_tac >> strip_tac >> drule_all fagt_10_20_c1_aux_s_step >> strip_tac >>
  qexists_tac `hG` >> conj_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_assum `c1016b_st mm_addParameter_L _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_s_L) >>
  qpat_assum `c1016b_st mm_addParameter_R _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_s_R) >>
  `c1020s_nv hT mm_vn = 4` by metis_tac[] >>
  `c1020s_nv hT mm_n1 = 5` by
    (imp_res_tac fagt_10_16_c2_aux_b_n1 >> fs[c1020s_nv_def]) >>
  `c1016b_mor D0 dt (c1020s_nv hD) P0 (FST tP) (c1020s_nv hG) f0 /\
   c1016b_mor D0 dt (c1020s_nv hD) X0 (FST tX) (c1020s_nv h) g0 /\ c1016b_inj D0 g0 /\ c1016b_inj D0 f0` by
    metis_tac[c1016b_st_def] >>
  rpt (qpat_x_assum `c1016b_st _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `c1016b_mor _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_mor_def])) >>
  qpat_x_assum `c1016b_inj _ g0` (strip_assume_tac o REWRITE_RULE [c1016b_inj_def]) >>
  `MM_ena T_pname <> MM_ena T_noOfPars /\ MM_ena T_pname <> MM_ena T_kind /\ 5 <> 4n` by simp[] >>
  gen_tac >> conj_tac
  >- (REWRITE_TAC[c1020s_all_def] >> rpt strip_tac >>
      `b <> (FST n).fEEA (MM_it 10)` by metis_tac[] >>
      `?e. e IN D0.EEA /\ g0.fEEA e = b` by metis_tac[] >>
      `X0.targetG (X0.sourceEA b) = g0.fVG (D0.targetG (D0.sourceEA e)) /\
       D0.targetG (D0.sourceEA e) IN D0.VG` by metis_tac[] >>
      `a <> (FST n).fENA (MM_it 8)` by metis_tac[] >>
      `?d. d IN D0.ENA /\ g0.fENA d = a` by metis_tac[] >>
      `D0.sourceNA d = D0.targetG (D0.sourceEA e)` by metis_tac[] >>
      `dt.fENA d = MM_ena T_pname` by metis_tac[] >>
      `hG (MM_sort DS_string) (P0.targetNA (f0.fENA d)) = MM_val (V_string w)` by
        (qpat_x_assum `!a b. _ ==> _ = MM_val (V_string w)` (qspecl_then [`f0.fENA d`,`f0.fEEA e`] irule) >>
         rpt conj_tac >> metis_tac[]) >>
      metis_tac[])
  >> REWRITE_TAC[c1020s_ex_def] >> strip_tac >>
  `?e. e IN D0.EEA /\ f0.fEEA e = b` by
    (qpat_x_assum `!b. b IN P0.EEA ==> _` (qspec_then `b` mp_tac) >> asm_rewrite_tac[]) >>
  `a <> (FST m).fENA (MM_it 4)` by
    (strip_tac >> qpat_x_assum `(FST tP).fENA a = MM_ena T_pname` mp_tac >>
     asm_rewrite_tac[] >> simp_tac (srw_ss()) []) >>
  `?d. d IN D0.ENA /\ f0.fENA d = a` by
    (qpat_x_assum `!a. a IN P0.ENA ==> _` (qspec_then `a` mp_tac) >> asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `!b. b IN X0.EEA ==> _` kall_tac) >>
  rpt (qpat_x_assum `!a. a IN X0.ENA ==> _` kall_tac) >>
  `dt.fENA d = MM_ena T_pname` by metis_tac[] >>
  `D0.sourceNA d IN D0.VG /\ D0.targetG (D0.sourceEA e) IN D0.VG /\
   f0.fVG (D0.sourceNA d) = f0.fVG (D0.targetG (D0.sourceEA e))` by metis_tac[] >>
  `D0.sourceNA d = D0.targetG (D0.sourceEA e)` by metis_tac[c1016b_inj_def] >>
  qexistsl_tac [`g0.fENA d`,`g0.fEEA e`] >> rpt conj_tac >> metis_tac[]
QED

(* aux for 10.20-c1: the names of the Parameters of order 4 agree along a typed morphism *)
Theorem fagt_10_20_c1_aux_s_mor:
  !X0 X1 tX Y0 Y1 tY i h w w'.
    i IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((Y0,Y1),tY) ((X0,X1),tX) /\
    is_hom mm_sig X1 mm_D h ==>
    ?hY. is_hom mm_sig Y1 mm_D hY /\
         (c1020s_all X0 (FST tX) h w /\ c1020s_ex Y0 (FST tY) hY w' ==> w = w')
Proof
  rpt strip_tac >> drule fagt_10_16_c2_aux_b_mor >> strip_tac >> BasicProvers.VAR_EQ_TAC >>
  `?hY. is_hom mm_sig Y1 mm_D hY /\ !s x. x IN Y1.carrier s ==> h s (SND f s x) = hY s x` by
    (qexists_tac `\s x. if x IN Y1.carrier s then h s (SND f s x) else ARB` >> conj_tac
     >- (irule fagt_8_11_c1_aux_hom >> metis_tac[]) >> simp_tac bool_ss []) >>
  qexists_tac `hY` >> conj_tac >- first_assum ACCEPT_TAC >>
  `c1016b_mor Y0 (FST tY) (c1020s_nv hY) X0 (FST tX) (c1020s_nv h) (FST f)` by
    (irule fagt_10_16_c2_aux_b_mk >> REWRITE_TAC[c1020s_nv_def] >> metis_tac[]) >>
  `!a. a IN Y0.ENA /\ (FST tY).fENA a = MM_ena T_pname ==>
       h (MM_sort DS_string) (X0.targetNA ((FST f).fENA a)) = hY (MM_sort DS_string) (Y0.targetNA a)` by
    (rpt strip_tac >> irule fagt_10_20_c1_aux_s_pn >> metis_tac[]) >>
  qpat_x_assum `c1016b_mor _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_mor_def]) >>
  REWRITE_TAC[c1020s_all_def, c1020s_ex_def] >> strip_tac >>
  `h (MM_sort DS_string) (X0.targetNA ((FST f).fENA a)) = MM_val (V_string w)` by
    (qpat_x_assum `!a b. _ ==> _ = MM_val (V_string w)` (qspecl_then [`(FST f).fENA a`,`(FST f).fEEA b`] irule) >>
         rpt conj_tac >> metis_tac[]) >>
  `MM_val (V_string w) = MM_val (V_string w')` by metis_tac[] >> fs[]
QED

(* aux for 10.20-c1: the overlap has the invariant *)
Theorem fagt_10_20_c1_aux_s_INV:
  c1016b_INV c1020s_K
Proof
  REWRITE_TAC[c1016b_INV_def, c1020s_K_def, FST, SND] >>
  qexists_tac `\s x. if x IN mm_D.carrier s then x else ARB` >> conj_tac
  >- (irule fagt_10_16_c2_aux_b_id >> simp[fagt_9_6_u1_aux_alg]) >>
  simp[c1016b_ci_def, c1020s_Kg_def, c1020s_F_def, mm_gr_def]
QED

(* aux for 10.20-c1: addParameter keeps the invariant *)
Theorem fagt_10_20_c1_aux_s_stepINV:
  !G m D k f H n g.
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_addParameter_L,mm_addParameter_tL)
      (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR)
      mm_addParameter_k mm_addParameter_k G m D k f H n g /\ c1016b_INV G ==> c1016b_INV H
Proof
  rpt strip_tac >> `mm_addParameter IN mm_P` by simp[mm_P_def] >>
  pop_assum (strip_assume_tac o MATCH_MP fagt_10_16_c2_aux_b_prods o REWRITE_RULE [mm_addParameter_def]) >>
  metis_tac[fagt_10_16_c2_aux_b_step]
QED

(* aux for 10.20-c1: the printed case (1) of Claim 10.20-c1 fails *)
Theorem fagt_10_20_c1_aux_c1r:
  c1020_c1r
Proof
  REWRITE_TAC[c1020_c1r_def] >> strip_assume_tac fagt_10_20_c1_aux_s_cp >>
  goal_assum (first_assum o mp_then Any mp_tac) >>
  qpat_x_assum `c1020_cp _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [c1020_cp_def, mm_addParameter_def, fagt_10_13_def]) >>
  REWRITE_TAC[mm_addParameter_def, c1020_step_def] >> strip_tac >>
  `c1016b_INV X1` by metis_tac[fagt_10_20_c1_aux_s_INV, fagt_10_20_c1_aux_s_stepINV] >>
  `?j. j IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom X2 X1` by metis_tac[fagt_A_9_def] >>
  `?A0 A1 tA. P1 = ((A0,A1),tA)` by metis_tac[pair_CASES] >>
  `?B0 B1 tB. P2 = ((B0,B1),tB)` by metis_tac[pair_CASES] >>
  `?U0 U1 tU. X1 = ((U0,U1),tU)` by metis_tac[pair_CASES] >>
  `?V0 V1 tV. X2 = ((V0,V1),tV)` by metis_tac[pair_CASES] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `?h. is_hom mm_sig U1 mm_D h` by metis_tac[c1016b_INV_def, FST, SND] >>
  `?hV. is_hom mm_sig V1 mm_D hV /\
        (c1020s_all U0 (FST tU) h [] /\ c1020s_ex V0 (FST tV) hV [26] ==> [] = [26n])` by
    metis_tac[fagt_10_20_c1_aux_s_mor] >>
  `c1020s_all U0 (FST tU) h []` by
    metis_tac[fagt_10_20_c1_aux_s_first, fagt_10_20_c1_aux_s_second] >>
  `c1020s_ex V0 (FST tV) hV [26]` by
    metis_tac[fagt_10_20_c1_aux_s_first, fagt_10_20_c1_aux_s_second] >>
  fs[]
QED
