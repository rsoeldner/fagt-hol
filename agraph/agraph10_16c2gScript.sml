Theory agraph10_16c2g

Ancestors agraph10_16c2f agraph10_16c2a agraph10_16c3a agraph10_16c2d agraph9_15c1 agraph9_13c2 agraph9_9 agraph9_8 agraph10_13 agraph9_12 agraph9_2 agraph9_1 agraph9_23 agraph12_2c3 agraph9_6u1 agraph9_6u1a agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 catA_28c3 catA_1b algB_11c1 algB_8 algB_7 catA_1 pred_set pair list

(* aux for 10.16-c2: the renaming of L that moves the kept Parameter 3 and its edges 4, 5, 9, 10 to the copy 16 to 20 *)
Definition c16g_r_def:
  c16g_r b x =
    if ~b then x
    else if x = MM_it 3 then MM_it 16 else if x = MM_it 4 then MM_it 17
    else if x = MM_it 5 then MM_it 18 else if x = MM_it 9 then MM_it 19
    else if x = MM_it 10 then MM_it 20 else x
End

(* aux for 10.16-c2: sources, targets and data of L with the copy of the kept Parameter *)
Definition c16g_F_def:
  c16g_F =
    ([(MM_it 4,MM_it 1); (MM_it 5,MM_it 3); (MM_it 7,MM_it 1); (MM_it 8,MM_it 6);
      (MM_it 17,MM_it 1); (MM_it 18,MM_it 16)],
     [(MM_it 4,MM_it 3); (MM_it 5,MM_it 2); (MM_it 7,MM_it 6); (MM_it 8,MM_it 2);
      (MM_it 17,MM_it 16); (MM_it 18,MM_it 2)],
     [(MM_it 9,MM_it 3); (MM_it 10,MM_it 3); (MM_it 11,MM_it 6); (MM_it 12,MM_it 6);
      (MM_it 13,MM_it 1); (MM_it 19,MM_it 16); (MM_it 20,MM_it 16)],
     [(MM_it 9,mm_vp); (MM_it 10,mm_vk); (MM_it 11,mm_vp); (MM_it 12,mm_vk); (MM_it 13,mm_n1);
      (MM_it 19,mm_vp); (MM_it 20,mm_vk)],
     [(MM_it 14,MM_it 7)],
     [(MM_it 14,mm_n1)])
End

(* aux for 10.16-c2: the types of L and of the copy of the kept Parameter *)
Definition c16g_typ_def:
  c16g_typ = [(MM_it 16,MM_vg T_Parameter); (MM_it 17,MM_eg T_param); (MM_it 18,MM_eg T_type);
              (MM_it 19,MM_ena T_pname); (MM_it 20,MM_ena T_kind)] ++ mm_checkNewParameter_typ
End

(* aux for 10.16-c2: the overlap, L of checkNewParameter, with a second kept Parameter if b *)
Definition c16g_K_def:
  c16g_K b = mm_gr mm_T c16g_F
    ({MM_it 1; MM_it 2; MM_it 3; MM_it 6} UNION (if b then {MM_it 16} else {}))
    ({MM_it 4; MM_it 5; MM_it 7; MM_it 8} UNION (if b then {MM_it 17; MM_it 18} else {}))
    ({MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} UNION (if b then {MM_it 19; MM_it 20} else {}))
    {MM_it 14}
End

(* aux for 10.16-c2: the typed attributed overlap *)
Definition c16g_Q_def:
  c16g_Q b = ((c16g_K b, mm_T), mm_ty mm_T c16g_typ (c16g_K b))
End

(* aux for 10.16-c2: the match of checkNewParameter that renames by c16g_r and keeps the data *)
Definition c16g_m_def:
  c16g_m b = c16f_mor mm_T mm_checkNewParameter_L (c16g_r b) (\x. x)
End

(* aux for 10.16-c2: the items of the overlap in W *)
Definition c16g_e_def:
  c16g_e = mm_fn
    [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 4); (MM_it 16,MM_it 5); (MM_it 6,MM_it 6);
     (MM_it 4,MM_it 7); (MM_it 17,MM_it 8); (MM_it 7,MM_it 9); (MM_it 5,MM_it 10); (MM_it 18,MM_it 11);
     (MM_it 8,MM_it 12); (MM_it 9,MM_it 17); (MM_it 19,MM_it 18); (MM_it 11,MM_it 19); (MM_it 10,MM_it 20);
     (MM_it 20,MM_it 21); (MM_it 12,MM_it 22); (MM_it 13,MM_it 14); (MM_it 14,MM_it 25)]
End

(* aux for 10.16-c2: the values of c16g_e *)
Theorem fagt_10_16_c2_aux_ge:
  c16g_e (MM_it 1) = MM_it 1 /\ c16g_e (MM_it 2) = MM_it 2 /\ c16g_e (MM_it 3) = MM_it 4 /\
  c16g_e (MM_it 16) = MM_it 5 /\ c16g_e (MM_it 6) = MM_it 6 /\ c16g_e (MM_it 4) = MM_it 7 /\
  c16g_e (MM_it 17) = MM_it 8 /\ c16g_e (MM_it 7) = MM_it 9 /\ c16g_e (MM_it 5) = MM_it 10 /\
  c16g_e (MM_it 18) = MM_it 11 /\ c16g_e (MM_it 8) = MM_it 12 /\ c16g_e (MM_it 9) = MM_it 17 /\
  c16g_e (MM_it 19) = MM_it 18 /\ c16g_e (MM_it 11) = MM_it 19 /\ c16g_e (MM_it 10) = MM_it 20 /\
  c16g_e (MM_it 20) = MM_it 21 /\ c16g_e (MM_it 12) = MM_it 22 /\ c16g_e (MM_it 13) = MM_it 14 /\
  c16g_e (MM_it 14) = MM_it 25
Proof
  simp[c16g_e_def, mm_fn_def]
QED

(* aux for 10.16-c2: the embedding of the overlap into W *)
Definition c16g_w_def:
  c16g_w b = c16f_mor mm_T (c16g_K b) c16g_e c16f_dv
End

val c16g_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
               fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, fagt_10_16_c2_aux_fval,
               fagt_10_16_c2_aux_fdv, fagt_B_11_c1_aux_7,
               DISJ_IMP_THM, FORALL_AND_THM, c16g_typ_def, c16g_r_def,
               mm_checkNewParameter_typ_def];

(* aux for 10.16-c2: the matches are morphisms, case F F *)
Theorem fagt_10_16_c2_aux_gmFF:
  (((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL),(c16g_m F,c16g_Q F)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL) (c16g_Q F)
Proof
  simp[mm_checkNewParameter_tL_def, mm_checkNewParameter_L_def, c16g_m_def, c16g_Q_def, c16g_K_def,
       mm_checkNewParameter_F_def, c16g_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp c16g_ss
QED

(* aux for 10.16-c2: the matches are morphisms, case F T *)
Theorem fagt_10_16_c2_aux_gmFT:
  (((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL),(c16g_m F,c16g_Q T)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL) (c16g_Q T)
Proof
  simp[mm_checkNewParameter_tL_def, mm_checkNewParameter_L_def, c16g_m_def, c16g_Q_def, c16g_K_def,
       mm_checkNewParameter_F_def, c16g_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp c16g_ss
QED

(* aux for 10.16-c2: the matches are morphisms, case T T *)
Theorem fagt_10_16_c2_aux_gmTT:
  (((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL),(c16g_m T,c16g_Q T)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL) (c16g_Q T)
Proof
  simp[mm_checkNewParameter_tL_def, mm_checkNewParameter_L_def, c16g_m_def, c16g_Q_def, c16g_K_def,
       mm_checkNewParameter_F_def, c16g_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp c16g_ss
QED

(* aux for 10.16-c2: the two matches are morphisms *)
Theorem fagt_10_16_c2_aux_gm:
  !b b'. (b ==> b') ==>
    (((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL),(c16g_m b,c16g_Q b')) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL) (c16g_Q b')
Proof
  Cases >> Cases >> simp[fagt_10_16_c2_aux_gmFF, fagt_10_16_c2_aux_gmFT, fagt_10_16_c2_aux_gmTT]
QED

(* aux for 10.16-c2: the overlap embeds into W by an M'_2 morphism *)
Theorem fagt_10_16_c2_aux_gw:
  !b. (c16g_Q b,(c16g_w b,c1016_W)) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c16g_Q b) c1016_W /\
      (c16g_Q b,(c16g_w b,c1016_W)) IN agM2 mm_sig mm_SD I mm_TG
Proof
  gen_tac >> conj_asm1_tac
  >- (simp[c16g_Q_def, c16g_w_def, c16g_K_def, c1016_W_def, c1016_Wg_def, c1016_WF_def,
           c16g_F_def] >>
      irule fagt_10_16_c2_aux_fmor >> Cases_on `b` >> rpt conj_tac >>
      TRY (ACCEPT_TAC (REWRITE_RULE [c1016_WF_def] fagt_10_16_c2_aux_fWok)) >>
      simp[DISJ_IMP_THM, FORALL_AND_THM, fagt_10_16_c2_aux_ge] >>
      simp(fagt_10_16_c2_aux_ge :: c1016_Wty_def :: fagt_9_6_u1_aux_car :: fagt_8_5_c2_def :: dsig_carrier_def ::
           REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms :: c16g_ss))
  >> asm_simp_tac (srw_ss()) [agM2_def] >> pop_assum kall_tac >> Cases_on `b` >>
  simp[c16g_Q_def, c16g_w_def, c16g_K_def, c1016_W_def, c1016_Wg_def, c1016_WF_def,
       c16g_F_def, c16f_mor_def, fagt_9_15_c1_aux_gr] >>
  rewrite_tac[INJ_DEF] >> rpt conj_tac >> rpt gen_tac >>
  simp_tac (srw_ss()) [] >> strip_tac >> gvs[fagt_10_16_c2_aux_ge]
QED

(* aux for 10.16-c2: the values of c16g_r *)
Theorem fagt_10_16_c2_aux_grv:
  !b. c16g_r b (MM_it 1) = MM_it 1 /\
      c16g_r b (MM_it 2) = MM_it 2 /\
      c16g_r b (MM_it 6) = MM_it 6 /\
      c16g_r b (MM_it 7) = MM_it 7 /\
      c16g_r b (MM_it 8) = MM_it 8 /\
      c16g_r b (MM_it 11) = MM_it 11 /\
      c16g_r b (MM_it 12) = MM_it 12 /\
      c16g_r b (MM_it 13) = MM_it 13 /\
      c16g_r b (MM_it 14) = MM_it 14 /\
      c16g_r b (MM_it 3) = (if b then MM_it 16 else MM_it 3) /\
      c16g_r b (MM_it 4) = (if b then MM_it 17 else MM_it 4) /\
      c16g_r b (MM_it 5) = (if b then MM_it 18 else MM_it 5) /\
      c16g_r b (MM_it 9) = (if b then MM_it 19 else MM_it 9) /\
      c16g_r b (MM_it 10) = (if b then MM_it 20 else MM_it 10)
Proof
  Cases >> simp[c16g_r_def]
QED

(* aux for 10.16-c2: the match c16g_m on the items of L *)
Theorem fagt_10_16_c2_aux_gmv:
  !b. (!x. x IN {MM_it 1; MM_it 2; MM_it 3; MM_it 6} ==> (FST (c16g_m b)).fVG x = c16g_r b x) /\
      (!x. x IN {MM_it 4; MM_it 5; MM_it 7; MM_it 8} ==> (FST (c16g_m b)).fEG x = c16g_r b x) /\
      (!x. x IN {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} ==>
           (FST (c16g_m b)).fENA x = c16g_r b x) /\
      (FST (c16g_m b)).fEEA (MM_it 14) = MM_it 14
Proof
  simp[c16g_m_def, c16f_mor_def, mm_checkNewParameter_L_def, mm_checkNewParameter_F_def,
       fagt_9_15_c1_aux_gr, fagt_10_16_c2_aux_grv]
QED

(* aux for 10.16-c2: the items of L *)
Theorem fagt_10_16_c2_aux_gL:
  mm_checkNewParameter_L.VG = {MM_it 1; MM_it 2; MM_it 3; MM_it 6} /\
  mm_checkNewParameter_L.EG = {MM_it 4; MM_it 5; MM_it 7; MM_it 8} /\
  mm_checkNewParameter_L.ENA = {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} /\
  mm_checkNewParameter_L.EEA = {MM_it 14}
Proof
  simp[mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr]
QED

(* aux for 10.16-c2: c16g_r is injective on the items of L *)
Theorem fagt_10_16_c2_aux_grj:
  !b x y. x NOTIN {MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20} /\
          y NOTIN {MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20} /\
          c16g_r b x = c16g_r b y ==> x = y
Proof
  rpt gen_tac >> simp[c16g_r_def] >> rw[] >> fs[]
QED

(* aux for 10.16-c2: the matches identify nothing *)
Theorem fagt_10_16_c2_aux_gip:
  !b. ip_vg (mm_checkNewParameter_L,mm_T) (c16g_m b) = {} /\
      ip_eg (mm_checkNewParameter_L,mm_T) (c16g_m b) = {} /\
      ip_ena (mm_checkNewParameter_L,mm_T) (c16g_m b) = {} /\
      ip_eea (mm_checkNewParameter_L,mm_T) (c16g_m b) = {}
Proof
  gen_tac >>
  `!x. x IN mm_checkNewParameter_L.VG \/ x IN mm_checkNewParameter_L.EG \/
       x IN mm_checkNewParameter_L.ENA \/ x IN mm_checkNewParameter_L.EEA ==>
       x NOTIN {MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20}` by
    (simp[mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr] >>
     rpt strip_tac >> gvs[]) >>
  simp[ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def, c16g_m_def, c16f_mor_def, EXTENSION] >>
  metis_tac[fagt_10_16_c2_aux_grj]
QED

(* aux for 10.16-c2: no edge dangles at the deleted node 6 or at an edge *)
Theorem fagt_10_16_c2_aux_gdp:
  !b b'. (b ==> b') ==>
    MM_it 6 NOTIN dp_vg (mm_checkNewParameter_L,mm_T) (c16g_K b',mm_T) (c16g_m b) /\
    dp_eg (mm_checkNewParameter_L,mm_T) (c16g_K b',mm_T) (c16g_m b) = {}
Proof
  rpt gen_tac >> strip_tac >>
  `(!e. e IN (c16g_K b').ENA /\ (c16g_K b').sourceNA e = MM_it 6 ==> e = MM_it 11 \/ e = MM_it 12) /\
   (!e. e IN (c16g_K b').EG /\ ((c16g_K b').sourceG e = MM_it 6 \/ (c16g_K b').targetG e = MM_it 6) ==>
        e = MM_it 7 \/ e = MM_it 8) /\
   (!e. e IN (c16g_K b').EEA ==> e = MM_it 14)` by
    (rewrite_tac[c16g_K_def, c16g_F_def, fagt_9_15_c1_aux_gr] >> Cases_on `b'` >>
     simp_tac (srw_ss()) [] >> rpt conj_tac >> gen_tac >> strip_tac >>
     BasicProvers.VAR_EQ_TAC >> fs[mm_fn_def]) >>
  `(FST (c16g_m b)).fVG (MM_it 6) = MM_it 6 /\ (FST (c16g_m b)).fEG (MM_it 7) = MM_it 7 /\
   (FST (c16g_m b)).fEG (MM_it 8) = MM_it 8 /\ (FST (c16g_m b)).fENA (MM_it 11) = MM_it 11 /\
   (FST (c16g_m b)).fENA (MM_it 12) = MM_it 12 /\ (FST (c16g_m b)).fEEA (MM_it 14) = MM_it 14 /\
   MM_it 7 IN mm_checkNewParameter_L.EG /\ MM_it 8 IN mm_checkNewParameter_L.EG /\
   MM_it 11 IN mm_checkNewParameter_L.ENA /\ MM_it 12 IN mm_checkNewParameter_L.ENA /\
   MM_it 14 IN mm_checkNewParameter_L.EEA` by
    simp[fagt_10_16_c2_aux_gmv, fagt_10_16_c2_aux_gL, fagt_10_16_c2_aux_grv] >>
  simp[dp_vg_def, dp_eg_def, EXTENSION] >> metis_tac[]
QED

(* aux for 10.16-c2: the two matches satisfy the gluing condition *)
Theorem fagt_10_16_c2_aux_ggl:
  !b b'. (b ==> b') ==>
    gluing_condition_AGraphs mm_sig mm_SD (mm_checkNewParameter_L,mm_T) (mm_checkNewParameter_K,mm_T)
      (mm_checkNewParameter_R,mm_T) (c16g_K b',mm_T) mm_checkNewParameter_k mm_checkNewParameter_k
      (c16g_m b)
Proof
  rpt gen_tac >> disch_tac >> drule fagt_10_16_c2_aux_gm >> strip_tac >>
  assume_tac fagt_9_6_u1_aux_checkNewParameter >>
  fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_8_def, fagt_A_28_c3_aux_3, c16g_Q_def] >>
  drule fagt_10_16_c2_aux_gdp >> strip_tac >>
  gvs[fagt_9_8_def, fagt_10_16_c2_aux_gip] >>
  qpat_x_assum `MM_it 6 NOTIN _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  simp[gp_vg_def, mm_checkNewParameter_k_def, mm_inc_def,
       egmor_id_def, fagt_10_16_c2_aux_imid] >>
  rpt strip_tac >>
  `a IN mm_checkNewParameter_L.VG /\ a <> MM_it 6` by
    (conj_tac >- fs[dp_vg_def] >> metis_tac[]) >>
  fs[fagt_10_16_c2_aux_gL, mm_checkNewParameter_K_def, mm_checkNewParameter_F_def,
     fagt_9_15_c1_aux_gr]
QED

(* aux for 10.16-c2: the two overlaps are critical pairs in the language *)
Theorem fagt_10_16_c2_aux_glcp:
  !b. c1016_W IN typed_attr_language fagt_9_6_u1 ==>
      c1016_lcp mm_checkNewParameter mm_checkNewParameter (c16g_Q b) (c16g_m F) (c16g_m b)
Proof
  rpt strip_tac >>
  qspecl_then [`F`,`b`] mp_tac fagt_10_16_c2_aux_gm >>
  qspecl_then [`b`,`b`] mp_tac fagt_10_16_c2_aux_gm >>
  qspecl_then [`F`,`b`] mp_tac fagt_10_16_c2_aux_ggl >>
  qspecl_then [`b`,`b`] mp_tac fagt_10_16_c2_aux_ggl >>
  qspec_then `b` mp_tac fagt_10_16_c2_aux_gw >> simp[] >> rpt strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `?t. c16g_Q b = ((c16g_K b,mm_T),t)` by simp[c16g_Q_def] >>
  `f923_jsurj mm_checkNewParameter_L mm_checkNewParameter_L (c16g_K b) (FST (c16g_m F)) (FST (c16g_m b))` by
    (rpt (pop_assum kall_tac) >> Cases_on `b` >>
     rewrite_tac[f923_jsurj_def, c16g_K_def, c16g_F_def, fagt_10_16_c2_aux_gL,
                 fagt_9_15_c1_aux_gr] >>
     simp_tac (srw_ss()) [] >> dsimp[fagt_10_16_c2_aux_gmv, fagt_10_16_c2_aux_grv]) >>
  `MM_it 13 IN mm_checkNewParameter_L.ENA /\
   MM_it 13 NOTIN IMAGE (FST mm_checkNewParameter_k).fENA mm_checkNewParameter_K.ENA /\
   (FST (c16g_m F)).fENA (MM_it 13) = (FST (c16g_m b)).fENA (MM_it 13)` by
    (rpt (pop_assum kall_tac) >>
     simp[mm_checkNewParameter_k_def, mm_inc_def, egmor_id_def, fagt_10_16_c2_aux_imid] >>
     simp[mm_checkNewParameter_K_def, mm_checkNewParameter_F_def, fagt_10_16_c2_aux_gL,
          fagt_9_15_c1_aux_gr, fagt_10_16_c2_aux_gmv, fagt_10_16_c2_aux_grv] >>
     rpt strip_tac >> gvs[]) >>
  simp[c1016_lcp_def] >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_checkNewParameter_L`,`mm_checkNewParameter_tL`,
               `mm_checkNewParameter_K`,`mm_checkNewParameter_tK`,`mm_checkNewParameter_R`,
               `mm_checkNewParameter_tR`,`mm_checkNewParameter_k`,`mm_checkNewParameter_k`,
               `(c16g_K b,mm_T)`,`t`] mp_tac fagt_10_16_c3_aux_step >>
  disch_then (fn th => qspec_then `c16g_m F` mp_tac th >> qspec_then `c16g_m b` mp_tac th) >>
  impl_tac >- (simp[fagt_9_6_u1_aux_checkNewParameter] >> metis_tac[]) >> strip_tac >>
  impl_tac >- (simp[fagt_9_6_u1_aux_checkNewParameter] >> metis_tac[]) >> strip_tac >>
  rename1 `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ (c16g_m F) D1 k1 f1 P1 n1 g1` >>
  rename1 `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ (c16g_m b) D2 k2 f2 P2 n2 g2` >>
  qexistsl_tac [`D1`,`k1`,`f1`,`P1`,`n1`,`g1`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`,`c1016_W`,
                `(c16g_Q b,(c16g_w b,c1016_W))`] >>
  reverse conj_tac >- (gvs[] >> metis_tac[]) >>
  rewrite_tac[mm_checkNewParameter_def] >>
  irule fagt_10_16_c3_aux_cp >> rewrite_tac[fagt_10_16_c3_aux_pf] >> rpt conj_tac
  >- (qexists_tac `MM_it 13` >> metis_tac[])
  >- (simp[agE2p_def] >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 10.16-c2: the two overlaps have different numbers of nodes *)
Theorem fagt_10_16_c2_aux_gne:
  !GL1 GL2 b b' o1 o2 o1' o2'.
    c1016_sim GL1 GL2 (c16g_Q b,o1,o2) (c16g_Q b',o1',o2') ==> (b <=> b')
Proof
  Cases_on `b` >> Cases_on `b'` >>
  rw[c1016_sim_def, c16g_Q_def, c16g_K_def, c16g_F_def, fagt_9_15_c1_aux_gr] >>
  CCONTR_TAC >> fs[] >> imp_res_tac FINITE_BIJ_CARD >> fs[INSERT_UNION_EQ]
QED

(* aux for 10.16-c2: in a critical pair the match of checkNewParameter does not identify Parameters 3 and 6 *)
Theorem fagt_10_16_c2_aux_g36:
  !p1 Q o1 o2. c1016_lcp p1 mm_checkNewParameter Q o1 o2 ==>
    (FST o2).fVG (MM_it 3) <> (FST o2).fVG (MM_it 6)
Proof
  rpt gen_tac >> PairCases_on `p1` >> PairCases_on `Q` >>
  simp[c1016_lcp_def, fagt_10_13_def, mm_checkNewParameter_def] >>
  strip_tac >>
  qpat_x_assum `attr_dpo_step _ _ _ _ _ (mm_checkNewParameter_L,_) _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >> simp[fagt_9_2_def] >> strip_tac >>
  PairCases_on `D2` >> PairCases_on `k2` >> PairCases_on `f2` >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `gluing_condition_AGraphs mm_sig mm_SD (mm_checkNewParameter_L,mm_T) (mm_checkNewParameter_K,mm_T)
     (mm_checkNewParameter_R,mm_T) (Q0,Q1) mm_checkNewParameter_k mm_checkNewParameter_k o2` by
    (qpat_assum `is_pushout _ (_,((mm_checkNewParameter_L,_),_),_) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     gvs[fagt_8_8_def, fagt_A_28_c3_aux_3] >>
     irule fagt_9_9_aux_8 >> fs[GSYM fagt_8_8_def] >>
     fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >> metis_tac[]) >>
  qpat_x_assum `gluing_condition_AGraphs _ _ _ _ _ _ _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  simp[fagt_9_8_def, ip_vg_def, gp_vg_def] >> rpt strip_tac >>
  qpat_x_assum `!a. a IN mm_checkNewParameter_L.VG /\ (?a'. _) \/ _ ==> _` (qspec_then `MM_it 6` mp_tac) >>
  simp[mm_checkNewParameter_L_def, mm_checkNewParameter_K_def, mm_checkNewParameter_F_def,
       mm_checkNewParameter_k_def, mm_inc_def, egmor_id_def, fagt_9_15_c1_aux_gr] >>
  conj_tac >- (disj1_tac >> qexists_tac `MM_it 3` >> simp[]) >>
  rw[] >> gvs[]
QED

(* aux for 10.16-c2: a match of checkNewParameter read on the items: they lie in g, keep types, sources, targets, and both n+1 have the same value *)
Definition c16g_at_def:
  c16g_at (g : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
          (t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor)
          (f : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) <=>
    (!x. x IN {MM_it 1; MM_it 2; MM_it 3; MM_it 6} ==>
         f.fVG x IN g.VG /\ t.fVG (f.fVG x) = mm_fn mm_checkNewParameter_typ x) /\
    (!x. x IN {MM_it 4; MM_it 5; MM_it 7; MM_it 8} ==>
         f.fEG x IN g.EG /\ t.fEG (f.fEG x) = mm_fn mm_checkNewParameter_typ x) /\
    (!x. x IN {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} ==>
         f.fENA x IN g.ENA /\ t.fENA (f.fENA x) = mm_fn mm_checkNewParameter_typ x) /\
    f.fEEA (MM_it 14) IN g.EEA /\
    g.sourceG (f.fEG (MM_it 4)) = f.fVG (MM_it 1) /\ g.targetG (f.fEG (MM_it 4)) = f.fVG (MM_it 3) /\
    g.sourceG (f.fEG (MM_it 5)) = f.fVG (MM_it 3) /\ g.targetG (f.fEG (MM_it 5)) = f.fVG (MM_it 2) /\
    g.sourceG (f.fEG (MM_it 7)) = f.fVG (MM_it 1) /\ g.targetG (f.fEG (MM_it 7)) = f.fVG (MM_it 6) /\
    g.sourceG (f.fEG (MM_it 8)) = f.fVG (MM_it 6) /\ g.targetG (f.fEG (MM_it 8)) = f.fVG (MM_it 2) /\
    g.sourceNA (f.fENA (MM_it 9)) = f.fVG (MM_it 3) /\ g.sourceNA (f.fENA (MM_it 10)) = f.fVG (MM_it 3) /\
    g.sourceNA (f.fENA (MM_it 11)) = f.fVG (MM_it 6) /\ g.sourceNA (f.fENA (MM_it 12)) = f.fVG (MM_it 6) /\
    g.sourceNA (f.fENA (MM_it 13)) = f.fVG (MM_it 1) /\
    g.sourceEA (f.fEEA (MM_it 14)) = f.fEG (MM_it 7) /\
    g.targetEA (f.fEEA (MM_it 14)) = g.targetNA (f.fENA (MM_it 13)) /\
    f.fVG (MM_it 3) <> f.fVG (MM_it 6)
End

(* aux for 10.16-c2: c16g_at item by item *)
val c16g_ats = SIMP_RULE (srw_ss()) [DISJ_IMP_THM, FORALL_AND_THM, mm_checkNewParameter_typ_def,
                                     mm_fn_def] c16g_at_def;

(* aux for 10.16-c2: an E-graph morphism out of L that keeps types satisfies c16g_at *)
Theorem fagt_10_16_c2_aux_gat:
  !g t f. is_egmor mm_checkNewParameter_L g f /\
          egmor_comp mm_checkNewParameter_L t f = FST mm_checkNewParameter_tL /\
          f.fVG (MM_it 3) <> f.fVG (MM_it 6) ==> c16g_at g t f
Proof
  rpt strip_tac >> fs[mm_checkNewParameter_tL_def] >> imp_res_tac fagt_10_16_c2_aux_fti >>
  qpat_x_assum `egmor_comp _ _ _ = _` kall_tac >>
  `mm_n1 IN BIGUNION (IMAGE mm_T.carrier mm_SD)` by
    (simp[PULL_EXISTS] >> qexists_tac `MM_sort DS_nat` >>
     simp[fagt_9_6_u1_aux_terms, mm_SD_def, dsig_SD_def]) >>
  rewrite_tac[c16g_at_def] >>
  fs[fagt_8_1_egmor_def, mm_checkNewParameter_L_def, mm_checkNewParameter_F_def,
     fagt_9_15_c1_aux_gr] >>
  rpt (qpat_x_assum `!v. v NOTIN _ ==> _` kall_tac) >>
  fs[DISJ_IMP_THM, FORALL_AND_THM, mm_checkNewParameter_typ_def, mm_fn_def] >>
  rpt conj_tac >> metis_tac[]
QED

(* aux for 10.16-c2: the matches of a critical pair, read on the items *)
Theorem fagt_10_16_c2_aux_git:
  !Q o1 o2. c1016_lcp mm_checkNewParameter mm_checkNewParameter Q o1 o2 ==>
    c16g_at (FST (FST Q)) (FST (SND Q)) (FST o1) /\ c16g_at (FST (FST Q)) (FST (SND Q)) (FST o2) /\
    f923_jsurj mm_checkNewParameter_L mm_checkNewParameter_L (FST (FST Q)) (FST o1) (FST o2)
Proof
  rpt gen_tac >> strip_tac >> drule fagt_10_16_c2_aux_fty >>
  imp_res_tac fagt_10_16_c2_aux_lcpsym >> imp_res_tac fagt_10_16_c2_aux_g36 >>
  simp[mm_checkNewParameter_def] >> strip_tac >>
  rpt conj_tac >> irule fagt_10_16_c2_aux_gat >> simp[]
QED

(* aux for 10.16-c2: if the matches share a Parameter or an item of one, they share the Method *)
Theorem fagt_10_16_c2_aux_gsh:
  !g t f1 f2. c16g_at g t f1 /\ c16g_at g t f2 /\ c1016_inv g t /\ f1.fVG (MM_it 1) <> f2.fVG (MM_it 1) ==>
    (!x y. x IN {MM_it 3; MM_it 6} /\ y IN {MM_it 3; MM_it 6} ==> f1.fVG x <> f2.fVG y) /\
    (!x y. x IN {MM_it 4; MM_it 5; MM_it 7; MM_it 8} /\ y IN {MM_it 4; MM_it 5; MM_it 7; MM_it 8} ==>
           f1.fEG x <> f2.fEG y) /\
    (!x y. x IN {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} /\
           y IN {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} ==> f1.fENA x <> f2.fENA y) /\
    f1.fEEA (MM_it 14) <> f2.fEEA (MM_it 14)
Proof
  rpt gen_tac >> strip_tac >>
  `!e1 e2. e1 IN g.EG /\ e2 IN g.EG /\ t.fEG e1 = MM_eg T_param /\ t.fEG e2 = MM_eg T_param /\
           g.targetG e1 = g.targetG e2 ==> e1 = e2` by fs[c1016_inv_def] >>
  qpat_x_assum `c1016_inv _ _` kall_tac >>
  rpt (qpat_x_assum `c16g_at _ _ _` (strip_assume_tac o REWRITE_RULE [c16g_ats])) >>
  `f1.fVG (MM_it 3) <> f2.fVG (MM_it 3) /\ f1.fVG (MM_it 3) <> f2.fVG (MM_it 6) /\
   f1.fVG (MM_it 6) <> f2.fVG (MM_it 3) /\ f1.fVG (MM_it 6) <> f2.fVG (MM_it 6)` by
    (rpt conj_tac >> metis_tac[]) >>
  qpat_x_assum `!e1 e2. _` kall_tac >>
  `f1.fEG (MM_it 7) <> f2.fEG (MM_it 7)` by metis_tac[] >>
  simp_tac (srw_ss() ++ boolSimps.DNF_ss) [] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> 
  TRY (disch_then (fn th => mp_tac (Q.AP_TERM `(g : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph).sourceG` th) >>
         mp_tac (Q.AP_TERM `(t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor).fEG` th)) >>
       asm_simp_tac (srw_ss()) [] >> NO_TAC) >>
  TRY (disch_then (fn th => mp_tac (Q.AP_TERM `(g : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph).sourceNA` th) >>
         mp_tac (Q.AP_TERM `(t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor).fENA` th)) >>
       asm_simp_tac (srw_ss()) [] >> NO_TAC) >>
  metis_tac[]
QED

(* aux for 10.16-c2: in a critical pair the two Methods are identified *)
Theorem fagt_10_16_c2_aux_g11:
  !Q o1 o2. c1016_lcp mm_checkNewParameter mm_checkNewParameter Q o1 o2 /\
            c1016_inv (FST (FST Q)) (FST (SND Q)) ==>
    (FST o1).fVG (MM_it 1) = (FST o2).fVG (MM_it 1)
Proof
  rpt strip_tac >> drule fagt_10_16_c2_aux_git >> strip_tac >>
  CCONTR_TAC >>
  qspecl_then [`FST (FST Q)`,`FST (SND Q)`,`FST o1`,`FST o2`] mp_tac fagt_10_16_c2_aux_gsh >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `c1016_lcp _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss())
       [c1016_lcp_def, fagt_10_13_def, mm_checkNewParameter_def]) >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  qpat_x_assum `~attr_par_indep _ _ _ _ _ _ _ _ _` mp_tac >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_checkNewParameter_L`,`mm_checkNewParameter_tL`,
    `mm_checkNewParameter_K`,`mm_checkNewParameter_tK`,`mm_checkNewParameter_R`,
    `mm_checkNewParameter_tR`,`mm_checkNewParameter_k`,`mm_checkNewParameter_k`,
    `mm_T`,`mm_checkNewParameter_L`,`mm_checkNewParameter_tL`,
    `mm_checkNewParameter_K`,`mm_checkNewParameter_tK`,`mm_checkNewParameter_R`,
    `mm_checkNewParameter_tR`,`mm_checkNewParameter_k`,`mm_checkNewParameter_k`,`Q`,
    `o1`,`D1`,`k1`,`f1`,`P1`,`n1`,`g1`,`o2`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`] mp_tac
    (CONJUNCT1 fagt_9_13_c2) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >> simp[] >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
  qpat_x_assum `f923_jsurj _ _ _ _ _` kall_tac >>
  simp[mm_checkNewParameter_k_def, mm_inc_def, egmor_id_def, fagt_10_16_c2_aux_imid] >>
  rpt (qpat_x_assum `c16g_at _ _ _` (strip_assume_tac o REWRITE_RULE [c16g_ats])) >>
  fs[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[fagt_10_16_c2_aux_gL, mm_checkNewParameter_K_def, mm_checkNewParameter_F_def,
       fagt_9_15_c1_aux_gr] >>
  simp[SUBSET_DEF] >> rpt conj_tac >> rpt strip_tac >> gvs[] >> gvs[] >>
  rewrite_tac[EXTENSION, IN_INTER, IN_INSERT, NOT_IN_EMPTY] >> rpt strip_tac >> metis_tac[]
QED

(* aux for 10.16-c2: with one Method the matches share all but the kept Parameter, and all if they share it *)
Theorem fagt_10_16_c2_aux_gall:
  !g t f1 f2. c16g_at g t f1 /\ c16g_at g t f2 /\ c1016_inv g t /\ f1.fVG (MM_it 1) = f2.fVG (MM_it 1) ==>
    f2.fVG (MM_it 6) = f1.fVG (MM_it 6) /\ f2.fVG (MM_it 2) = f1.fVG (MM_it 2) /\
    f2.fEG (MM_it 7) = f1.fEG (MM_it 7) /\ f2.fEG (MM_it 8) = f1.fEG (MM_it 8) /\
    f2.fENA (MM_it 11) = f1.fENA (MM_it 11) /\ f2.fENA (MM_it 12) = f1.fENA (MM_it 12) /\
    f2.fENA (MM_it 13) = f1.fENA (MM_it 13) /\ f2.fEEA (MM_it 14) = f1.fEEA (MM_it 14) /\
    (f1.fVG (MM_it 3) = f2.fVG (MM_it 3) ==>
       f2.fEG (MM_it 4) = f1.fEG (MM_it 4) /\ f2.fEG (MM_it 5) = f1.fEG (MM_it 5) /\
       f2.fENA (MM_it 9) = f1.fENA (MM_it 9) /\ f2.fENA (MM_it 10) = f1.fENA (MM_it 10))
Proof
  rpt gen_tac >> strip_tac >>
  rpt (qpat_x_assum `c16g_at _ _ _` (strip_assume_tac o REWRITE_RULE [c16g_ats])) >>
  qpat_x_assum `c1016_inv _ _` (fn th =>
    let val [c1,c2,c3,c4,c5] = CONJUNCTS (REWRITE_RULE [c1016_inv_def] th) in
        qspecl_then [`f2.fENA (MM_it 13)`,`f1.fENA (MM_it 13)`] mp_tac c3 >>
        impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
        qspecl_then [`f2.fEEA (MM_it 14)`,`f1.fEEA (MM_it 14)`] mp_tac c5 >>
        impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
        `f2.fEG (MM_it 7) = f1.fEG (MM_it 7)` by metis_tac[] >>
        `f2.fVG (MM_it 6) = f1.fVG (MM_it 6)` by metis_tac[] >>
        qspecl_then [`f2.fEG (MM_it 8)`,`f1.fEG (MM_it 8)`] mp_tac c2 >>
        impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
        `f2.fVG (MM_it 2) = f1.fVG (MM_it 2)` by metis_tac[] >>
        qspecl_then [`f2.fENA (MM_it 11)`,`f1.fENA (MM_it 11)`] mp_tac c3 >>
        impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
        qspecl_then [`f2.fENA (MM_it 12)`,`f1.fENA (MM_it 12)`] mp_tac c3 >>
        impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
        rpt (conj_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
        qspecl_then [`f2.fEG (MM_it 4)`,`f1.fEG (MM_it 4)`] mp_tac c1 >>
        impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
        qspecl_then [`f2.fEG (MM_it 5)`,`f1.fEG (MM_it 5)`] mp_tac c2 >>
        impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
        qspecl_then [`f2.fENA (MM_it 9)`,`f1.fENA (MM_it 9)`] mp_tac c3 >>
        impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
        qspecl_then [`f2.fENA (MM_it 10)`,`f1.fENA (MM_it 10)`] mp_tac c3 >>
        impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
        rpt conj_tac >> first_assum ACCEPT_TAC
    end)
QED

(* aux for 10.16-c2: a map with distinct values on a list is a bijection onto them *)
Theorem fagt_10_16_c2_aux_gbij:
  !f l t. ALL_DISTINCT (MAP f l) /\ set (MAP f l) = t ==> BIJ f (set l) t
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF, MEM_MAP] >>
  metis_tac[ALL_DISTINCT_MAP_INJ, EL_ALL_DISTINCT_EL_EQ, MEM_EL, LENGTH_MAP, EL_MAP]
QED

(* aux for 10.16-c2: every critical pair is isomorphic to one of the two overlaps, b when the kept Parameters differ *)
Theorem fagt_10_16_c2_aux_gcpl:
  !Q o1 o2. c1016_lcp mm_checkNewParameter mm_checkNewParameter Q o1 o2 /\
            c1016_inv (FST (FST Q)) (FST (SND Q)) ==>
    ?b. c1016_sim mm_checkNewParameter_L mm_checkNewParameter_L (c16g_Q b,c16g_m F,c16g_m b) (Q,o1,o2)
Proof
  rpt strip_tac >> `?g d t u. Q = ((g,d),t,u)` by metis_tac[pairTheory.PAIR] >>
  `?f1 h1 f2 h2. o1 = (f1,h1) /\ o2 = (f2,h2)` by metis_tac[pairTheory.PAIR] >>
  imp_res_tac fagt_10_16_c2_aux_g11 >> drule fagt_10_16_c2_aux_git >> strip_tac >> gvs[] >>
  qpat_x_assum `c1016_lcp _ _ _ _ _` kall_tac >>
  qspecl_then [`g`,`t`,`f1`,`f2`] mp_tac fagt_10_16_c2_aux_gall >> impl_tac >- simp[] >>
  qpat_x_assum `c1016_inv _ _` kall_tac >> strip_tac >>
  qexists_tac `f1.fVG (MM_it 3) <> f2.fVG (MM_it 3)` >>
  rpt (qpat_x_assum `c16g_at _ _ _` (strip_assume_tac o REWRITE_RULE [c16g_ats])) >>
  `f1.fEG (MM_it 4) <> f1.fEG (MM_it 7) /\ f1.fEG (MM_it 5) <> f1.fEG (MM_it 8) /\
   f1.fENA (MM_it 9) <> f1.fENA (MM_it 11) /\ f1.fENA (MM_it 10) <> f1.fENA (MM_it 12) /\
   f2.fEG (MM_it 4) <> f1.fEG (MM_it 7) /\ f2.fEG (MM_it 5) <> f1.fEG (MM_it 8) /\
   f2.fENA (MM_it 9) <> f1.fENA (MM_it 11) /\ f2.fENA (MM_it 10) <> f1.fENA (MM_it 12)` by
    metis_tac[] >>
  fs[f923_jsurj_def] >>
  simp[c1016_sim_def, c16g_Q_def] >>
  qexistsl_tac [`\x. if x = MM_it 16 then f2.fVG (MM_it 3) else f1.fVG x`,
                `\x. if x = MM_it 17 then f2.fEG (MM_it 4) else
                     if x = MM_it 18 then f2.fEG (MM_it 5) else f1.fEG x`,
                `\x. if x = MM_it 19 then f2.fENA (MM_it 9) else
                     if x = MM_it 20 then f2.fENA (MM_it 10) else f1.fENA x`, `f1.fEEA`] >>
  Cases_on `f1.fVG (MM_it 3) = f2.fVG (MM_it 3)`
  >- (fs[c16g_K_def, c16g_F_def, fagt_10_16_c2_aux_gL, fagt_10_16_c2_aux_gmv, fagt_10_16_c2_aux_grv,
         fagt_9_15_c1_aux_gr, DISJ_IMP_THM, FORALL_AND_THM] >>
      rpt conj_tac >>
      (simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >> rpt strip_tac >> gvs[] >>
       TRY (qpat_x_assum `x IN _` (fn th => first_x_assum (strip_assume_tac o C MATCH_MP th)) >>
            gvs[] >> dsimp[] >> NO_TAC) >>
       CCONTR_TAC >> gvs[]))
  >> `f1.fEG (MM_it 4) <> f2.fEG (MM_it 4) /\ f1.fEG (MM_it 5) <> f2.fEG (MM_it 5) /\
      f1.fENA (MM_it 9) <> f2.fENA (MM_it 9) /\ f1.fENA (MM_it 10) <> f2.fENA (MM_it 10)` by
    metis_tac[] >>
  qpat_x_assum `!x. x IN g.EEA ==> _` (fn eea => qpat_x_assum `!x. x IN g.ENA ==> _` (fn ena =>
    qpat_x_assum `!x. x IN g.EG ==> _` (fn eg => qpat_x_assum `!x. x IN g.VG ==> _` (fn vg =>
      map_every (assume_tac o REWRITE_RULE [fagt_10_16_c2_aux_gL]) [vg, eg, ena, eea])))) >>
  `g.VG = {f1.fVG (MM_it 1); f1.fVG (MM_it 2); f1.fVG (MM_it 3); f1.fVG (MM_it 6); f2.fVG (MM_it 3)}` by
    (rewrite_tac[EXTENSION] >> gen_tac >> eq_tac
     >- (disch_then (fn th => first_x_assum (mp_tac o C MATCH_MP th)) >>
         simp_tac (srw_ss()) [] >> strip_tac >>
         rpt BasicProvers.VAR_EQ_TAC >> asm_simp_tac (srw_ss()) [])
     >> rewrite_tac[IN_INSERT, NOT_IN_EMPTY] >> strip_tac >> BasicProvers.VAR_EQ_TAC >>
     first_assum ACCEPT_TAC) >>
  `g.EG = {f1.fEG (MM_it 4); f1.fEG (MM_it 5); f1.fEG (MM_it 7); f1.fEG (MM_it 8); f2.fEG (MM_it 4); f2.fEG (MM_it 5)}` by
    (rewrite_tac[EXTENSION] >> gen_tac >> eq_tac
     >- (disch_then (fn th => first_x_assum (mp_tac o C MATCH_MP th)) >>
         simp_tac (srw_ss()) [] >> strip_tac >>
         rpt BasicProvers.VAR_EQ_TAC >> asm_simp_tac (srw_ss()) [])
     >> rewrite_tac[IN_INSERT, NOT_IN_EMPTY] >> strip_tac >> BasicProvers.VAR_EQ_TAC >>
     first_assum ACCEPT_TAC) >>
  `g.ENA = {f1.fENA (MM_it 9); f1.fENA (MM_it 10); f1.fENA (MM_it 11); f1.fENA (MM_it 12); f1.fENA (MM_it 13); f2.fENA (MM_it 9); f2.fENA (MM_it 10)}` by
    (rewrite_tac[EXTENSION] >> gen_tac >> eq_tac
     >- (disch_then (fn th => first_x_assum (mp_tac o C MATCH_MP th)) >>
         simp_tac (srw_ss()) [] >> strip_tac >>
         rpt BasicProvers.VAR_EQ_TAC >> asm_simp_tac (srw_ss()) [])
     >> rewrite_tac[IN_INSERT, NOT_IN_EMPTY] >> strip_tac >> BasicProvers.VAR_EQ_TAC >>
     first_assum ACCEPT_TAC) >>
  `g.EEA = {f1.fEEA (MM_it 14)}` by
    (rewrite_tac[EXTENSION] >> gen_tac >> eq_tac
     >- (disch_then (fn th => first_x_assum (mp_tac o C MATCH_MP th)) >>
         simp_tac (srw_ss()) [] >> strip_tac >>
         rpt BasicProvers.VAR_EQ_TAC >> asm_simp_tac (srw_ss()) [])
     >> rewrite_tac[IN_INSERT, NOT_IN_EMPTY] >> strip_tac >> BasicProvers.VAR_EQ_TAC >>
     first_assum ACCEPT_TAC) >>
  asm_simp_tac (srw_ss()) [c16g_K_def, c16g_F_def, fagt_10_16_c2_aux_gL, fagt_9_15_c1_aux_gr,
    INSERT_UNION_EQ, DISJ_IMP_THM, FORALL_AND_THM, fagt_10_16_c2_aux_gmv, fagt_10_16_c2_aux_grv] >>
  rpt conj_tac
  >- (qmatch_goalsub_abbrev_tac `BIJ h _ _` >>
      Q.ISPECL_THEN [`h`,`[MM_it 1; MM_it 2; MM_it 3; MM_it 6; MM_it 16]`] mp_tac
        fagt_10_16_c2_aux_gbij >>
      asm_simp_tac (srw_ss()) [Abbr`h`] >> disch_then irule >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (disch_then (mp_tac o Q.AP_TERM `(t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor).fVG`) >>
           asm_simp_tac (srw_ss()) [] >> NO_TAC) >> metis_tac[])
  >- (qmatch_goalsub_abbrev_tac `BIJ h _ _` >>
      Q.ISPECL_THEN [`h`,`[MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 17; MM_it 18]`] mp_tac
        fagt_10_16_c2_aux_gbij >>
      asm_simp_tac (srw_ss()) [Abbr`h`] >> disch_then irule >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (disch_then (mp_tac o Q.AP_TERM `(t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor).fEG`) >>
           asm_simp_tac (srw_ss()) [] >> NO_TAC) >> metis_tac[])
  >- (qmatch_goalsub_abbrev_tac `BIJ h _ _` >>
      Q.ISPECL_THEN [`h`,`[MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13; MM_it 19; MM_it 20]`] mp_tac
        fagt_10_16_c2_aux_gbij >>
      asm_simp_tac (srw_ss()) [Abbr`h`] >> disch_then irule >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (disch_then (mp_tac o Q.AP_TERM `(t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor).fENA`) >>
           asm_simp_tac (srw_ss()) [] >> NO_TAC) >> metis_tac[])
  >> simp[BIJ_DEF, INJ_DEF, SURJ_DEF]
QED

(* aux for 10.16-c2: (checkNewParameter, checkNewParameter) has 2 critical pairs in the language *)
Theorem fagt_10_16_c2_aux_pCC:
  c1016_W IN typed_attr_language fagt_9_6_u1 /\
  (!Q o1 o2. c1016_lcp mm_checkNewParameter mm_checkNewParameter Q o1 o2 ==>
             c1016_inv (FST (FST Q)) (FST (SND Q))) ==>
  c1016_cpn mm_checkNewParameter mm_checkNewParameter 2
Proof
  strip_tac >> imp_res_tac fagt_10_16_c2_aux_glcp >>
  `FST (FST (SND mm_checkNewParameter)) = mm_checkNewParameter_L` by simp[mm_checkNewParameter_def] >>
  simp[c1016_cpn_def] >>
  qexistsl_tac [`\i. c16g_Q (i = 1)`, `\i. c16g_m F`, `\i. c16g_m (i = 1)`] >>
  rpt conj_tac
  >- simp[]
  >- (rpt strip_tac >> fs[] >> imp_res_tac fagt_10_16_c2_aux_gne >> fs[])
  >> rpt strip_tac >>
  `?b. c1016_sim mm_checkNewParameter_L mm_checkNewParameter_L (c16g_Q b,c16g_m F,c16g_m b) (K0,a1,a2)` by
    metis_tac[fagt_10_16_c2_aux_gcpl] >>
  `c1016_sim mm_checkNewParameter_L mm_checkNewParameter_L (K0,a1,a2) (c16g_Q b,c16g_m F,c16g_m b)` by
    (irule fagt_10_16_c2_aux_sym >> simp[] >>
     `c1016_lcp mm_checkNewParameter mm_checkNewParameter (c16g_Q b) (c16g_m F) (c16g_m b)` by simp[] >>
     drule fagt_10_16_c2_aux_img >> simp[]) >>
  qexists_tac `if b then 1 else 0` >> Cases_on `b` >> fs[]
QED
