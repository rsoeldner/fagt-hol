Theory agraph10_16c2h

Ancestors agraph10_16c2f agraph10_16c2e agraph10_16c2d agraph10_16c2a agraph10_16c3a agraph9_15c1 agraph9_13c2 agraph9_9 agraph9_8 agraph10_13 agraph9_12 agraph9_2 agraph9_1 agraph9_23 agraph12_2c3 agraph9_6u1 agraph9_6u1a agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 catA_28c3 catA_1b algB_16 algB_15 algB_14 algB_11c1 algB_8 algB_7 algB_1 catA_1 pred_set pair list

(* aux for 10.16-c2: the substitution of n+1 for the order of the shared Parameter and y for the other one *)
Definition c16h_sb_def:
  c16h_sb b s v =
    if s = DS_nat then
      (if v = (if b then MV_x else MV_y) then mm_untm mm_n1 else TVar DS_nat MV_y)
    else TVar s v
End

(* aux for 10.16-c2: this substitution on the terms of mm_T *)
Definition c16h_ds_def:
  c16h_ds b x = MM_tm (ext_asg (term_alg dsig mm_X) (c16h_sb b) (mm_untm x))
End

(* aux for 10.16-c2: the assignment n = 2, x = y = 1, strings empty, kinds in *)
Definition c16h_as_def:
  c16h_as s (v : mm_var) =
    case s of DS_nat => V_nat (if v = MV_n then 2 else 1) | DS_string => V_string []
            | DS_pDK => V_pdk PK_in | DS_char => V_char 0
End

(* aux for 10.16-c2: evaluation of the terms of mm_T in mm_D under c16h_as *)
Definition c16h_dv_def:
  c16h_dv x = MM_val (ext_asg fagt_8_5_c2 c16h_as (mm_untm x))
End

(* aux for 10.16-c2: the substitution is a homomorphism from mm_T to mm_T *)
Theorem fagt_10_16_c2_aux_hds:
  !b. is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then c16h_ds b x else ARB)
Proof
  gen_tac >>
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  `is_alg dsig (term_alg dsig mm_X)` by simp[fagt_B_16_aux_alg] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_tm`, `mm_untm`, `term_alg dsig mm_X`, `term_alg dsig mm_X`,
               `b16_bar dsig mm_X (term_alg dsig mm_X) (c16h_sb b)`, `c16h_ds b`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def] >> disch_then irule >>
  simp[mm_untm_def] >> conj_tac
  >- (simp[c16h_ds_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >> rpt gen_tac >> strip_tac >>
  assume_tac fagt_9_6_u1_aux_terms >> simp[c16h_sb_def] >>
  Cases_on `s = DS_nat` >> simp[]
  >- (IF_CASES_TAC >> fs[fagt_9_6_u1_aux_car] >> metis_tac[mm_untm_def, mm_vy_def])
  >> simp[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >>
  Cases_on `s` >> fs[mm_X_def, dsig_def]
QED

(* aux for 10.16-c2: the evaluation is a homomorphism from mm_T to mm_D *)
Theorem fagt_10_16_c2_aux_hdv:
  is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then c16h_dv x else ARB)
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_val`, `mm_unval`, `term_alg dsig mm_X`, `fagt_8_5_c2`,
               `b16_bar dsig mm_X fagt_8_5_c2 c16h_as`, `c16h_dv`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM mm_D_def] >> disch_then irule >>
  simp[mm_untm_def, mm_unval_def] >> conj_tac
  >- (simp[c16h_dv_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[mm_X_def, c16h_as_def, fagt_8_5_c2_def, dsig_carrier_def]
QED

(* aux for 10.16-c2: the values of the terms used *)
Theorem fagt_10_16_c2_aux_hval:
  c16h_ds T mm_vx = mm_n1 /\ c16h_ds T mm_vy = mm_vy /\
  c16h_ds F mm_vy = mm_n1 /\ c16h_ds F mm_vx = mm_vy /\
  c16h_dv mm_n1 = MM_val (V_nat 3) /\ c16h_dv mm_vy = MM_val (V_nat 1) /\
  c16h_dv mm_vp = MM_val (V_string []) /\ c16h_dv mm_vk = MM_val (V_pdk PK_in)
Proof
  simp[c16h_ds_def, c16h_dv_def, mm_vx_def, mm_vy_def, mm_n1_def, mm_vp_def, mm_vk_def,
       mm_untm_def, fagt_B_14_def, c16h_sb_def, c16h_as_def, fagt_9_15_c1_aux_zero,
       fagt_10_16_c2_aux_fop]
QED

(* aux for 10.16-c2: the types of the overlap, the items of checkNewParameter, a third Parameter 16 with param edge 17, and an order 18 *)
Definition c16h_typ_def:
  c16h_typ = (MM_it 16, MM_vg T_Parameter) :: (MM_it 17, MM_eg T_param) ::
             (MM_it 18, MM_eea T_order) :: mm_checkNewParameter_typ
End

(* aux for 10.16-c2: the other Parameter of exchangeParameter, 3 if c and a third one otherwise *)
Definition c16h_q_def:
  c16h_q c = if c then MM_it 3 else MM_it 16
End

(* aux for 10.16-c2: the param edge of the other Parameter *)
Definition c16h_r_def:
  c16h_r c = if c then MM_it 4 else MM_it 17
End

(* aux for 10.16-c2: the overlap, L of checkNewParameter with the other Parameter of exchangeParameter and its order 18 *)
Definition c16h_K_def:
  c16h_K c = mm_gr mm_T
    ([(MM_it 4,MM_it 1); (MM_it 5,MM_it 3); (MM_it 7,MM_it 1); (MM_it 8,MM_it 6); (MM_it 17,MM_it 1)],
     [(MM_it 4,MM_it 3); (MM_it 5,MM_it 2); (MM_it 7,MM_it 6); (MM_it 8,MM_it 2); (MM_it 17,MM_it 16)],
     [(MM_it 9,MM_it 3); (MM_it 10,MM_it 3); (MM_it 11,MM_it 6); (MM_it 12,MM_it 6); (MM_it 13,MM_it 1)],
     [(MM_it 9,mm_vp); (MM_it 10,mm_vk); (MM_it 11,mm_vp); (MM_it 12,mm_vk); (MM_it 13,mm_n1)],
     [(MM_it 14,MM_it 7); (MM_it 18,c16h_r c)],
     [(MM_it 14,mm_n1); (MM_it 18,mm_vy)])
    {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c16h_q c}
    {MM_it 4; MM_it 5; MM_it 7; MM_it 8; c16h_r c}
    {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14; MM_it 18}
End

(* aux for 10.16-c2: the typed attributed overlap *)
Definition c16h_Q_def:
  c16h_Q c = ((c16h_K c, mm_T), mm_ty mm_T c16h_typ (c16h_K c))
End

(* aux for 10.16-c2: the renaming of exchangeParameter, Parameter 1 goes to 6 if b and Parameter 2 otherwise *)
Definition c16h_rn_def:
  c16h_rn b c = mm_fn
    (if b then [(MM_it 1,MM_it 6); (MM_it 2,c16h_q c); (MM_it 3,MM_it 1); (MM_it 4,MM_it 7);
                (MM_it 5,c16h_r c); (MM_it 6,MM_it 14); (MM_it 7,MM_it 18)]
     else [(MM_it 2,MM_it 6); (MM_it 1,c16h_q c); (MM_it 3,MM_it 1); (MM_it 5,MM_it 7);
           (MM_it 4,c16h_r c); (MM_it 7,MM_it 14); (MM_it 6,MM_it 18)])
End

(* aux for 10.16-c2: the match of exchangeParameter *)
Definition c16h_o1_def:
  c16h_o1 b c = c16f_mor mm_T mm_exchangeParameter_L (c16h_rn b c) (c16h_ds b)
End

(* aux for 10.16-c2: the match of checkNewParameter, the inclusion *)
Definition c16h_o2_def:
  c16h_o2 = c16f_mor mm_T mm_checkNewParameter_L (\x. x) (\x. x)
End

(* aux for 10.16-c2: the embedding of the overlap into W *)
Definition c16h_w_def:
  c16h_w c = c16f_mor mm_T (c16h_K c)
     (mm_fn ((if c then [(MM_it 3,MM_it 4); (MM_it 4,MM_it 7); (MM_it 5,MM_it 10);
                         (MM_it 9,MM_it 17); (MM_it 10,MM_it 20)]
              else [(MM_it 3,MM_it 5); (MM_it 4,MM_it 8); (MM_it 5,MM_it 11);
                    (MM_it 9,MM_it 18); (MM_it 10,MM_it 21)]) ++
             [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 16,MM_it 4); (MM_it 17,MM_it 7);
              (MM_it 18,MM_it 23); (MM_it 6,MM_it 6); (MM_it 7,MM_it 9);
              (MM_it 8,MM_it 12); (MM_it 11,MM_it 19); (MM_it 12,MM_it 22);
              (MM_it 13,MM_it 14); (MM_it 14,MM_it 25)])) c16h_dv
End

val c16h_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
               fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, fagt_10_16_c2_aux_hval,
               fagt_10_16_c2_aux_hds, fagt_10_16_c2_aux_hdv, fagt_B_11_c1_aux_7,
               DISJ_IMP_THM, FORALL_AND_THM, mm_exchangeParameter_typ_def, c16h_typ_def,
               mm_checkNewParameter_typ_def, c16h_rn_def, c16h_q_def, c16h_r_def];

(* aux for 10.16-c2: the match of exchangeParameter is a morphism, case T T *)
Theorem fagt_10_16_c2_aux_ho1TT:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16h_o1 T T,c16h_Q T)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16h_Q T)
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16h_o1_def, c16h_Q_def, c16h_K_def,
       mm_exchangeParameter_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp c16h_ss
QED

(* aux for 10.16-c2: the match of exchangeParameter is a morphism, case T F *)
Theorem fagt_10_16_c2_aux_ho1TF:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16h_o1 T F,c16h_Q F)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16h_Q F)
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16h_o1_def, c16h_Q_def, c16h_K_def,
       mm_exchangeParameter_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp c16h_ss
QED

(* aux for 10.16-c2: the match of exchangeParameter is a morphism, case F T *)
Theorem fagt_10_16_c2_aux_ho1FT:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16h_o1 F T,c16h_Q T)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16h_Q T)
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16h_o1_def, c16h_Q_def, c16h_K_def,
       mm_exchangeParameter_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp c16h_ss
QED

(* aux for 10.16-c2: the match of exchangeParameter is a morphism, case F F *)
Theorem fagt_10_16_c2_aux_ho1FF:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16h_o1 F F,c16h_Q F)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16h_Q F)
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16h_o1_def, c16h_Q_def, c16h_K_def,
       mm_exchangeParameter_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp c16h_ss
QED

(* aux for 10.16-c2: the match of exchangeParameter is a morphism *)
Theorem fagt_10_16_c2_aux_ho1:
  !b c.
    (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16h_o1 b c,c16h_Q c)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16h_Q c)
Proof
  Cases >> Cases >>
  simp[fagt_10_16_c2_aux_ho1TT, fagt_10_16_c2_aux_ho1TF, fagt_10_16_c2_aux_ho1FT,
       fagt_10_16_c2_aux_ho1FF]
QED

(* aux for 10.16-c2: the match of checkNewParameter is a morphism, case T *)
Theorem fagt_10_16_c2_aux_ho2T:
  (((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL),(c16h_o2,c16h_Q T)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL) (c16h_Q T)
Proof
  simp[mm_checkNewParameter_tL_def, mm_checkNewParameter_L_def, c16h_o2_def, c16h_Q_def, c16h_K_def,
       mm_checkNewParameter_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp c16h_ss
QED

(* aux for 10.16-c2: the match of checkNewParameter is a morphism, case F *)
Theorem fagt_10_16_c2_aux_ho2F:
  (((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL),(c16h_o2,c16h_Q F)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL) (c16h_Q F)
Proof
  simp[mm_checkNewParameter_tL_def, mm_checkNewParameter_L_def, c16h_o2_def, c16h_Q_def, c16h_K_def,
       mm_checkNewParameter_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp c16h_ss
QED

(* aux for 10.16-c2: the match of checkNewParameter is a morphism *)
Theorem fagt_10_16_c2_aux_ho2:
  !c.
    (((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL),(c16h_o2,c16h_Q c)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL) (c16h_Q c)
Proof
  Cases >> simp[fagt_10_16_c2_aux_ho2T, fagt_10_16_c2_aux_ho2F]
QED

(* aux for 10.16-c2: the overlap embeds into W by an M'_2 morphism *)
Theorem fagt_10_16_c2_aux_hw:
  !c.
    (c16h_Q c,(c16h_w c,c1016_W)) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c16h_Q c) c1016_W /\
    (c16h_Q c,(c16h_w c,c1016_W)) IN agM2 mm_sig mm_SD I mm_TG
Proof
  Cases >>
  (conj_asm1_tac
   >- (simp[c16h_Q_def, c16h_w_def, c16h_K_def, c1016_W_def, c1016_Wg_def, c1016_WF_def] >>
       irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
       TRY (ACCEPT_TAC (REWRITE_RULE [c1016_WF_def] fagt_10_16_c2_aux_fWok)) >>
       simp[DISJ_IMP_THM, FORALL_AND_THM] >>
       simp(c1016_Wty_def :: fagt_9_6_u1_aux_car :: fagt_8_5_c2_def :: dsig_carrier_def ::
            REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms :: c16h_ss))
   >> asm_simp_tac (srw_ss()) [agM2_def] >> pop_assum kall_tac >>
   simp[c16h_Q_def, c16h_w_def, c16h_K_def, c1016_W_def, c1016_Wg_def, c1016_WF_def,
        c16f_mor_def, fagt_9_15_c1_aux_gr, c16h_q_def, c16h_r_def] >>
   rewrite_tac[INJ_DEF] >> rpt conj_tac >> rpt gen_tac >>
   simp_tac (srw_ss()) [] >> strip_tac >> gvs[mm_fn_def])
QED

(* aux for 10.16-c2: the inclusion of L of checkNewParameter identifies nothing *)
Theorem fagt_10_16_c2_aux_hip:
  ip_vg (mm_checkNewParameter_L,mm_T) c16h_o2 = {} /\ ip_eg (mm_checkNewParameter_L,mm_T) c16h_o2 = {} /\
  ip_ena (mm_checkNewParameter_L,mm_T) c16h_o2 = {} /\ ip_eea (mm_checkNewParameter_L,mm_T) c16h_o2 = {}
Proof
  simp[ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def, c16h_o2_def, c16f_mor_def, EXTENSION] >>
  metis_tac[]
QED

(* aux for 10.16-c2: the match of checkNewParameter satisfies the gluing condition *)
Theorem fagt_10_16_c2_aux_hgl2:
  !c.
    gluing_condition_AGraphs mm_sig mm_SD (mm_checkNewParameter_L,mm_T) (mm_checkNewParameter_K,mm_T)
      (mm_checkNewParameter_R,mm_T) (c16h_K c,mm_T) mm_checkNewParameter_k mm_checkNewParameter_k c16h_o2
Proof
  gen_tac >> qspec_then `c` assume_tac fagt_10_16_c2_aux_ho2 >>
  assume_tac fagt_9_6_u1_aux_checkNewParameter >>
  fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_8_def, fagt_A_28_c3_aux_3, c16h_Q_def] >>
  simp[fagt_9_8_def, fagt_10_16_c2_aux_hip] >> rpt (pop_assum kall_tac) >>
  `(c16h_K c).ENA = mm_checkNewParameter_L.ENA` by
    simp[c16h_K_def, mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr] >>
  simp[dp_vg_def, dp_eg_def, c16h_o2_def, c16f_mor_def, fagt_10_16_c2_aux_imid] >>
  simp[gp_vg_def, gp_eg_def, c16h_K_def,
       mm_checkNewParameter_L_def, mm_checkNewParameter_K_def, mm_checkNewParameter_F_def,
       mm_checkNewParameter_k_def, mm_inc_def, egmor_id_def, fagt_9_15_c1_aux_gr,
       fagt_10_16_c2_aux_imid] >>
  Cases_on `c` >> simp[c16h_q_def, c16h_r_def, DISJ_IMP_THM, FORALL_AND_THM, mm_fn_def] >>
  dsimp[mm_fn_def]
QED

(* aux for 10.16-c2: the match of exchangeParameter satisfies the gluing condition *)
Theorem fagt_10_16_c2_aux_hgl1:
  !b c.
    gluing_condition_AGraphs mm_sig mm_SD (mm_exchangeParameter_L,mm_T) (mm_exchangeParameter_K,mm_T)
      (mm_exchangeParameter_R,mm_T) (c16h_K c,mm_T) mm_exchangeParameter_k mm_exchangeParameter_k
      (c16h_o1 b c)
Proof
  rpt gen_tac >> qspecl_then [`b`,`c`] assume_tac fagt_10_16_c2_aux_ho1 >>
  assume_tac fagt_9_6_u1_aux_exchangeParameter >>
  fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_8_def, fagt_A_28_c3_aux_3, c16h_Q_def] >>
  simp[fagt_9_8_def] >> rpt (pop_assum kall_tac) >>
  simp[ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def, dp_vg_def, dp_eg_def,
       gp_vg_def, gp_eg_def, gp_ena_def, gp_eea_def, c16h_o1_def, c16f_mor_def,
       mm_exchangeParameter_L_def, mm_exchangeParameter_K_def, mm_exchangeParameter_F_def,
       mm_exchangeParameter_k_def, mm_inc_def, egmor_id_def, fagt_9_15_c1_aux_gr] >>
  `c16h_rn b c (MM_it 6) <> c16h_rn b c (MM_it 7)` by
    (Cases_on `b` >> simp[c16h_rn_def, mm_fn_def]) >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 10.16-c2: the matches are jointly surjective *)
Theorem fagt_10_16_c2_aux_hjs:
  !b c. f923_jsurj mm_exchangeParameter_L mm_checkNewParameter_L (c16h_K c) (FST (c16h_o1 b c)) (FST c16h_o2)
Proof
  rpt gen_tac >>
  simp[f923_jsurj_def, c16h_K_def, c16h_o1_def, c16h_o2_def, c16f_mor_def,
       mm_exchangeParameter_L_def, mm_exchangeParameter_F_def, mm_checkNewParameter_L_def,
       mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr] >>
  Cases_on `b` >> Cases_on `c` >> simp[c16h_rn_def, mm_fn_def, c16h_q_def, c16h_r_def] >>
  dsimp[] >> rpt conj_tac >> rpt strip_tac >> gvs[]
QED

(* aux for 10.16-c2: the four overlaps are critical pairs in the language *)
Theorem fagt_10_16_c2_aux_hlcp:
  !b c. c1016_W IN typed_attr_language fagt_9_6_u1 ==>
    c1016_lcp mm_exchangeParameter mm_checkNewParameter (c16h_Q c) (c16h_o1 b c) c16h_o2
Proof
  rpt strip_tac >>
  qspecl_then [`b`,`c`] assume_tac fagt_10_16_c2_aux_ho1 >>
  qspec_then `c` assume_tac fagt_10_16_c2_aux_ho2 >>
  qspecl_then [`b`,`c`] assume_tac fagt_10_16_c2_aux_hgl1 >>
  qspec_then `c` assume_tac fagt_10_16_c2_aux_hgl2 >>
  qspec_then `c` strip_assume_tac fagt_10_16_c2_aux_hw >>
  qspecl_then [`b`,`c`] assume_tac fagt_10_16_c2_aux_hjs >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `?t. c16h_Q c = ((c16h_K c,mm_T),t)` by simp[c16h_Q_def] >>
  simp[c1016_lcp_def] >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_exchangeParameter_L`,`mm_exchangeParameter_tL`,
               `mm_exchangeParameter_K`,`mm_exchangeParameter_tK`,`mm_exchangeParameter_R`,
               `mm_exchangeParameter_tR`,`mm_exchangeParameter_k`,`mm_exchangeParameter_k`,
               `(c16h_K c,mm_T)`,`t`,`c16h_o1 b c`]
    mp_tac fagt_10_16_c3_aux_step >>
  impl_tac >- (simp[fagt_9_6_u1_aux_exchangeParameter] >> metis_tac[]) >> strip_tac >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_checkNewParameter_L`,`mm_checkNewParameter_tL`,
               `mm_checkNewParameter_K`,`mm_checkNewParameter_tK`,`mm_checkNewParameter_R`,
               `mm_checkNewParameter_tR`,`mm_checkNewParameter_k`,`mm_checkNewParameter_k`,
               `(c16h_K c,mm_T)`,`t`,`c16h_o2`] mp_tac fagt_10_16_c3_aux_step >>
  impl_tac >- (simp[fagt_9_6_u1_aux_checkNewParameter] >> metis_tac[]) >> strip_tac >>
  rename1 `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ c16h_o2 D2 k2 f2 P2 n2 g2` >>
  qexistsl_tac [`D`,`k`,`f`,`H`,`n`,`g`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`,`c1016_W`,
                `(c16h_Q c,(c16h_w c,c1016_W))`] >>
  reverse conj_tac >- (gvs[] >> metis_tac[]) >>
  simp[mm_exchangeParameter_def, mm_checkNewParameter_def, fagt_10_13_def, fagt_10_16_c3_aux_pf] >>
  reverse conj_tac >- (simp[agE2p_def] >> gvs[]) >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_exchangeParameter_L`,`mm_exchangeParameter_tL`,
    `mm_exchangeParameter_K`,`mm_exchangeParameter_tK`,`mm_exchangeParameter_R`,`mm_exchangeParameter_tR`,
    `mm_exchangeParameter_k`,`mm_exchangeParameter_k`,`mm_T`,`mm_checkNewParameter_L`,`mm_checkNewParameter_tL`,
    `mm_checkNewParameter_K`,`mm_checkNewParameter_tK`,`mm_checkNewParameter_R`,
    `mm_checkNewParameter_tR`,`mm_checkNewParameter_k`,`mm_checkNewParameter_k`,`((c16h_K c,mm_T),t)`,
    `c16h_o1 b c`,`D`,`k`,`f`,`H`,`n`,`g`,`c16h_o2`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`] mp_tac
    (CONJUNCT1 fagt_9_13_c2) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >>
  rpt (pop_assum kall_tac) >>
  `mm_exchangeParameter_K.EEA = {} /\
   MM_it 14 IN IMAGE (FST (c16h_o1 b c)).fEEA mm_exchangeParameter_L.EEA /\
   MM_it 14 IN IMAGE (FST c16h_o2).fEEA mm_checkNewParameter_L.EEA` by
    (simp[mm_exchangeParameter_L_def, mm_exchangeParameter_K_def, mm_exchangeParameter_F_def,
          mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, c16h_o1_def, c16h_o2_def,
          c16f_mor_def, fagt_9_15_c1_aux_gr] >>
     Cases_on `b` >> dsimp[c16h_rn_def, mm_fn_def]) >>
  simp[] >> metis_tac[NOT_IN_EMPTY, IN_INTER]
QED

(* aux for 10.16-c2: an isomorphism of two of the overlaps keeps c, the number of nodes, and b, whether Parameter 1 lies on 6 *)
Theorem fagt_10_16_c2_aux_hne:
  !b c b' c'.
    c1016_sim mm_exchangeParameter_L mm_checkNewParameter_L
      (c16h_Q c,c16h_o1 b c,c16h_o2) (c16h_Q c',c16h_o1 b' c',c16h_o2) ==> b = b' /\ c = c'
Proof
  rpt gen_tac >>
  simp[c1016_sim_def, c16h_Q_def, c16h_K_def, fagt_9_15_c1_aux_gr, c16h_o1_def, c16h_o2_def,
       c16f_mor_def, mm_exchangeParameter_L_def, mm_exchangeParameter_F_def,
       mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  strip_tac >> conj_tac
  >- (`bV (MM_it 6) = MM_it 6` by simp[] >>
      `INJ bV {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c16h_q c}
              {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c16h_q c'}` by fs[BIJ_DEF] >>
      `bV (c16h_q c) = MM_it 6 ==> c16h_q c = MM_it 6` by
        (strip_tac >>
         qpat_x_assum `INJ _ _ _` (irule o CONJUNCT2 o REWRITE_RULE [INJ_DEF]) >> simp[]) >>
      Cases_on `b` >> Cases_on `b'` >> fs[c16h_rn_def, mm_fn_def] >>
      Cases_on `c` >> Cases_on `c'` >> gvs[c16h_q_def])
  >> imp_res_tac FINITE_BIJ_CARD >> Cases_on `c` >> Cases_on `c'` >> fs[c16h_q_def]
QED

(* aux for 10.16-c2: the match of a direct transformation satisfies the gluing condition *)
Theorem fagt_10_16_c2_aux_hglue:
  !GL tL GK tK GR tR l r G m D k f P n g.
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (GL,tL) (GK,tK) (GR,tR) l r G m D k f P n g ==>
    gluing_condition_AGraphs mm_sig mm_SD (GL,mm_T) (GK,mm_T) (GR,mm_T) (FST G) l r m
Proof
  rpt gen_tac >> simp[fagt_9_2_def] >> strip_tac >>
  PairCases_on `G` >> PairCases_on `D` >> PairCases_on `k` >> PairCases_on `f` >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  qpat_assum `is_pushout _ (_,((GL,_),_),_) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  gvs[fagt_8_8_def, fagt_A_28_c3_aux_3] >>
  irule fagt_9_9_aux_8 >> fs[GSYM fagt_8_8_def] >>
  fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >> metis_tac[]
QED

(* aux for 10.16-c2: in a critical pair Parameters 3 and 6 of checkNewParameter and the orders 6 and 7 of exchangeParameter stay distinct *)
Theorem fagt_10_16_c2_aux_h36:
  !Q o1 o2. c1016_lcp mm_exchangeParameter mm_checkNewParameter Q o1 o2 ==>
    (FST o2).fVG (MM_it 3) <> (FST o2).fVG (MM_it 6) /\
    (FST o1).fEEA (MM_it 6) <> (FST o1).fEEA (MM_it 7)
Proof
  rpt gen_tac >>
  simp[c1016_lcp_def, fagt_10_13_def, mm_exchangeParameter_def, mm_checkNewParameter_def] >>
  strip_tac >> imp_res_tac fagt_10_16_c2_aux_hglue >>
  ntac 2 (pop_assum mp_tac) >> rpt (pop_assum kall_tac) >>
  simp[fagt_9_8_def, ip_vg_def, gp_vg_def, ip_eea_def, gp_eea_def] >> rpt strip_tac
  >- (qpat_x_assum `!a. a IN mm_checkNewParameter_L.VG /\ (?a'. _) \/ _ ==> _`
        (qspec_then `MM_it 6` mp_tac) >>
      simp[mm_checkNewParameter_L_def, mm_checkNewParameter_K_def, mm_checkNewParameter_F_def,
           mm_checkNewParameter_k_def, mm_inc_def, egmor_id_def, fagt_9_15_c1_aux_gr] >>
      conj_tac >- (disj1_tac >> qexists_tac `MM_it 3` >> simp[]) >>
      rw[] >> gvs[])
  >> qpat_x_assum `!a. a IN mm_exchangeParameter_L.EEA /\ _ ==> _` (qspec_then `MM_it 6` mp_tac) >>
  simp[mm_exchangeParameter_L_def, mm_exchangeParameter_K_def, mm_exchangeParameter_F_def,
       fagt_9_15_c1_aux_gr] >>
  qexists_tac `MM_it 7` >> simp[]
QED

(* aux for 10.16-c2: the matches of a critical pair, read on the items of the left-hand sides *)
Theorem fagt_10_16_c2_aux_hit:
  !g d t o1 o2. c1016_lcp mm_exchangeParameter mm_checkNewParameter ((g,d),t) o1 o2 ==>
    ?f1 f2 h1 h2 tt u. o1 = (f1,h1) /\ o2 = (f2,h2) /\ t = (tt,u) /\
      is_egmor mm_exchangeParameter_L g f1 /\ is_egmor mm_checkNewParameter_L g f2 /\
      (!x. x IN mm_exchangeParameter_L.VG ==> tt.fVG (f1.fVG x) = mm_fn mm_exchangeParameter_typ x) /\
      (!x. x IN mm_exchangeParameter_L.EG ==> tt.fEG (f1.fEG x) = mm_fn mm_exchangeParameter_typ x) /\
      (!x. x IN mm_checkNewParameter_L.VG ==> tt.fVG (f2.fVG x) = mm_fn mm_checkNewParameter_typ x) /\
      (!x. x IN mm_checkNewParameter_L.EG ==> tt.fEG (f2.fEG x) = mm_fn mm_checkNewParameter_typ x) /\
      (!x. x IN mm_checkNewParameter_L.ENA ==> tt.fENA (f2.fENA x) = mm_fn mm_checkNewParameter_typ x) /\
      f923_jsurj mm_exchangeParameter_L mm_checkNewParameter_L g f1 f2 /\
      f2.fVG (MM_it 3) <> f2.fVG (MM_it 6) /\ f1.fEEA (MM_it 6) <> f1.fEEA (MM_it 7)
Proof
  rpt strip_tac >> imp_res_tac fagt_10_16_c2_aux_h36 >> drule fagt_10_16_c2_aux_fty >>
  PairCases_on `o1` >> PairCases_on `o2` >> PairCases_on `t` >>
  simp[mm_exchangeParameter_def, mm_checkNewParameter_def, mm_exchangeParameter_tL_def,
       mm_checkNewParameter_tL_def] >> strip_tac >>
  imp_res_tac fagt_10_16_c2_aux_fti >> fs[]
QED

(* aux for 10.16-c2: the conflict, a Parameter, param edge or order of exchangeParameter lies on 6, 7 or 14 *)
Theorem fagt_10_16_c2_aux_hcf:
  !Q o1 o2. c1016_lcp mm_exchangeParameter mm_checkNewParameter Q o1 o2 ==>
    (FST o1).fVG (MM_it 1) = (FST o2).fVG (MM_it 6) \/
    (FST o1).fVG (MM_it 2) = (FST o2).fVG (MM_it 6) \/
    (FST o1).fEG (MM_it 4) = (FST o2).fEG (MM_it 7) \/
    (FST o1).fEG (MM_it 5) = (FST o2).fEG (MM_it 7) \/
    (FST o1).fEEA (MM_it 6) = (FST o2).fEEA (MM_it 14) \/
    (FST o1).fEEA (MM_it 7) = (FST o2).fEEA (MM_it 14)
Proof
  rpt strip_tac >> PairCases_on `Q` >> rename1 `((g,d),t0,t1)` >>
  drule fagt_10_16_c2_aux_hit >> strip_tac >> gvs[] >>
  qpat_x_assum `c1016_lcp _ _ _ _ _` mp_tac >>
  simp[c1016_lcp_def, fagt_10_13_def, mm_exchangeParameter_def, mm_checkNewParameter_def] >> strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  qpat_x_assum `~attr_par_indep _ _ _ _ _ _ _ _ _` mp_tac >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_exchangeParameter_L`,`mm_exchangeParameter_tL`,
    `mm_exchangeParameter_K`,`mm_exchangeParameter_tK`,`mm_exchangeParameter_R`,`mm_exchangeParameter_tR`,
    `mm_exchangeParameter_k`,`mm_exchangeParameter_k`,`mm_T`,`mm_checkNewParameter_L`,`mm_checkNewParameter_tL`,
    `mm_checkNewParameter_K`,`mm_checkNewParameter_tK`,`mm_checkNewParameter_R`,
    `mm_checkNewParameter_tR`,`mm_checkNewParameter_k`,`mm_checkNewParameter_k`,`((g,d),t0,t1)`,
    `(f1,h1)`,`D1`,`k1`,`f1'`,`P1`,`n1`,`g1`,`(f2,h2)`,`D2`,`k2`,`f2'`,`P2`,`n2`,`g2`] mp_tac
    (CONJUNCT1 fagt_9_13_c2) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
  disch_tac >> CCONTR_TAC >> qpat_x_assum `~(_ /\ _)` mp_tac >>
  qpat_x_assum `is_egmor _ _ _` kall_tac >> qpat_x_assum `is_egmor _ _ _` kall_tac >>
  qpat_x_assum `f923_jsurj _ _ _ _ _` kall_tac >>
  fs[mm_exchangeParameter_L_def, mm_checkNewParameter_L_def, mm_exchangeParameter_K_def,
     mm_checkNewParameter_K_def, mm_exchangeParameter_k_def, mm_checkNewParameter_k_def, mm_inc_def,
     egmor_id_def, mm_exchangeParameter_F_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr,
     fagt_10_16_c2_aux_imid, DISJ_IMP_THM, FORALL_AND_THM, mm_exchangeParameter_typ_def,
     mm_checkNewParameter_typ_def, mm_fn_def] >>
  rw[SUBSET_DEF, EXTENSION] >> gvs[] >>
  CCONTR_TAC >> gvs[] >> gvs[]
QED

(* aux for 10.16-c2: a match of exchangeParameter keeps sources and targets, item by item *)
Theorem fagt_10_16_c2_aux_hm1:
  !g f. is_egmor mm_exchangeParameter_L g f ==>
    f.fVG (MM_it 1) IN g.VG /\
    f.fVG (MM_it 2) IN g.VG /\
    f.fVG (MM_it 3) IN g.VG /\
    f.fEG (MM_it 4) IN g.EG /\
    f.fEG (MM_it 5) IN g.EG /\
    f.fEEA (MM_it 6) IN g.EEA /\
    f.fEEA (MM_it 7) IN g.EEA /\
    g.sourceG (f.fEG (MM_it 4)) = f.fVG (MM_it 3) /\
    g.sourceG (f.fEG (MM_it 5)) = f.fVG (MM_it 3) /\
    g.targetG (f.fEG (MM_it 4)) = f.fVG (MM_it 1) /\
    g.targetG (f.fEG (MM_it 5)) = f.fVG (MM_it 2) /\
    g.sourceEA (f.fEEA (MM_it 6)) = f.fEG (MM_it 4) /\
    g.sourceEA (f.fEEA (MM_it 7)) = f.fEG (MM_it 5)
Proof
  rpt gen_tac >> disch_then (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `MM_it 1 IN mm_exchangeParameter_L.VG /\
   MM_it 2 IN mm_exchangeParameter_L.VG /\
   MM_it 3 IN mm_exchangeParameter_L.VG /\
   MM_it 4 IN mm_exchangeParameter_L.EG /\
   MM_it 5 IN mm_exchangeParameter_L.EG /\
   MM_it 6 IN mm_exchangeParameter_L.EEA /\
   MM_it 7 IN mm_exchangeParameter_L.EEA /\
   mm_exchangeParameter_L.sourceG (MM_it 4) = MM_it 3 /\
   mm_exchangeParameter_L.sourceG (MM_it 5) = MM_it 3 /\
   mm_exchangeParameter_L.targetG (MM_it 4) = MM_it 1 /\
   mm_exchangeParameter_L.targetG (MM_it 5) = MM_it 2 /\
   mm_exchangeParameter_L.sourceEA (MM_it 6) = MM_it 4 /\
   mm_exchangeParameter_L.sourceEA (MM_it 7) = MM_it 5` by
    simp[mm_exchangeParameter_L_def, mm_exchangeParameter_F_def, fagt_9_15_c1_aux_gr, mm_fn_def] >>
  rpt conj_tac >> metis_tac[]
QED

(* aux for 10.16-c2: a match of checkNewParameter keeps sources and targets, item by item *)
Theorem fagt_10_16_c2_aux_hm2:
  !g f. is_egmor mm_checkNewParameter_L g f ==>
    f.fVG (MM_it 1) IN g.VG /\
    f.fVG (MM_it 2) IN g.VG /\
    f.fVG (MM_it 3) IN g.VG /\
    f.fVG (MM_it 6) IN g.VG /\
    f.fEG (MM_it 4) IN g.EG /\
    f.fEG (MM_it 5) IN g.EG /\
    f.fEG (MM_it 7) IN g.EG /\
    f.fEG (MM_it 8) IN g.EG /\
    f.fENA (MM_it 9) IN g.ENA /\
    f.fENA (MM_it 10) IN g.ENA /\
    f.fENA (MM_it 11) IN g.ENA /\
    f.fENA (MM_it 12) IN g.ENA /\
    f.fENA (MM_it 13) IN g.ENA /\
    f.fEEA (MM_it 14) IN g.EEA /\
    g.sourceG (f.fEG (MM_it 4)) = f.fVG (MM_it 1) /\
    g.sourceG (f.fEG (MM_it 5)) = f.fVG (MM_it 3) /\
    g.sourceG (f.fEG (MM_it 7)) = f.fVG (MM_it 1) /\
    g.sourceG (f.fEG (MM_it 8)) = f.fVG (MM_it 6) /\
    g.targetG (f.fEG (MM_it 4)) = f.fVG (MM_it 3) /\
    g.targetG (f.fEG (MM_it 5)) = f.fVG (MM_it 2) /\
    g.targetG (f.fEG (MM_it 7)) = f.fVG (MM_it 6) /\
    g.targetG (f.fEG (MM_it 8)) = f.fVG (MM_it 2) /\
    g.sourceNA (f.fENA (MM_it 9)) = f.fVG (MM_it 3) /\
    g.sourceNA (f.fENA (MM_it 10)) = f.fVG (MM_it 3) /\
    g.sourceNA (f.fENA (MM_it 11)) = f.fVG (MM_it 6) /\
    g.sourceNA (f.fENA (MM_it 12)) = f.fVG (MM_it 6) /\
    g.sourceNA (f.fENA (MM_it 13)) = f.fVG (MM_it 1) /\
    g.sourceEA (f.fEEA (MM_it 14)) = f.fEG (MM_it 7)
Proof
  rpt gen_tac >> disch_then (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `MM_it 1 IN mm_checkNewParameter_L.VG /\
   MM_it 2 IN mm_checkNewParameter_L.VG /\
   MM_it 3 IN mm_checkNewParameter_L.VG /\
   MM_it 6 IN mm_checkNewParameter_L.VG /\
   MM_it 4 IN mm_checkNewParameter_L.EG /\
   MM_it 5 IN mm_checkNewParameter_L.EG /\
   MM_it 7 IN mm_checkNewParameter_L.EG /\
   MM_it 8 IN mm_checkNewParameter_L.EG /\
   MM_it 9 IN mm_checkNewParameter_L.ENA /\
   MM_it 10 IN mm_checkNewParameter_L.ENA /\
   MM_it 11 IN mm_checkNewParameter_L.ENA /\
   MM_it 12 IN mm_checkNewParameter_L.ENA /\
   MM_it 13 IN mm_checkNewParameter_L.ENA /\
   MM_it 14 IN mm_checkNewParameter_L.EEA /\
   mm_checkNewParameter_L.sourceG (MM_it 4) = MM_it 1 /\
   mm_checkNewParameter_L.sourceG (MM_it 5) = MM_it 3 /\
   mm_checkNewParameter_L.sourceG (MM_it 7) = MM_it 1 /\
   mm_checkNewParameter_L.sourceG (MM_it 8) = MM_it 6 /\
   mm_checkNewParameter_L.targetG (MM_it 4) = MM_it 3 /\
   mm_checkNewParameter_L.targetG (MM_it 5) = MM_it 2 /\
   mm_checkNewParameter_L.targetG (MM_it 7) = MM_it 6 /\
   mm_checkNewParameter_L.targetG (MM_it 8) = MM_it 2 /\
   mm_checkNewParameter_L.sourceNA (MM_it 9) = MM_it 3 /\
   mm_checkNewParameter_L.sourceNA (MM_it 10) = MM_it 3 /\
   mm_checkNewParameter_L.sourceNA (MM_it 11) = MM_it 6 /\
   mm_checkNewParameter_L.sourceNA (MM_it 12) = MM_it 6 /\
   mm_checkNewParameter_L.sourceNA (MM_it 13) = MM_it 1 /\
   mm_checkNewParameter_L.sourceEA (MM_it 14) = MM_it 7` by
    simp[mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr, mm_fn_def] >>
  rpt conj_tac >> metis_tac[]
QED

(* aux for 10.16-c2: the types of the images of the items of L of exchangeParameter *)
Theorem fagt_10_16_c2_aux_ht1:
  !(tt : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor)
   (f : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor).
    (!x. x IN mm_exchangeParameter_L.VG ==> tt.fVG (f.fVG x) = mm_fn mm_exchangeParameter_typ x) /\
    (!x. x IN mm_exchangeParameter_L.EG ==> tt.fEG (f.fEG x) = mm_fn mm_exchangeParameter_typ x) ==>
    tt.fVG (f.fVG (MM_it 1)) = MM_vg T_Parameter /\
    tt.fVG (f.fVG (MM_it 2)) = MM_vg T_Parameter /\
    tt.fVG (f.fVG (MM_it 3)) = MM_vg T_Method /\
    tt.fEG (f.fEG (MM_it 4)) = MM_eg T_param /\
    tt.fEG (f.fEG (MM_it 5)) = MM_eg T_param
Proof
  rpt gen_tac >>
  `MM_it 1 IN mm_exchangeParameter_L.VG /\
   MM_it 2 IN mm_exchangeParameter_L.VG /\
   MM_it 3 IN mm_exchangeParameter_L.VG /\
   MM_it 4 IN mm_exchangeParameter_L.EG /\
   MM_it 5 IN mm_exchangeParameter_L.EG` by
    simp[mm_exchangeParameter_L_def, mm_exchangeParameter_F_def, fagt_9_15_c1_aux_gr] >>
  strip_tac >> res_tac >> fs[mm_fn_def, mm_exchangeParameter_typ_def]
QED

(* aux for 10.16-c2: the types of the images of the items of L of checkNewParameter *)
Theorem fagt_10_16_c2_aux_ht2:
  !(tt : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor)
   (f : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor).
    (!x. x IN mm_checkNewParameter_L.VG ==> tt.fVG (f.fVG x) = mm_fn mm_checkNewParameter_typ x) /\
    (!x. x IN mm_checkNewParameter_L.EG ==> tt.fEG (f.fEG x) = mm_fn mm_checkNewParameter_typ x) /\
    (!x. x IN mm_checkNewParameter_L.ENA ==> tt.fENA (f.fENA x) = mm_fn mm_checkNewParameter_typ x) ==>
    tt.fVG (f.fVG (MM_it 1)) = MM_vg T_Method /\
    tt.fVG (f.fVG (MM_it 2)) = MM_vg T_Class /\
    tt.fVG (f.fVG (MM_it 3)) = MM_vg T_Parameter /\
    tt.fVG (f.fVG (MM_it 6)) = MM_vg T_Parameter /\
    tt.fEG (f.fEG (MM_it 4)) = MM_eg T_param /\
    tt.fEG (f.fEG (MM_it 5)) = MM_eg T_type /\
    tt.fEG (f.fEG (MM_it 7)) = MM_eg T_param /\
    tt.fEG (f.fEG (MM_it 8)) = MM_eg T_type /\
    tt.fENA (f.fENA (MM_it 9)) = MM_ena T_pname /\
    tt.fENA (f.fENA (MM_it 10)) = MM_ena T_kind /\
    tt.fENA (f.fENA (MM_it 11)) = MM_ena T_pname /\
    tt.fENA (f.fENA (MM_it 12)) = MM_ena T_kind /\
    tt.fENA (f.fENA (MM_it 13)) = MM_ena T_noOfPars
Proof
  rpt gen_tac >>
  `MM_it 1 IN mm_checkNewParameter_L.VG /\
   MM_it 2 IN mm_checkNewParameter_L.VG /\
   MM_it 3 IN mm_checkNewParameter_L.VG /\
   MM_it 6 IN mm_checkNewParameter_L.VG /\
   MM_it 4 IN mm_checkNewParameter_L.EG /\
   MM_it 5 IN mm_checkNewParameter_L.EG /\
   MM_it 7 IN mm_checkNewParameter_L.EG /\
   MM_it 8 IN mm_checkNewParameter_L.EG /\
   MM_it 9 IN mm_checkNewParameter_L.ENA /\
   MM_it 10 IN mm_checkNewParameter_L.ENA /\
   MM_it 11 IN mm_checkNewParameter_L.ENA /\
   MM_it 12 IN mm_checkNewParameter_L.ENA /\
   MM_it 13 IN mm_checkNewParameter_L.ENA` by
    simp[mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr] >>
  strip_tac >> res_tac >> fs[mm_fn_def, mm_checkNewParameter_typ_def]
QED

(* aux for 10.16-c2: in a critical pair of a derivable overlap one Parameter of exchangeParameter with its param edge and order lies on 6, 7, 14, and the other one is 3 with 4 or new *)
Theorem fagt_10_16_c2_aux_hid:
  !g d t o1 o2.
    c1016_lcp mm_exchangeParameter mm_checkNewParameter ((g,d),t) o1 o2 /\ c1016_inv g (FST t) ==>
    ?f1 f2 h1 h2 b. o1 = (f1,h1) /\ o2 = (f2,h2) /\
      f1.fVG (MM_it 3) = f2.fVG (MM_it 1) /\
      f1.fVG (if b then MM_it 1 else MM_it 2) = f2.fVG (MM_it 6) /\
      f1.fEG (if b then MM_it 4 else MM_it 5) = f2.fEG (MM_it 7) /\
      f1.fEEA (if b then MM_it 6 else MM_it 7) = f2.fEEA (MM_it 14) /\
      f1.fEEA (if b then MM_it 7 else MM_it 6) <> f2.fEEA (MM_it 14) /\
      f1.fVG (if b then MM_it 2 else MM_it 1) NOTIN
        {f2.fVG (MM_it 1); f2.fVG (MM_it 2); f2.fVG (MM_it 6)} /\
      f1.fEG (if b then MM_it 5 else MM_it 4) NOTIN
        {f2.fEG (MM_it 5); f2.fEG (MM_it 7); f2.fEG (MM_it 8)} /\
      (f1.fVG (if b then MM_it 2 else MM_it 1) = f2.fVG (MM_it 3) <=>
       f1.fEG (if b then MM_it 5 else MM_it 4) = f2.fEG (MM_it 4))
Proof
  rpt strip_tac >>
  drule fagt_10_16_c2_aux_hit >> strip_tac >> gvs[] >>
  drule fagt_10_16_c2_aux_hcf >>
  qpat_x_assum `c1016_lcp _ _ _ _ _` kall_tac >> disch_tac >>
  qpat_x_assum `f923_jsurj _ _ _ _ _` kall_tac >>
  qpat_x_assum `c1016_inv _ _` mp_tac >> rewrite_tac[c1016_inv_def] >>
  disch_then (fn th => assume_tac (cj 1 th) >> assume_tac (cj 4 th)) >>
  pop_assum mp_tac >> pop_assum mp_tac >>
  qpat_x_assum `_ \/ _` mp_tac >>
  drule_all fagt_10_16_c2_aux_ht1 >> drule_all fagt_10_16_c2_aux_ht2 >>
  rpt (qpat_x_assum `!x. _ ==> _ = mm_fn _ _` kall_tac) >> ntac 2 strip_tac >>
  imp_res_tac fagt_10_16_c2_aux_hm1 >> imp_res_tac fagt_10_16_c2_aux_hm2 >>
  rpt (qpat_x_assum `is_egmor _ _ _` kall_tac) >>
  rewrite_tac[FST] >>
  ntac 3 disch_tac >>
  `f1.fEG (MM_it 4) <> f1.fEG (MM_it 5)` by metis_tac[] >>
  `f1.fVG (MM_it 1) <> f1.fVG (MM_it 2)` by metis_tac[] >>
  `(f1.fVG (MM_it 1) = f2.fVG (MM_it 6) ==> f1.fEG (MM_it 4) = f2.fEG (MM_it 7)) /\
   (f1.fVG (MM_it 2) = f2.fVG (MM_it 6) ==> f1.fEG (MM_it 5) = f2.fEG (MM_it 7)) /\
   (f1.fVG (MM_it 1) = f2.fVG (MM_it 3) ==> f1.fEG (MM_it 4) = f2.fEG (MM_it 4)) /\
   (f1.fVG (MM_it 2) = f2.fVG (MM_it 3) ==> f1.fEG (MM_it 5) = f2.fEG (MM_it 4))` by
    (rpt conj_tac >> strip_tac >> qpat_x_assum `!e1 e2. e1 IN g.EG /\ _ ==> _` irule >> asm_rewrite_tac[]) >>
  `(f1.fEG (MM_it 4) = f2.fEG (MM_it 7) ==> f1.fEEA (MM_it 6) = f2.fEEA (MM_it 14)) /\
   (f1.fEG (MM_it 5) = f2.fEG (MM_it 7) ==> f1.fEEA (MM_it 7) = f2.fEEA (MM_it 14))` by
    (rpt conj_tac >> strip_tac >> qpat_x_assum `!a1 a2. a1 IN g.EEA /\ _ ==> _` irule >> asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `!x. _` kall_tac) >>
  `MM_vg T_Parameter <> MM_vg T_Method /\ MM_vg T_Parameter <> MM_vg T_Class /\
   MM_eg T_param <> MM_eg T_type` by simp[] >>
  `(f1.fVG (MM_it 1) = f2.fVG (MM_it 6) /\ f1.fEG (MM_it 4) = f2.fEG (MM_it 7) /\
    f1.fEEA (MM_it 6) = f2.fEEA (MM_it 14)) \/
   (f1.fVG (MM_it 2) = f2.fVG (MM_it 6) /\ f1.fEG (MM_it 5) = f2.fEG (MM_it 7) /\
    f1.fEEA (MM_it 7) = f2.fEEA (MM_it 14))` by metis_tac[]
  >- (qexists_tac `T` >> rewrite_tac[IN_INSERT, NOT_IN_EMPTY] >> metis_tac[])
  >> qexists_tac `F` >> rewrite_tac[IN_INSERT, NOT_IN_EMPTY] >> metis_tac[]
QED

(* aux for 10.16-c2: a map that is injective on s is a bijection onto its image *)
Theorem fagt_10_16_c2_aux_hbij:
  !f s t. t = IMAGE f s /\ (!x y. x IN s /\ y IN s ==> f x = f y ==> x = y) ==> BIJ f s t
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 10.16-c2: every critical pair of a derivable overlap is isomorphic to one of the four overlaps *)
Theorem fagt_10_16_c2_aux_hcpl:
  !Q o1 o2.
    c1016_lcp mm_exchangeParameter mm_checkNewParameter Q o1 o2 /\
    c1016_inv (FST (FST Q)) (FST (SND Q)) ==>
    ?b c. c1016_sim mm_exchangeParameter_L mm_checkNewParameter_L
            (c16h_Q c,c16h_o1 b c,c16h_o2) (Q,o1,o2)
Proof
  rpt strip_tac >> `?g d t0 t1. Q = ((g,d),t0,t1)` by metis_tac[pairTheory.PAIR] >> gvs[] >>
  qspecl_then [`g`,`d`,`(t0,t1)`,`o1`,`o2`] mp_tac fagt_10_16_c2_aux_hid >> simp[] >> strip_tac >>
  drule fagt_10_16_c2_aux_hit >> strip_tac >> gvs[] >>
  qpat_x_assum `c1016_lcp _ _ _ _ _` kall_tac >> qpat_x_assum `c1016_inv _ _` kall_tac >>
  drule_all fagt_10_16_c2_aux_ht1 >> drule_all fagt_10_16_c2_aux_ht2 >>
  rpt (qpat_x_assum `!x. _ ==> _ = mm_fn _ _` kall_tac) >> ntac 2 strip_tac >>
  imp_res_tac fagt_10_16_c2_aux_hm1 >> imp_res_tac fagt_10_16_c2_aux_hm2 >>
  rpt (qpat_x_assum `is_egmor _ _ _` kall_tac) >> fs[f923_jsurj_def] >>
  fs[mm_exchangeParameter_L_def, mm_checkNewParameter_L_def, mm_exchangeParameter_F_def,
     mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr] >>
  `f2.fEG (MM_it 4) <> f2.fEG (MM_it 7) /\ f2.fEG (MM_it 5) <> f2.fEG (MM_it 8) /\
   f2.fENA (MM_it 9) <> f2.fENA (MM_it 11) /\ f2.fENA (MM_it 10) <> f2.fENA (MM_it 12)` by
    metis_tac[] >>
  rpt (qpat_x_assum `_.sourceG _ = _` kall_tac) >> rpt (qpat_x_assum `_.targetG _ = _` kall_tac) >>
  rpt (qpat_x_assum `_.sourceNA _ = _` kall_tac) >> rpt (qpat_x_assum `_.sourceEA _ = _` kall_tac) >>
  qabbrev_tac `q = f1.fVG (if b then MM_it 2 else MM_it 1)` >>
  qabbrev_tac `r = f1.fEG (if b then MM_it 5 else MM_it 4)` >>
  qabbrev_tac `z = f1.fEEA (if b then MM_it 7 else MM_it 6)` >>
  `g.VG = {f2.fVG (MM_it 1); f2.fVG (MM_it 2); f2.fVG (MM_it 3); f2.fVG (MM_it 6); q} /\
   g.EG = {f2.fEG (MM_it 4); f2.fEG (MM_it 5); f2.fEG (MM_it 7); f2.fEG (MM_it 8); r} /\
   g.ENA = {f2.fENA (MM_it 9); f2.fENA (MM_it 10); f2.fENA (MM_it 11); f2.fENA (MM_it 12); f2.fENA (MM_it 13)} /\
   g.EEA = {f2.fEEA (MM_it 14); z}` by
    (rpt conj_tac >> irule SUBSET_ANTISYM >>
     (conj_tac
      >- (rewrite_tac[SUBSET_DEF] >> rpt strip_tac >>
          qpat_x_assum `x IN _` (fn th => first_x_assum (strip_assume_tac o C MATCH_MP th)) >>
          rpt BasicProvers.VAR_EQ_TAC >> Cases_on `b` >> fs[Abbr`q`, Abbr`r`, Abbr`z`])
      >> simp[Abbr`q`, Abbr`r`, Abbr`z`] >> Cases_on `b` >> simp[])) >>
  `MM_vg T_Method <> MM_vg T_Class /\ MM_vg T_Method <> MM_vg T_Parameter /\
   MM_vg T_Class <> MM_vg T_Parameter /\ MM_eg T_param <> MM_eg T_type /\
   MM_ena T_pname <> MM_ena T_kind /\ MM_ena T_pname <> MM_ena T_noOfPars /\
   MM_ena T_kind <> MM_ena T_noOfPars` by simp[] >>
  `f2.fVG (MM_it 1) <> f2.fVG (MM_it 2) /\
   f2.fVG (MM_it 1) <> f2.fVG (MM_it 3) /\
   f2.fVG (MM_it 1) <> f2.fVG (MM_it 6) /\
   f2.fVG (MM_it 2) <> f2.fVG (MM_it 3) /\
   f2.fVG (MM_it 2) <> f2.fVG (MM_it 6)` by
    (rpt conj_tac >> metis_tac[]) >>
  `f2.fEG (MM_it 4) <> f2.fEG (MM_it 5) /\
   f2.fEG (MM_it 4) <> f2.fEG (MM_it 8) /\
   f2.fEG (MM_it 5) <> f2.fEG (MM_it 7) /\
   f2.fEG (MM_it 7) <> f2.fEG (MM_it 8)` by
    (rpt conj_tac >> metis_tac[]) >>
  `f2.fENA (MM_it 9) <> f2.fENA (MM_it 10) /\
   f2.fENA (MM_it 9) <> f2.fENA (MM_it 12) /\
   f2.fENA (MM_it 9) <> f2.fENA (MM_it 13) /\
   f2.fENA (MM_it 10) <> f2.fENA (MM_it 11) /\
   f2.fENA (MM_it 10) <> f2.fENA (MM_it 13) /\
   f2.fENA (MM_it 11) <> f2.fENA (MM_it 12) /\
   f2.fENA (MM_it 11) <> f2.fENA (MM_it 13) /\
   f2.fENA (MM_it 12) <> f2.fENA (MM_it 13)` by
    (rpt conj_tac >> metis_tac[]) >>
  rpt (qpat_x_assum `t0._ _ = _` kall_tac) >>
  rpt (qpat_x_assum `!x. _` kall_tac) >>
  rpt (qpat_x_assum `_ IN _` kall_tac) >>
  qexistsl_tac [`b`,`q = f2.fVG (MM_it 3)`] >>
  simp[c1016_sim_def, c16h_Q_def, c16h_o1_def, c16h_o2_def, c16f_mor_def, c16h_K_def,
       mm_exchangeParameter_L_def, mm_checkNewParameter_L_def, mm_exchangeParameter_F_def,
       mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr, DISJ_IMP_THM, FORALL_AND_THM] >>
  qexistsl_tac [`\x. if x = MM_it 16 then q else f2.fVG x`,
                `\x. if x = MM_it 17 then r else f2.fEG x`, `f2.fENA`,
                `\x. if x = MM_it 18 then z else f2.fEEA x`] >>
  rpt (qpat_x_assum `MM_vg _ <> _` kall_tac) >>
  `!f s t. t = IMAGE f s /\ (!x y. x IN s /\ y IN s ==> f x = f y ==> x = y) ==>
           BIJ (f : mm_el -> mm_el) s t` by metis_tac[fagt_10_16_c2_aux_hbij] >>
  ntac 4 (conj_tac
  >- (first_x_assum irule >> Cases_on `q = f2.fVG (MM_it 3)` >>
      qpat_x_assum `_ <=> _` mp_tac >> asm_rewrite_tac[] >> strip_tac >>
      asm_simp_tac (srw_ss()) [c16h_q_def, c16h_r_def] >>
      rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> pop_assum mp_tac >>
      asm_simp_tac (srw_ss()) [])) >>
  pop_assum kall_tac >>
  Cases_on `b` >> Cases_on `q = f2.fVG (MM_it 3)` >>
  fs[c16h_q_def, c16h_r_def, c16h_rn_def, mm_fn_def, Abbr`q`, Abbr`r`, Abbr`z`]
QED

(* aux for 10.16-c2: (exchangeParameter, checkNewParameter) has 4 critical pairs in the language *)
Theorem fagt_10_16_c2_aux_pEC:
  c1016_W IN typed_attr_language fagt_9_6_u1 /\
  (!Q o1 o2. c1016_lcp mm_exchangeParameter mm_checkNewParameter Q o1 o2 ==>
             c1016_inv (FST (FST Q)) (FST (SND Q))) ==>
  c1016_cpn mm_exchangeParameter mm_checkNewParameter 4
Proof
  strip_tac >>
  `!b c. c1016_lcp mm_exchangeParameter mm_checkNewParameter (c16h_Q c) (c16h_o1 b c) c16h_o2` by
    metis_tac[fagt_10_16_c2_aux_hlcp] >>
  `FST (FST (SND mm_exchangeParameter)) = mm_exchangeParameter_L /\
   FST (FST (SND mm_checkNewParameter)) = mm_checkNewParameter_L` by
    simp[mm_exchangeParameter_def, mm_checkNewParameter_def] >>
  simp[c1016_cpn_def] >>
  qexistsl_tac [`\i. c16h_Q (i < 2)`, `\i. c16h_o1 (i = 0 \/ i = 3) (i < 2)`, `\i. c16h_o2`] >>
  rpt conj_tac
  >- rw[]
  >- (rpt gen_tac >> simp[] >> strip_tac >> drule fagt_10_16_c2_aux_hne >> simp[])
  >> rpt strip_tac >>
  `c1016_inv (FST (FST K0)) (FST (SND K0))` by metis_tac[] >>
  drule_all fagt_10_16_c2_aux_hcpl >> strip_tac >>
  `c1016_sim mm_exchangeParameter_L mm_checkNewParameter_L (K0,a1,a2) (c16h_Q c,c16h_o1 b c,c16h_o2)` by
    (irule fagt_10_16_c2_aux_sym >> simp[] >>
     `c1016_lcp mm_exchangeParameter mm_checkNewParameter (c16h_Q c) (c16h_o1 b c) c16h_o2` by
       metis_tac[] >>
     drule fagt_10_16_c2_aux_img >> simp[]) >>
  qexists_tac `if c then (if b then 0 else 1) else (if b then 3 else 2)` >>
  Cases_on `b` >> Cases_on `c` >> fs[]
QED
