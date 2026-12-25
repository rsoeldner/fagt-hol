Theory agraph10_16c2i

Ancestors agraph10_16c2f agraph10_16c2e agraph10_16c2a agraph10_16c3a agraph10_16c2d agraph9_15c1 agraph9_13c2 agraph9_9 agraph9_8 agraph10_13 agraph9_12 agraph9_2 agraph9_1 agraph9_23 agraph12_2c3 agraph9_6u1 agraph9_6u1a agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 catA_28c3 catA_1b algB_16 algB_15 algB_14 algB_11c1 algB_8 algB_7 algB_1 catA_1 pred_set pair list

(* aux for 10.16-c2: the six pairs (a,b) of images of Parameters 1, 2 of the second match, 10 is a third Parameter *)
Definition c16i_ab_def:
  c16i_ab = [(MM_it 1,MM_it 2); (MM_it 2,MM_it 1); (MM_it 1,MM_it 10);
             (MM_it 10,MM_it 2); (MM_it 2,MM_it 10); (MM_it 10,MM_it 1)]
End

(* aux for 10.16-c2: the param edge into a Parameter of the overlap *)
Definition c16i_e_def:
  c16i_e v = if v = MM_it 1 then MM_it 4 else if v = MM_it 2 then MM_it 5 else MM_it 11
End

(* aux for 10.16-c2: the order attribute edge of a Parameter of the overlap *)
Definition c16i_o_def:
  c16i_o v = if v = MM_it 1 then MM_it 6 else if v = MM_it 2 then MM_it 7 else MM_it 12
End

(* aux for 10.16-c2: the order term of a Parameter of the overlap *)
Definition c16i_t_def:
  c16i_t v = if v = MM_it 1 then mm_vx else if v = MM_it 2 then mm_vy else mm_vn
End

(* aux for 10.16-c2: the renaming of the second match, 1 to a and 2 to b *)
Definition c16i_rn_def:
  c16i_rn a b x =
    if x = MM_it 1 then a else if x = MM_it 2 then b
    else if x = MM_it 4 then c16i_e a else if x = MM_it 5 then c16i_e b
    else if x = MM_it 6 then c16i_o a else if x = MM_it 7 then c16i_o b else x
End

(* aux for 10.16-c2: the substitution of the second match, x and y to the orders of a and b *)
Definition c16i_sb_def:
  c16i_sb a b s v =
    if s = DS_nat /\ v = MV_x then mm_untm (c16i_t a)
    else if s = DS_nat /\ v = MV_y then mm_untm (c16i_t b) else TVar s v
End

(* aux for 10.16-c2: the substitution c16i_sb on the terms of mm_T *)
Definition c16i_ds_def:
  c16i_ds a b x = MM_tm (ext_asg (term_alg dsig mm_X) (c16i_sb a b) (mm_untm x))
End

(* aux for 10.16-c2: the assignment x = 1, y = 2, n = 3, strings empty, kinds in *)
Definition c16i_as_def:
  c16i_as s (v : mm_var) =
    case s of
      DS_nat => V_nat (if v = MV_x then 1 else if v = MV_y then 2 else 3)
    | DS_string => V_string [] | DS_pDK => V_pdk PK_in | DS_char => V_char 0
End

(* aux for 10.16-c2: evaluation of the terms of mm_T in mm_D under c16i_as *)
Definition c16i_dv_def:
  c16i_dv x = MM_val (ext_asg fagt_8_5_c2 c16i_as (mm_untm x))
End

(* aux for 10.16-c2: the substitution is a homomorphism from mm_T to mm_T *)
Theorem fagt_10_16_c2_aux_ids:
  !a b. is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then c16i_ds a b x else ARB)
Proof
  rpt gen_tac >>
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  `is_alg dsig (term_alg dsig mm_X)` by simp[fagt_B_16_aux_alg] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_tm`, `mm_untm`, `term_alg dsig mm_X`, `term_alg dsig mm_X`,
               `b16_bar dsig mm_X (term_alg dsig mm_X) (c16i_sb a b)`, `c16i_ds a b`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def] >> disch_then irule >>
  simp[mm_untm_def] >> conj_tac
  >- (simp[c16i_ds_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >> rpt strip_tac >>
  simp[c16i_sb_def, c16i_t_def] >> rw[] >>
  simp[mm_vx_def, mm_vy_def, mm_vn_def, mm_untm_def] >>
  fs[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def, mm_X_def, dsig_def] >>
  Cases_on `s` >> fs[]
QED

(* aux for 10.16-c2: the evaluation is a homomorphism from mm_T to mm_D *)
Theorem fagt_10_16_c2_aux_idv:
  is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then c16i_dv x else ARB)
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_val`, `mm_unval`, `term_alg dsig mm_X`, `fagt_8_5_c2`,
               `b16_bar dsig mm_X fagt_8_5_c2 c16i_as`, `c16i_dv`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM mm_D_def] >> disch_then irule >>
  simp[mm_untm_def, mm_unval_def] >> conj_tac
  >- (simp[c16i_dv_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[mm_X_def, c16i_as_def, fagt_8_5_c2_def, dsig_carrier_def]
QED

(* aux for 10.16-c2: the values of the terms used *)
Theorem fagt_10_16_c2_aux_ival:
  (!a b. c16i_ds a b mm_vx = c16i_t a) /\ (!a b. c16i_ds a b mm_vy = c16i_t b) /\
  c16i_dv mm_vx = MM_val (V_nat 1) /\ c16i_dv mm_vy = MM_val (V_nat 2) /\
  c16i_dv mm_vn = MM_val (V_nat 3)
Proof
  rw[c16i_ds_def, c16i_dv_def, c16i_t_def, mm_vn_def, mm_vx_def, mm_vy_def, mm_untm_def,
     fagt_B_14_def, c16i_sb_def, c16i_as_def]
QED

(* aux for 10.16-c2: sources, targets and orders of the overlap, exchangeParameter and a third Parameter 10 with edge 11, order 12 *)
Definition c16i_F_def:
  c16i_F =
    ([(MM_it 4,MM_it 3); (MM_it 5,MM_it 3); (MM_it 11,MM_it 3)],
     [(MM_it 4,MM_it 1); (MM_it 5,MM_it 2); (MM_it 11,MM_it 10)],
     ([] : (mm_el # mm_el) list), ([] : (mm_el # mm_el) list),
     [(MM_it 6,MM_it 4); (MM_it 7,MM_it 5); (MM_it 12,MM_it 11)],
     [(MM_it 6,mm_vx); (MM_it 7,mm_vy); (MM_it 12,mm_vn)])
End

(* aux for 10.16-c2: the types of the overlap *)
Definition c16i_typ_def:
  c16i_typ = [(MM_it 1,MM_vg T_Parameter); (MM_it 2,MM_vg T_Parameter);
              (MM_it 10,MM_vg T_Parameter); (MM_it 3,MM_vg T_Method);
              (MM_it 4,MM_eg T_param); (MM_it 5,MM_eg T_param); (MM_it 11,MM_eg T_param);
              (MM_it 6,MM_eea T_order); (MM_it 7,MM_eea T_order); (MM_it 12,MM_eea T_order)]
End

(* aux for 10.16-c2: the overlap, L with the Parameters a, b, their param edges and orders *)
Definition c16i_K_def:
  c16i_K a b = mm_gr mm_T c16i_F {MM_it 1; MM_it 2; MM_it 3; a; b}
                 {MM_it 4; MM_it 5; c16i_e a; c16i_e b} ({} : mm_el set)
                 {MM_it 6; MM_it 7; c16i_o a; c16i_o b}
End

(* aux for 10.16-c2: the typed attributed overlap *)
Definition c16i_Q_def:
  c16i_Q a b = ((c16i_K a b, mm_T), mm_ty mm_T c16i_typ (c16i_K a b))
End

(* aux for 10.16-c2: the first match, the inclusion *)
Definition c16i_o1_def:
  c16i_o1 = c16f_mor mm_T mm_exchangeParameter_L (\x. x) (\x. x)
End

(* aux for 10.16-c2: the second match, 1 to a and 2 to b *)
Definition c16i_o2_def:
  c16i_o2 a b = c16f_mor mm_T mm_exchangeParameter_L (c16i_rn a b) (c16i_ds a b)
End

(* aux for 10.16-c2: the embedding of the overlap into W *)
Definition c16i_w_def:
  c16i_w a b = c16f_mor mm_T (c16i_K a b)
     (mm_fn [(MM_it 3,MM_it 1); (MM_it 1,MM_it 4); (MM_it 2,MM_it 5); (MM_it 10,MM_it 6);
             (MM_it 4,MM_it 7); (MM_it 5,MM_it 8); (MM_it 11,MM_it 9);
             (MM_it 6,MM_it 23); (MM_it 7,MM_it 24); (MM_it 12,MM_it 25)]) c16i_dv
End

val c16i_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
               fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, fagt_10_16_c2_aux_ival,
               fagt_10_16_c2_aux_ids, fagt_10_16_c2_aux_idv, fagt_B_11_c1_aux_7,
               DISJ_IMP_THM, FORALL_AND_THM, c16i_typ_def, c16i_e_def, c16i_o_def, c16i_t_def,
               c16i_rn_def, mm_exchangeParameter_typ_def];

val c16i_cases = simp_tac (srw_ss()) [c16i_ab_def] >>
  disch_then (REPEAT_TCL DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC));

(* aux for 10.16-c2: the first match is a morphism, case 1 2 *)
Theorem fagt_10_16_c2_aux_io1_1_2:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o1,c16i_Q (MM_it 1) (MM_it 2))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 1) (MM_it 2))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o1_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the first match is a morphism, case 2 1 *)
Theorem fagt_10_16_c2_aux_io1_2_1:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o1,c16i_Q (MM_it 2) (MM_it 1))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 2) (MM_it 1))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o1_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the first match is a morphism, case 1 10 *)
Theorem fagt_10_16_c2_aux_io1_1_10:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o1,c16i_Q (MM_it 1) (MM_it 10))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 1) (MM_it 10))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o1_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the first match is a morphism, case 10 2 *)
Theorem fagt_10_16_c2_aux_io1_10_2:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o1,c16i_Q (MM_it 10) (MM_it 2))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 10) (MM_it 2))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o1_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the first match is a morphism, case 2 10 *)
Theorem fagt_10_16_c2_aux_io1_2_10:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o1,c16i_Q (MM_it 2) (MM_it 10))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 2) (MM_it 10))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o1_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the first match is a morphism, case 10 1 *)
Theorem fagt_10_16_c2_aux_io1_10_1:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o1,c16i_Q (MM_it 10) (MM_it 1))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 10) (MM_it 1))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o1_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the first match is a morphism *)
Theorem fagt_10_16_c2_aux_io1:
  !a b. MEM (a,b) c16i_ab ==>
    (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o1,c16i_Q a b)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q a b)
Proof
  rpt gen_tac >> c16i_cases >>
  simp[fagt_10_16_c2_aux_io1_1_2, fagt_10_16_c2_aux_io1_2_1, fagt_10_16_c2_aux_io1_1_10, fagt_10_16_c2_aux_io1_10_2, fagt_10_16_c2_aux_io1_2_10, fagt_10_16_c2_aux_io1_10_1]
QED
(* aux for 10.16-c2: the second match is a morphism, case 1 2 *)
Theorem fagt_10_16_c2_aux_io2_1_2:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o2 (MM_it 1) (MM_it 2),c16i_Q (MM_it 1) (MM_it 2))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 1) (MM_it 2))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o2_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the second match is a morphism, case 2 1 *)
Theorem fagt_10_16_c2_aux_io2_2_1:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o2 (MM_it 2) (MM_it 1),c16i_Q (MM_it 2) (MM_it 1))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 2) (MM_it 1))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o2_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the second match is a morphism, case 1 10 *)
Theorem fagt_10_16_c2_aux_io2_1_10:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o2 (MM_it 1) (MM_it 10),c16i_Q (MM_it 1) (MM_it 10))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 1) (MM_it 10))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o2_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the second match is a morphism, case 10 2 *)
Theorem fagt_10_16_c2_aux_io2_10_2:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o2 (MM_it 10) (MM_it 2),c16i_Q (MM_it 10) (MM_it 2))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 10) (MM_it 2))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o2_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the second match is a morphism, case 2 10 *)
Theorem fagt_10_16_c2_aux_io2_2_10:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o2 (MM_it 2) (MM_it 10),c16i_Q (MM_it 2) (MM_it 10))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 2) (MM_it 10))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o2_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the second match is a morphism, case 10 1 *)
Theorem fagt_10_16_c2_aux_io2_10_1:
  (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o2 (MM_it 10) (MM_it 1),c16i_Q (MM_it 10) (MM_it 1))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q (MM_it 10) (MM_it 1))
Proof
  simp[mm_exchangeParameter_tL_def, mm_exchangeParameter_L_def, c16i_o2_def, c16i_Q_def,
       c16i_K_def, mm_exchangeParameter_F_def, c16i_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> simp c16i_ss
QED

(* aux for 10.16-c2: the second match is a morphism *)
Theorem fagt_10_16_c2_aux_io2:
  !a b. MEM (a,b) c16i_ab ==>
    (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(c16i_o2 a b,c16i_Q a b)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (c16i_Q a b)
Proof
  rpt gen_tac >> c16i_cases >>
  simp[fagt_10_16_c2_aux_io2_1_2, fagt_10_16_c2_aux_io2_2_1, fagt_10_16_c2_aux_io2_1_10, fagt_10_16_c2_aux_io2_10_2, fagt_10_16_c2_aux_io2_2_10, fagt_10_16_c2_aux_io2_10_1]
QED
(* aux for 10.16-c2: the overlap embeds into W by an M'_2 morphism *)
Theorem fagt_10_16_c2_aux_iw:
  !a b. MEM (a,b) c16i_ab ==>
    (c16i_Q a b,(c16i_w a b,c1016_W)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c16i_Q a b) c1016_W /\
    (c16i_Q a b,(c16i_w a b,c1016_W)) IN agM2 mm_sig mm_SD I mm_TG
Proof
  rpt gen_tac >> c16i_cases >>
  (conj_asm1_tac
   >- (simp[c16i_Q_def, c16i_w_def, c16i_K_def, c1016_W_def, c1016_Wg_def, c1016_WF_def,
            c16i_F_def] >>
       irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
       TRY (ACCEPT_TAC (REWRITE_RULE [c1016_WF_def] fagt_10_16_c2_aux_fWok)) >>
       (simp[DISJ_IMP_THM, FORALL_AND_THM] >>
        simp(c1016_Wty_def :: fagt_9_6_u1_aux_car :: fagt_8_5_c2_def :: dsig_carrier_def ::
             REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms :: c16i_ss)))
   >> asm_simp_tac (srw_ss()) [agM2_def] >> pop_assum kall_tac >>
   simp[c16i_Q_def, c16i_w_def, c16i_K_def, c1016_W_def, c1016_Wg_def, c1016_WF_def,
        c16i_F_def, c16i_e_def, c16i_o_def, c16f_mor_def, fagt_9_15_c1_aux_gr] >>
   rewrite_tac[INJ_DEF] >> rpt conj_tac >> rpt gen_tac >>
   simp_tac (srw_ss()) [] >> strip_tac >> gvs[mm_fn_def])
QED

(* aux for 10.16-c2: exchangeParameter keeps nodes and edges, so a match that separates the orders 6 and 7 satisfies the gluing condition *)
Theorem fagt_10_16_c2_aux_igl:
  !G tG m.
    (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(m,(G,tG))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) (G,tG) /\
    (FST m).fEEA (MM_it 6) <> (FST m).fEEA (MM_it 7) ==>
    gluing_condition_AGraphs mm_sig mm_SD (mm_exchangeParameter_L,mm_T) (mm_exchangeParameter_K,mm_T)
      (mm_exchangeParameter_R,mm_T) G mm_exchangeParameter_k mm_exchangeParameter_k m
Proof
  rpt strip_tac >>
  assume_tac fagt_9_6_u1_aux_exchangeParameter >>
  fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_8_def, fagt_A_28_c3_aux_3] >>
  simp[fagt_9_8_def, ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def, dp_vg_def, dp_eg_def,
       gp_vg_def, gp_eg_def, gp_ena_def, gp_eea_def] >>
  simp[mm_exchangeParameter_L_def, mm_exchangeParameter_K_def, mm_exchangeParameter_F_def,
       fagt_9_15_c1_aux_gr, mm_exchangeParameter_k_def, mm_inc_def, egmor_id_def,
       fagt_10_16_c2_aux_imid] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 10.16-c2: the items of L and K of exchangeParameter *)
Theorem fagt_10_16_c2_aux_iit:
  mm_exchangeParameter_L.VG = {MM_it 1; MM_it 2; MM_it 3} /\
  mm_exchangeParameter_L.EG = {MM_it 4; MM_it 5} /\ mm_exchangeParameter_L.ENA = {} /\
  mm_exchangeParameter_L.EEA = {MM_it 6; MM_it 7} /\ mm_exchangeParameter_K.EEA = {} /\
  IMAGE (FST mm_exchangeParameter_k).fVG mm_exchangeParameter_K.VG = {MM_it 1; MM_it 2; MM_it 3} /\
  IMAGE (FST mm_exchangeParameter_k).fEG mm_exchangeParameter_K.EG = {MM_it 4; MM_it 5}
Proof
  simp[mm_exchangeParameter_L_def, mm_exchangeParameter_K_def, mm_exchangeParameter_F_def,
       fagt_9_15_c1_aux_gr, mm_exchangeParameter_k_def, mm_inc_def, egmor_id_def,
       fagt_10_16_c2_aux_imid]
QED

(* aux for 10.16-c2: two steps by exchangeParameter are parallel dependent iff the matches share an order *)
Theorem fagt_10_16_c2_aux_idep:
  !G m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 H2 n2 g2.
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_exchangeParameter_L,mm_exchangeParameter_tL)
      (mm_exchangeParameter_K,mm_exchangeParameter_tK) (mm_exchangeParameter_R,mm_exchangeParameter_tR)
      mm_exchangeParameter_k mm_exchangeParameter_k G m1 D1 k1 f1 H1 n1 g1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_exchangeParameter_L,mm_exchangeParameter_tL)
      (mm_exchangeParameter_K,mm_exchangeParameter_tK) (mm_exchangeParameter_R,mm_exchangeParameter_tR)
      mm_exchangeParameter_k mm_exchangeParameter_k G m2 D2 k2 f2 H2 n2 g2 ==>
    (~attr_par_indep mm_sig mm_SD I mm_TG mm_exchangeParameter mm_exchangeParameter G
        (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,H2,n2,g2) <=>
     ?i j. (i = MM_it 6 \/ i = MM_it 7) /\ (j = MM_it 6 \/ j = MM_it 7) /\
           (FST m1).fEEA i = (FST m2).fEEA j)
Proof
  rpt strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  rewrite_tac[mm_exchangeParameter_def] >>
  drule_at (Pos last) (CONJUNCT1 fagt_9_13_c2) >>
  disch_then (qspecl_then [`mm_T`,`mm_exchangeParameter_L`,`mm_exchangeParameter_tL`,
     `mm_exchangeParameter_K`,`mm_exchangeParameter_tK`,`mm_exchangeParameter_R`,
     `mm_exchangeParameter_tR`,`mm_exchangeParameter_k`,`mm_exchangeParameter_k`,
     `m1`,`D1`,`k1`,`f1`,`H1`,`n1`,`g1`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >>
  rpt (pop_assum kall_tac) >>
  rewrite_tac[fagt_10_16_c2_aux_iit] >> simp[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 10.16-c2: the six overlaps are critical pairs in the language *)
Theorem fagt_10_16_c2_aux_ilcp:
  !a b. MEM (a,b) c16i_ab /\ c1016_W IN typed_attr_language fagt_9_6_u1 ==>
    c1016_lcp mm_exchangeParameter mm_exchangeParameter (c16i_Q a b) c16i_o1 (c16i_o2 a b)
Proof
  rpt strip_tac >>
  drule fagt_10_16_c2_aux_io1 >> drule fagt_10_16_c2_aux_io2 >>
  drule fagt_10_16_c2_aux_iw >> rpt strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `?t. c16i_Q a b = ((c16i_K a b,mm_T),t)` by simp[c16i_Q_def] >>
  `(FST c16i_o1).fEEA (MM_it 6) = MM_it 6 /\ (FST c16i_o1).fEEA (MM_it 7) = MM_it 7 /\
   (FST (c16i_o2 a b)).fEEA (MM_it 6) = c16i_o a /\
   (FST (c16i_o2 a b)).fEEA (MM_it 7) = c16i_o b` by
    simp[c16i_o1_def, c16i_o2_def, c16f_mor_def, fagt_10_16_c2_aux_iit, c16i_rn_def] >>
  `c16i_o a <> c16i_o b /\
   (c16i_o a <> MM_it 6 /\ c16i_o a <> MM_it 7 /\ c16i_o b <> MM_it 6 ==>
    c16i_o b = MM_it 7)` by
    (qpat_x_assum `MEM _ _` mp_tac >> rpt (pop_assum kall_tac) >> c16i_cases >>
     simp[c16i_o_def]) >>
  `f923_jsurj mm_exchangeParameter_L mm_exchangeParameter_L (c16i_K a b) (FST c16i_o1)
     (FST (c16i_o2 a b))` by
    (rpt (pop_assum kall_tac) >>
     simp[f923_jsurj_def, c16i_o1_def, c16i_o2_def, c16f_mor_def, fagt_10_16_c2_aux_iit] >>
     simp[c16i_K_def, c16i_F_def, fagt_9_15_c1_aux_gr] >>
     dsimp[c16i_rn_def] >> metis_tac[]) >>
  qpat_x_assum `c16i_Q a b = _` SUBST_ALL_TAC >>
  simp[c1016_lcp_def] >>
  `!m. (((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL),(m,((c16i_K a b,mm_T),t))) IN
         (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
           ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) ((c16i_K a b,mm_T),t) /\
       (FST m).fEEA (MM_it 6) <> (FST m).fEEA (MM_it 7) ==>
       ?D k f H n g. attr_dpo_step mm_sig mm_SD I mm_TG mm_T
         (mm_exchangeParameter_L,mm_exchangeParameter_tL)
         (mm_exchangeParameter_K,mm_exchangeParameter_tK)
         (mm_exchangeParameter_R,mm_exchangeParameter_tR)
         mm_exchangeParameter_k mm_exchangeParameter_k ((c16i_K a b,mm_T),t) m D k f H n g` by
    (rpt strip_tac >>
     qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_exchangeParameter_L`,
       `mm_exchangeParameter_tL`,`mm_exchangeParameter_K`,`mm_exchangeParameter_tK`,
       `mm_exchangeParameter_R`,`mm_exchangeParameter_tR`,`mm_exchangeParameter_k`,
       `mm_exchangeParameter_k`,`(c16i_K a b,mm_T)`,`t`,`m`] mp_tac fagt_10_16_c3_aux_step >>
     impl_tac >- (simp[fagt_9_6_u1_aux_exchangeParameter] >>
                  irule fagt_10_16_c2_aux_igl >> simp[] >> metis_tac[]) >>
     metis_tac[]) >>
  first_assum (qspec_then `c16i_o1` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  first_x_assum (qspec_then `c16i_o2 a b` mp_tac) >> impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`D2`,`k2`,`f2`,`P2`,`n2`,`g2`] assume_tac) >>
  qexistsl_tac [`D`,`k`,`f`,`H`,`n`,`g`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`,`c1016_W`,
                `(((c16i_K a b,mm_T),t),(c16i_w a b,c1016_W))`] >>
  reverse conj_tac >- simp[] >>
  qspecl_then [`((c16i_K a b,mm_T),t)`,`c16i_o1`,`D`,`k`,`f`,`H`,`n`,`g`,`c16i_o2 a b`,
               `D2`,`k2`,`f2`,`P2`,`n2`,`g2`] mp_tac fagt_10_16_c2_aux_idep >>
  impl_tac >- asm_rewrite_tac[] >>
  rewrite_tac[mm_exchangeParameter_def] >> strip_tac >>
  asm_simp_tac bool_ss [fagt_10_13_def, fagt_10_16_c3_aux_pf] >> conj_tac
  >- metis_tac[]
  >> simp[agE2p_def]
QED

(* aux for 10.16-c2: an isomorphism fixes the first match, so it fixes a and b *)
Theorem fagt_10_16_c2_aux_ine:
  !a b a' b'.
    MEM (a,b) c16i_ab /\ MEM (a',b') c16i_ab /\
    c1016_sim mm_exchangeParameter_L mm_exchangeParameter_L
      (c16i_Q a b,c16i_o1,c16i_o2 a b) (c16i_Q a' b',c16i_o1,c16i_o2 a' b') ==>
    a = a' /\ b = b'
Proof
  rpt gen_tac >> strip_tac >> pop_assum mp_tac >>
  simp[c1016_sim_def, fagt_10_16_c2_aux_iit, DISJ_IMP_THM, FORALL_AND_THM] >> strip_tac >>
  `(FST c16i_o1).fVG (MM_it 1) = MM_it 1 /\ (FST c16i_o1).fVG (MM_it 2) = MM_it 2 /\
   (!u v. (FST (c16i_o2 u v)).fVG (MM_it 1) = u /\ (FST (c16i_o2 u v)).fVG (MM_it 2) = v)` by
    simp[c16i_o1_def, c16i_o2_def, c16f_mor_def, fagt_10_16_c2_aux_iit, c16i_rn_def] >>
  `(FST (FST (c16i_Q a b))).VG = {MM_it 1; MM_it 2; MM_it 3; a; b}` by
    simp[c16i_Q_def, c16i_K_def, c16i_F_def, fagt_9_15_c1_aux_gr] >>
  `!x y. x IN {MM_it 1; MM_it 2; MM_it 3; a; b} /\ y IN {MM_it 1; MM_it 2; MM_it 3; a; b} /\
         bV x = bV y ==> x = y` by metis_tac[BIJ_DEF, INJ_DEF] >>
  `MM_it 1 IN {MM_it 1; MM_it 2; MM_it 3; a; b} /\ MM_it 2 IN {MM_it 1; MM_it 2; MM_it 3; a; b} /\
   a IN {MM_it 1; MM_it 2; MM_it 3; a; b} /\ b IN {MM_it 1; MM_it 2; MM_it 3; a; b}` by
    simp_tac (srw_ss()) [] >>
  qabbrev_tac `S5 = {MM_it 1; MM_it 2; MM_it 3; a; b}` >>
  `bV (MM_it 1) = MM_it 1 /\ bV (MM_it 2) = MM_it 2 /\ bV a = a' /\ bV b = b'` by metis_tac[] >>
  `(a' = MM_it 1 <=> a = MM_it 1) /\ (a' = MM_it 2 <=> a = MM_it 2) /\
   (b' = MM_it 1 <=> b = MM_it 1) /\ (b' = MM_it 2 <=> b = MM_it 2)` by metis_tac[] >>
  `!u v. MEM (u,v) c16i_ab ==> (u = MM_it 1 \/ u = MM_it 2 \/ u = MM_it 10) /\
                               (v = MM_it 1 \/ v = MM_it 2 \/ v = MM_it 10)` by
    (rpt (pop_assum kall_tac) >> simp[c16i_ab_def] >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 10.16-c2: a graph morphism out of L of exchangeParameter, read on the items *)
Theorem fagt_10_16_c2_aux_ieg:
  !g f. is_egmor mm_exchangeParameter_L g f ==>
    f.fVG (MM_it 1) IN g.VG /\ f.fVG (MM_it 2) IN g.VG /\ f.fVG (MM_it 3) IN g.VG /\
    f.fEG (MM_it 4) IN g.EG /\ f.fEG (MM_it 5) IN g.EG /\
    f.fEEA (MM_it 6) IN g.EEA /\ f.fEEA (MM_it 7) IN g.EEA /\
    g.sourceG (f.fEG (MM_it 4)) = f.fVG (MM_it 3) /\ g.sourceG (f.fEG (MM_it 5)) = f.fVG (MM_it 3) /\
    g.targetG (f.fEG (MM_it 4)) = f.fVG (MM_it 1) /\ g.targetG (f.fEG (MM_it 5)) = f.fVG (MM_it 2) /\
    g.sourceEA (f.fEEA (MM_it 6)) = f.fEG (MM_it 4) /\ g.sourceEA (f.fEEA (MM_it 7)) = f.fEG (MM_it 5)
Proof
  rpt gen_tac >> strip_tac >>
  `mm_exchangeParameter_L.sourceG (MM_it 4) = MM_it 3 /\ mm_exchangeParameter_L.sourceG (MM_it 5) = MM_it 3 /\
   mm_exchangeParameter_L.targetG (MM_it 4) = MM_it 1 /\ mm_exchangeParameter_L.targetG (MM_it 5) = MM_it 2 /\
   mm_exchangeParameter_L.sourceEA (MM_it 6) = MM_it 4 /\ mm_exchangeParameter_L.sourceEA (MM_it 7) = MM_it 5` by
    simp[mm_exchangeParameter_L_def, mm_exchangeParameter_F_def, fagt_9_15_c1_aux_gr, mm_fn_def] >>
  `MM_it 1 IN mm_exchangeParameter_L.VG /\ MM_it 2 IN mm_exchangeParameter_L.VG /\
   MM_it 3 IN mm_exchangeParameter_L.VG /\ MM_it 4 IN mm_exchangeParameter_L.EG /\
   MM_it 5 IN mm_exchangeParameter_L.EG /\ MM_it 6 IN mm_exchangeParameter_L.EEA /\
   MM_it 7 IN mm_exchangeParameter_L.EEA` by simp[fagt_10_16_c2_aux_iit] >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  rpt conj_tac >> metis_tac[]
QED

(* aux for 10.16-c2: a match of exchangeParameter into a graph with the facts c1016_inv that identifies the two Parameters has no step *)
Theorem fagt_10_16_c2_aux_noid:
  !G t m D k f H n g.
    c1016_inv (FST G) (FST t) /\ (FST m).fVG (MM_it 1) = (FST m).fVG (MM_it 2) ==>
    ~attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_exchangeParameter_L,mm_exchangeParameter_tL)
      (mm_exchangeParameter_K,mm_exchangeParameter_tK) (mm_exchangeParameter_R,mm_exchangeParameter_tR)
      mm_exchangeParameter_k mm_exchangeParameter_k (G,t) m D k f H n g
Proof
  rpt gen_tac >> strip_tac >> simp[fagt_9_2_def] >> CCONTR_TAC >> fs[] >>
  PairCases_on `D` >> PairCases_on `k` >> PairCases_on `f` >> PairCases_on `G` >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `gluing_condition_AGraphs mm_sig mm_SD (mm_exchangeParameter_L,mm_T) (mm_exchangeParameter_K,mm_T)
     (mm_exchangeParameter_R,mm_T) (G0,G1) mm_exchangeParameter_k mm_exchangeParameter_k m` by
    (qpat_assum `is_pushout _ (_,((mm_exchangeParameter_L,_),_),_) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     gvs[fagt_8_8_def, fagt_A_28_c3_aux_3] >>
     irule fagt_9_9_aux_8 >> fs[GSYM fagt_8_8_def] >>
     fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >> metis_tac[]) >>
  `(FST m).fEEA (MM_it 6) <> (FST m).fEEA (MM_it 7)` by
    (qpat_x_assum `gluing_condition_AGraphs _ _ _ _ _ _ _ _ _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[fagt_9_8_def, ip_eea_def, gp_eea_def, fagt_10_16_c2_aux_iit] >> rpt strip_tac >>
     first_x_assum (qspec_then `MM_it 6` mp_tac) >> simp[] >>
     qexists_tac `MM_it 7` >> simp[]) >>
  `is_egmor mm_exchangeParameter_L G0 (FST m) /\
   egmor_comp mm_exchangeParameter_L (FST t) (FST m) = FST mm_exchangeParameter_tL` by
    (qpat_x_assum `(((mm_exchangeParameter_L,_),_),_) IN _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def] >> strip_tac >>
     qpat_x_assum `_ = mm_exchangeParameter_tL` (SUBST1_TAC o SYM) >> simp[]) >>
  `(FST t).fEG ((FST m).fEG (MM_it 4)) = MM_eg T_param /\
   (FST t).fEG ((FST m).fEG (MM_it 5)) = MM_eg T_param` by
    (qpat_x_assum `egmor_comp _ _ _ = _` mp_tac >> rpt (pop_assum kall_tac) >>
     rewrite_tac[mm_exchangeParameter_tL_def] >>
     disch_then (mp_tac o MATCH_MP fagt_10_16_c2_aux_fti) >>
     simp[fagt_10_16_c2_aux_iit, mm_exchangeParameter_typ_def, mm_fn_def]) >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o MATCH_MP fagt_10_16_c2_aux_ieg) >>
  qpat_x_assum `c1016_inv _ _` (strip_assume_tac o REWRITE_RULE [c1016_inv_def, FST]) >>
  `(FST m).fEG (MM_it 4) = (FST m).fEG (MM_it 5)` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 10.16-c2: a critical pair, read on the items of the left-hand sides *)
Theorem fagt_10_16_c2_aux_iread:
  !g d t o1 o2.
    c1016_lcp mm_exchangeParameter mm_exchangeParameter ((g,d),t) o1 o2 /\ c1016_inv g (FST t) ==>
    is_egmor mm_exchangeParameter_L g (FST o1) /\ is_egmor mm_exchangeParameter_L g (FST o2) /\
    (!x. x IN mm_exchangeParameter_L.VG ==>
         (FST t).fVG ((FST o1).fVG x) = mm_fn mm_exchangeParameter_typ x /\
         (FST t).fVG ((FST o2).fVG x) = mm_fn mm_exchangeParameter_typ x) /\
    (!x. x IN mm_exchangeParameter_L.EG ==>
         (FST t).fEG ((FST o1).fEG x) = mm_fn mm_exchangeParameter_typ x /\
         (FST t).fEG ((FST o2).fEG x) = mm_fn mm_exchangeParameter_typ x) /\
    f923_jsurj mm_exchangeParameter_L mm_exchangeParameter_L g (FST o1) (FST o2) /\
    (FST o1).fVG (MM_it 1) <> (FST o1).fVG (MM_it 2) /\
    (FST o2).fVG (MM_it 1) <> (FST o2).fVG (MM_it 2) /\
    ?i j. (i = MM_it 6 \/ i = MM_it 7) /\ (j = MM_it 6 \/ j = MM_it 7) /\
          (FST o1).fEEA i = (FST o2).fEEA j
Proof
  rpt gen_tac >> strip_tac >> drule fagt_10_16_c2_aux_fty >>
  `FST (SND mm_exchangeParameter) = (mm_exchangeParameter_L,mm_exchangeParameter_tL)` by
    simp[mm_exchangeParameter_def] >>
  simp[mm_exchangeParameter_tL_def] >> strip_tac >>
  imp_res_tac fagt_10_16_c2_aux_fti >> simp[] >>
  qpat_x_assum `c1016_lcp _ _ _ _ _` mp_tac >>
  simp[c1016_lcp_def] >> strip_tac >>
  qpat_x_assum `attr_critical_pair _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  `mm_exchangeParameter = (mm_T,(mm_exchangeParameter_L,mm_exchangeParameter_tL),
     (mm_exchangeParameter_K,mm_exchangeParameter_tK),(mm_exchangeParameter_R,mm_exchangeParameter_tR),
     mm_exchangeParameter_k,mm_exchangeParameter_k)` by simp[mm_exchangeParameter_def] >>
  pop_assum (fn th => ONCE_REWRITE_TAC [th] >> assume_tac th) >>
  rewrite_tac[fagt_10_13_def] >> pop_assum (REWRITE_TAC o single o SYM) >> strip_tac >>
  rpt conj_tac
  >- (CCONTR_TAC >> fs[] >>
      qspecl_then [`(g,d)`,`t`,`o1`,`D1`,`k1`,`f1`,`P1`,`n1`,`g1`] mp_tac fagt_10_16_c2_aux_noid >>
      simp[])
  >- (CCONTR_TAC >> fs[] >>
      qspecl_then [`(g,d)`,`t`,`o2`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`] mp_tac fagt_10_16_c2_aux_noid >>
      simp[])
  >> metis_tac[fagt_10_16_c2_aux_idep]
QED

(* aux for 10.16-c2: the matches of a critical pair share the Method, a shared Parameter is the same as a shared param edge or order, and some Parameter is shared *)
Theorem fagt_10_16_c2_aux_ish:
  !g d t f1 h1 f2 h2.
    c1016_lcp mm_exchangeParameter mm_exchangeParameter ((g,d),t) (f1,h1) (f2,h2) /\
    c1016_inv g (FST t) ==>
    f2.fVG (MM_it 3) = f1.fVG (MM_it 3) /\
    f1.fVG (MM_it 1) <> f1.fVG (MM_it 3) /\ f1.fVG (MM_it 2) <> f1.fVG (MM_it 3) /\
    f2.fVG (MM_it 1) <> f1.fVG (MM_it 3) /\ f2.fVG (MM_it 2) <> f1.fVG (MM_it 3) /\
    f1.fVG (MM_it 1) <> f1.fVG (MM_it 2) /\ f2.fVG (MM_it 1) <> f2.fVG (MM_it 2) /\
    f1.fEG (MM_it 4) <> f1.fEG (MM_it 5) /\ f2.fEG (MM_it 4) <> f2.fEG (MM_it 5) /\
    f1.fEEA (MM_it 6) <> f1.fEEA (MM_it 7) /\ f2.fEEA (MM_it 6) <> f2.fEEA (MM_it 7) /\
    (f1.fEG (MM_it 4) = f2.fEG (MM_it 4) <=> f1.fVG (MM_it 1) = f2.fVG (MM_it 1)) /\
    (f1.fEG (MM_it 4) = f2.fEG (MM_it 5) <=> f1.fVG (MM_it 1) = f2.fVG (MM_it 2)) /\
    (f1.fEG (MM_it 5) = f2.fEG (MM_it 4) <=> f1.fVG (MM_it 2) = f2.fVG (MM_it 1)) /\
    (f1.fEG (MM_it 5) = f2.fEG (MM_it 5) <=> f1.fVG (MM_it 2) = f2.fVG (MM_it 2)) /\
    (f1.fEEA (MM_it 6) = f2.fEEA (MM_it 6) <=> f1.fVG (MM_it 1) = f2.fVG (MM_it 1)) /\
    (f1.fEEA (MM_it 6) = f2.fEEA (MM_it 7) <=> f1.fVG (MM_it 1) = f2.fVG (MM_it 2)) /\
    (f1.fEEA (MM_it 7) = f2.fEEA (MM_it 6) <=> f1.fVG (MM_it 2) = f2.fVG (MM_it 1)) /\
    (f1.fEEA (MM_it 7) = f2.fEEA (MM_it 7) <=> f1.fVG (MM_it 2) = f2.fVG (MM_it 2)) /\
    (f1.fVG (MM_it 1) = f2.fVG (MM_it 1) \/ f1.fVG (MM_it 1) = f2.fVG (MM_it 2) \/
     f1.fVG (MM_it 2) = f2.fVG (MM_it 1) \/ f1.fVG (MM_it 2) = f2.fVG (MM_it 2)) /\
    g.VG = {f1.fVG (MM_it 1); f1.fVG (MM_it 2); f1.fVG (MM_it 3); f2.fVG (MM_it 1); f2.fVG (MM_it 2)} /\
    g.EG = {f1.fEG (MM_it 4); f1.fEG (MM_it 5); f2.fEG (MM_it 4); f2.fEG (MM_it 5)} /\
    g.ENA = {} /\
    g.EEA = {f1.fEEA (MM_it 6); f1.fEEA (MM_it 7); f2.fEEA (MM_it 6); f2.fEEA (MM_it 7)}
Proof
  rpt gen_tac >> strip_tac >> drule_all fagt_10_16_c2_aux_iread >>
  qpat_x_assum `c1016_lcp _ _ _ _ _` kall_tac >>
  rewrite_tac[FST] >> strip_tac >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o MATCH_MP fagt_10_16_c2_aux_ieg)) >>
  qpat_x_assum `f923_jsurj _ _ _ _ _` mp_tac >>
  simp_tac (srw_ss()) [f923_jsurj_def, fagt_10_16_c2_aux_iit] >> strip_tac >>
  qpat_x_assum `!x. x IN mm_exchangeParameter_L.VG ==> _` mp_tac >>
  qpat_x_assum `!x. x IN mm_exchangeParameter_L.EG ==> _` mp_tac >>
  simp_tac (srw_ss()) [fagt_10_16_c2_aux_iit, DISJ_IMP_THM, FORALL_AND_THM,
    mm_exchangeParameter_typ_def, mm_fn_def] >> ntac 2 strip_tac >>
  `MM_vg T_Parameter <> MM_vg T_Method` by simp_tac (srw_ss()) [] >>
  qpat_x_assum `c1016_inv _ _` (strip_assume_tac o REWRITE_RULE [c1016_inv_def]) >>
  rpt (qpat_x_assum `!a1 a2. _ /\ _ /\ _ /\ g.targetEA _ = _ ==> _` kall_tac) >>
  `f1.fVG (MM_it 1) <> f1.fVG (MM_it 3) /\ f1.fVG (MM_it 2) <> f1.fVG (MM_it 3) /\
   f2.fVG (MM_it 1) <> f1.fVG (MM_it 3) /\ f2.fVG (MM_it 2) <> f1.fVG (MM_it 3)` by
    metis_tac[] >>
  `f1.fEG (MM_it 4) <> f1.fEG (MM_it 5) /\ f2.fEG (MM_it 4) <> f2.fEG (MM_it 5)` by
    metis_tac[] >>
  `f1.fEEA (MM_it 6) <> f1.fEEA (MM_it 7) /\ f2.fEEA (MM_it 6) <> f2.fEEA (MM_it 7)` by
    metis_tac[] >>
  `(f1.fEG (MM_it 4) = f2.fEG (MM_it 4) <=> f1.fVG (MM_it 1) = f2.fVG (MM_it 1)) /\
   (f1.fEG (MM_it 4) = f2.fEG (MM_it 5) <=> f1.fVG (MM_it 1) = f2.fVG (MM_it 2)) /\
   (f1.fEG (MM_it 5) = f2.fEG (MM_it 4) <=> f1.fVG (MM_it 2) = f2.fVG (MM_it 1)) /\
   (f1.fEG (MM_it 5) = f2.fEG (MM_it 5) <=> f1.fVG (MM_it 2) = f2.fVG (MM_it 2))` by
    (rpt conj_tac >> eq_tac >> strip_tac >> metis_tac[]) >>
  `(f1.fEEA (MM_it 6) = f2.fEEA (MM_it 6) <=> f1.fEG (MM_it 4) = f2.fEG (MM_it 4)) /\
   (f1.fEEA (MM_it 6) = f2.fEEA (MM_it 7) <=> f1.fEG (MM_it 4) = f2.fEG (MM_it 5)) /\
   (f1.fEEA (MM_it 7) = f2.fEEA (MM_it 6) <=> f1.fEG (MM_it 5) = f2.fEG (MM_it 4)) /\
   (f1.fEEA (MM_it 7) = f2.fEEA (MM_it 7) <=> f1.fEG (MM_it 5) = f2.fEG (MM_it 5))` by
    (rpt conj_tac >> eq_tac >> strip_tac >> metis_tac[]) >>
  `f1.fEG (MM_it 4) = f2.fEG (MM_it 4) \/ f1.fEG (MM_it 4) = f2.fEG (MM_it 5) \/
   f1.fEG (MM_it 5) = f2.fEG (MM_it 4) \/ f1.fEG (MM_it 5) = f2.fEG (MM_it 5)` by
    (rpt BasicProvers.VAR_EQ_TAC >> metis_tac[]) >>
  `f2.fVG (MM_it 3) = f1.fVG (MM_it 3)` by metis_tac[] >>
  rpt (qpat_x_assum `!e1 e2. _` kall_tac) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (simp[EXTENSION] >> metis_tac[] >> NO_TAC) >>
  metis_tac[]
QED

(* aux for 10.16-c2: two pairs of distinct items with a common one overlap in one of six ways *)
Theorem fagt_10_16_c2_aux_isix:
  !p q u (v : 'a).
    p <> q /\ u <> v /\ (p = u \/ p = v \/ q = u \/ q = v) ==>
    ?a b. MEM (a,b) c16i_ab /\
      (u = p <=> a = MM_it 1) /\ (u = q <=> a = MM_it 2) /\
      (v = p <=> b = MM_it 1) /\ (v = q <=> b = MM_it 2)
Proof
  rpt strip_tac >> gvs[c16i_ab_def] >> dsimp[] >> metis_tac[]
QED

(* aux for 10.16-c2: a map on a set that separates its elements is a bijection onto the image *)
Theorem fagt_10_16_c2_aux_ibij:
  !f s t. IMAGE f s = t /\ (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) ==> BIJ f s t
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[IN_IMAGE]
QED

(* aux for 10.16-c2: every critical pair is isomorphic to one of the six overlaps, a and b are the images of Parameters 1 and 2 of the second match *)
Theorem fagt_10_16_c2_aux_icpl:
  !g d t f1 h1 f2 h2.
    c1016_lcp mm_exchangeParameter mm_exchangeParameter ((g,d),t) (f1,h1) (f2,h2) /\
    c1016_inv g (FST t) ==>
    ?a b. MEM (a,b) c16i_ab /\
      c1016_sim mm_exchangeParameter_L mm_exchangeParameter_L
        (c16i_Q a b,c16i_o1,c16i_o2 a b) (((g,d),t),(f1,h1),(f2,h2))
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP fagt_10_16_c2_aux_ish) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qspecl_then [`f1.fVG (MM_it 1)`,`f1.fVG (MM_it 2)`,`f2.fVG (MM_it 1)`,`f2.fVG (MM_it 2)`]
    mp_tac fagt_10_16_c2_aux_isix >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `(f2.fEG (MM_it 4) = f1.fEG (MM_it 4) <=> a = MM_it 1) /\
   (f2.fEG (MM_it 4) = f1.fEG (MM_it 5) <=> a = MM_it 2) /\
   (f2.fEG (MM_it 5) = f1.fEG (MM_it 4) <=> b = MM_it 1) /\
   (f2.fEG (MM_it 5) = f1.fEG (MM_it 5) <=> b = MM_it 2) /\
   (f2.fEEA (MM_it 6) = f1.fEEA (MM_it 6) <=> a = MM_it 1) /\
   (f2.fEEA (MM_it 6) = f1.fEEA (MM_it 7) <=> a = MM_it 2) /\
   (f2.fEEA (MM_it 7) = f1.fEEA (MM_it 6) <=> b = MM_it 1) /\
   (f2.fEEA (MM_it 7) = f1.fEEA (MM_it 7) <=> b = MM_it 2)` by metis_tac[] >>
  rpt (qpat_x_assum `f1.fEG _ = f2.fEG _ <=> _` kall_tac) >>
  rpt (qpat_x_assum `f1.fEEA _ = f2.fEEA _ <=> _` kall_tac) >>
  qpat_x_assum `_ \/ _` kall_tac >>
  qexistsl_tac [`a`,`b`] >> conj_tac >- first_assum ACCEPT_TAC >>
  simp[c1016_sim_def] >>
  qexistsl_tac
    [`\x. if x = MM_it 10 then f2.fVG (if a = MM_it 10 then MM_it 1 else MM_it 2) else f1.fVG x`,
     `\x. if x = MM_it 11 then f2.fEG (if a = MM_it 10 then MM_it 4 else MM_it 5) else f1.fEG x`,
     `I`,
     `\x. if x = MM_it 12 then f2.fEEA (if a = MM_it 10 then MM_it 6 else MM_it 7) else f1.fEEA x`] >>
  qpat_x_assum `MEM _ _` mp_tac >>
  c16i_cases >>
  rpt (qpat_x_assum `_ <=> _` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  asm_simp_tac (srw_ss()) [c16i_Q_def, c16i_o1_def, c16i_o2_def, c16f_mor_def, c16i_K_def,
    c16i_F_def, fagt_9_15_c1_aux_gr, fagt_10_16_c2_aux_iit, DISJ_IMP_THM, FORALL_AND_THM,
    c16i_rn_def, c16i_e_def, c16i_o_def] >>
  rpt conj_tac >> irule fagt_10_16_c2_aux_ibij >>
  (conj_tac
   >- (rpt gen_tac >> simp_tac (srw_ss()) [] >>
       strip_tac >> pop_assum mp_tac >> rpt BasicProvers.VAR_EQ_TAC >>
       asm_simp_tac (srw_ss()) [])
   >> asm_simp_tac (srw_ss()) [] >> simp_tac (srw_ss()) [EXTENSION] >> metis_tac[])
QED

(* aux for 10.16-c2: (exchangeParameter, exchangeParameter) has 6 critical pairs in the language *)
Theorem fagt_10_16_c2_aux_pEE:
  c1016_W IN typed_attr_language fagt_9_6_u1 /\
  (!Q o1 o2. c1016_lcp mm_exchangeParameter mm_exchangeParameter Q o1 o2 ==>
             c1016_inv (FST (FST Q)) (FST (SND Q))) ==>
  c1016_cpn mm_exchangeParameter mm_exchangeParameter 6
Proof
  strip_tac >>
  `FST (FST (SND mm_exchangeParameter)) = mm_exchangeParameter_L` by
    simp[mm_exchangeParameter_def] >>
  `LENGTH c16i_ab = 6 /\ ALL_DISTINCT c16i_ab` by simp[c16i_ab_def] >>
  `!i. i < 6 ==> MEM (FST (EL i c16i_ab),SND (EL i c16i_ab)) c16i_ab` by
    metis_tac[MEM_EL, pairTheory.PAIR] >>
  simp[c1016_cpn_def] >>
  qexistsl_tac [`\i. c16i_Q (FST (EL i c16i_ab)) (SND (EL i c16i_ab))`, `\i. c16i_o1`,
                `\i. c16i_o2 (FST (EL i c16i_ab)) (SND (EL i c16i_ab))`] >>
  rpt conj_tac
  >- (rpt strip_tac >> simp[] >> irule fagt_10_16_c2_aux_ilcp >> simp[])
  >- (simp[] >> rpt strip_tac >>
      `EL i c16i_ab = EL j c16i_ab` suffices_by metis_tac[ALL_DISTINCT_EL_IMP] >>
      `FST (EL i c16i_ab) = FST (EL j c16i_ab) /\ SND (EL i c16i_ab) = SND (EL j c16i_ab)`
        suffices_by metis_tac[pairTheory.PAIR] >>
      irule fagt_10_16_c2_aux_ine >> simp[])
  >> rpt strip_tac >> first_x_assum drule >> strip_tac >>
  PairCases_on `K0` >> Cases_on `a1` >> Cases_on `a2` >> fs[] >>
  drule fagt_10_16_c2_aux_icpl >> simp[] >> strip_tac >>
  `?i. i < 6 /\ EL i c16i_ab = (a,b)` by metis_tac[MEM_EL] >>
  qexists_tac `i` >> simp[] >> irule fagt_10_16_c2_aux_sym >> simp[] >>
  `c1016_lcp mm_exchangeParameter mm_exchangeParameter (c16i_Q a b) c16i_o1 (c16i_o2 a b)` by
    (irule fagt_10_16_c2_aux_ilcp >> simp[]) >>
  drule fagt_10_16_c2_aux_img >> simp[]
QED
