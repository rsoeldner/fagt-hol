Theory agraph9_6c1b

Ancestors agraph9_6c1a agraph8_9c2 agraph10_4c3 agraph10_4c3c agraph10_4c3b agraph10_4c3a agraph9_15c1 agraph9_14 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 algB_16 algB_15 algB_14 algB_8 algB_1 catA_1 alist list pred_set

(* aux for 9.6-c1: maps of AG_5; item 7k-1 is parameter k, 7k, 7k+1 its param and type edges,
   7k+2 the noOfPars edge after step k, 7k+3, 7k+4 its pname and kind, 7k+5 the order of 7k *)
Definition c96_F5_def:
  c96_F5 =
    ([(MM_it 7,MM_it 1); (MM_it 8,MM_it 6); (MM_it 14,MM_it 1); (MM_it 15,MM_it 13); (MM_it 21,MM_it 1); (MM_it 22,MM_it 20)],
     [(MM_it 7,MM_it 6); (MM_it 8,MM_it 4); (MM_it 14,MM_it 13); (MM_it 15,MM_it 4); (MM_it 21,MM_it 20); (MM_it 22,MM_it 4)],
     [(MM_it 2,MM_it 1); (MM_it 5,MM_it 4); (MM_it 10,MM_it 6); (MM_it 11,MM_it 6); (MM_it 17,MM_it 13); (MM_it 18,MM_it 13); (MM_it 23,MM_it 1); (MM_it 24,MM_it 20); (MM_it 25,MM_it 20)],
     [(MM_it 2,MM_val (c915_add)); (MM_it 5,MM_val (c915_nat)); (MM_it 10,MM_val (V_string [41; 53])); (MM_it 11,MM_val (V_pdk PK_in)); (MM_it 17,MM_val (V_string [41; 54])); (MM_it 18,MM_val (V_pdk PK_in)); (MM_it 23,MM_val (V_nat 3)); (MM_it 24,MM_val (V_string [41; 55])); (MM_it 25,MM_val (V_pdk PK_return))],
     [(MM_it 12,MM_it 7); (MM_it 19,MM_it 14); (MM_it 26,MM_it 21)],
     [(MM_it 12,MM_val (V_nat 1)); (MM_it 19,MM_val (V_nat 2)); (MM_it 26,MM_val (V_nat 3))])
End

(* aux for 9.6-c1: maps of all other graphs: those of AG_5 and the noOfPars edges 3, 9, 16 *)
Definition c96_F_def:
  c96_F =
    ([(MM_it 7,MM_it 1); (MM_it 8,MM_it 6); (MM_it 14,MM_it 1); (MM_it 15,MM_it 13); (MM_it 21,MM_it 1); (MM_it 22,MM_it 20)],
     [(MM_it 7,MM_it 6); (MM_it 8,MM_it 4); (MM_it 14,MM_it 13); (MM_it 15,MM_it 4); (MM_it 21,MM_it 20); (MM_it 22,MM_it 4)],
     [(MM_it 3,MM_it 1); (MM_it 9,MM_it 1); (MM_it 16,MM_it 1); (MM_it 2,MM_it 1); (MM_it 5,MM_it 4); (MM_it 10,MM_it 6); (MM_it 11,MM_it 6); (MM_it 17,MM_it 13); (MM_it 18,MM_it 13); (MM_it 23,MM_it 1); (MM_it 24,MM_it 20); (MM_it 25,MM_it 20)],
     [(MM_it 3,MM_val (V_nat 0)); (MM_it 9,MM_val (V_nat 1)); (MM_it 16,MM_val (V_nat 2)); (MM_it 2,MM_val (c915_add)); (MM_it 5,MM_val (c915_nat)); (MM_it 10,MM_val (V_string [41; 53])); (MM_it 11,MM_val (V_pdk PK_in)); (MM_it 17,MM_val (V_string [41; 54])); (MM_it 18,MM_val (V_pdk PK_in)); (MM_it 23,MM_val (V_nat 3)); (MM_it 24,MM_val (V_string [41; 55])); (MM_it 25,MM_val (V_pdk PK_return))],
     [(MM_it 12,MM_it 7); (MM_it 19,MM_it 14); (MM_it 26,MM_it 21)],
     [(MM_it 12,MM_val (V_nat 1)); (MM_it 19,MM_val (V_nat 2)); (MM_it 26,MM_val (V_nat 3))])
End

(* aux for 9.6-c1: the typing of all graphs *)
Definition c96_ty_def:
  c96_ty =
    [(MM_it 1,MM_vg T_Method); (MM_it 2,MM_ena T_mname); (MM_it 3,MM_ena T_noOfPars); (MM_it 4,MM_vg T_Class); (MM_it 5,MM_ena T_cname); (MM_it 6,MM_vg T_Parameter); (MM_it 7,MM_eg T_param); (MM_it 8,MM_eg T_type); (MM_it 9,MM_ena T_noOfPars); (MM_it 10,MM_ena T_pname); (MM_it 11,MM_ena T_kind); (MM_it 12,MM_eea T_order); (MM_it 13,MM_vg T_Parameter); (MM_it 14,MM_eg T_param); (MM_it 15,MM_eg T_type); (MM_it 16,MM_ena T_noOfPars); (MM_it 17,MM_ena T_pname); (MM_it 18,MM_ena T_kind); (MM_it 19,MM_eea T_order); (MM_it 20,MM_vg T_Parameter); (MM_it 21,MM_eg T_param); (MM_it 22,MM_eg T_type); (MM_it 23,MM_ena T_noOfPars); (MM_it 24,MM_ena T_pname); (MM_it 25,MM_ena T_kind); (MM_it 26,MM_eea T_order)]
End

(* aux for 9.6-c1: AG_1: v:Method with mname(v) = add, noOfPars(v) = 0 *)
Definition c96_AG1_def:
  c96_AG1 = c1043_ob mm_D c96_F c96_ty {MM_it 1} {} {MM_it 2; MM_it 3} {}
End

(* aux for 9.6-c1: AG_2: AG_1 plus c:Class with cname(c) = Nat *)
Definition c96_AG2_def:
  c96_AG2 = c1043_ob mm_D c96_F c96_ty {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 3; MM_it 5} {}
End

(* aux for 9.6-c1: D_3: AG_2 without the noOfPars edge of v *)
Definition c96_D3_def:
  c96_D3 = c1043_ob mm_D c96_F c96_ty {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {}
End

(* aux for 9.6-c1: AG_3: AG_2 with noOfPars(v) = 1 and parameter 6 (pname p1, kind in, order 1) *)
Definition c96_AG3_def:
  c96_AG3 = c1043_ob mm_D c96_F c96_ty {MM_it 1; MM_it 4; MM_it 6} {MM_it 7; MM_it 8} {MM_it 2; MM_it 5; MM_it 9; MM_it 10; MM_it 11} {MM_it 12}
End

(* aux for 9.6-c1: D_4: AG_3 without the noOfPars edge of v *)
Definition c96_D4_def:
  c96_D4 = c1043_ob mm_D c96_F c96_ty {MM_it 1; MM_it 4; MM_it 6} {MM_it 7; MM_it 8} {MM_it 2; MM_it 5; MM_it 10; MM_it 11} {MM_it 12}
End

(* aux for 9.6-c1: AG_4: AG_3 with noOfPars(v) = 2 and parameter 13 (pname p2, kind in, order 2) *)
Definition c96_AG4_def:
  c96_AG4 = c1043_ob mm_D c96_F c96_ty {MM_it 1; MM_it 4; MM_it 6; MM_it 13} {MM_it 7; MM_it 8; MM_it 14; MM_it 15} {MM_it 2; MM_it 5; MM_it 10; MM_it 11; MM_it 16; MM_it 17; MM_it 18} {MM_it 12; MM_it 19}
End

(* aux for 9.6-c1: D_5: AG_4 without the noOfPars edge of v *)
Definition c96_D5_def:
  c96_D5 = c1043_ob mm_D c96_F c96_ty {MM_it 1; MM_it 4; MM_it 6; MM_it 13} {MM_it 7; MM_it 8; MM_it 14; MM_it 15} {MM_it 2; MM_it 5; MM_it 10; MM_it 11; MM_it 17; MM_it 18} {MM_it 12; MM_it 19}
End

(* aux for 9.6-c1: AG_5: AG_4 with noOfPars(v) = 3 and parameter 20 (pname p3, kind return, order 3) *)
Definition c96_AG5_def:
  c96_AG5 = c1043_ob mm_D c96_F5 c96_ty {MM_it 1; MM_it 4; MM_it 6; MM_it 13; MM_it 20} {MM_it 7; MM_it 8; MM_it 14; MM_it 15; MM_it 21; MM_it 22} {MM_it 2; MM_it 5; MM_it 10; MM_it 11; MM_it 17; MM_it 18; MM_it 23; MM_it 24; MM_it 25} {MM_it 12; MM_it 19; MM_it 26}
End

(* aux for 9.6-c1: S of MethodModeling as c1043_ob *)
Theorem fagt_9_6_c1_aux_S:
  mm_S = c1043_ob mm_D ([],[],[],[],[],[]) [] {} {} {} {}
Proof
  simp[mm_S_def, c1043_ob_def]
QED

(* aux for 9.6-c1: unfolding for the side conditions of the steps *)
val c96_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
              REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms,
              fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def, c915_add_def,
              c915_nat_def, fagt_9_15_c1_aux_dvval, fagt_9_15_c1_aux_dvhom,
              fagt_9_6_c1_aux_dvval, fagt_9_6_c1_aux_dvhom,
              fagt_9_6_u1_aux_disj, fagt_9_6_u1_aux_alg, c96_ty_def,
              mm_addMethod_typ_def, mm_addClass_typ_def, mm_addParameter_typ_def,
              DISJ_IMP_THM, FORALL_AND_THM, SUBSET_DEF];

(* aux for 9.6-c1: S => AG_1 by addMethod with m mapped to add *)
Theorem fagt_9_6_c1_aux_s1:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addMethod_L,mm_addMethod_tL) (mm_addMethod_K,mm_addMethod_tK) (mm_addMethod_R,mm_addMethod_tR) mm_addMethod_k mm_addMethod_k
    mm_S (c1043_mor mm_T mm_addMethod_L (\v. v) (\e. e) (\e. e) (\e. e) c915_dv) mm_S
    (c1043_ob mm_T mm_addMethod_F mm_addMethod_typ {} {} {} {}, (c1043_mor mm_T mm_addMethod_K (\v. v) (\e. e) (\e. e) (\e. e) c915_dv, mm_S))
    (mm_S, (c1043_mor mm_D (mm_gr mm_D ([],[],[],[],[],[]) {} {} {} {}) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), mm_S))
    c96_AG1 (c1043_mor mm_T mm_addMethod_R (\v. v) (\e. e) (\e. e) (\e. e) c915_dv)
    (mm_S, (c1043_mor mm_D (mm_gr mm_D ([],[],[],[],[],[]) {} {} {} {}) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG1))
Proof
  PURE_REWRITE_TAC[fagt_9_6_c1_aux_S, c96_AG1_def, c96_AG2_def, c96_D3_def, c96_AG3_def,
    c96_D4_def, c96_AG4_def, c96_D5_def, c96_AG5_def,
    mm_addMethod_L_def, mm_addMethod_K_def, mm_addMethod_R_def, mm_addMethod_tL_def,
    mm_addMethod_tK_def, mm_addMethod_tR_def, mm_addMethod_k_def,
    mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tL_def,
    mm_addClass_tK_def, mm_addClass_tR_def, mm_addClass_k_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def,
    mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def,
    mm_addParameter_k_def] >>
  PURE_REWRITE_TAC[mm_addMethod_F_def, mm_addClass_F_def, mm_addParameter_F_def,
    c96_F_def, c96_F5_def] >>
  irule fagt_10_4_c3_aux_step >> rpt conj_tac >>
  TRY (simp[SUBSET_DEF] >> NO_TAC) >>
  TRY (MATCH_MP_TAC fagt_10_4_c3_aux_apo >>
       qexistsl_tac [`mm_addMethod_typ`, `c96_ty`] >>
       simp c96_ss >> rw[EXTENSION] >> metis_tac[] >> NO_TAC) >>
  TRY (simp c96_ss >> NO_TAC) >>
  TRY (irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> simp c96_ss >> rw[] >> NO_TAC) >>
  irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> TRY (simp c96_ss >> NO_TAC) >>
  simp c96_ss >> irule fagt_8_12_aux_idhom >> simp c96_ss
QED

(* aux for 9.6-c1: AG_1 => AG_2 by addClass with ptype mapped to Nat *)
Theorem fagt_9_6_c1_aux_s2:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addClass_L,mm_addClass_tL) (mm_addClass_K,mm_addClass_tK) (mm_addClass_R,mm_addClass_tR) mm_addClass_k mm_addClass_k
    c96_AG1 (c1043_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) c915_dv) c96_AG1
    (c1043_ob mm_T mm_addClass_F mm_addClass_typ {} {} {} {}, (c1043_mor mm_T mm_addClass_K (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) c915_dv, c96_AG1))
    (c96_AG1, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1} {} {MM_it 2; MM_it 3} {}) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG1))
    c96_AG2 (c1043_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) c915_dv)
    (c96_AG1, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1} {} {MM_it 2; MM_it 3} {}) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG2))
Proof
  PURE_REWRITE_TAC[fagt_9_6_c1_aux_S, c96_AG1_def, c96_AG2_def, c96_D3_def, c96_AG3_def,
    c96_D4_def, c96_AG4_def, c96_D5_def, c96_AG5_def,
    mm_addMethod_L_def, mm_addMethod_K_def, mm_addMethod_R_def, mm_addMethod_tL_def,
    mm_addMethod_tK_def, mm_addMethod_tR_def, mm_addMethod_k_def,
    mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tL_def,
    mm_addClass_tK_def, mm_addClass_tR_def, mm_addClass_k_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def,
    mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def,
    mm_addParameter_k_def] >>
  PURE_REWRITE_TAC[mm_addMethod_F_def, mm_addClass_F_def, mm_addParameter_F_def,
    c96_F_def, c96_F5_def] >>
  irule fagt_10_4_c3_aux_step >> rpt conj_tac >>
  TRY (simp[SUBSET_DEF] >> NO_TAC) >>
  TRY (MATCH_MP_TAC fagt_10_4_c3_aux_apo >>
       qexistsl_tac [`mm_addClass_typ`, `c96_ty`] >>
       simp c96_ss >> rw[EXTENSION] >> metis_tac[] >> NO_TAC) >>
  TRY (simp c96_ss >> NO_TAC) >>
  TRY (irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> simp c96_ss >> rw[] >> NO_TAC) >>
  irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> TRY (simp c96_ss >> NO_TAC) >>
  simp c96_ss >> irule fagt_8_12_aux_idhom >> simp c96_ss
QED

(* aux for 9.6-c1: AG_2 => AG_3 by addParameter with p, k, n mapped to p1, in, 0 *)
Theorem fagt_9_6_c1_aux_s3:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
    c96_AG2 (c1043_mor mm_T mm_addParameter_L (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
      (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
      (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
           else if e = MM_it 8 then MM_it 10 else MM_it 11)
      (\e. MM_it 12) (c96_dv 1)) c96_D3
    (c1043_ob mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {} {}, (c1043_mor mm_T mm_addParameter_K (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
      (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
      (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
           else if e = MM_it 8 then MM_it 10 else MM_it 11)
      (\e. MM_it 12) (c96_dv 1), c96_D3))
    (c96_D3, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {}) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG2))
    c96_AG3 (c1043_mor mm_T mm_addParameter_R (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
      (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
      (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
           else if e = MM_it 8 then MM_it 10 else MM_it 11)
      (\e. MM_it 12) (c96_dv 1))
    (c96_D3, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {}) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG3))
Proof
  PURE_REWRITE_TAC[fagt_9_6_c1_aux_S, c96_AG1_def, c96_AG2_def, c96_D3_def, c96_AG3_def,
    c96_D4_def, c96_AG4_def, c96_D5_def, c96_AG5_def,
    mm_addMethod_L_def, mm_addMethod_K_def, mm_addMethod_R_def, mm_addMethod_tL_def,
    mm_addMethod_tK_def, mm_addMethod_tR_def, mm_addMethod_k_def,
    mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tL_def,
    mm_addClass_tK_def, mm_addClass_tR_def, mm_addClass_k_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def,
    mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def,
    mm_addParameter_k_def] >>
  PURE_REWRITE_TAC[mm_addMethod_F_def, mm_addClass_F_def, mm_addParameter_F_def,
    c96_F_def, c96_F5_def] >>
  irule fagt_10_4_c3_aux_step >> rpt conj_tac >>
  TRY (simp[SUBSET_DEF] >> NO_TAC) >>
  TRY (MATCH_MP_TAC fagt_10_4_c3_aux_apo >>
       qexistsl_tac [`mm_addParameter_typ`, `c96_ty`] >>
       simp c96_ss >> rw[EXTENSION] >> metis_tac[] >> NO_TAC) >>
  TRY (simp c96_ss >> NO_TAC) >>
  TRY (irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> simp c96_ss >> rw[] >> NO_TAC) >>
  irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> TRY (simp c96_ss >> NO_TAC) >>
  simp c96_ss >> irule fagt_8_12_aux_idhom >> simp c96_ss
QED

(* aux for 9.6-c1: AG_3 => AG_4 by addParameter with p, k, n mapped to p2, in, 1 *)
Theorem fagt_9_6_c1_aux_s4:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
    c96_AG3 (c1043_mor mm_T mm_addParameter_L (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 13)
      (\e. if e = MM_it 5 then MM_it 14 else MM_it 15)
      (\e. if e = MM_it 4 then MM_it 9 else if e = MM_it 7 then MM_it 16
           else if e = MM_it 8 then MM_it 17 else MM_it 18)
      (\e. MM_it 19) (c96_dv 2)) c96_D4
    (c1043_ob mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {} {}, (c1043_mor mm_T mm_addParameter_K (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 13)
      (\e. if e = MM_it 5 then MM_it 14 else MM_it 15)
      (\e. if e = MM_it 4 then MM_it 9 else if e = MM_it 7 then MM_it 16
           else if e = MM_it 8 then MM_it 17 else MM_it 18)
      (\e. MM_it 19) (c96_dv 2), c96_D4))
    (c96_D4, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1; MM_it 4; MM_it 6} {MM_it 7; MM_it 8} {MM_it 2; MM_it 5; MM_it 10; MM_it 11} {MM_it 12}) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG3))
    c96_AG4 (c1043_mor mm_T mm_addParameter_R (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 13)
      (\e. if e = MM_it 5 then MM_it 14 else MM_it 15)
      (\e. if e = MM_it 4 then MM_it 9 else if e = MM_it 7 then MM_it 16
           else if e = MM_it 8 then MM_it 17 else MM_it 18)
      (\e. MM_it 19) (c96_dv 2))
    (c96_D4, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1; MM_it 4; MM_it 6} {MM_it 7; MM_it 8} {MM_it 2; MM_it 5; MM_it 10; MM_it 11} {MM_it 12}) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG4))
Proof
  PURE_REWRITE_TAC[fagt_9_6_c1_aux_S, c96_AG1_def, c96_AG2_def, c96_D3_def, c96_AG3_def,
    c96_D4_def, c96_AG4_def, c96_D5_def, c96_AG5_def,
    mm_addMethod_L_def, mm_addMethod_K_def, mm_addMethod_R_def, mm_addMethod_tL_def,
    mm_addMethod_tK_def, mm_addMethod_tR_def, mm_addMethod_k_def,
    mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tL_def,
    mm_addClass_tK_def, mm_addClass_tR_def, mm_addClass_k_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def,
    mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def,
    mm_addParameter_k_def] >>
  PURE_REWRITE_TAC[mm_addMethod_F_def, mm_addClass_F_def, mm_addParameter_F_def,
    c96_F_def, c96_F5_def] >>
  irule fagt_10_4_c3_aux_step >> rpt conj_tac >>
  TRY (simp[SUBSET_DEF] >> NO_TAC) >>
  TRY (MATCH_MP_TAC fagt_10_4_c3_aux_apo >>
       qexistsl_tac [`mm_addParameter_typ`, `c96_ty`] >>
       simp c96_ss >> rw[EXTENSION] >> metis_tac[] >> NO_TAC) >>
  TRY (simp c96_ss >> NO_TAC) >>
  TRY (irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> simp c96_ss >> rw[] >> NO_TAC) >>
  irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> TRY (simp c96_ss >> NO_TAC) >>
  simp c96_ss >> irule fagt_8_12_aux_idhom >> simp c96_ss
QED

(* aux for 9.6-c1: AG_4 => AG_5 by addParameter with p, k, n mapped to p3, return, 2 *)
Theorem fagt_9_6_c1_aux_s5:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
    c96_AG4 (c1043_mor mm_T mm_addParameter_L (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 20)
      (\e. if e = MM_it 5 then MM_it 21 else MM_it 22)
      (\e. if e = MM_it 4 then MM_it 16 else if e = MM_it 7 then MM_it 23
           else if e = MM_it 8 then MM_it 24 else MM_it 25)
      (\e. MM_it 26) (c96_dv 3)) c96_D5
    (c1043_ob mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {} {}, (c1043_mor mm_T mm_addParameter_K (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 20)
      (\e. if e = MM_it 5 then MM_it 21 else MM_it 22)
      (\e. if e = MM_it 4 then MM_it 16 else if e = MM_it 7 then MM_it 23
           else if e = MM_it 8 then MM_it 24 else MM_it 25)
      (\e. MM_it 26) (c96_dv 3), c96_D5))
    (c96_D5, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1; MM_it 4; MM_it 6; MM_it 13} {MM_it 7; MM_it 8; MM_it 14; MM_it 15} {MM_it 2; MM_it 5; MM_it 10; MM_it 11; MM_it 17; MM_it 18} {MM_it 12; MM_it 19}) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG4))
    c96_AG5 (c1043_mor mm_T mm_addParameter_R (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 20)
      (\e. if e = MM_it 5 then MM_it 21 else MM_it 22)
      (\e. if e = MM_it 4 then MM_it 16 else if e = MM_it 7 then MM_it 23
           else if e = MM_it 8 then MM_it 24 else MM_it 25)
      (\e. MM_it 26) (c96_dv 3))
    (c96_D5, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1; MM_it 4; MM_it 6; MM_it 13} {MM_it 7; MM_it 8; MM_it 14; MM_it 15} {MM_it 2; MM_it 5; MM_it 10; MM_it 11; MM_it 17; MM_it 18} {MM_it 12; MM_it 19}) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG5))
Proof
  PURE_REWRITE_TAC[fagt_9_6_c1_aux_S, c96_AG1_def, c96_AG2_def, c96_D3_def, c96_AG3_def,
    c96_D4_def, c96_AG4_def, c96_D5_def, c96_AG5_def,
    mm_addMethod_L_def, mm_addMethod_K_def, mm_addMethod_R_def, mm_addMethod_tL_def,
    mm_addMethod_tK_def, mm_addMethod_tR_def, mm_addMethod_k_def,
    mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tL_def,
    mm_addClass_tK_def, mm_addClass_tR_def, mm_addClass_k_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def,
    mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def,
    mm_addParameter_k_def] >>
  PURE_REWRITE_TAC[mm_addMethod_F_def, mm_addClass_F_def, mm_addParameter_F_def,
    c96_F_def, c96_F5_def] >>
  irule fagt_10_4_c3_aux_step >> rpt conj_tac >>
  TRY (simp[SUBSET_DEF] >> NO_TAC) >>
  TRY (MATCH_MP_TAC fagt_10_4_c3_aux_apo >>
       qexistsl_tac [`mm_addParameter_typ`, `c96_ty`] >>
       simp c96_ss >> rw[EXTENSION] >> metis_tac[] >> NO_TAC) >>
  TRY (simp c96_ss >> NO_TAC) >>
  TRY (irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> simp c96_ss >> rw[] >> NO_TAC) >>
  irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> TRY (simp c96_ss >> NO_TAC) >>
  simp c96_ss >> irule fagt_8_12_aux_idhom >> simp c96_ss
QED
