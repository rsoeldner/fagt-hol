Theory agraph10_4c3

Ancestors agraph10_4c3c agraph10_4c3b agraph10_4c3a agraph10_4c2 agraph10_2 agraph9_15c1 agraph9_14 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c8 algB_16 algB_15 algB_14 algB_8 algB_1 graph2_2 catA_1 alist list pred_set

(* aux for 10.4-c3: the string p1, characters numbered as in Ex B.10 *)
Definition c1043_p1_def:
  c1043_p1 = V_string [41; 53]
End

(* aux for 10.4-c3: the assignment of addParameter's variables: n to 0, p to p1, k to in *)
Definition c1043_asg_def:
  c1043_asg s v = if s = DS_string /\ v = MV_p then c1043_p1 else c915_asg s v
End

(* aux for 10.4-c3: evaluation of the terms of mm_T in mm_D under c1043_asg *)
Definition c1043_dv_def:
  c1043_dv x = MM_val (ext_asg fagt_8_5_c2 c1043_asg (mm_untm x))
End

(* aux for 10.4-c3: evaluation under c1043_asg is a homomorphism from mm_T to mm_D *)
Theorem fagt_10_4_c3_aux_dvhom:
  is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then c1043_dv x else ARB)
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_val`, `mm_unval`, `term_alg dsig mm_X`, `fagt_8_5_c2`,
               `b16_bar dsig mm_X fagt_8_5_c2 c1043_asg`, `c1043_dv`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM mm_D_def] >> disch_then irule >>
  simp[mm_untm_def, mm_unval_def] >> conj_tac
  >- (simp[c1043_dv_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[mm_X_def, c1043_asg_def, c915_asg_def, fagt_8_5_c2_def, dsig_carrier_def] >>
  rw[] >> simp[c915_add_def, c915_nat_def, c1043_p1_def]
QED

(* aux for 10.4-c3: the operations succ and add of D on natural numbers *)
Theorem fagt_10_4_c3_aux_ops:
  (!x. fagt_8_5_c2.opfn DS_succ [V_nat x] = V_nat (x + 1)) /\
  (!x y. fagt_8_5_c2.opfn DS_add [V_nat x; V_nat y] = V_nat (x + y))
Proof
  conj_tac >> rpt gen_tac >> simp[fagt_8_5_c2_def] >> IF_CASES_TAC
  >- simp[dsig_opfn_def]
  >- (pop_assum mp_tac >> simp[] >>
      disch_then (qspecl_then [`[DS_nat]`,`DS_nat`] mp_tac) >>
      simp[dsig_def, dsig_carrier_def])
  >- simp[dsig_opfn_def]
  >> pop_assum mp_tac >> simp[] >>
  disch_then (qspecl_then [`[DS_nat; DS_nat]`,`DS_nat`] mp_tac) >>
  simp[dsig_def, dsig_carrier_def] >> strip_tac >>
  `i = 0 \/ i = 1` by decide_tac >> fs[]
QED

(* aux for 10.4-c3: the values of addParameter's terms under c1043_dv *)
Theorem fagt_10_4_c3_aux_dvval:
  c1043_dv mm_vn = MM_val (V_nat 0) /\ c1043_dv mm_n1 = MM_val (V_nat 1) /\
  c1043_dv mm_vp = MM_val c1043_p1 /\ c1043_dv mm_vk = MM_val (V_pdk PK_in)
Proof
  simp[c1043_dv_def, mm_vn_def, mm_n1_def, mm_vp_def, mm_vk_def, mm_untm_def, fagt_B_14_def,
       c1043_asg_def, c915_asg_def, fagt_9_15_c1_aux_zero, fagt_10_4_c3_aux_ops]
QED

(* aux for 10.4-c3: the match m_3 of addParameter and its comatch: nodes 1, 2, 3 to v, c, q,
   edges 5, 6 to param, type, attribute edges 4, 7, 8, 9 to the old noOfPars and the new
   noOfPars, pname, kind, the order edge 10 to 12 *)
Definition c1043_m3_def:
  c1043_m3 G =
    c1043_mor mm_T G
      (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
      (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
      (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
           else if e = MM_it 8 then MM_it 10 else MM_it 11)
      (\e. MM_it 12) c1043_dv
End

(* aux for 10.4-c3: source and target maps of AG_3 *)
Definition c1043_Fh_def:
  c1043_Fh =
    ([(MM_it 7,MM_it 1); (MM_it 8,MM_it 6)],
     [(MM_it 7,MM_it 6); (MM_it 8,MM_it 4)],
     [(MM_it 2,MM_it 1); (MM_it 5,MM_it 4); (MM_it 9,MM_it 1); (MM_it 10,MM_it 6);
      (MM_it 11,MM_it 6)],
     [(MM_it 2,MM_val c915_add); (MM_it 5,MM_val c915_nat); (MM_it 9,MM_val (V_nat 1));
      (MM_it 10,MM_val c1043_p1); (MM_it 11,MM_val (V_pdk PK_in))],
     [(MM_it 12,MM_it 7)],
     [(MM_it 12,MM_val (V_nat 1))])
End

(* aux for 10.4-c3: the typing of AG_3: node 6 a Parameter, edges 7, 8 param and type *)
Definition c1043_ty_def:
  c1043_ty =
    [(MM_it 1,MM_vg T_Method); (MM_it 2,MM_ena T_mname); (MM_it 4,MM_vg T_Class);
     (MM_it 5,MM_ena T_cname); (MM_it 6,MM_vg T_Parameter); (MM_it 7,MM_eg T_param);
     (MM_it 8,MM_eg T_type); (MM_it 9,MM_ena T_noOfPars); (MM_it 10,MM_ena T_pname);
     (MM_it 11,MM_ena T_kind); (MM_it 12,MM_eea T_order)]
End

(* aux for 10.4-c3: AG_3, v:Method, q:Parameter, c:Class with param: v -> q, type: q -> c,
   mname(v) = add, noOfPars(v) = 1, order(param) = 1, pname(q) = p1, kind(q) = in, cname(c) = Nat *)
Definition c1043_AG3_def:
  c1043_AG3 =
    c1043_ob mm_D c1043_Fh c1043_ty {MM_it 1; MM_it 4; MM_it 6} {MM_it 7; MM_it 8}
      {MM_it 2; MM_it 5; MM_it 9; MM_it 10; MM_it 11} {MM_it 12}
End

(* aux for 10.4-c3: D_2, AG_2 without the noOfPars edge of v *)
Definition c1043_D2_def:
  c1043_D2 = c1043_ob mm_D c915_Fa c915_ty {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {}
End

(* aux for 10.4-c3: D, the Method node v with mname(v) = add *)
Definition c1043_D_def:
  c1043_D = c1043_ob mm_D c915_Fa c915_ty {MM_it 1} {} {MM_it 2} {}
End

(* aux for 10.4-c3: the objects of 9.15-c1 as c1043_ob *)
Theorem fagt_10_4_c3_aux_obs:
  c915_AG1 = c1043_ob mm_D c915_Fa c915_ty {MM_it 1} {} {MM_it 2; MM_it 3} {} /\
  c915_AG2 = c1043_ob mm_D c915_Fa c915_ty {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 3; MM_it 5} {}
Proof
  simp[c915_AG1_def, c915_AG2_def, c915_ob_def, c1043_ob_def]
QED

(* aux for 10.4-c3: c915_mor is c1043_mor on graphs without edges *)
Theorem fagt_10_4_c3_aux_morid:
  !A Fm V NA fV fE fNA fEA dv.
    c915_mor A (mm_gr A Fm V {} NA {}) fV fNA dv =
    c1043_mor A (mm_gr A Fm V {} NA {}) fV fE fNA fEA dv
Proof
  rpt gen_tac >> `?a b c d e f. Fm = (a,b,c,d,e,f)` by metis_tac[pairTheory.PAIR] >>
  simp[c915_mor_def, c1043_mor_def, mm_gr_def, FUN_EQ_THM]
QED

(* aux for 10.4-c3: unfolding for the side conditions of the step *)
val c1043_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
               REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms,
               fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def, c915_add_def,
               c915_nat_def, c1043_p1_def, fagt_10_4_c3_aux_dvval, fagt_10_4_c3_aux_dvhom,
               fagt_9_6_u1_aux_disj, fagt_9_6_u1_aux_alg, c915_ty_def, c1043_ty_def,
               mm_addParameter_typ_def, DISJ_IMP_THM, FORALL_AND_THM, SUBSET_DEF];

(* aux for 10.4-c3: AG_2 => AG_3 by addParameter with n, p, k mapped to 0, p1, in *)
Theorem fagt_10_4_c3_aux_s2:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK)
    (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
    c915_AG2 (c1043_m3 mm_addParameter_L) c1043_D2
    (c1043_ob mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {} {},
     (c1043_m3 mm_addParameter_K, c1043_D2))
    (c1043_D2, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
                  (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c915_AG2))
    c1043_AG3 (c1043_m3 mm_addParameter_R)
    (c1043_D2, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
                  (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_AG3))
Proof
  PURE_REWRITE_TAC[fagt_10_4_c3_aux_obs, c1043_D2_def, c1043_AG3_def, c1043_m3_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def,
    mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def,
    mm_addParameter_k_def] >>
  PURE_REWRITE_TAC[mm_addParameter_F_def, c915_Fa_def, c1043_Fh_def] >>
  irule fagt_10_4_c3_aux_step >> rpt conj_tac >>
  TRY (simp[SUBSET_DEF] >> NO_TAC) >>
  TRY (simp c1043_ss >> NO_TAC) >>
  TRY (irule fagt_10_4_c3_aux_mor >> simp c1043_ss >> rw[] >> NO_TAC) >>
  TRY (MATCH_MP_TAC fagt_10_4_c3_aux_apo >>
       qexistsl_tac [`mm_addParameter_typ`, `c915_ty`] >>
       simp c1043_ss >> rw[EXTENSION] >> metis_tac[]) >>
  irule fagt_10_4_c3_aux_mor >> simp c1043_ss >>
  irule fagt_8_12_aux_idhom >> simp c1043_ss
QED

(* aux for 10.4-c3: the inclusion of AG_1 into AG_2 of 9.15-c1 *)
Definition c1043_g1_def:
  c1043_g1 =
    (c915_AG1, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
                  (\v. v) (\e. e) (\x. x), c915_AG2))
End

(* aux for 10.4-c3: the inclusion of D_2 into AG_2 *)
Definition c1043_f2_def:
  c1043_f2 =
    (c1043_D2, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
                  (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c915_AG2))
End

(* aux for 10.4-c3: the inclusion of D_2 into AG_3 *)
Definition c1043_g2_def:
  c1043_g2 =
    (c1043_D2, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
                  (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_AG3))
End

(* aux for 10.4-c3: fagt_10_4_c3_aux_morid with identities on edges and attribute edges *)
Theorem fagt_10_4_c3_aux_morid2:
  !A Fm V NA fV fNA dv.
    c915_mor A (mm_gr A Fm V {} NA {}) fV fNA dv =
    c1043_mor A (mm_gr A Fm V {} NA {}) fV (\e. e) fNA (\e. e) dv
Proof
  metis_tac[fagt_10_4_c3_aux_morid]
QED

(* aux for 10.4-c3: D with its inclusions into D_2 and AG_1 is the pullback of D_2 -> AG_2 <- AG_1 *)
Theorem fagt_10_4_c3_aux_pbD:
  is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1043_D, c1043_D2, c915_AG1, c915_AG2)
    (c1043_g1, c1043_f2)
    (c1043_inc c915_Fa c915_ty {MM_it 1} {} {MM_it 2} {} {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {},
     c1043_inc c915_Fa c915_ty {MM_it 1} {} {MM_it 2} {} {MM_it 1} {} {MM_it 2; MM_it 3} {})
Proof
  REWRITE_TAC[c1043_g1_def, c1043_f2_def, fagt_10_4_c3_aux_obs, c1043_D_def, c1043_D2_def,
    fagt_10_4_c3_aux_morid2] >>
  PURE_REWRITE_TAC[GSYM c1043_inc_def] >>
  irule fagt_10_4_c3_aux_pb >> rpt conj_tac >>
  TRY (simp[SUBSET_DEF] >> NO_TAC) >>
  TRY (simp[EXTENSION] >> rw[] >> eq_tac >> rw[] >> NO_TAC) >>
  simp (c915_Fa_def :: c1043_ss)
QED

(* aux for 10.4-c3: the left leg, id after the inclusion of D into AG_1 *)
Theorem fagt_10_4_c3_aux_left:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1043_D c915_AG1 c915_AG1
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_AG1)
    (c1043_inc c915_Fa c915_ty {MM_it 1} {} {MM_it 2} {} {MM_it 1} {} {MM_it 2; MM_it 3} {}) =
  c1043_inc c915_Fa c915_ty {MM_it 1} {} {MM_it 2} {} {MM_it 1} {} {MM_it 2; MM_it 3} {}
Proof
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, egmor_comp_def, egmor_id_def,
       c1043_mor_def, c1043_inc_def, c1043_ob_def, c1043_D_def, fagt_10_4_c3_aux_obs,
       c915_ob_def, c915_Fa_def, mm_gr_def, FUN_EQ_THM] >>
  rw[] >> fs[]
QED

(* aux for 10.4-c3: the right leg, the inclusion of D_2 into AG_3 after that of D into D_2 *)
Theorem fagt_10_4_c3_aux_right:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1043_D c1043_D2 c1043_AG3 c1043_g2
    (c1043_inc c915_Fa c915_ty {MM_it 1} {} {MM_it 2} {} {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {}) =
  (c1043_D, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2} {})
               (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_AG3))
Proof
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, egmor_comp_def, c1043_g2_def,
       c1043_mor_def, c1043_inc_def, c1043_ob_def, c1043_D_def, c1043_D2_def,
       c915_Fa_def, mm_gr_def, FUN_EQ_THM] >>
  rw[] >> fs[]
QED

(* aux for 10.4-c3: the left leg as the inclusion of D into AG_1 *)
Theorem fagt_10_4_c3_aux_left2:
  c1043_inc c915_Fa c915_ty {MM_it 1} {} {MM_it 2} {} {MM_it 1} {} {MM_it 2; MM_it 3} {} =
  (c1043_D, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2} {})
               (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c915_AG1))
Proof
  simp[c1043_inc_def, c1043_D_def, fagt_10_4_c3_aux_obs]
QED

(* Claim 10.4-c3 p209 l51 | deps: Def 10.2, Ex 9.6 | proof: book *)
Theorem fagt_10_4_c3:
  attr_derived_span mm_sig mm_SD I mm_TG
    [((mm_T,(mm_addClass_L,mm_addClass_tL),(mm_addClass_K,mm_addClass_tK),
       (mm_addClass_R,mm_addClass_tR),mm_addClass_k,mm_addClass_k),
      (c915_AG1, c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv, c915_AG1,
       (c915_ob mm_T mm_addClass_F mm_addClass_typ {} {},
        (c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv, c915_AG1)),
       (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_AG1, c915_AG2,
       c915_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. MM_it 5) c915_dv,
       (c915_AG1, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
                     (\v. v) (\e. e) (\x. x), c915_AG2))));
     ((mm_T,(mm_addParameter_L,mm_addParameter_tL),(mm_addParameter_K,mm_addParameter_tK),
       (mm_addParameter_R,mm_addParameter_tR),mm_addParameter_k,mm_addParameter_k),
      (c915_AG2, c1043_m3 mm_addParameter_L, c1043_D2,
       (c1043_ob mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {} {},
        (c1043_m3 mm_addParameter_K, c1043_D2)),
       (c1043_D2, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
                     (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c915_AG2)),
       c1043_AG3, c1043_m3 mm_addParameter_R,
       (c1043_D2, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
                     (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_AG3))))]
    c915_AG1 c1043_D c1043_AG3
    (c1043_D, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2} {})
                 (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c915_AG1))
    (c1043_D, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2} {})
                 (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_AG3))
Proof
  assume_tac fagt_9_15_c1_aux_s2 >> assume_tac fagt_10_4_c3_aux_s2 >>
  assume_tac (REWRITE_RULE [c1043_g1_def, c1043_f2_def] fagt_10_4_c3_aux_pbD) >>
  drule_all fagt_10_4_c3_aux_two >>
  REWRITE_TAC[fagt_10_4_c3_aux_left, REWRITE_RULE [c1043_g2_def] fagt_10_4_c3_aux_right,
              fagt_10_4_c3_aux_left2]
QED
