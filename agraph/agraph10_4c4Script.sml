Theory agraph10_4c4

Ancestors agraph10_4c3 agraph10_4c3c agraph10_4c3b agraph10_4c3a agraph10_4c2 agraph10_2 agraph9_15c1 agraph9_14 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 algB_16 algB_15 algB_14 algB_8 algB_1 graph2_2 catA_1 alist list pred_set

(* aux for 10.4-c4: S of 9.15-c1 as c1043_ob *)
Theorem fagt_10_4_c4_aux_S:
  c915_S = c1043_ob mm_D c915_Fa c915_ty {} {} {} {}
Proof
  simp[c915_S_def, c915_ob_def, c1043_ob_def]
QED

(* aux for 10.4-c4: the right leg of the span of the first two steps is the inclusion of S into AG_2 *)
Theorem fagt_10_4_c4_aux_r2:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c915_S c915_AG1 c915_AG2
    (c915_AG1, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
                  (\v. v) (\e. e) (\x. x), c915_AG2))
    (c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x),
              c915_AG1)) =
  c1043_inc c915_Fa c915_ty {} {} {} {} {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 3; MM_it 5} {}
Proof
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, egmor_comp_def, c915_mor_def,
       c1043_mor_def, c1043_inc_def, c1043_ob_def, fagt_10_4_c4_aux_S,
       fagt_10_4_c3_aux_obs, c915_Fa_def, mm_gr_def, FUN_EQ_THM] >>
  rw[] >> fs[]
QED

(* aux for 10.4-c4: S with its inclusions into D_2 and S is the pullback of D_2 -> AG_2 <- S *)
Theorem fagt_10_4_c4_aux_pb:
  is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (c915_S, c1043_D2, c915_S, c915_AG2)
    (c1043_inc c915_Fa c915_ty {} {} {} {} {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 3; MM_it 5} {},
     c1043_f2)
    (c1043_inc c915_Fa c915_ty {} {} {} {} {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {},
     c1043_inc c915_Fa c915_ty {} {} {} {} {} {} {} {})
Proof
  REWRITE_TAC[c1043_f2_def, fagt_10_4_c3_aux_obs, fagt_10_4_c4_aux_S, c1043_D2_def] >>
  PURE_REWRITE_TAC[GSYM c1043_inc_def] >>
  irule fagt_10_4_c3_aux_pb >> rpt conj_tac >>
  TRY (simp[SUBSET_DEF] >> NO_TAC) >>
  TRY (simp[EXTENSION] >> NO_TAC) >>
  simp[c915_Fa_def, mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
       REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms,
       fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def, c915_add_def,
       c915_nat_def, c915_ty_def, SUBSET_DEF, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.4-c4: the left leg, id after the inclusion of S into itself *)
Theorem fagt_10_4_c4_aux_left:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c915_S c915_S c915_S
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S)
    (c1043_inc c915_Fa c915_ty {} {} {} {} {} {} {} {}) =
  (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S
Proof
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, egmor_comp_def, egmor_id_def,
       c1043_mor_def, c1043_inc_def, c1043_ob_def, fagt_10_4_c4_aux_S,
       c915_Fa_def, mm_gr_def, FUN_EQ_THM] >>
  rw[] >> fs[]
QED

(* aux for 10.4-c4: the right leg, the inclusion of D_2 into AG_3 after that of S into D_2 *)
Theorem fagt_10_4_c4_aux_right:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c915_S c1043_D2 c1043_AG3
    (c1043_D2, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
                  (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_AG3))
    (c1043_inc c915_Fa c915_ty {} {} {} {} {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {}) =
  (c915_S, (c1043_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {})
              (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_AG3))
Proof
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, egmor_comp_def,
       c1043_mor_def, c1043_inc_def, c1043_ob_def, fagt_10_4_c4_aux_S, c1043_D2_def,
       c915_Fa_def, mm_gr_def, FUN_EQ_THM] >>
  rw[] >> fs[]
QED

(* Claim 10.4-c4 p210 l26 | deps: Def 10.2, Ex 9.6 | proof: book *)
Theorem fagt_10_4_c4:
  (FST (FST c915_S)).VG = {} /\ (FST (FST c915_S)).EG = {} /\
  (FST (FST c915_S)).ENA = {} /\ (FST (FST c915_S)).EEA = {} /\
  attr_derived_span mm_sig mm_SD I mm_TG
    [((mm_T,(mm_addMethod_L,mm_addMethod_tL),(mm_addMethod_K,mm_addMethod_tK),
       (mm_addMethod_R,mm_addMethod_tR),mm_addMethod_k,mm_addMethod_k),
      (c915_S, c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv, c915_S,
       (c915_ob mm_T mm_addMethod_F mm_addMethod_typ {} {},
        (c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv, c915_S)),
       (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S, c915_AG1,
       c915_mor mm_T mm_addMethod_R (\v. v) (\e. e) c915_dv,
       (c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x),
                 c915_AG1))));
     ((mm_T,(mm_addClass_L,mm_addClass_tL),(mm_addClass_K,mm_addClass_tK),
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
    c915_S c915_S c1043_AG3
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S)
    (c915_S, (c1043_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {})
                (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_AG3))
Proof
  rpt conj_tac >~ [`attr_derived_span`]
  >- (assume_tac (REWRITE_RULE [fagt_10_4_c4_aux_r2] (cj 5 fagt_10_4_c2)) >>
      assume_tac fagt_10_4_c3_aux_s2 >>
      assume_tac (REWRITE_RULE [c1043_f2_def] fagt_10_4_c4_aux_pb) >>
      REWRITE_TAC[GSYM fagt_10_4_c4_aux_right] >>
      ONCE_REWRITE_TAC[prove(``!x y z. [x; y; z] = [x; y] ++ [z]``, simp[])] >>
      irule fagt_10_4_c2_aux_snoc >>
      rpt (first_assum (irule_at Any)) >>
      ACCEPT_TAC fagt_10_4_c4_aux_left)
  >> simp[c915_S_def, c915_ob_def, c915_Fa_def, fagt_9_15_c1_aux_gr]
QED
