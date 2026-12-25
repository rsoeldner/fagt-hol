Theory agraph10_16c2k

Ancestors agraph10_16c2j agraph10_16c2a agraph9_15c1 agraph9_14 agraph9_12 agraph9_6u1 agraph9_6u1a agraph9_4 agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c8 algB_16 algB_15 algB_14 algB_11c1 algB_8 algB_7 algB_1 graph2_3 catA_1b catA_1 alist list pred_set relation pair

val c1016k_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
                 REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms,
                 fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def,
                 c1016k_F_def, c1016k_ty_def, c1016_WF_def, c1016_Wty_def, c1016k_cm_def,
                 fagt_10_16_c2_aux_W_dvval, DISJ_IMP_THM, FORALL_AND_THM,
                 mm_addMethod_F_def, mm_addMethod_typ_def, mm_addClass_F_def, mm_addClass_typ_def,
                 mm_addParameter_F_def, mm_addParameter_typ_def];

(* aux for 10.16-c2: membership of the unfolded productions in P *)
Theorem fagt_10_16_c2_aux_W_inP:
  (mm_T, (mm_gr mm_T mm_addMethod_F {} {} {} {}, mm_ty mm_T mm_addMethod_typ (mm_gr mm_T mm_addMethod_F {} {} {} {})),
   (mm_gr mm_T mm_addMethod_F {} {} {} {}, mm_ty mm_T mm_addMethod_typ (mm_gr mm_T mm_addMethod_F {} {} {} {})),
   (mm_gr mm_T mm_addMethod_F {MM_it 1} {} {MM_it 2; MM_it 3} {}, mm_ty mm_T mm_addMethod_typ (mm_gr mm_T mm_addMethod_F {MM_it 1} {} {MM_it 2; MM_it 3} {})),
   mm_inc mm_T (mm_gr mm_T mm_addMethod_F {} {} {} {}), mm_inc mm_T (mm_gr mm_T mm_addMethod_F {} {} {} {})) IN mm_P /\
  (mm_T, (mm_gr mm_T mm_addClass_F {} {} {} {}, mm_ty mm_T mm_addClass_typ (mm_gr mm_T mm_addClass_F {} {} {} {})),
   (mm_gr mm_T mm_addClass_F {} {} {} {}, mm_ty mm_T mm_addClass_typ (mm_gr mm_T mm_addClass_F {} {} {} {})),
   (mm_gr mm_T mm_addClass_F {MM_it 1} {} {MM_it 2} {}, mm_ty mm_T mm_addClass_typ (mm_gr mm_T mm_addClass_F {MM_it 1} {} {MM_it 2} {})),
   mm_inc mm_T (mm_gr mm_T mm_addClass_F {} {} {} {}), mm_inc mm_T (mm_gr mm_T mm_addClass_F {} {} {} {})) IN mm_P /\
  (mm_T, (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {})),
   (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {})),
   (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10})),
   mm_inc mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}), mm_inc mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {})) IN mm_P
Proof
  `mm_addMethod IN mm_P /\ mm_addClass IN mm_P /\ mm_addParameter IN mm_P` by simp[mm_P_def] >>
  rpt (pop_assum mp_tac) >>
  PURE_REWRITE_TAC[mm_addMethod_def, mm_addClass_def, mm_addParameter_def,
    mm_addMethod_L_def, mm_addMethod_K_def, mm_addMethod_R_def, mm_addMethod_tL_def, mm_addMethod_tK_def, mm_addMethod_tR_def, mm_addMethod_k_def, mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tL_def, mm_addClass_tK_def, mm_addClass_tR_def, mm_addClass_k_def, mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def, mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def, mm_addParameter_k_def] >>
  rpt strip_tac >> first_assum ACCEPT_TAC
QED


(* aux for 10.16-c2: the side conditions already proved *)
val c1016k_oks =
        [fagt_10_16_c2_aux_W_ok0, fagt_10_16_c2_aux_W_ok1, fagt_10_16_c2_aux_W_ok2, fagt_10_16_c2_aux_W_ok3, fagt_10_16_c2_aux_W_ok4, fagt_10_16_c2_aux_W_ok5, fagt_10_16_c2_aux_W_ok6, fagt_10_16_c2_aux_W_ok7, fagt_10_16_c2_aux_W_ok8, fagt_10_16_c2_aux_W_ok9,
         fagt_10_16_c2_aux_W_okP, fagt_10_16_c2_aux_W_inP, fagt_10_16_c2_aux_W_dvhom];

(* aux for 10.16-c2: step 1 of the derivation of W, by addMethod *)
Theorem fagt_10_16_c2_aux_W_s1:
  attr_gt_direct mm_sig mm_SD I mm_TG mm_P
    (c1016k_ob c1016k_F c1016k_ty {} {} {} {})
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1}
      {}
      {MM_it 13; MM_it 26}
      {})
Proof
  qspecl_then [`mm_addMethod_F`,`mm_addMethod_typ`,`c1016k_F`,`c1016k_ty`,
    `mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 13); (MM_it 3,MM_it 26)]`,`c1016k_dv 0`,
    `{}`,`{}`,`{}`,`{}`,
    `{}`,`{}`,`{}`,`{}`,
    `{MM_it 1}`,`{}`,`{MM_it 2; MM_it 3}`,`{}`,
    `{}`,`{}`,`{}`,`{}`,
    `{}`,`{}`,`{}`,`{}`,
    `{MM_it 1}`,`{}`,`{MM_it 13; MM_it 26}`,`{}`]
    mp_tac fagt_10_16_c2_aux_W_step >>
  impl_tac
  >- (REWRITE_TAC c1016k_oks >> rpt conj_tac
      >- simp c1016k_ss
      >- simp c1016k_ss
      >> simp[c1016k_pc_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM] >>
      rw[EXTENSION] >> eq_tac >> strip_tac >> simp[])
  >> REWRITE_TAC[]
QED

(* aux for 10.16-c2: step 2 of the derivation of W, by addClass *)
Theorem fagt_10_16_c2_aux_W_s2:
  attr_gt_direct mm_sig mm_SD I mm_TG mm_P
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1} {} {MM_it 13; MM_it 26} {})
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1; MM_it 2}
      {}
      {MM_it 13; MM_it 15; MM_it 26}
      {})
Proof
  qspecl_then [`mm_addClass_F`,`mm_addClass_typ`,`c1016k_F`,`c1016k_ty`,
    `mm_fn [(MM_it 1,MM_it 2); (MM_it 2,MM_it 15)]`,`c1016k_dv 0`,
    `{}`,`{}`,`{}`,`{}`,
    `{}`,`{}`,`{}`,`{}`,
    `{MM_it 1}`,`{}`,`{MM_it 2}`,`{}`,
    `{MM_it 1}`,`{}`,`{MM_it 13; MM_it 26}`,`{}`,
    `{MM_it 1}`,`{}`,`{MM_it 13; MM_it 26}`,`{}`,
    `{MM_it 1; MM_it 2}`,`{}`,`{MM_it 13; MM_it 15; MM_it 26}`,`{}`]
    mp_tac fagt_10_16_c2_aux_W_step >>
  impl_tac
  >- (REWRITE_TAC c1016k_oks >> rpt conj_tac
      >- simp c1016k_ss
      >- simp c1016k_ss
      >> simp[c1016k_pc_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM] >>
      rw[EXTENSION] >> eq_tac >> strip_tac >> simp[])
  >> REWRITE_TAC[]
QED

(* aux for 10.16-c2: step 3 of the derivation of W, by addClass *)
Theorem fagt_10_16_c2_aux_W_s3:
  attr_gt_direct mm_sig mm_SD I mm_TG mm_P
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1; MM_it 2} {} {MM_it 13; MM_it 15; MM_it 26} {})
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1; MM_it 2; MM_it 3}
      {}
      {MM_it 13; MM_it 15; MM_it 16; MM_it 26}
      {})
Proof
  qspecl_then [`mm_addClass_F`,`mm_addClass_typ`,`c1016k_F`,`c1016k_ty`,
    `mm_fn [(MM_it 1,MM_it 3); (MM_it 2,MM_it 16)]`,`c1016k_dv 0`,
    `{}`,`{}`,`{}`,`{}`,
    `{}`,`{}`,`{}`,`{}`,
    `{MM_it 1}`,`{}`,`{MM_it 2}`,`{}`,
    `{MM_it 1; MM_it 2}`,`{}`,`{MM_it 13; MM_it 15; MM_it 26}`,`{}`,
    `{MM_it 1; MM_it 2}`,`{}`,`{MM_it 13; MM_it 15; MM_it 26}`,`{}`,
    `{MM_it 1; MM_it 2; MM_it 3}`,`{}`,`{MM_it 13; MM_it 15; MM_it 16; MM_it 26}`,`{}`]
    mp_tac fagt_10_16_c2_aux_W_step >>
  impl_tac
  >- (REWRITE_TAC c1016k_oks >> rpt conj_tac
      >- simp c1016k_ss
      >- simp c1016k_ss
      >> simp[c1016k_pc_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM] >>
      rw[EXTENSION] >> eq_tac >> strip_tac >> simp[])
  >> REWRITE_TAC[]
QED

(* aux for 10.16-c2: step 4 of the derivation of W, by addParameter *)
Theorem fagt_10_16_c2_aux_W_s4:
  attr_gt_direct mm_sig mm_SD I mm_TG mm_P
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1; MM_it 2; MM_it 3} {} {MM_it 13; MM_it 15; MM_it 16; MM_it 26} {})
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1; MM_it 2; MM_it 3; MM_it 4}
      {MM_it 7; MM_it 10}
      {MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 20; MM_it 27}
      {MM_it 23})
Proof
  qspecl_then [`mm_addParameter_F`,`mm_addParameter_typ`,`c1016k_F`,`c1016k_ty`,
    `mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 4); (MM_it 4,MM_it 26); (MM_it 5,MM_it 7); (MM_it 6,MM_it 10); (MM_it 7,MM_it 27); (MM_it 8,MM_it 17); (MM_it 9,MM_it 20); (MM_it 10,MM_it 23)]`,`c1016k_dv 0`,
    `{MM_it 1; MM_it 2}`,`{}`,`{}`,`{}`,
    `{MM_it 1; MM_it 2}`,`{}`,`{MM_it 4}`,`{}`,
    `{MM_it 1; MM_it 2; MM_it 3}`,`{MM_it 5; MM_it 6}`,`{MM_it 7; MM_it 8; MM_it 9}`,`{MM_it 10}`,
    `{MM_it 1; MM_it 2; MM_it 3}`,`{}`,`{MM_it 13; MM_it 15; MM_it 16}`,`{}`,
    `{MM_it 1; MM_it 2; MM_it 3}`,`{}`,`{MM_it 13; MM_it 15; MM_it 16; MM_it 26}`,`{}`,
    `{MM_it 1; MM_it 2; MM_it 3; MM_it 4}`,`{MM_it 7; MM_it 10}`,`{MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 20; MM_it 27}`,`{MM_it 23}`]
    mp_tac fagt_10_16_c2_aux_W_step >>
  impl_tac
  >- (REWRITE_TAC c1016k_oks >> rpt conj_tac
      >- simp c1016k_ss
      >- simp c1016k_ss
      >> simp[c1016k_pc_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM] >>
      rw[EXTENSION] >> eq_tac >> strip_tac >> simp[])
  >> REWRITE_TAC[]
QED

(* aux for 10.16-c2: step 5 of the derivation of W, by addParameter *)
Theorem fagt_10_16_c2_aux_W_s5:
  attr_gt_direct mm_sig mm_SD I mm_TG mm_P
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1; MM_it 2; MM_it 3; MM_it 4} {MM_it 7; MM_it 10} {MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 20; MM_it 27} {MM_it 23})
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5}
      {MM_it 7; MM_it 8; MM_it 10; MM_it 11}
      {MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 20; MM_it 21; MM_it 28}
      {MM_it 23; MM_it 24})
Proof
  qspecl_then [`mm_addParameter_F`,`mm_addParameter_typ`,`c1016k_F`,`c1016k_ty`,
    `mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 5); (MM_it 4,MM_it 27); (MM_it 5,MM_it 8); (MM_it 6,MM_it 11); (MM_it 7,MM_it 28); (MM_it 8,MM_it 18); (MM_it 9,MM_it 21); (MM_it 10,MM_it 24)]`,`c1016k_dv 1`,
    `{MM_it 1; MM_it 2}`,`{}`,`{}`,`{}`,
    `{MM_it 1; MM_it 2}`,`{}`,`{MM_it 4}`,`{}`,
    `{MM_it 1; MM_it 2; MM_it 3}`,`{MM_it 5; MM_it 6}`,`{MM_it 7; MM_it 8; MM_it 9}`,`{MM_it 10}`,
    `{MM_it 1; MM_it 2; MM_it 3; MM_it 4}`,`{MM_it 7; MM_it 10}`,`{MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 20}`,`{MM_it 23}`,
    `{MM_it 1; MM_it 2; MM_it 3; MM_it 4}`,`{MM_it 7; MM_it 10}`,`{MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 20; MM_it 27}`,`{MM_it 23}`,
    `{MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5}`,`{MM_it 7; MM_it 8; MM_it 10; MM_it 11}`,`{MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 20; MM_it 21; MM_it 28}`,`{MM_it 23; MM_it 24}`]
    mp_tac fagt_10_16_c2_aux_W_step >>
  impl_tac
  >- (REWRITE_TAC c1016k_oks >> rpt conj_tac
      >- simp c1016k_ss
      >- simp c1016k_ss
      >> simp[c1016k_pc_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM] >>
      rw[EXTENSION] >> eq_tac >> strip_tac >> simp[])
  >> REWRITE_TAC[]
QED

(* aux for 10.16-c2: step 6 of the derivation of W, by addParameter *)
Theorem fagt_10_16_c2_aux_W_s6:
  attr_gt_direct mm_sig mm_SD I mm_TG mm_P
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5} {MM_it 7; MM_it 8; MM_it 10; MM_it 11} {MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 20; MM_it 21; MM_it 28} {MM_it 23; MM_it 24})
    (c1016k_ob c1016k_F c1016k_ty {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6}
      {MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12}
      {MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20; MM_it 21; MM_it 22}
      {MM_it 23; MM_it 24; MM_it 25})
Proof
  qspecl_then [`mm_addParameter_F`,`mm_addParameter_typ`,`c1016k_F`,`c1016k_ty`,
    `mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 6); (MM_it 4,MM_it 28); (MM_it 5,MM_it 9); (MM_it 6,MM_it 12); (MM_it 7,MM_it 14); (MM_it 8,MM_it 19); (MM_it 9,MM_it 22); (MM_it 10,MM_it 25)]`,`c1016k_dv 2`,
    `{MM_it 1; MM_it 2}`,`{}`,`{}`,`{}`,
    `{MM_it 1; MM_it 2}`,`{}`,`{MM_it 4}`,`{}`,
    `{MM_it 1; MM_it 2; MM_it 3}`,`{MM_it 5; MM_it 6}`,`{MM_it 7; MM_it 8; MM_it 9}`,`{MM_it 10}`,
    `{MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5}`,`{MM_it 7; MM_it 8; MM_it 10; MM_it 11}`,`{MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 20; MM_it 21}`,`{MM_it 23; MM_it 24}`,
    `{MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5}`,`{MM_it 7; MM_it 8; MM_it 10; MM_it 11}`,`{MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 20; MM_it 21; MM_it 28}`,`{MM_it 23; MM_it 24}`,
    `{MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6}`,`{MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12}`,`{MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20; MM_it 21; MM_it 22}`,`{MM_it 23; MM_it 24; MM_it 25}`]
    mp_tac fagt_10_16_c2_aux_W_step >>
  impl_tac
  >- (REWRITE_TAC c1016k_oks >> rpt conj_tac
      >- simp c1016k_ss
      >- simp c1016k_ss
      >> simp[c1016k_pc_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM] >>
      rw[EXTENSION] >> eq_tac >> strip_tac >> simp[])
  >> REWRITE_TAC[]
QED

(* aux for 10.16-c2: one direct step or isomorphism before a derivation *)
Theorem fagt_10_16_c2_aux_W_star:
  !G H X.
    (attr_gt_direct mm_sig mm_SD I mm_TG mm_P G H \/
     ?i. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) G H i) /\
    attr_gt_star mm_sig mm_SD I mm_TG mm_P H X ==>
    attr_gt_star mm_sig mm_SD I mm_TG mm_P G X
Proof
  simp[attr_gt_star_def] >> rpt strip_tac >> irule (cj 2 RTC_RULES) >>
  qexists_tac `H` >> simp[] >> metis_tac[]
QED

(* aux for 10.16-c2: the start graph is isomorphic to the empty graph of the derivation *)
Theorem fagt_10_16_c2_aux_W_iso0:
  ?i. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) mm_S (c1016k_ob c1016k_F c1016k_ty {} {} {} {}) i
Proof
  `mm_S = c1016k_ob ([],[],[],[],[],[]) [] {} {} {} {}` by simp[mm_S_def, c1016k_ob_def] >>
  pop_assum SUBST1_TAC >> irule fagt_10_16_c2_aux_W_iso >> rpt conj_tac >> simp c1016k_ss
QED

(* aux for 10.16-c2: the end graph of the derivation satisfies the side conditions of mm_gr graphs *)
Theorem fagt_10_16_c2_aux_W_okF:
  mm_ok mm_D c1016k_F c1016k_ty {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12} {MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20; MM_it 21; MM_it 22} {MM_it 23; MM_it 24; MM_it 25}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: W satisfies the side conditions of mm_gr graphs *)
Theorem fagt_10_16_c2_aux_W_okW:
  mm_ok mm_D c1016_WF c1016_Wty {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12} {MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20; MM_it 21; MM_it 22} {MM_it 23; MM_it 24; MM_it 25}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: the end graph of the derivation and W agree up to the identity *)
Theorem fagt_10_16_c2_aux_W_cm:
  c1016k_cm c1016k_F c1016k_ty c1016_WF c1016_Wty I I {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12} {MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20; MM_it 21; MM_it 22} {MM_it 23; MM_it 24; MM_it 25}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: the end graph of the derivation is isomorphic to W *)
Theorem fagt_10_16_c2_aux_W_iso1:
  ?i. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1016k_ob c1016k_F c1016k_ty {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12} {MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20; MM_it 21; MM_it 22} {MM_it 23; MM_it 24; MM_it 25}) c1016_W i
Proof
  `c1016_W = c1016k_ob c1016_WF c1016_Wty {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12} {MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20; MM_it 21; MM_it 22} {MM_it 23; MM_it 24; MM_it 25}` by simp[c1016_W_def, c1016_Wg_def, c1016k_ob_def] >>
  pop_assum SUBST1_TAC >> irule fagt_10_16_c2_aux_W_iso >>
  simp[fagt_10_16_c2_aux_W_okF, fagt_10_16_c2_aux_W_okW, fagt_10_16_c2_aux_W_cm]
QED

(* aux for 10.16-c2: W is derivable from the empty graph in MethodModeling *)
Theorem fagt_10_16_c2_aux_Wlang:
  c1016_W IN typed_attr_language fagt_9_6_u1
Proof
  assume_tac fagt_10_16_c2_aux_W_iso0 >> assume_tac fagt_10_16_c2_aux_W_iso1 >> fs[] >>
  simp[fagt_9_6_u1_def, fagt_9_4_lang_def] >>
  `attr_gt_star mm_sig mm_SD I mm_TG mm_P c1016_W c1016_W` by simp[attr_gt_star_def] >>
  metis_tac[fagt_10_16_c2_aux_W_star, fagt_10_16_c2_aux_W_s1, fagt_10_16_c2_aux_W_s2, fagt_10_16_c2_aux_W_s3, fagt_10_16_c2_aux_W_s4, fagt_10_16_c2_aux_W_s5, fagt_10_16_c2_aux_W_s6]
QED
