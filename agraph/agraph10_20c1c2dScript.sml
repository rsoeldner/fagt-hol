Theory agraph10_20c1c2d

Ancestors agraph10_20c1c2c agraph10_20c1c1b agraph10_20c1c3a agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2j agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_9c2 pred_set

(* aux for 10.20-c1: simpset that looks up the lists of maps and types *)
val fn_ss = srw_ss() ++ simpLib.std_conv_ss
  {name = "mm_fn", pats = [``mm_fn al (MM_it n)``], conv = EVAL}

(* aux for 10.20-c1: step Q => P1 by addParameter of the join of case (2) *)
Theorem fagt_10_20_c1_aux_c2_s1:
  !d c n N M p k p' k' dv.
    c1020b_vals d c n N M p k p' k' /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    dv mm_vn = N /\ dv mm_n1 = M /\ dv mm_vp = p' /\ dv mm_vk = k' ==>
    ?k0 n0. attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14})
      (c1016k_mor mm_T mm_addParameter_L (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,c); (MM_it 3,MM_it 21); (MM_it 4,MM_it 13); (MM_it 5,MM_it 22); (MM_it 6,MM_it 23); (MM_it 7,MM_it 24); (MM_it 8,MM_it 25); (MM_it 9,MM_it 26); (MM_it 10,MM_it 27)]) dv)
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12} {MM_it 14})
      k0
      (c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c},{MM_it 4; MM_it 5; MM_it 7; MM_it 8},{MM_it 9; MM_it 10; MM_it 11; MM_it 12},{MM_it 14})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c},{MM_it 4; MM_it 5; MM_it 7; MM_it 8},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13},{MM_it 14}))
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {MM_it 14; MM_it 27})
      n0
      (c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c},{MM_it 4; MM_it 5; MM_it 7; MM_it 8},{MM_it 9; MM_it 10; MM_it 11; MM_it 12},{MM_it 14})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{MM_it 14; MM_it 27}))
Proof
  rpt strip_tac >>
  `is_alg mm_sig d /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2))` by
    fs[c1020b_vals_def] >>
  rewrite_tac[mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def, mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def, mm_addParameter_k_def] >>
  irule_at Any fagt_10_20_c1_aux_c1_cstep >>
  rewrite_tac[fagt_10_20_c1_aux_c3_ok, fagt_10_20_c1_aux_c2_okE] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okD1 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okQ >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okP1 >> first_assum ACCEPT_TAC) >>
  fs[c1020b_vals_def] >> rpt (BasicProvers.VAR_EQ_TAC) >>
  rewrite_tac[c1016k_cm_def, c1016k_pc_def, mm_addParameter_F_def, c1020b_F_def] >>
  asm_simp_tac fn_ss [DISJ_IMP_THM, FORALL_AND_THM, INSERT_SUBSET, EMPTY_SUBSET] >>
  rpt strip_tac >> gvs[] >> full_simp_tac fn_ss [] >>
  TRY (rewrite_tac[EXTENSION] >> gen_tac >> simp_tac fn_ss [] >> tautLib.TAUT_TAC)
QED

(* aux for 10.20-c1: step Q => P2 by checkNewParameter of the join of case (2) *)
Theorem fagt_10_20_c1_aux_c2_s2:
  !d c n N M p k p' k' dv.
    c1020b_vals d c n N M p k p' k' /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    dv mm_vn = n /\ dv mm_n1 = N /\ dv mm_vp = p /\ dv mm_vk = k ==>
    ?k0 n0. attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_checkNewParameter_L,mm_checkNewParameter_tL) (mm_checkNewParameter_K,mm_checkNewParameter_tK) (mm_checkNewParameter_R,mm_checkNewParameter_tR) mm_checkNewParameter_k mm_checkNewParameter_k
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14})
      (c1016k_mor mm_T mm_checkNewParameter_L (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 3); (MM_it 4,MM_it 4); (MM_it 5,MM_it 5); (MM_it 6,MM_it 6); (MM_it 7,MM_it 7); (MM_it 8,MM_it 8); (MM_it 9,MM_it 9); (MM_it 10,MM_it 10); (MM_it 11,MM_it 11); (MM_it 12,MM_it 12); (MM_it 13,MM_it 13); (MM_it 14,MM_it 14); (MM_it 15,MM_it 15)]) dv)
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10} {})
      k0
      (c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c},{MM_it 4; MM_it 5; MM_it 7; MM_it 8},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13},{MM_it 14}))
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10; MM_it 15} {})
      n0
      (c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10; MM_it 15},{}))
Proof
  rpt strip_tac >>
  `is_alg mm_sig d /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2))` by
    fs[c1020b_vals_def] >>
  rewrite_tac[mm_checkNewParameter_L_def, mm_checkNewParameter_K_def, mm_checkNewParameter_R_def, mm_checkNewParameter_tL_def, mm_checkNewParameter_tK_def, mm_checkNewParameter_tR_def, mm_checkNewParameter_k_def] >>
  irule_at Any fagt_10_20_c1_aux_c1_cstep >>
  rewrite_tac[fagt_10_20_c1_aux_c3_ok, fagt_10_20_c1_aux_c2_okE] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okD2 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okQ >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okP2 >> first_assum ACCEPT_TAC) >>
  fs[c1020b_vals_def] >> rpt (BasicProvers.VAR_EQ_TAC) >>
  rewrite_tac[c1016k_cm_def, c1016k_pc_def, mm_checkNewParameter_F_def, c1020b_F_def] >>
  asm_simp_tac fn_ss [DISJ_IMP_THM, FORALL_AND_THM, INSERT_SUBSET, EMPTY_SUBSET] >>
  rpt strip_tac >> gvs[] >> full_simp_tac fn_ss [] >>
  TRY (rewrite_tac[EXTENSION] >> gen_tac >> simp_tac fn_ss [] >> tautLib.TAUT_TAC)
QED

(* aux for 10.20-c1: step P1 => X1 by exchangeParameter of the join of case (2) *)
Theorem fagt_10_20_c1_aux_c2_s3:
  !d c n N M p k p' k' dv.
    c1020b_vals d c n N M p k p' k' /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    dv mm_vx = N /\ dv mm_vy = M ==>
    ?k0 n0. attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_exchangeParameter_L,mm_exchangeParameter_tL) (mm_exchangeParameter_K,mm_exchangeParameter_tK) (mm_exchangeParameter_R,mm_exchangeParameter_tR) mm_exchangeParameter_k mm_exchangeParameter_k
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {MM_it 14; MM_it 27})
      (c1016k_mor mm_T mm_exchangeParameter_L (mm_fn [(MM_it 1,MM_it 6); (MM_it 2,MM_it 21); (MM_it 3,MM_it 1); (MM_it 4,MM_it 7); (MM_it 5,MM_it 22); (MM_it 6,MM_it 14); (MM_it 7,MM_it 27); (MM_it 8,MM_it 28); (MM_it 9,MM_it 29)]) dv)
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {})
      k0
      (c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{MM_it 14; MM_it 27}))
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {MM_it 28; MM_it 29})
      n0
      (c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{MM_it 28; MM_it 29}))
Proof
  rpt strip_tac >>
  `is_alg mm_sig d /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2))` by
    fs[c1020b_vals_def] >>
  rewrite_tac[mm_exchangeParameter_L_def, mm_exchangeParameter_K_def, mm_exchangeParameter_R_def, mm_exchangeParameter_tL_def, mm_exchangeParameter_tK_def, mm_exchangeParameter_tR_def, mm_exchangeParameter_k_def] >>
  irule_at Any fagt_10_20_c1_aux_c1_cstep >>
  rewrite_tac[fagt_10_20_c1_aux_c3_ok, fagt_10_20_c1_aux_c2_okE] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okE3 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okP1 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okX1 >> first_assum ACCEPT_TAC) >>
  fs[c1020b_vals_def] >> rpt (BasicProvers.VAR_EQ_TAC) >>
  rewrite_tac[c1016k_cm_def, c1016k_pc_def, mm_exchangeParameter_F_def, c1020b_F_def] >>
  asm_simp_tac fn_ss [DISJ_IMP_THM, FORALL_AND_THM, INSERT_SUBSET, EMPTY_SUBSET] >>
  rpt strip_tac >> gvs[] >> full_simp_tac fn_ss [] >>
  TRY (rewrite_tac[EXTENSION] >> gen_tac >> simp_tac fn_ss [] >> tautLib.TAUT_TAC)
QED

(* aux for 10.20-c1: step X1 => X by checkNewParameter of the join of case (2) *)
Theorem fagt_10_20_c1_aux_c2_s4:
  !d c n N M p k p' k' dv.
    c1020b_vals d c n N M p k p' k' /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    dv mm_vn = N /\ dv mm_n1 = M /\ dv mm_vp = p /\ dv mm_vk = k ==>
    ?k0 n0. attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_checkNewParameter_L,mm_checkNewParameter_tL) (mm_checkNewParameter_K,mm_checkNewParameter_tK) (mm_checkNewParameter_R,mm_checkNewParameter_tR) mm_checkNewParameter_k mm_checkNewParameter_k
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {MM_it 28; MM_it 29})
      (c1016k_mor mm_T mm_checkNewParameter_L (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 3); (MM_it 4,MM_it 4); (MM_it 5,MM_it 5); (MM_it 6,MM_it 6); (MM_it 7,MM_it 7); (MM_it 8,MM_it 8); (MM_it 9,MM_it 9); (MM_it 10,MM_it 10); (MM_it 11,MM_it 11); (MM_it 12,MM_it 12); (MM_it 13,MM_it 24); (MM_it 14,MM_it 28); (MM_it 15,MM_it 30)]) dv)
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 25; MM_it 26} {MM_it 29})
      k0
      (c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 25; MM_it 26},{MM_it 29})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{MM_it 28; MM_it 29}))
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 25; MM_it 26; MM_it 30} {MM_it 29})
      n0
      (c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 25; MM_it 26},{MM_it 29})
         ({MM_it 1; MM_it 2; MM_it 3; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 25; MM_it 26; MM_it 30},{MM_it 29}))
Proof
  rpt strip_tac >>
  `is_alg mm_sig d /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2))` by
    fs[c1020b_vals_def] >>
  rewrite_tac[mm_checkNewParameter_L_def, mm_checkNewParameter_K_def, mm_checkNewParameter_R_def, mm_checkNewParameter_tL_def, mm_checkNewParameter_tK_def, mm_checkNewParameter_tR_def, mm_checkNewParameter_k_def] >>
  irule_at Any fagt_10_20_c1_aux_c1_cstep >>
  rewrite_tac[fagt_10_20_c1_aux_c3_ok, fagt_10_20_c1_aux_c2_okE] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okE4 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okX1 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okX >> first_assum ACCEPT_TAC) >>
  fs[c1020b_vals_def] >> rpt (BasicProvers.VAR_EQ_TAC) >>
  rewrite_tac[c1016k_cm_def, c1016k_pc_def, mm_checkNewParameter_F_def, c1020b_F_def] >>
  asm_simp_tac fn_ss [DISJ_IMP_THM, FORALL_AND_THM, INSERT_SUBSET, EMPTY_SUBSET] >>
  rpt strip_tac >> gvs[] >> full_simp_tac fn_ss [] >>
  TRY (rewrite_tac[EXTENSION] >> gen_tac >> simp_tac fn_ss [] >> tautLib.TAUT_TAC)
QED

(* aux for 10.20-c1: step P2 => X by addParameter of the join of case (2) *)
Theorem fagt_10_20_c1_aux_c2_s5:
  !d c n N M p k p' k' dv.
    c1020b_vals d c n N M p k p' k' /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    dv mm_vn = n /\ dv mm_n1 = N /\ dv mm_vp = p' /\ dv mm_vk = k' ==>
    ?k0 n0. attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10; MM_it 15} {})
      (c1016k_mor mm_T mm_addParameter_L (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,c); (MM_it 3,MM_it 21); (MM_it 4,MM_it 15); (MM_it 5,MM_it 22); (MM_it 6,MM_it 23); (MM_it 7,MM_it 30); (MM_it 8,MM_it 25); (MM_it 9,MM_it 26); (MM_it 10,MM_it 29)]) dv)
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10} {})
      k0
      (c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10; MM_it 15},{}))
      (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 25; MM_it 26; MM_it 30} {MM_it 29})
      n0
      (c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 25; MM_it 26; MM_it 30},{MM_it 29}))
Proof
  rpt strip_tac >>
  `is_alg mm_sig d /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2))` by
    fs[c1020b_vals_def] >>
  rewrite_tac[mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def, mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def, mm_addParameter_k_def] >>
  irule_at Any fagt_10_20_c1_aux_c1_cstep >>
  rewrite_tac[fagt_10_20_c1_aux_c3_ok, fagt_10_20_c1_aux_c2_okE] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okD2 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okP2 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c2_okX >> first_assum ACCEPT_TAC) >>
  fs[c1020b_vals_def] >> rpt (BasicProvers.VAR_EQ_TAC) >>
  rewrite_tac[c1016k_cm_def, c1016k_pc_def, mm_addParameter_F_def, c1020b_F_def] >>
  asm_simp_tac fn_ss [DISJ_IMP_THM, FORALL_AND_THM, INSERT_SUBSET, EMPTY_SUBSET] >>
  rpt strip_tac >> gvs[] >> full_simp_tac fn_ss [] >>
  TRY (rewrite_tac[EXTENSION] >> gen_tac >> simp_tac fn_ss [] >> tautLib.TAUT_TAC)
QED
