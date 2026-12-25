Theory agraph9_28c1c

Ancestors agraph9_28c1b agraph9_28c1a agraph9_6c1b agraph9_6c1a agraph10_4c3a agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_5c2 agraph8_1 agraph4_11c8 hlr5_1 algB_16 algB_15 algB_14 catA_1 alist list pred_set

(* aux for 9.28-c1: unfolding for the side conditions *)
val c928c_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
               REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms,
               fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def, c915_add_def,
               c915_nat_def, fagt_9_6_u1_aux_disj, fagt_9_6_u1_aux_alg, c96_ty_def,
               mm_addClass_typ_def, mm_addParameter_typ_def, fagt_9_28_c1_aux_alg,
               fagt_9_28_c1_aux_dval, fagt_9_28_c1_aux_dinhoms, fagt_9_28_c1_aux_dmhom,
               DISJ_IMP_THM, FORALL_AND_THM, SUBSET_DEF];

(* aux for 9.28-c1: k_1 written with the item maps of e_1 (K_1 is empty) *)
Theorem fagt_9_28_c1_aux_k1:
  c928_k1 = (((mm_addClass_K,mm_T),mm_addClass_tK),
             (c1043_mor mm_T mm_addClass_K (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) (c928_din INL),
              c928_C1))
Proof
  simp[c928_k1_def, c1043_mor_def, mm_addClass_K_def, mm_addClass_F_def, mm_gr_def, FUN_EQ_THM]
QED

(* aux for 9.28-c1: k_2 written with the item maps of e_2 (K_2 has no edges) *)
Theorem fagt_9_28_c1_aux_k2:
  c928_k2 = (((mm_addParameter_K,mm_T),mm_addParameter_tK),
             (c1043_mor mm_T mm_addParameter_K
                (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
                (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
                (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
                     else if e = MM_it 8 then MM_it 10 else MM_it 11)
                (\e. MM_it 12) (c928_din INR),
              c928_C2))
Proof
  simp[c928_k2_def, c1043_mor_def, mm_addParameter_K_def, mm_addParameter_F_def, mm_gr_def, FUN_EQ_THM] >> rw[] >> fs[]
QED

(* aux for 9.28-c1: addClass and addParameter are typed attributed productions *)
Theorem fagt_9_28_c1_aux_tprods:
  is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
    (mm_addClass_L,mm_addClass_tL) (mm_addClass_K,mm_addClass_tK) (mm_addClass_R,mm_addClass_tR)
    mm_addClass_k mm_addClass_k /\
  is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
    (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK)
    (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
Proof
  PURE_REWRITE_TAC[mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tL_def,
    mm_addClass_tK_def, mm_addClass_tR_def, mm_addClass_k_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def,
    mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def,
    mm_addParameter_k_def] >>
  PURE_REWRITE_TAC[mm_addClass_F_def, mm_addParameter_F_def] >>
  conj_tac >> irule fagt_9_6_u1_aux_prod >> simp c928c_ss
QED

(* aux for 9.28-c1: pushout (1): K_1 -> R_1, K_1 -> C_1, C_1 -> E, R_1 -> E *)
Theorem fagt_9_28_c1_aux_po1:
  is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
    (((mm_addClass_K,mm_T),mm_addClass_tK), ((mm_addClass_R,mm_T),mm_addClass_tR), c928_C1, c928_E)
    ((((mm_addClass_K,mm_T),mm_addClass_tK),(mm_addClass_k,((mm_addClass_R,mm_T),mm_addClass_tR))),
     c928_k1)
    (c928_f1, c928_e1)
Proof
  `is_M_typed_mor mm_sig mm_SD I mm_TG (mm_addClass_K,mm_T) mm_addClass_tK
     (mm_addClass_R,mm_T) mm_addClass_tR mm_addClass_k` by
    (assume_tac fagt_9_28_c1_aux_tprods >> fs[fagt_9_1_def]) >>
  pop_assum mp_tac >>
  PURE_REWRITE_TAC[fagt_9_28_c1_aux_k1, c928_f1_def, c928_e1_def, c928_C1_def, c928_E_def,
    c1043_ob_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tK_def, mm_addClass_tR_def,
    mm_addClass_k_def] >>
  strip_tac >> irule fagt_9_28_c1_aux_po >> rpt conj_tac
  >- (PURE_REWRITE_TAC[mm_addClass_F_def, c928_F_def] >>
      MATCH_MP_TAC fagt_9_28_c1_aux_apo >>
      qexistsl_tac [`mm_addClass_typ`, `c96_ty`] >>
      simp c928c_ss >> rw[EXTENSION] >> metis_tac[])
  >> TRY (first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC[mm_addClass_F_def, c928_F_def] >>
  irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> TRY (simp c928c_ss >> NO_TAC) >>
  simp c928c_ss >> rw[] >> TRY (irule fagt_8_12_aux_idhom) >> simp c928c_ss
QED

(* aux for 9.28-c1: pushout (2): K_2 -> L_2, K_2 -> C_2, C_2 -> E, L_2 -> E *)
Theorem fagt_9_28_c1_aux_po2:
  is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
    (((mm_addParameter_K,mm_T),mm_addParameter_tK), ((mm_addParameter_L,mm_T),mm_addParameter_tL),
     c928_C2, c928_E)
    ((((mm_addParameter_K,mm_T),mm_addParameter_tK),
      (mm_addParameter_k,((mm_addParameter_L,mm_T),mm_addParameter_tL))), c928_k2)
    (c928_f2, c928_e2)
Proof
  `is_M_typed_mor mm_sig mm_SD I mm_TG (mm_addParameter_K,mm_T) mm_addParameter_tK
     (mm_addParameter_L,mm_T) mm_addParameter_tL mm_addParameter_k` by
    (assume_tac fagt_9_28_c1_aux_tprods >> fs[fagt_9_1_def]) >>
  pop_assum mp_tac >>
  PURE_REWRITE_TAC[fagt_9_28_c1_aux_k2, c928_f2_def, c928_e2_def, c928_C2_def, c928_E_def,
    c1043_ob_def, mm_addParameter_K_def, mm_addParameter_L_def, mm_addParameter_tK_def,
    mm_addParameter_tL_def, mm_addParameter_k_def] >>
  strip_tac >> irule fagt_9_28_c1_aux_po >> rpt conj_tac
  >- (PURE_REWRITE_TAC[mm_addParameter_F_def, c928_F_def] >>
      MATCH_MP_TAC fagt_9_28_c1_aux_apo >>
      qexistsl_tac [`mm_addParameter_typ`, `c96_ty`] >>
      simp c928c_ss >> rw[EXTENSION] >> metis_tac[])
  >> TRY (first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC[mm_addParameter_F_def, c928_F_def] >>
  irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> TRY (simp c928c_ss >> NO_TAC) >>
  simp c928c_ss >> rw[] >> TRY (irule fagt_8_12_aux_idhom) >> simp c928c_ss
QED
