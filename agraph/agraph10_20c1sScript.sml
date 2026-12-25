Theory agraph10_20c1s

Ancestors agraph10_20c1a agraph10_16c2k agraph10_16c2e agraph10_16c2b agraph10_16c2a agraph10_16c3a agraph10_13 agraph9_23 agraph9_15c1 agraph9_2 agraph9_1 agraph9_6u1 agraph9_6u1a agraph12_2c3 agraph8_11c4 agraph8_11c1 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c9 agraph4_11c8 algB_16 algB_15 algB_14 algB_8 algB_7 catA_1b catA_1 alist list pred_set pair

(* aux for 10.20-c1: the assignment with n = 3, all strings w and kind in *)
Definition c1020s_asg_def:
  c1020s_asg w (s : dsig_sort) (v : mm_var) =
    case s of
      DS_nat => V_nat 3
    | DS_string => V_string w
    | DS_pDK => V_pdk PK_in
    | DS_char => V_char 0
End

(* aux for 10.20-c1: evaluation of the terms of mm_T in mm_D under c1020s_asg *)
Definition c1020s_dv_def:
  c1020s_dv w x = MM_val (ext_asg fagt_8_5_c2 (c1020s_asg w) (mm_untm x))
End

(* aux for 10.20-c1: evaluation under c1020s_asg is a homomorphism from mm_T to mm_D *)
Theorem fagt_10_20_c1_aux_s_dvhom:
  !w. EVERY (\n. n < 62n) w ==>
      is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then c1020s_dv w x else ARB)
Proof
  rpt strip_tac >>
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_val`, `mm_unval`, `term_alg dsig mm_X`, `fagt_8_5_c2`,
               `b16_bar dsig mm_X fagt_8_5_c2 (c1020s_asg w)`, `c1020s_dv w`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM mm_D_def] >> disch_then irule >>
  simp[mm_untm_def, mm_unval_def] >> conj_tac
  >- (simp[c1020s_dv_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[mm_X_def, c1020s_asg_def, fagt_8_5_c2_def, dsig_carrier_def] >>
  rw[] >> simp[]
QED

(* aux for 10.20-c1: source, target and data of the overlap: noOfPars(1) = 3 *)
Definition c1020s_F_def:
  c1020s_F = (([] : (mm_el # mm_el) list), ([] : (mm_el # mm_el) list), [(MM_it 4,MM_it 1)],
              [(MM_it 4,MM_val (V_nat 3))], ([] : (mm_el # mm_el) list), ([] : (mm_el # mm_el) list))
End

(* aux for 10.20-c1: the E-graph of the overlap, one Method 1 and one Class 2 over D *)
Definition c1020s_Kg_def:
  c1020s_Kg = mm_gr mm_D c1020s_F {MM_it 1; MM_it 2} {} {MM_it 4} {}
End

(* aux for 10.20-c1: the overlap *)
Definition c1020s_K_def:
  c1020s_K = ((c1020s_Kg, mm_D), mm_ty mm_D mm_addParameter_typ c1020s_Kg)
End

(* aux for 10.20-c1: the match of addParameter into the overlap with parameter name w *)
Definition c1020s_o_def:
  c1020s_o w = (c915_mor mm_T mm_addParameter_L I I (c1020s_dv w) :
    (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor # (mm_el -> mm_el -> mm_el))
End

(* aux for 10.20-c1: the values of n and p under the evaluation *)
Theorem fagt_10_20_c1_aux_s_dvval:
  c1020s_dv w mm_vn = MM_val (V_nat 3) /\ c1020s_dv w mm_vp = MM_val (V_string w)
Proof
  simp[c1020s_dv_def, mm_vn_def, mm_vp_def, mm_untm_def, fagt_B_14_def, c1020s_asg_def]
QED

val c1020s_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
                 fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, mm_addParameter_typ_def,
                 fagt_10_20_c1_aux_s_dvval, DISJ_IMP_THM, FORALL_AND_THM];

(* aux for 10.20-c1: the match is a morphism of AGraphs_ATG *)
Theorem fagt_10_20_c1_aux_s_hom:
  !w. EVERY (\n. n < 62n) w ==>
      (((mm_addParameter_L,mm_T),mm_addParameter_tL),(c1020s_o w,c1020s_K)) IN
        (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) c1020s_K
Proof
  rpt strip_tac >> imp_res_tac fagt_10_20_c1_aux_s_dvhom >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  simp[c1020s_K_def, fagt_4_11_c8_aux_hom] >>
  simp[c1020s_o_def, mm_addParameter_tL_def, mm_addParameter_L_def, c1020s_Kg_def] >>
  PURE_REWRITE_TAC[mm_addParameter_F_def, c1020s_F_def] >>
  irule fagt_10_16_c2_aux_pAA_mor >> simp c1020s_ss >>
  simp[REWRITE_RULE [mm_vn_def] fagt_9_6_u1_aux_terms, mm_vn_def, fagt_9_6_u1_aux_car,
       fagt_8_5_c2_def, dsig_carrier_def]
QED

(* aux for 10.20-c1: the overlap embeds into W, 1 to 1, 2 to 2, 4 to 14 *)
Theorem fagt_10_20_c1_aux_s_emb:
  ?m. m IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1020s_K c1016_W /\ m IN agM2 mm_sig mm_SD I mm_TG
Proof
  qabbrev_tac `(mo : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor #
                     (mm_el -> mm_el -> mm_el)) =
                 c915_mor mm_D c1020s_Kg I (\e. MM_it 14) I` >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG (c1020s_Kg,mm_D)
     (mm_ty mm_D mm_addParameter_typ c1020s_Kg) (c1016_Wg, mm_D) (mm_ty mm_D c1016_Wty c1016_Wg) mo` by
    (mp_tac fagt_10_16_c2_aux_pAA_Wok >> simp[Abbr`mo`, c1016_Wg_def, c1020s_Kg_def] >>
     PURE_REWRITE_TAC[c1020s_F_def, c1016_WF_def] >> strip_tac >>
     irule fagt_10_16_c2_aux_pAA_mor >>
     simp(fagt_10_16_c2_aux_b_id :: c1016_Wty_def :: c1020s_ss) >>
     simp[fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def]) >>
  qexists_tac `(c1020s_K,(mo,c1016_W))` >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  conj_asm1_tac >- simp[c1020s_K_def, c1016_W_def, fagt_4_11_c8_aux_hom]
  >> simp[agM2_def] >>
  simp[Abbr`mo`, c1020s_K_def, c1020s_Kg_def, c1016_W_def, c1016_Wg_def, c915_mor_def, c1020s_F_def,
       c1016_WF_def, mm_gr_def, INJ_DEF] >>
  rpt strip_tac >> gvs[]
QED

(* aux for 10.20-c1: the matches with parameter names empty and a give a critical pair in the language *)
Theorem fagt_10_20_c1_aux_s_cp:
  ?D1 k1 f1 P1 n1 g1 D2 k2 f2 P2 n2 g2.
    c1020_cp mm_addParameter mm_addParameter c1020s_K
      (c1020s_o [],D1,k1,f1,P1,n1,g1) (c1020s_o [26],D2,k2,f2,P2,n2,g2)
Proof
  simp[c1020_cp_def] >>
  `?m. m IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1020s_K c1016_W /\ m IN agM2 mm_sig mm_SD I mm_TG` by
    simp[fagt_10_20_c1_aux_s_emb] >>
  assume_tac fagt_10_16_c2_aux_Wlang >>
  `(((mm_addParameter_L,mm_T),mm_addParameter_tL),(c1020s_o [],c1020s_K)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) c1020s_K /\
   (((mm_addParameter_L,mm_T),mm_addParameter_tL),(c1020s_o [26],c1020s_K)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) c1020s_K` by
    simp[fagt_10_20_c1_aux_s_hom] >>
  `?G t. c1020s_K = (G,t)` by metis_tac[pair_CASES] >>
  `FST G = c1020s_Kg` by fs[c1020s_K_def] >>
  `f923_jsurj mm_addParameter_L mm_addParameter_L (FST G) (FST (c1020s_o [])) (FST (c1020s_o [26])) /\
   (FST (c1020s_o [])).fENA (MM_it 4) = (FST (c1020s_o [26])).fENA (MM_it 4)` by
    (simp[c1020s_o_def, c915_mor_def, mm_addParameter_L_def, mm_addParameter_F_def, c1020s_Kg_def,
          c1020s_F_def, mm_gr_def, f923_jsurj_def] >>
     rpt strip_tac >> qexists_tac `x` >> simp[]) >>
  qpat_x_assum `c1020s_K = _` SUBST_ALL_TAC >>
  qspecl_then [`G`,`t`,`c1020s_o []`,`c1020s_o [26]`] mp_tac fagt_10_16_c3_aux_cpg >>
  impl_tac
  >- (asm_rewrite_tac[] >> metis_tac[fagt_10_16_c3_aux_glue]) >>
  strip_tac >> metis_tac[]
QED
