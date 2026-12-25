Theory agraph10_16c2e

Ancestors agraph10_16c2a agraph10_16c3a agraph10_16c2d agraph9_15c1 agraph9_13c2 agraph12_2c3 agraph10_13 agraph9_23 agraph9_12 agraph9_2 agraph9_6u1 agraph9_6u1a agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c8 algB_16 algB_15 algB_14 algB_11c1 algB_8 catA_28c3 catA_1 alist list pred_set pair

(* aux for 10.16-c2: the assignment of the variables with n = 3, all names s and kind in *)
Definition c1016e_asg_def:
  c1016e_asg (s : dsig_sort) (v : mm_var) =
    case s of
      DS_nat => V_nat 3
    | DS_string => V_string []
    | DS_pDK => V_pdk PK_in
    | DS_char => V_char 0
End

(* aux for 10.16-c2: evaluation of the terms of mm_T in mm_D under c1016e_asg *)
Definition c1016e_dv_def:
  c1016e_dv x = MM_val (ext_asg fagt_8_5_c2 c1016e_asg (mm_untm x))
End

(* aux for 10.16-c2: evaluation under c1016e_asg is a homomorphism from mm_T to mm_D *)
Theorem fagt_10_16_c2_aux_pAA_dvhom:
  is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then c1016e_dv x else ARB)
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_val`, `mm_unval`, `term_alg dsig mm_X`, `fagt_8_5_c2`,
               `b16_bar dsig mm_X fagt_8_5_c2 c1016e_asg`, `c1016e_dv`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM mm_D_def] >> disch_then irule >>
  simp[mm_untm_def, mm_unval_def] >> conj_tac
  >- (simp[c1016e_dv_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[mm_X_def, c1016e_asg_def, fagt_8_5_c2_def, dsig_carrier_def] >>
  rw[] >> simp[]
QED

(* aux for 10.16-c2: c915_mor from an mm_gr graph with no edges into any mm_gr graph is a morphism of typed attributed graphs *)
Theorem fagt_10_16_c2_aux_pAA_mor:
  !A B sG tG sNA tNA sEA tEA ty V NA sG' tG' sNA' tNA' sEA' tEA' ty' V' E' NA' EA' fV fNA dv.
    is_alg mm_sig A /\ is_alg mm_sig B /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (B.carrier s1) (B.carrier s2)) /\
    mm_ok A (sG,tG,sNA,tNA,sEA,tEA) ty V {} NA {} /\
    mm_ok B (sG',tG',sNA',tNA',sEA',tEA') ty' V' E' NA' EA' /\
    is_hom mm_sig A B (\s x. if x IN A.carrier s then dv x else ARB) /\
    (!v. v IN V ==> fV v IN V' /\ mm_fn ty' (fV v) = mm_fn ty v) /\
    (!e. e IN NA ==> fNA e IN NA' /\ mm_fn ty' (fNA e) = mm_fn ty e /\
         mm_fn sNA' (fNA e) = fV (mm_fn sNA e) /\ mm_fn tNA' (fNA e) = dv (mm_fn tNA e)) ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}, A)
      (mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}))
      (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', B)
      (mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA'))
      (c915_mor A (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}) fV fNA dv)
Proof
  rpt gen_tac >> strip_tac >>
  `!s x. s IN mm_SD /\ x IN A.carrier s ==> (@s'. s' IN mm_SD /\ x IN A.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. s IN mm_SD /\ x IN B.carrier s ==> (@s'. s' IN mm_SD /\ x IN B.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. x IN A.carrier s ==> dv x IN B.carrier s` by
    (fs[fagt_B_8_def] >> rpt strip_tac >> first_x_assum (qspecl_then [`s`,`x`] mp_tac) >>
     simp[]) >>
  `((mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}, A),
    mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V {} NA {})) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
   ((mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', B),
    mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA')) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by
    (conj_tac >> irule fagt_9_6_u1_aux_obj >> simp[]) >>
  `is_attr_type_graph mm_sig mm_SD I mm_TG` by simp[fagt_9_6_u1_aux_atg] >>
  fs[fagt_8_8_def, fagt_A_5_def] >>
  simp[fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  conj_tac
  >- (rpt conj_tac
      >- (simp[fagt_8_1_egmor_def, c915_mor_def] >> simp[mm_gr_def] >> fs[mm_ok_def] >>
          simp[PULL_EXISTS] >> rpt strip_tac >> rw[] >>
      TRY (qexists_tac `x` >> simp[] >> NO_TAC) >>
      `mm_TG.targetNA (mm_fn ty e) IN mm_SD` by metis_tac[fagt_9_6_u1_aux_tg] >> metis_tac[])
      >- simp[c915_mor_def]
      >> simp[c915_mor_def, mm_gr_def, PULL_EXISTS] >> rpt strip_tac >> rw[] >> metis_tac[])
  >> simp[c915_mor_def, mm_ty_def, egmor_comp_def, FUN_EQ_THM] >> fs[mm_gr_def, PULL_EXISTS] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 10.16-c2: W satisfies the side conditions of mm_gr graphs over D *)
Theorem fagt_10_16_c2_aux_pAA_Wok:
  mm_ok mm_D c1016_WF c1016_Wty {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6}
    {MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12}
    {MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19;
     MM_it 20; MM_it 21; MM_it 22}
    {MM_it 23; MM_it 24; MM_it 25}
Proof
  simp[c1016_WF_def, c1016_Wty_def, mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def,
       fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.16-c2: a graph with Method and Class nodes and one attribute edge 4 embeds into W, 1 to 1, 2 to 2, 11 to 3, 4 to 14 *)
Theorem fagt_10_16_c2_aux_pAA_emb:
  !V. V SUBSET {MM_it 1; MM_it 2; MM_it 11} /\ MM_it 1 IN V ==>
    ?m. m IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
              ((mm_gr mm_T mm_addParameter_F V {} {MM_it 4} {}, mm_T),
               mm_ty mm_T c1016_typ (mm_gr mm_T mm_addParameter_F V {} {MM_it 4} {})) c1016_W /\
        m IN agM2 mm_sig mm_SD I mm_TG
Proof
  rpt strip_tac >>
  qabbrev_tac `f = \v. if v = MM_it 11 then MM_it 3 else v` >>
  qabbrev_tac `mo = c915_mor mm_T (mm_gr mm_T mm_addParameter_F V {} {MM_it 4} {}) f
                     (\e. MM_it 14) c1016e_dv` >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG
     (mm_gr mm_T mm_addParameter_F V {} {MM_it 4} {}, mm_T)
     (mm_ty mm_T c1016_typ (mm_gr mm_T mm_addParameter_F V {} {MM_it 4} {}))
     (c1016_Wg, mm_D) (mm_ty mm_D c1016_Wty c1016_Wg) mo` by
    (mp_tac fagt_10_16_c2_aux_pAA_Wok >> simp[Abbr`mo`, c1016_Wg_def] >>
     PURE_REWRITE_TAC[mm_addParameter_F_def, c1016_WF_def] >> strip_tac >>
     irule fagt_10_16_c2_aux_pAA_mor >>
     simp[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, fagt_10_16_c2_aux_pAA_dvhom] >>
     fs[SUBSET_DEF] >> rpt conj_tac
     >- simp[mm_fn_def, c1016e_dv_def, mm_vn_def, mm_untm_def, fagt_B_14_def, c1016e_asg_def,
             Abbr`f`, c1016_Wty_def, c1016_typ_def, mm_addParameter_typ_def]
     >- (rpt strip_tac >> res_tac >>
         gvs[Abbr`f`, mm_fn_def, c1016_Wty_def, c1016_typ_def, mm_addParameter_typ_def])
     >> simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, c1016_typ_def,
             mm_addParameter_typ_def, fagt_9_6_u1_aux_terms] >>
     rpt strip_tac >> res_tac >> gvs[]) >>
  qexists_tac `(((mm_gr mm_T mm_addParameter_F V {} {MM_it 4} {}, mm_T),
               mm_ty mm_T c1016_typ (mm_gr mm_T mm_addParameter_F V {} {MM_it 4} {})),(mo,c1016_W))` >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  conj_asm1_tac
  >- (simp[c1016_W_def, fagt_4_11_c8_aux_hom] >>
      fs[fagt_8_7_mor_def, fagt_8_7_def])
  >> simp[agM2_def] >>
  `is_egmor (mm_gr mm_T mm_addParameter_F V {} {MM_it 4} {}) c1016_Wg (FST mo)` by
    fs[fagt_8_7_mor_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  fs[fagt_8_1_egmor_def, c1016_W_def, INJ_DEF] >>
  simp[Abbr`mo`, c915_mor_def, mm_addParameter_F_def, mm_gr_def, Abbr`f`] >>
  fs[SUBSET_DEF] >> rpt strip_tac >> res_tac >> gvs[]
QED

(* aux for 10.16-c2: L of addParameter with the types of K' *)
Theorem fagt_10_16_c2_aux_pAA_tL:
  mm_addParameter_tL = mm_ty mm_T c1016_typ mm_addParameter_L
Proof
  simp[mm_addParameter_tL_def, mm_ty_def, FUN_EQ_THM] >>
  simp[mm_addParameter_L_def, mm_addParameter_F_def, mm_gr_def, mm_fn_def, c1016_typ_def] >>
  rw[] >> simp[]
QED

(* aux for 10.16-c2: the two pairs of 10.16-c3 are critical pairs in the language *)
Theorem fagt_10_16_c2_aux_pAA_reps:
  c1016_W IN typed_attr_language fagt_9_6_u1 ==>
  c1016_lcp mm_addParameter mm_addParameter ((mm_addParameter_L,mm_T),mm_addParameter_tL)
    c1016_o c1016_o /\
  c1016_lcp mm_addParameter mm_addParameter ((c1016_Kp,mm_T),c1016_tKp) c1016_o1p c1016_o2p
Proof
  strip_tac >> simp[c1016_lcp_def] >> strip_assume_tac fagt_10_16_c3 >> conj_tac
  >- (qspec_then `{MM_it 1; MM_it 2}` mp_tac fagt_10_16_c2_aux_pAA_emb >>
      simp[GSYM mm_addParameter_L_def, GSYM fagt_10_16_c2_aux_pAA_tL] >> metis_tac[])
  >> qspec_then `{MM_it 1; MM_it 2; MM_it 11}` mp_tac fagt_10_16_c2_aux_pAA_emb >>
  simp[GSYM c1016_Kp_def, GSYM c1016_tKp_def] >> metis_tac[]
QED

(* aux for 10.16-c2: the two pairs have different numbers of nodes *)
Theorem fagt_10_16_c2_aux_pAA_nsim:
  !GL1 GL2 t t' o1 o2 o1' o2'.
    ~c1016_sim GL1 GL2 (((mm_addParameter_L,mm_T),t),o1,o2) (((c1016_Kp,mm_T),t'),o1',o2') /\
    ~c1016_sim GL1 GL2 (((c1016_Kp,mm_T),t'),o1',o2') (((mm_addParameter_L,mm_T),t),o1,o2)
Proof
  `mm_addParameter_L.VG = {MM_it 1; MM_it 2} /\ c1016_Kp.VG = {MM_it 1; MM_it 2; MM_it 11}` by
    simp[mm_addParameter_L_def, c1016_Kp_def, mm_addParameter_F_def, mm_gr_def] >>
  rw[c1016_sim_def] >> CCONTR_TAC >> fs[] >>
  imp_res_tac FINITE_BIJ_CARD >> fs[]
QED

(* aux for 10.16-c2: a match of addParameter maps the attribute edge 4 to one of the image of node 1, and keeps node types *)
Theorem fagt_10_16_c2_aux_pAA_match:
  !m G D t.
    (((mm_addParameter_L,mm_T),mm_addParameter_tL),(m,((G,D),t))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) ((G,D),t) ==>
    (FST m).fVG (MM_it 1) IN G.VG /\ (FST m).fVG (MM_it 2) IN G.VG /\
    (FST m).fENA (MM_it 4) IN G.ENA /\
    (FST m).fVG (MM_it 1) = G.sourceNA ((FST m).fENA (MM_it 4)) /\
    (FST t).fVG ((FST m).fVG (MM_it 1)) = MM_vg T_Method /\
    (FST t).fVG ((FST m).fVG (MM_it 2)) = MM_vg T_Class
Proof
  rpt gen_tac >> strip_tac >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG (mm_addParameter_L,mm_T) mm_addParameter_tL (G,D) t m` by
    (qpat_x_assum `_ IN (AGraphs_ATG _ _ _ _).hom _ _` mp_tac >> simp[fagt_4_11_c8_aux_hom]) >>
  fs[fagt_8_7_mor_def] >>
  `is_egmor mm_addParameter_L G (FST m)` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `mm_addParameter_L.VG = {MM_it 1; MM_it 2} /\ mm_addParameter_L.ENA = {MM_it 4} /\
   mm_addParameter_L.sourceNA (MM_it 4) = MM_it 1` by
    simp[mm_addParameter_L_def, mm_addParameter_F_def, mm_gr_def, mm_fn_def] >>
  `(FST mm_addParameter_tL).fVG (MM_it 1) = MM_vg T_Method /\
   (FST mm_addParameter_tL).fVG (MM_it 2) = MM_vg T_Class` by
    simp[mm_addParameter_tL_def, mm_ty_def, mm_fn_def, mm_addParameter_typ_def] >>
  `!x. x IN mm_addParameter_L.VG ==>
       (FST t).fVG ((FST m).fVG x) = (FST mm_addParameter_tL).fVG x` by
    (qpat_x_assum `_ = mm_addParameter_tL` (SUBST1_TAC o SYM) >>
     simp[fagt_8_6_def, egmor_comp_def]) >>
  fs[fagt_8_1_egmor_def]
QED

(* aux for 10.16-c2: the overlap of a critical pair of addParameter with itself identifies the deleted attribute edges and is covered by the matches *)
Theorem fagt_10_16_c2_aux_pAA_ov:
  !K0 a1 a2.
    c1016_lcp mm_addParameter mm_addParameter K0 a1 a2 ==>
    ?u v w x G D t.
      K0 = ((G,D),t) /\ G.VG = {u; v; w} /\ G.EG = {} /\ G.ENA = {x} /\ G.EEA = {} /\
      u <> v /\ u <> w /\
      (FST a1).fVG (MM_it 1) = u /\ (FST a2).fVG (MM_it 1) = u /\
      (FST a1).fVG (MM_it 2) = v /\ (FST a2).fVG (MM_it 2) = w /\
      (FST a1).fENA (MM_it 4) = x /\ (FST a2).fENA (MM_it 4) = x
Proof
  rpt gen_tac >> simp[c1016_lcp_def, mm_addParameter_def, fagt_10_13_def] >> strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `?G0 D0 t. K0 = ((G0,D0),t)` by metis_tac[pair_CASES] >>
  `mm_addParameter_L.VG = {MM_it 1; MM_it 2} /\ mm_addParameter_L.ENA = {MM_it 4} /\
   mm_addParameter_L.EG = {} /\ mm_addParameter_L.EEA = {} /\
   mm_addParameter_K.VG = {MM_it 1; MM_it 2} /\ mm_addParameter_K.ENA = {} /\
   mm_addParameter_K.EG = {} /\ mm_addParameter_K.EEA = {} /\
   IMAGE (FST mm_addParameter_k).fVG {MM_it 1; MM_it 2} = {MM_it 1; MM_it 2}` by
    (simp[mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_F_def, mm_gr_def,
          mm_addParameter_k_def, mm_inc_def, egmor_id_def]) >>
  `(FST a1).fENA (MM_it 4) = (FST a2).fENA (MM_it 4)` by
    (qpat_x_assum `~attr_par_indep _ _ _ _ _ _ _ _ _` mp_tac >>
     qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_addParameter_L`,`mm_addParameter_tL`,
       `mm_addParameter_K`,`mm_addParameter_tK`,`mm_addParameter_R`,`mm_addParameter_tR`,
       `mm_addParameter_k`,`mm_addParameter_k`,
       `mm_T`,`mm_addParameter_L`,`mm_addParameter_tL`,
       `mm_addParameter_K`,`mm_addParameter_tK`,`mm_addParameter_R`,`mm_addParameter_tR`,
       `mm_addParameter_k`,`mm_addParameter_k`,`K0`,`a1`,`D1`,`k1`,`f1`,`P1`,`n1`,`g1`,
       `a2`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`] mp_tac (CONJUNCT1 fagt_9_13_c2) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then SUBST1_TAC >> asm_rewrite_tac[] >>
     simp[SUBSET_DEF] >> metis_tac[]) >>
  `f923_jsurj mm_addParameter_L mm_addParameter_L G0 (FST a1) (FST a2)` by
    (qpat_x_assum `_ IN agE2p _ _ _ _` mp_tac >> simp[agE2p_def]) >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
         (strip_assume_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [fagt_9_2_def])) >>
  gvs[] >> imp_res_tac fagt_10_16_c2_aux_pAA_match >>
  qexistsl_tac [`G0`] >> gvs[f923_jsurj_def] >>
  simp[EXTENSION] >>
  `MM_vg T_Method <> MM_vg T_Class` by simp[] >> metis_tac[]
QED

(* aux for 10.16-c2: every critical pair of addParameter with itself in the language is one of the two *)
Theorem fagt_10_16_c2_aux_pAA_compl:
  !K0 a1 a2.
    c1016_lcp mm_addParameter mm_addParameter K0 a1 a2 ==>
    c1016_sim mm_addParameter_L mm_addParameter_L (K0,a1,a2)
      (((mm_addParameter_L,mm_T),mm_addParameter_tL),c1016_o,c1016_o) \/
    c1016_sim mm_addParameter_L mm_addParameter_L (K0,a1,a2)
      (((c1016_Kp,mm_T),c1016_tKp),c1016_o1p,c1016_o2p)
Proof
  rpt strip_tac >> imp_res_tac fagt_10_16_c2_aux_pAA_ov >> gvs[] >>
  Cases_on `(FST a1).fVG (MM_it 2) = (FST a2).fVG (MM_it 2)`
  >- (disj1_tac >> simp[c1016_sim_def] >>
      qexistsl_tac [`\v. if v = (FST a2).fVG (MM_it 1) then MM_it 1 else MM_it 2`,`I`,
                    `\e. MM_it 4`,`I`] >>
      simp[c1016_o_def, mm_map_def, mm_addParameter_L_def, mm_addParameter_F_def, mm_gr_def,
           BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[])
  >> disj2_tac >> simp[c1016_sim_def] >>
  qexistsl_tac [`\v. if v = (FST a2).fVG (MM_it 1) then MM_it 1
                     else if v = (FST a1).fVG (MM_it 2) then MM_it 2 else MM_it 11`,`I`,
                `\e. MM_it 4`,`I`] >>
  simp[c1016_o1p_def, c1016_o2p_def, c1016_rn_def, mm_map_def, mm_addParameter_L_def,
       c1016_Kp_def, mm_addParameter_F_def, mm_gr_def, BIJ_DEF, INJ_DEF, SURJ_DEF] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 10.16-c2: (addParameter, addParameter) has 2 critical pairs in the language *)
Theorem fagt_10_16_c2_aux_pAA:
  c1016_W IN typed_attr_language fagt_9_6_u1 /\
  (!Q o1 o2. c1016_lcp mm_addParameter mm_addParameter Q o1 o2 ==>
             c1016_inv (FST (FST Q)) (FST (SND Q))) ==>
  c1016_cpn mm_addParameter mm_addParameter 2
Proof
  strip_tac >> imp_res_tac fagt_10_16_c2_aux_pAA_reps >>
  `FST (FST (SND mm_addParameter)) = mm_addParameter_L` by simp[mm_addParameter_def] >>
  simp[c1016_cpn_def] >>
  qexistsl_tac [`\i. if i = 0 then ((mm_addParameter_L,mm_T),mm_addParameter_tL)
                     else ((c1016_Kp,mm_T),c1016_tKp)`,
                `\i. if i = 0 then c1016_o else c1016_o1p`,
                `\i. if i = 0 then c1016_o else c1016_o2p`] >>
  rpt conj_tac
  >- (rw[] >> simp[])
  >- (rpt gen_tac >> Cases_on `i = 0` >> Cases_on `j = 0` >>
      simp[fagt_10_16_c2_aux_pAA_nsim])
  >> rpt strip_tac >> drule fagt_10_16_c2_aux_pAA_compl >> strip_tac
  >- (qexists_tac `0` >> simp[])
  >> qexists_tac `1` >> simp[]
QED
