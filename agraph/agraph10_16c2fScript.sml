Theory agraph10_16c2f

Ancestors agraph10_16c2a agraph10_16c3a agraph10_16c2d agraph9_15c1 agraph9_13c2 agraph9_9 agraph9_8 agraph10_13 agraph9_12 agraph9_2 agraph9_1 agraph9_23 agraph12_2c3 agraph9_6u1 agraph9_6u1a agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 catA_28c3 catA_1b algB_16 algB_15 algB_14 algB_11c1 algB_8 algB_7 algB_1 catA_1 pred_set pair list

(* aux for 10.16-c2: the morphism out of G that renames the items by rn and maps the data by dv *)
Definition c16f_mor_def:
  c16f_mor (A : (mm_el, dsig_op, mm_el) alg) (G : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) rn dv =
    (<| fVG := (\v. if v IN G.VG then rn v else ARB) ;
        fVD := (\x. if x IN G.VD then dv x else ARB) ;
        fEG := (\e. if e IN G.EG then rn e else ARB) ;
        fENA := (\e. if e IN G.ENA then rn e else ARB) ;
        fEEA := (\e. if e IN G.EEA then rn e else ARB) |>,
     (\s x. if x IN A.carrier s then dv x else ARB))
End

(* aux for 10.16-c2: c16f_mor is a morphism of AGraphs_ATG when rn and dv keep structure, types and values *)
Theorem fagt_10_16_c2_aux_fmor:
  !(A : (mm_el, dsig_op, mm_el) alg) (B : (mm_el, dsig_op, mm_el) alg)
     sG tG sNA tNA sEA tEA ty V E NA EA sG' tG' sNA' tNA' sEA' tEA' ty' V' E' NA' EA' rn dv.
    is_alg mm_sig A /\ is_alg mm_sig B /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (B.carrier s1) (B.carrier s2)) /\
    mm_ok A (sG,tG,sNA,tNA,sEA,tEA) ty V E NA EA /\
    mm_ok B (sG',tG',sNA',tNA',sEA',tEA') ty' V' E' NA' EA' /\
    is_hom mm_sig A B (\s x. if x IN A.carrier s then dv x else ARB) /\
    (!v. v IN V ==> rn v IN V' /\ mm_fn ty' (rn v) = mm_fn ty v) /\
    (!e. e IN E ==> rn e IN E' /\ mm_fn ty' (rn e) = mm_fn ty e /\
         mm_fn sG' (rn e) = rn (mm_fn sG e) /\ mm_fn tG' (rn e) = rn (mm_fn tG e)) /\
    (!e. e IN NA ==> rn e IN NA' /\ mm_fn ty' (rn e) = mm_fn ty e /\
         mm_fn sNA' (rn e) = rn (mm_fn sNA e) /\ mm_fn tNA' (rn e) = dv (mm_fn tNA e)) /\
    (!e. e IN EA ==> rn e IN EA' /\ mm_fn ty' (rn e) = mm_fn ty e /\
         mm_fn sEA' (rn e) = rn (mm_fn sEA e) /\ mm_fn tEA' (rn e) = dv (mm_fn tEA e)) ==>
    (((mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, A),
      mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA)),
     (c16f_mor A (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA) rn dv,
      ((mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', B),
       mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA')))) IN
    (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
      ((mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, A),
       mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA))
      ((mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', B),
       mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA'))
Proof
  rpt gen_tac >> strip_tac >>
  `!s x. s IN mm_SD /\ x IN A.carrier s ==> (@s'. s' IN mm_SD /\ x IN A.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. s IN mm_SD /\ x IN B.carrier s ==> (@s'. s' IN mm_SD /\ x IN B.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. x IN A.carrier s ==> dv x IN B.carrier s` by
    (fs[fagt_B_8_def] >> rpt strip_tac >> first_x_assum (qspecl_then [`s`,`x`] mp_tac) >>
     simp[]) >>
  `((mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, A),
    mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
   ((mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', B),
    mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA')) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by
    (conj_tac >> irule fagt_9_6_u1_aux_obj >> simp[]) >>
  `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
   (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
  fs[fagt_8_8_def, fagt_A_5_def] >>
  `is_attr_graph mm_sig mm_SD (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA) A /\
   is_attr_graph mm_sig mm_SD (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA') B` by
    fs[fagt_8_6_def] >>
  rpt (qpat_x_assum `_ IN (AGraphs _ _).obj` kall_tac) >>
  rpt (qpat_x_assum `_ IN (AGraphs _ _).hom _ _` kall_tac) >>
  conj_tac
  >- (simp[fagt_8_6_def, fagt_8_4_mor_def] >>
      rpt (qpat_x_assum `is_attr_graph _ _ _ _` kall_tac) >>
      rpt conj_tac
      >- (simp[fagt_8_1_egmor_def, c16f_mor_def] >> simp[fagt_9_15_c1_aux_gr] >>
          qpat_x_assum `is_hom _ _ _ _` kall_tac >>
          fs[mm_ok_def] >> simp[PULL_EXISTS] >> rpt conj_tac >> rpt strip_tac >> rw[] >>
          metis_tac[])
      >- simp[c16f_mor_def]
      >> simp[c16f_mor_def, fagt_9_15_c1_aux_gr, PULL_EXISTS] >> rw[] >> metis_tac[])
  >> simp[fagt_8_6_def, c16f_mor_def, mm_ty_def, egmor_comp_def, egmor_component_equality,
          FUN_EQ_THM] >>
  simp[fagt_9_15_c1_aux_gr, PULL_EXISTS] >>
  rpt (qpat_x_assum `is_attr_graph _ _ _ _` kall_tac) >>
  qpat_x_assum `is_hom _ _ _ _` kall_tac >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 10.16-c2: the substitution of n+1 for n *)
Definition c16f_sb_def:
  c16f_sb s v = if s = DS_nat then mm_untm mm_n1 else TVar s v
End

(* aux for 10.16-c2: the substitution of n+1 for n on the terms of mm_T *)
Definition c16f_ds_def:
  c16f_ds x = MM_tm (ext_asg (term_alg dsig mm_X) c16f_sb (mm_untm x))
End

(* aux for 10.16-c2: the assignment n = 2, strings empty, kinds in *)
Definition c16f_as_def:
  c16f_as s (v : mm_var) =
    case s of DS_nat => V_nat 2 | DS_string => V_string [] | DS_pDK => V_pdk PK_in | DS_char => V_char 0
End

(* aux for 10.16-c2: evaluation of the terms of mm_T in mm_D under c16f_as *)
Definition c16f_dv_def:
  c16f_dv x = MM_val (ext_asg fagt_8_5_c2 c16f_as (mm_untm x))
End

(* aux for 10.16-c2: the substitution is a homomorphism from mm_T to mm_T *)
Theorem fagt_10_16_c2_aux_fds:
  is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then c16f_ds x else ARB)
Proof
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  `is_alg dsig (term_alg dsig mm_X)` by simp[fagt_B_16_aux_alg] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_tm`, `mm_untm`, `term_alg dsig mm_X`, `term_alg dsig mm_X`,
               `b16_bar dsig mm_X (term_alg dsig mm_X) c16f_sb`, `c16f_ds`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def] >> disch_then irule >>
  simp[mm_untm_def] >> conj_tac
  >- (simp[c16f_ds_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >> rpt strip_tac >>
  assume_tac fagt_9_6_u1_aux_terms >> rw[c16f_sb_def]
  >- (fs[fagt_9_6_u1_aux_car] >> metis_tac[mm_untm_def])
  >> simp[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >>
  Cases_on `s` >> fs[mm_X_def, dsig_def]
QED

(* aux for 10.16-c2: the evaluation is a homomorphism from mm_T to mm_D *)
Theorem fagt_10_16_c2_aux_fdv:
  is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then c16f_dv x else ARB)
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_val`, `mm_unval`, `term_alg dsig mm_X`, `fagt_8_5_c2`,
               `b16_bar dsig mm_X fagt_8_5_c2 c16f_as`, `c16f_dv`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM mm_D_def] >> disch_then irule >>
  simp[mm_untm_def, mm_unval_def] >> conj_tac
  >- (simp[c16f_dv_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[mm_X_def, c16f_as_def, fagt_8_5_c2_def, dsig_carrier_def]
QED

(* aux for 10.16-c2: succ and add of D *)
Theorem fagt_10_16_c2_aux_fop:
  (!x. fagt_8_5_c2.opfn DS_succ [V_nat x] = V_nat (x + 1)) /\
  (!x y. fagt_8_5_c2.opfn DS_add [V_nat x; V_nat y] = V_nat (x + y))
Proof
  simp[fagt_8_5_c2_def] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[dsig_opfn_def] >> pop_assum mp_tac >> simp[]
  >- (disch_then (qspecl_then [`[DS_nat]`,`DS_nat`] mp_tac) >> simp[dsig_def, dsig_carrier_def])
  >> disch_then (qspecl_then [`[DS_nat; DS_nat]`,`DS_nat`] mp_tac) >> simp[dsig_def] >>
  rpt strip_tac >> `i = 0 \/ i = 1` by simp[] >> gvs[dsig_carrier_def]
QED

(* aux for 10.16-c2: the values of the terms used *)
Theorem fagt_10_16_c2_aux_fval:
  c16f_ds mm_vn = mm_n1 /\ c16f_dv mm_n1 = MM_val (V_nat 3) /\
  c16f_dv mm_vp = MM_val (V_string []) /\ c16f_dv mm_vk = MM_val (V_pdk PK_in)
Proof
  simp[c16f_ds_def, c16f_dv_def, mm_vn_def, mm_n1_def, mm_vp_def, mm_vk_def, mm_untm_def,
       fagt_B_14_def, c16f_sb_def, c16f_as_def, fagt_9_15_c1_aux_zero, fagt_10_16_c2_aux_fop]
QED

(* aux for 10.16-c2: the types of the overlap, the items of checkNewParameter and a second Class 16 *)
Definition c16f_typ_def:
  c16f_typ = (MM_it 16, MM_vg T_Class) :: mm_checkNewParameter_typ
End

(* aux for 10.16-c2: the overlap, L of checkNewParameter with the Class c of addParameter, c = 2 or c = 16 *)
Definition c16f_K_def:
  c16f_K c = mm_gr mm_T mm_checkNewParameter_F {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c}
               {MM_it 4; MM_it 5; MM_it 7; MM_it 8}
               {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}
End

(* aux for 10.16-c2: the typed attributed overlap *)
Definition c16f_Q_def:
  c16f_Q c = ((c16f_K c, mm_T), mm_ty mm_T c16f_typ (c16f_K c))
End

(* aux for 10.16-c2: the match of addParameter, 2 to c, 4 to 13, n to n+1 *)
Definition c16f_o1_def:
  c16f_o1 c = c16f_mor mm_T mm_addParameter_L
                (\x. if x = MM_it 2 then c else if x = MM_it 4 then MM_it 13 else x) c16f_ds
End

(* aux for 10.16-c2: the match of checkNewParameter, the inclusion *)
Definition c16f_o2_def:
  c16f_o2 = c16f_mor mm_T mm_checkNewParameter_L (\x. x) (\x. x)
End

(* aux for 10.16-c2: the embedding of the overlap into W *)
Definition c16f_w_def:
  c16f_w c = c16f_mor mm_T (c16f_K c)
     (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 16,MM_it 3); (MM_it 3,MM_it 4);
             (MM_it 6,MM_it 6); (MM_it 4,MM_it 7); (MM_it 5,MM_it 10); (MM_it 7,MM_it 9);
             (MM_it 8,MM_it 12); (MM_it 9,MM_it 17); (MM_it 10,MM_it 20); (MM_it 11,MM_it 19);
             (MM_it 12,MM_it 22); (MM_it 13,MM_it 14); (MM_it 14,MM_it 25)]) c16f_dv
End

val c16f_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
               fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, fagt_10_16_c2_aux_fval,
               fagt_10_16_c2_aux_fds, fagt_10_16_c2_aux_fdv, fagt_B_11_c1_aux_7,
               DISJ_IMP_THM, FORALL_AND_THM, mm_addParameter_typ_def, c16f_typ_def,
               mm_checkNewParameter_typ_def];

(* aux for 10.16-c2: the match of addParameter is a morphism *)
Theorem fagt_10_16_c2_aux_fo1:
  !c. c = MM_it 2 \/ c = MM_it 16 ==>
    (((mm_addParameter_L,mm_T),mm_addParameter_tL),(c16f_o1 c,c16f_Q c)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) (c16f_Q c)
Proof
  rpt strip_tac >>
  simp[mm_addParameter_tL_def, mm_addParameter_L_def, c16f_o1_def, c16f_Q_def, c16f_K_def,
       mm_addParameter_F_def, mm_checkNewParameter_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> simp c16f_ss
QED

(* aux for 10.16-c2: the match of checkNewParameter is a morphism *)
Theorem fagt_10_16_c2_aux_fo2:
  !c. c = MM_it 2 \/ c = MM_it 16 ==>
    (((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL),(c16f_o2,c16f_Q c)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
        ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL) (c16f_Q c)
Proof
  rpt strip_tac >>
  simp[mm_checkNewParameter_tL_def, mm_checkNewParameter_L_def, c16f_o2_def, c16f_Q_def, c16f_K_def,
       mm_checkNewParameter_F_def] >>
  irule fagt_10_16_c2_aux_fmor >> simp c16f_ss
QED

(* aux for 10.16-c2: W satisfies the side conditions of mm_gr graphs over D *)
Theorem fagt_10_16_c2_aux_fWok:
  mm_ok mm_D c1016_WF c1016_Wty {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6}
    {MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12}
    {MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19;
     MM_it 20; MM_it 21; MM_it 22}
    {MM_it 23; MM_it 24; MM_it 25}
Proof
  simp[c1016_WF_def, c1016_Wty_def, mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def,
       fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.16-c2: the overlap embeds into W by an M'_2 morphism, Class 2 *)
Theorem fagt_10_16_c2_aux_fw2:
  (c16f_Q (MM_it 2),(c16f_w (MM_it 2),c1016_W)) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c16f_Q (MM_it 2)) c1016_W /\
    (c16f_Q (MM_it 2),(c16f_w (MM_it 2),c1016_W)) IN agM2 mm_sig mm_SD I mm_TG
Proof
  (conj_asm1_tac
   >- (simp[c16f_Q_def, c16f_w_def, c16f_K_def, c1016_W_def, c1016_Wg_def, c1016_WF_def,
            mm_checkNewParameter_F_def] >>
       irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
       TRY (ACCEPT_TAC (REWRITE_RULE [c1016_WF_def] fagt_10_16_c2_aux_fWok)) >>
       simp[DISJ_IMP_THM, FORALL_AND_THM] >>
       simp(c1016_Wty_def :: fagt_9_6_u1_aux_car :: fagt_8_5_c2_def :: dsig_carrier_def ::
            REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms :: c16f_ss))
   >> asm_simp_tac (srw_ss()) [agM2_def] >> pop_assum kall_tac >>
   simp[c16f_Q_def, c16f_w_def, c16f_K_def, c1016_W_def, c1016_Wg_def, c1016_WF_def,
        mm_checkNewParameter_F_def, c16f_mor_def, fagt_9_15_c1_aux_gr] >>
   rewrite_tac[INJ_DEF] >> rpt conj_tac >> rpt gen_tac >>
   simp_tac (srw_ss()) [] >> strip_tac >> gvs[mm_fn_def])
QED

(* aux for 10.16-c2: the overlap embeds into W by an M'_2 morphism, Class 16 *)
Theorem fagt_10_16_c2_aux_fw16:
  (c16f_Q (MM_it 16),(c16f_w (MM_it 16),c1016_W)) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c16f_Q (MM_it 16)) c1016_W /\
    (c16f_Q (MM_it 16),(c16f_w (MM_it 16),c1016_W)) IN agM2 mm_sig mm_SD I mm_TG
Proof
  (conj_asm1_tac
   >- (simp[c16f_Q_def, c16f_w_def, c16f_K_def, c1016_W_def, c1016_Wg_def, c1016_WF_def,
            mm_checkNewParameter_F_def] >>
       irule fagt_10_16_c2_aux_fmor >> rpt conj_tac >>
       TRY (ACCEPT_TAC (REWRITE_RULE [c1016_WF_def] fagt_10_16_c2_aux_fWok)) >>
       simp[DISJ_IMP_THM, FORALL_AND_THM] >>
       simp(c1016_Wty_def :: fagt_9_6_u1_aux_car :: fagt_8_5_c2_def :: dsig_carrier_def ::
            REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms :: c16f_ss))
   >> asm_simp_tac (srw_ss()) [agM2_def] >> pop_assum kall_tac >>
   simp[c16f_Q_def, c16f_w_def, c16f_K_def, c1016_W_def, c1016_Wg_def, c1016_WF_def,
        mm_checkNewParameter_F_def, c16f_mor_def, fagt_9_15_c1_aux_gr] >>
   rewrite_tac[INJ_DEF] >> rpt conj_tac >> rpt gen_tac >>
   simp_tac (srw_ss()) [] >> strip_tac >> gvs[mm_fn_def])
QED

(* aux for 10.16-c2: the overlap embeds into W by an M'_2 morphism *)
Theorem fagt_10_16_c2_aux_fw:
  !c. c = MM_it 2 \/ c = MM_it 16 ==>
    (c16f_Q c,(c16f_w c,c1016_W)) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c16f_Q c) c1016_W /\
    (c16f_Q c,(c16f_w c,c1016_W)) IN agM2 mm_sig mm_SD I mm_TG
Proof
  rpt strip_tac >> gvs[fagt_10_16_c2_aux_fw2, fagt_10_16_c2_aux_fw16]
QED
(* aux for 10.16-c2: the inclusion identifies nothing and leaves no edge dangling *)
Theorem fagt_10_16_c2_aux_fip:
  !c. ip_vg (mm_checkNewParameter_L,mm_T) c16f_o2 = {} /\ ip_eg (mm_checkNewParameter_L,mm_T) c16f_o2 = {} /\
      ip_ena (mm_checkNewParameter_L,mm_T) c16f_o2 = {} /\ ip_eea (mm_checkNewParameter_L,mm_T) c16f_o2 = {} /\
      dp_vg (mm_checkNewParameter_L,mm_T) (c16f_K c,mm_T) c16f_o2 = {} /\
      dp_eg (mm_checkNewParameter_L,mm_T) (c16f_K c,mm_T) c16f_o2 = {}
Proof
  gen_tac >>
  `(c16f_K c).EG = mm_checkNewParameter_L.EG /\ (c16f_K c).ENA = mm_checkNewParameter_L.ENA /\
   (c16f_K c).EEA = mm_checkNewParameter_L.EEA` by
    simp[c16f_K_def, mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr] >>
  simp[ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def, dp_vg_def, dp_eg_def, c16f_o2_def,
       c16f_mor_def, fagt_10_16_c2_aux_imid, EXTENSION] >>
  metis_tac[]
QED

(* aux for 10.16-c2: the match of checkNewParameter satisfies the gluing condition *)
Theorem fagt_10_16_c2_aux_fgl:
  !c. c = MM_it 2 \/ c = MM_it 16 ==>
    gluing_condition_AGraphs mm_sig mm_SD (mm_checkNewParameter_L,mm_T) (mm_checkNewParameter_K,mm_T)
      (mm_checkNewParameter_R,mm_T) (c16f_K c,mm_T) mm_checkNewParameter_k mm_checkNewParameter_k c16f_o2
Proof
  gen_tac >> disch_tac >> drule fagt_10_16_c2_aux_fo2 >> strip_tac >>
  assume_tac fagt_9_6_u1_aux_checkNewParameter >>
  fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_8_def, fagt_A_28_c3_aux_3, c16f_Q_def] >>
  gvs[fagt_9_8_def, fagt_10_16_c2_aux_fip]
QED

(* aux for 10.16-c2: the two overlaps are critical pairs in the language *)
Theorem fagt_10_16_c2_aux_flcp:
  !c. (c = MM_it 2 \/ c = MM_it 16) /\ c1016_W IN typed_attr_language fagt_9_6_u1 ==>
    c1016_lcp mm_addParameter mm_checkNewParameter (c16f_Q c) (c16f_o1 c) c16f_o2
Proof
  rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
  drule fagt_10_16_c2_aux_fo1 >> drule fagt_10_16_c2_aux_fo2 >>
  drule fagt_10_16_c2_aux_fgl >> drule fagt_10_16_c2_aux_fw >> rpt strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `?t. c16f_Q c = ((c16f_K c,mm_T),t)` by simp[c16f_Q_def] >>
  `gluing_condition_AGraphs mm_sig mm_SD (mm_addParameter_L,mm_T) (mm_addParameter_K,mm_T)
      (mm_addParameter_R,mm_T) (c16f_K c,mm_T) mm_addParameter_k mm_addParameter_k (c16f_o1 c)` by
    metis_tac[fagt_10_16_c3_aux_glue] >>
  `f923_jsurj mm_addParameter_L mm_checkNewParameter_L (c16f_K c) (FST (c16f_o1 c)) (FST c16f_o2)` by
    (rpt (pop_assum kall_tac) >>
     simp[f923_jsurj_def, c16f_K_def, c16f_o1_def, c16f_o2_def, c16f_mor_def,
          mm_addParameter_L_def, mm_addParameter_F_def, mm_checkNewParameter_L_def,
          mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr] >>
     rpt conj_tac >> rpt gen_tac >> strip_tac >>
     TRY (disj2_tac >> qexists_tac `x` >> simp[] >> NO_TAC) >>
     TRY (qexists_tac `x` >> simp[] >> NO_TAC) >>
     disj1_tac >> qexists_tac `MM_it 2` >> simp[]) >>
  `MM_it 4 IN mm_addParameter_L.ENA /\ mm_addParameter_K.ENA = {} /\
   MM_it 13 IN mm_checkNewParameter_L.ENA /\
   (FST (c16f_o1 c)).fENA (MM_it 4) = MM_it 13 /\ (FST c16f_o2).fENA (MM_it 13) = MM_it 13` by
    simp[mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_F_def,
         mm_checkNewParameter_L_def, mm_checkNewParameter_F_def, c16f_o1_def, c16f_o2_def,
         c16f_mor_def, fagt_9_15_c1_aux_gr] >>
  simp[c1016_lcp_def] >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_addParameter_L`,`mm_addParameter_tL`,
               `mm_addParameter_K`,`mm_addParameter_tK`,`mm_addParameter_R`,`mm_addParameter_tR`,
               `mm_addParameter_k`,`mm_addParameter_k`,`(c16f_K c,mm_T)`,`t`,`c16f_o1 c`]
    mp_tac fagt_10_16_c3_aux_step >>
  impl_tac >- (simp[fagt_9_6_u1_aux_addParameter] >> metis_tac[]) >> strip_tac >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_checkNewParameter_L`,`mm_checkNewParameter_tL`,
               `mm_checkNewParameter_K`,`mm_checkNewParameter_tK`,`mm_checkNewParameter_R`,
               `mm_checkNewParameter_tR`,`mm_checkNewParameter_k`,`mm_checkNewParameter_k`,
               `(c16f_K c,mm_T)`,`t`,`c16f_o2`] mp_tac fagt_10_16_c3_aux_step >>
  impl_tac >- (simp[fagt_9_6_u1_aux_checkNewParameter] >> metis_tac[]) >> strip_tac >>
  rename1 `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ c16f_o2 D2 k2 f2 P2 n2 g2` >>
  qexistsl_tac [`D`,`k`,`f`,`H`,`n`,`g`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`,`c1016_W`,
                `(c16f_Q c,(c16f_w c,c1016_W))`] >>
  reverse conj_tac >- (gvs[] >> metis_tac[]) >>
  rewrite_tac[mm_addParameter_def, mm_checkNewParameter_def] >>
  irule fagt_10_16_c3_aux_cp >> rewrite_tac[fagt_10_16_c3_aux_pf] >> rpt conj_tac
  >- (qexists_tac `MM_it 13` >> simp[] >> rpt strip_tac >>
      qpat_x_assum `!y e. y IN (FST (FST D)).ENA /\ _ ==> _` (qspecl_then [`y`,`MM_it 4`] mp_tac) >>
      simp[])
  >- (simp[agE2p_def] >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 10.16-c2: c is Class 2 or a second Class, the two overlaps are not isomorphic *)
Theorem fagt_10_16_c2_aux_fne:
  !GL1 GL2 o1 o2 o1' o2'.
    ~c1016_sim GL1 GL2 (c16f_Q (MM_it 2),o1,o2) (c16f_Q (MM_it 16),o1',o2') /\
    ~c1016_sim GL1 GL2 (c16f_Q (MM_it 16),o1,o2) (c16f_Q (MM_it 2),o1',o2')
Proof
  rw[c1016_sim_def, c16f_Q_def, c16f_K_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr] >>
  CCONTR_TAC >> fs[] >> imp_res_tac FINITE_BIJ_CARD >> fs[]
QED

(* aux for 10.16-c2: the matches of a critical pair keep structure and types *)
Theorem fagt_10_16_c2_aux_fty:
  !p1 p2 Q o1 o2.
    c1016_lcp p1 p2 Q o1 o2 ==>
    is_egmor (FST (FST (SND p1))) (FST (FST Q)) (FST o1) /\
    is_egmor (FST (FST (SND p2))) (FST (FST Q)) (FST o2) /\
    egmor_comp (FST (FST (SND p1))) (FST (SND Q)) (FST o1) = FST (SND (FST (SND p1))) /\
    egmor_comp (FST (FST (SND p2))) (FST (SND Q)) (FST o2) = FST (SND (FST (SND p2))) /\
    f923_jsurj (FST (FST (SND p1))) (FST (FST (SND p2))) (FST (FST Q)) (FST o1) (FST o2)
Proof
  rpt gen_tac >> PairCases_on `p1` >> PairCases_on `p2` >>
  simp[c1016_lcp_def, fagt_10_13_def, fagt_9_2_def, agE2p_def] >> strip_tac >>
  gvs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  rpt (qpat_x_assum `_ = (_ : 'a # 'b)` mp_tac) >> PairCases_on `Q` >> gvs[] >>
  metis_tac[FST]
QED

(* aux for 10.16-c2: a typing equation read on the items *)
Theorem fagt_10_16_c2_aux_fti:
  !A ty G t f.
    egmor_comp G t f = FST (mm_ty A ty G) ==>
    (!x. x IN G.VG ==> t.fVG (f.fVG x) = mm_fn ty x) /\
    (!x. x IN G.EG ==> t.fEG (f.fEG x) = mm_fn ty x) /\
    (!x. x IN G.ENA ==> t.fENA (f.fENA x) = mm_fn ty x) /\
    (!x. x IN G.EEA ==> t.fEEA (f.fEEA x) = mm_fn ty x)
Proof
  rw[egmor_comp_def, mm_ty_def, egmor_component_equality, FUN_EQ_THM] >> metis_tac[]
QED

(* aux for 10.16-c2: in a critical pair the match of checkNewParameter does not identify Parameters 3 and 6 *)
Theorem fagt_10_16_c2_aux_f36:
  !Q o1 o2. c1016_lcp mm_addParameter mm_checkNewParameter Q o1 o2 ==>
    (FST o2).fVG (MM_it 3) <> (FST o2).fVG (MM_it 6)
Proof
  rpt gen_tac >> PairCases_on `Q` >>
  simp[c1016_lcp_def, fagt_10_13_def, mm_addParameter_def, mm_checkNewParameter_def] >>
  strip_tac >>
  qpat_x_assum `attr_dpo_step _ _ _ _ _ (mm_checkNewParameter_L,_) _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >> simp[fagt_9_2_def] >> strip_tac >>
  PairCases_on `D2` >> PairCases_on `k2` >> PairCases_on `f2` >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `gluing_condition_AGraphs mm_sig mm_SD (mm_checkNewParameter_L,mm_T) (mm_checkNewParameter_K,mm_T)
     (mm_checkNewParameter_R,mm_T) (Q0,Q1) mm_checkNewParameter_k mm_checkNewParameter_k o2` by
    (qpat_assum `is_pushout _ (_,((mm_checkNewParameter_L,_),_),_) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     gvs[fagt_8_8_def, fagt_A_28_c3_aux_3] >>
     irule fagt_9_9_aux_8 >> fs[GSYM fagt_8_8_def] >>
     fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >> metis_tac[]) >>
  qpat_x_assum `gluing_condition_AGraphs _ _ _ _ _ _ _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  simp[fagt_9_8_def, ip_vg_def, gp_vg_def] >> rpt strip_tac >>
  qpat_x_assum `!a. a IN mm_checkNewParameter_L.VG /\ (?a'. _) \/ _ ==> _` (qspec_then `MM_it 6` mp_tac) >>
  simp[mm_checkNewParameter_L_def, mm_checkNewParameter_K_def, mm_checkNewParameter_F_def,
       mm_checkNewParameter_k_def, mm_inc_def, egmor_id_def, fagt_9_15_c1_aux_gr] >>
  conj_tac >- (disj1_tac >> qexists_tac `MM_it 3` >> simp[]) >>
  rw[] >> gvs[]
QED

(* aux for 10.16-c2: the matches of a critical pair, read on the items of the left-hand sides *)
Theorem fagt_10_16_c2_aux_fit:
  !g d t o1 o2. c1016_lcp mm_addParameter mm_checkNewParameter ((g,d),t) o1 o2 ==>
    ?f1 f2 h1 h2 tt u. o1 = (f1,h1) /\ o2 = (f2,h2) /\ t = (tt,u) /\
      is_egmor mm_addParameter_L g f1 /\ is_egmor mm_checkNewParameter_L g f2 /\
      (!x. x IN mm_addParameter_L.VG ==> tt.fVG (f1.fVG x) = mm_fn mm_addParameter_typ x) /\
      (!x. x IN mm_addParameter_L.ENA ==> tt.fENA (f1.fENA x) = mm_fn mm_addParameter_typ x) /\
      (!x. x IN mm_checkNewParameter_L.VG ==> tt.fVG (f2.fVG x) = mm_fn mm_checkNewParameter_typ x) /\
      (!x. x IN mm_checkNewParameter_L.EG ==> tt.fEG (f2.fEG x) = mm_fn mm_checkNewParameter_typ x) /\
      (!x. x IN mm_checkNewParameter_L.ENA ==> tt.fENA (f2.fENA x) = mm_fn mm_checkNewParameter_typ x) /\
      f923_jsurj mm_addParameter_L mm_checkNewParameter_L g f1 f2 /\
      f2.fVG (MM_it 3) <> f2.fVG (MM_it 6)
Proof
  rpt strip_tac >> imp_res_tac fagt_10_16_c2_aux_f36 >> drule fagt_10_16_c2_aux_fty >>
  PairCases_on `o1` >> PairCases_on `o2` >> PairCases_on `t` >>
  simp[mm_addParameter_def, mm_checkNewParameter_def, mm_addParameter_tL_def,
       mm_checkNewParameter_tL_def] >> strip_tac >>
  imp_res_tac fagt_10_16_c2_aux_fti >> fs[]
QED

(* aux for 10.16-c2: in a critical pair the two noOfPars edges are identified *)
Theorem fagt_10_16_c2_aux_f413:
  !Q o1 o2. c1016_lcp mm_addParameter mm_checkNewParameter Q o1 o2 ==>
    (FST o1).fENA (MM_it 4) = (FST o2).fENA (MM_it 13)
Proof
  rpt strip_tac >> PairCases_on `Q` >> rename1 `((g,d),t0,t1)` >>
  drule fagt_10_16_c2_aux_fit >> strip_tac >> gvs[] >>
  qpat_x_assum `c1016_lcp _ _ _ _ _` mp_tac >>
  simp[c1016_lcp_def, fagt_10_13_def, mm_addParameter_def, mm_checkNewParameter_def] >> strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  qpat_x_assum `~attr_par_indep _ _ _ _ _ _ _ _ _` mp_tac >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_addParameter_L`,`mm_addParameter_tL`,
    `mm_addParameter_K`,`mm_addParameter_tK`,`mm_addParameter_R`,`mm_addParameter_tR`,
    `mm_addParameter_k`,`mm_addParameter_k`,`mm_T`,`mm_checkNewParameter_L`,`mm_checkNewParameter_tL`,
    `mm_checkNewParameter_K`,`mm_checkNewParameter_tK`,`mm_checkNewParameter_R`,
    `mm_checkNewParameter_tR`,`mm_checkNewParameter_k`,`mm_checkNewParameter_k`,`((g,d),t0,t1)`,
    `(f1,h1)`,`D1`,`k1`,`f1'`,`P1`,`n1`,`g1`,`(f2,h2)`,`D2`,`k2`,`f2'`,`P2`,`n2`,`g2`] mp_tac
    (CONJUNCT1 fagt_9_13_c2) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
  disch_tac >> CCONTR_TAC >> qpat_x_assum `~(_ /\ _)` mp_tac >>
  qpat_x_assum `is_egmor _ _ _` kall_tac >> qpat_x_assum `is_egmor _ _ _` kall_tac >>
  qpat_x_assum `f923_jsurj _ _ _ _ _` kall_tac >>
  fs[mm_addParameter_L_def, mm_checkNewParameter_L_def, mm_addParameter_K_def,
     mm_checkNewParameter_K_def, mm_addParameter_k_def, mm_checkNewParameter_k_def, mm_inc_def,
     egmor_id_def, mm_addParameter_F_def, mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr,
     fagt_10_16_c2_aux_imid, DISJ_IMP_THM, FORALL_AND_THM, mm_addParameter_typ_def,
     mm_checkNewParameter_typ_def, mm_fn_def] >>
  rw[SUBSET_DEF, EXTENSION] >> gvs[] >>
  CCONTR_TAC >> gvs[] >> gvs[]
QED

(* aux for 10.16-c2: every critical pair is isomorphic to one of the two overlaps, c = 2 when the Classes are identified *)
Theorem fagt_10_16_c2_aux_fcpl:
  !Q o1 o2. c1016_lcp mm_addParameter mm_checkNewParameter Q o1 o2 ==>
    ?c. (c = MM_it 2 \/ c = MM_it 16) /\
        c1016_sim mm_addParameter_L mm_checkNewParameter_L (c16f_Q c,c16f_o1 c,c16f_o2) (Q,o1,o2)
Proof
  rpt strip_tac >> `?g d t0 t1. Q = ((g,d),t0,t1)` by metis_tac[pairTheory.PAIR] >> gvs[] >>
  imp_res_tac fagt_10_16_c2_aux_f413 >>
  drule fagt_10_16_c2_aux_fit >> strip_tac >> gvs[] >>
  qpat_x_assum `c1016_lcp _ _ _ _ _` kall_tac >>
  fs[fagt_8_1_egmor_def, f923_jsurj_def] >>
  rpt (qpat_x_assum `!v. v NOTIN _ ==> _` kall_tac) >>
  rpt (qpat_x_assum `!v. v IN _.VD ==> _` kall_tac) >>
  fs[mm_addParameter_L_def, mm_checkNewParameter_L_def, mm_addParameter_F_def,
     mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr, DISJ_IMP_THM, FORALL_AND_THM,
     mm_addParameter_typ_def, mm_checkNewParameter_typ_def, mm_fn_def] >>
  `f1.fVG (MM_it 1) = f2.fVG (MM_it 1)` by metis_tac[] >>
  `f2.fEG (MM_it 4) <> f2.fEG (MM_it 7) /\ f2.fEG (MM_it 5) <> f2.fEG (MM_it 8) /\
   f2.fENA (MM_it 9) <> f2.fENA (MM_it 11) /\ f2.fENA (MM_it 10) <> f2.fENA (MM_it 12)` by
    metis_tac[] >>
  `?c. (c = MM_it 2 \/ c = MM_it 16) /\
       (c = MM_it 2 ==> f1.fVG (MM_it 2) = f2.fVG (MM_it 2)) /\
       (c = MM_it 16 ==> f1.fVG (MM_it 2) <> f2.fVG (MM_it 2))` by
    (Cases_on `f1.fVG (MM_it 2) = f2.fVG (MM_it 2)`
     >- (qexists_tac `MM_it 2` >> simp[]) >> qexists_tac `MM_it 16` >> simp[]) >>
  (qexists_tac `c` >> conj_tac >- simp[] >>
  simp[c1016_sim_def, c16f_Q_def, c16f_o1_def, c16f_o2_def, c16f_mor_def, c16f_K_def,
       mm_addParameter_L_def, mm_checkNewParameter_L_def, mm_addParameter_F_def,
       mm_checkNewParameter_F_def, fagt_9_15_c1_aux_gr, DISJ_IMP_THM, FORALL_AND_THM] >>
  qexistsl_tac [`\x. if x = MM_it 16 then f1.fVG (MM_it 2) else f2.fVG x`, `f2.fEG`, `f2.fENA`,
                `f2.fEEA`] >>
  rpt conj_tac >>
  (simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >> gvs[] >> rpt strip_tac >> gvs[] >>
   TRY (qpat_x_assum `x IN _` (fn th => first_x_assum (strip_assume_tac o C MATCH_MP th)) >>
        gvs[] >> dsimp[] >> NO_TAC) >>
   CCONTR_TAC >> gvs[]))
QED

(* aux for 10.16-c2: (addParameter, checkNewParameter) has 2 critical pairs in the language *)
Theorem fagt_10_16_c2_aux_pAC:
  c1016_W IN typed_attr_language fagt_9_6_u1 /\
  (!Q o1 o2. c1016_lcp mm_addParameter mm_checkNewParameter Q o1 o2 ==>
             c1016_inv (FST (FST Q)) (FST (SND Q))) ==>
  c1016_cpn mm_addParameter mm_checkNewParameter 2
Proof
  strip_tac >> pop_assum kall_tac >>
  `!c. c = MM_it 2 \/ c = MM_it 16 ==>
       c1016_lcp mm_addParameter mm_checkNewParameter (c16f_Q c) (c16f_o1 c) c16f_o2` by
    metis_tac[fagt_10_16_c2_aux_flcp] >>
  `FST (FST (SND mm_addParameter)) = mm_addParameter_L /\
   FST (FST (SND mm_checkNewParameter)) = mm_checkNewParameter_L` by
    simp[mm_addParameter_def, mm_checkNewParameter_def] >>
  simp[c1016_cpn_def] >>
  qexistsl_tac [`\i. c16f_Q (if i = 0 then MM_it 2 else MM_it 16)`,
                `\i. c16f_o1 (if i = 0 then MM_it 2 else MM_it 16)`, `\i. c16f_o2`] >>
  rpt conj_tac
  >- rw[]
  >- (rpt gen_tac >> strip_tac >> CCONTR_TAC >>
      `(i = 0 /\ j = 1) \/ (i = 1 /\ j = 0)` by simp[] >> gvs[] >>
      metis_tac[fagt_10_16_c2_aux_fne])
  >> rpt strip_tac >> drule fagt_10_16_c2_aux_fcpl >> strip_tac >>
  `c1016_sim mm_addParameter_L mm_checkNewParameter_L (K0,a1,a2) (c16f_Q c,c16f_o1 c,c16f_o2)` by
    (irule fagt_10_16_c2_aux_sym >> simp[] >>
     `c1016_lcp mm_addParameter mm_checkNewParameter (c16f_Q c) (c16f_o1 c) c16f_o2` by
       metis_tac[] >>
     drule fagt_10_16_c2_aux_img >> simp[])
  >- (qexists_tac `0` >> gvs[])
  >> qexists_tac `1` >> gvs[]
QED
