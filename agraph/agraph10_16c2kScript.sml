Theory agraph10_16c2k

Ancestors agraph10_16c2a agraph9_15c1 agraph9_14 agraph9_12 agraph9_6u1 agraph9_6u1a agraph9_4 agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c8 algB_16 algB_15 algB_14 algB_11c1 algB_8 algB_7 algB_1 graph2_3 catA_1b catA_1 alist list pred_set relation pair

(* aux for 10.16-c2: the assignment of the variables with n = i, all names empty and kind in *)
Definition c1016k_asg_def:
  c1016k_asg i (s : dsig_sort) (v : mm_var) =
    case s of
      DS_nat => V_nat i
    | DS_string => V_string []
    | DS_pDK => V_pdk PK_in
    | DS_char => V_char 0
End

(* aux for 10.16-c2: evaluation of the terms of mm_T in mm_D under c1016k_asg i *)
Definition c1016k_dv_def:
  c1016k_dv i x = MM_val (ext_asg fagt_8_5_c2 (c1016k_asg i) (mm_untm x))
End

(* aux for 10.16-c2: evaluation under c1016k_asg i is a homomorphism from mm_T to mm_D *)
Theorem fagt_10_16_c2_aux_W_dvhom:
  !i. is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then c1016k_dv i x else ARB)
Proof
  gen_tac >> `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_val`, `mm_unval`, `term_alg dsig mm_X`, `fagt_8_5_c2`,
               `b16_bar dsig mm_X fagt_8_5_c2 (c1016k_asg i)`, `c1016k_dv i`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM mm_D_def] >> disch_then irule >>
  simp[mm_untm_def, mm_unval_def] >> conj_tac
  >- (simp[c1016k_dv_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[mm_X_def, c1016k_asg_def, fagt_8_5_c2_def, dsig_carrier_def] >>
  rw[] >> simp[]
QED

(* aux for 10.16-c2: the operations succ and add of D *)
Theorem fagt_10_16_c2_aux_W_ops:
  (!i. fagt_8_5_c2.opfn DS_succ [V_nat i] = V_nat (i + 1)) /\
  (!i j. fagt_8_5_c2.opfn DS_add [V_nat i; V_nat j] = V_nat (i + j))
Proof
  rpt strip_tac >> simp[fagt_8_5_c2_def] >> IF_CASES_TAC >> simp[dsig_opfn_def]
  >- (`F` by (pop_assum mp_tac >> REWRITE_TAC[] >>
        qexistsl_tac [`[DS_nat]`, `DS_nat`] >> simp[dsig_def, dsig_carrier_def]))
  >> `F` by (pop_assum mp_tac >> REWRITE_TAC[] >>
       qexistsl_tac [`[DS_nat; DS_nat]`, `DS_nat`] >> simp[dsig_def] >>
       Cases >> simp[dsig_carrier_def] >> Cases_on `n` >> simp[dsig_carrier_def])
QED

(* aux for 10.16-c2: the values of the terms of the productions under c1016k_dv i *)
Theorem fagt_10_16_c2_aux_W_dvval:
  !i. c1016k_dv i mm_vn = MM_val (V_nat i) /\ c1016k_dv i mm_n1 = MM_val (V_nat (i + 1)) /\
      c1016k_dv i mm_zero = MM_val (V_nat 0) /\ c1016k_dv i mm_vm = MM_val (V_string []) /\
      c1016k_dv i mm_vp = MM_val (V_string []) /\ c1016k_dv i mm_vptype = MM_val (V_string []) /\
      c1016k_dv i mm_vk = MM_val (V_pdk PK_in)
Proof
  simp[c1016k_dv_def, mm_vn_def, mm_n1_def, mm_zero_def, mm_vm_def, mm_vp_def, mm_vptype_def,
       mm_vk_def, mm_untm_def, fagt_B_14_def, c1016k_asg_def, fagt_9_15_c1_aux_zero,
       fagt_10_16_c2_aux_W_ops]
QED

(* aux for 10.16-c2: a morphism out of an mm_gr graph, given on items by f and on data by dv *)
Definition c1016k_mor_def:
  c1016k_mor (A : (mm_el, dsig_op, mm_el) alg) (G : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) f dv =
    (<| fVG := (\v. if v IN G.VG then f v else ARB) ;
        fVD := (\x. if x IN G.VD then dv x else ARB) ;
        fEG := (\e. if e IN G.EG then f e else ARB) ;
        fENA := (\e. if e IN G.ENA then f e else ARB) ;
        fEEA := (\e. if e IN G.EEA then f e else ARB) |>,
     (\s x. if x IN A.carrier s then dv x else ARB))
End

(* aux for 10.16-c2: f commutes with the maps and types of two mm_gr graphs *)
Definition c1016k_cm_def:
  c1016k_cm (sG,tG,sNA,tNA,sEA,tEA) ty (sG',tG',sNA',tNA',sEA',tEA') ty' f dv V E NA EA <=>
    (!v. v IN V ==> mm_fn ty' (f v) = mm_fn ty v) /\
    (!e. e IN E ==> mm_fn ty' (f e) = mm_fn ty e /\
         mm_fn sG' (f e) = f (mm_fn sG e) /\ mm_fn tG' (f e) = f (mm_fn tG e)) /\
    (!e. e IN NA ==> mm_fn ty' (f e) = mm_fn ty e /\
         mm_fn sNA' (f e) = f (mm_fn sNA e) /\ mm_fn tNA' (f e) = dv (mm_fn tNA e)) /\
    (!e. e IN EA ==> mm_fn ty' (f e) = mm_fn ty e /\
         mm_fn sEA' (f e) = f (mm_fn sEA e) /\ mm_fn tEA' (f e) = dv (mm_fn tEA e))
End

(* aux for 10.16-c2: c1016k_mor is a morphism of typed attributed graphs *)
Theorem fagt_10_16_c2_aux_W_mor:
  !A B Fm ty V E NA EA Fm' ty' V' E' NA' EA' f dv.
    is_alg mm_sig A /\ is_alg mm_sig B /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (B.carrier s1) (B.carrier s2)) /\
    mm_ok A Fm ty V E NA EA /\ mm_ok B Fm' ty' V' E' NA' EA' /\
    is_hom mm_sig A B (\s x. if x IN A.carrier s then dv x else ARB) /\
    c1016k_cm Fm ty Fm' ty' f dv V E NA EA /\
    (!v. v IN V ==> f v IN V') /\ (!v. v IN E ==> f v IN E') /\
    (!v. v IN NA ==> f v IN NA') /\ (!v. v IN EA ==> f v IN EA') ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr A Fm V E NA EA, A) (mm_ty A ty (mm_gr A Fm V E NA EA))
      (mm_gr B Fm' V' E' NA' EA', B) (mm_ty B ty' (mm_gr B Fm' V' E' NA' EA'))
      (c1016k_mor A (mm_gr A Fm V E NA EA) f dv)
Proof
  rpt gen_tac >> PairCases_on `Fm` >> PairCases_on `Fm'` >> strip_tac >>
  `!s x. s IN mm_SD /\ x IN A.carrier s ==> (@s'. s' IN mm_SD /\ x IN A.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. s IN mm_SD /\ x IN B.carrier s ==> (@s'. s' IN mm_SD /\ x IN B.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. x IN A.carrier s ==> dv x IN B.carrier s` by
    (fs[fagt_B_8_def] >> rpt strip_tac >> first_x_assum (qspecl_then [`s`,`x`] mp_tac) >>
     simp[]) >>
  `((mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V E NA EA, A),
    mm_ty A ty (mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V E NA EA)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
   ((mm_gr B (Fm'0,Fm'1,Fm'2,Fm'3,Fm'4,Fm'5) V' E' NA' EA', B),
    mm_ty B ty' (mm_gr B (Fm'0,Fm'1,Fm'2,Fm'3,Fm'4,Fm'5) V' E' NA' EA')) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by
    (conj_tac >> irule fagt_9_6_u1_aux_obj >> simp[]) >>
  `is_attr_type_graph mm_sig mm_SD I mm_TG` by simp[fagt_9_6_u1_aux_atg] >>
  `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
   (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
  fs[fagt_8_8_def, fagt_A_5_def, c1016k_cm_def] >>
  simp[fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  rpt (qpat_x_assum `is_egmor _ _ _` kall_tac) >>
  rpt (qpat_x_assum `is_attr_type_graph _ _ _ _` kall_tac) >>
  conj_tac
  >- (rpt conj_tac
      >- (simp[fagt_8_1_egmor_def, c1016k_mor_def] >> simp[mm_gr_def] >> fs[mm_ok_def] >>
          simp[PULL_EXISTS] >> rpt strip_tac >> rw[] >> metis_tac[])
      >- simp[c1016k_mor_def]
      >> simp[c1016k_mor_def, mm_gr_def, PULL_EXISTS] >> rpt strip_tac >> rw[] >> metis_tac[])
  >> simp[c1016k_mor_def, mm_ty_def, egmor_comp_def, FUN_EQ_THM] >> fs[mm_gr_def, PULL_EXISTS] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 10.16-c2: the pushout of sets of an inclusion of S0 in X along f, when f is injective outside S0 and maps the rest outside Y0 *)
Theorem fagt_10_16_c2_aux_W_spo:
  !S0 X Y0 (f : mm_el -> mm_el).
    S0 SUBSET X /\ (!a. a IN S0 ==> f a IN Y0) /\
    (!a b. a IN X /\ b IN X /\ a NOTIN S0 /\ b NOTIN S0 /\ f a = f b ==> a = b) /\
    (!a. a IN X /\ a NOTIN S0 ==> f a NOTIN Y0) ==>
    spo S0 X Y0 (\v. if v IN S0 then v else ARB) (\v. if v IN S0 then f v else ARB)
      (Y0 UNION IMAGE f X) (\v. if v IN Y0 then v else ARB) (\v. if v IN X then f v else ARB)
Proof
  rpt strip_tac >> fs[SUBSET_DEF] >>
  qmatch_goalsub_abbrev_tac `spo S0 X Y0 i1 g1 _ i2 g2` >>
  `!a. a IN S0 ==> EQC (po_rel S0 i1 g1) (INL a) (INR (f a))` by
    (rpt strip_tac >> irule EQC_R >> simp[po_rel_def, Abbr`i1`, Abbr`g1`] >> metis_tac[]) >>
  simp[spo_def] >> rpt conj_tac
  >- simp[Abbr`i2`]
  >- (simp[Abbr`g2`] >> metis_tac[])
  >- simp[Abbr`i2`]
  >- simp[Abbr`g2`]
  >- (simp[Abbr`i2`, Abbr`g2`] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >> eq_tac
  >- (Cases_on `u` >> Cases_on `v` >> fs[po_ok_def, po_val_def, Abbr`i2`, Abbr`g2`] >>
      strip_tac >> metis_tac[EQC_REFL, EQC_SYM, EQC_TRANS])
  >> `!a. a IN S0 ==> i2 (g1 a) = g2 (i1 a)` by simp[Abbr`i1`, Abbr`i2`, Abbr`g1`, Abbr`g2`] >>
  metis_tac[spo_aux_1]
QED

(* aux for 10.16-c2: the side conditions of the set pushouts on one kind of items *)
Definition c1016k_pc_def:
  c1016k_pc (f : mm_el -> mm_el) S0 X Y0 Y <=>
    S0 SUBSET X /\ (!a. a IN S0 ==> f a IN Y0) /\
    (!a b. a IN X /\ b IN X /\ a NOTIN S0 /\ b NOTIN S0 /\ f a = f b ==> a = b) /\
    (!a. a IN X /\ a NOTIN S0 ==> f a NOTIN Y0) /\ Y = Y0 UNION IMAGE f X
End

(* aux for 10.16-c2: the inclusions and images given by c1016k_pc *)
Theorem fagt_10_16_c2_aux_W_pc:
  !f S0 X Y0 Y. c1016k_pc f S0 X Y0 Y ==>
    S0 SUBSET X /\ Y0 SUBSET Y /\ (!a. a IN S0 ==> f a IN Y0) /\ (!a. a IN X ==> f a IN Y)
Proof
  rw[c1016k_pc_def] >> simp[]
QED

(* aux for 10.16-c2: c1016k_cm restricts to subsets *)
Theorem fagt_10_16_c2_aux_W_cmsub:
  !Fp typ Fa tya f dv V E NA EA V1 E1 NA1 EA1.
    c1016k_cm Fp typ Fa tya f dv V1 E1 NA1 EA1 /\
    V SUBSET V1 /\ E SUBSET E1 /\ NA SUBSET NA1 /\ EA SUBSET EA1 ==>
    c1016k_cm Fp typ Fa tya f dv V E NA EA
Proof
  rpt gen_tac >> PairCases_on `Fp` >> PairCases_on `Fa` >>
  REWRITE_TAC[c1016k_cm_def, SUBSET_DEF] >> strip_tac >> rpt conj_tac >> rpt strip_tac >>
  res_tac >> res_tac
QED

(* aux for 10.16-c2: the componentwise pushout of an inclusion of mm_gr graphs along c1016k_mor *)
Theorem fagt_10_16_c2_aux_W_apo:
  !Fp typ Fa tya f dv V E NA EA V1 E1 NA1 EA1 V2 E2 NA2 EA2 V3 E3 NA3 EA3.
    mm_ok mm_T Fp typ V1 E1 NA1 EA1 /\ mm_ok mm_D Fa tya V2 E2 NA2 EA2 /\
    c1016k_cm Fp typ Fa tya f dv V1 E1 NA1 EA1 /\
    c1016k_pc f V V1 V2 V3 /\ c1016k_pc f E E1 E2 E3 /\
    c1016k_pc f NA NA1 NA2 NA3 /\ c1016k_pc f EA EA1 EA2 EA3 ==>
    apo (mm_gr mm_T Fp V E NA EA, mm_T) (mm_gr mm_T Fp V1 E1 NA1 EA1, mm_T)
        (mm_gr mm_D Fa V2 E2 NA2 EA2, mm_D)
        (mm_inc mm_T (mm_gr mm_T Fp V E NA EA))
        (c1016k_mor mm_T (mm_gr mm_T Fp V E NA EA) f dv)
        (mm_gr mm_D Fa V3 E3 NA3 EA3, mm_D)
        (mm_inc mm_D (mm_gr mm_D Fa V2 E2 NA2 EA2))
        (c1016k_mor mm_T (mm_gr mm_T Fp V1 E1 NA1 EA1) f dv)
Proof
  rpt gen_tac >> PairCases_on `Fp` >> PairCases_on `Fa` >> strip_tac >>
  `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
   (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
  `!S0 X Y0 Y. c1016k_pc f S0 X Y0 Y ==>
     spo S0 X Y0 (\v. if v IN S0 then v else ARB) (\v. if v IN S0 then f v else ARB)
      Y (\v. if v IN Y0 then v else ARB) (\v. if v IN X then f v else ARB)` by
    (rw[c1016k_pc_def] >> irule fagt_10_16_c2_aux_W_spo >> simp[]) >>
  `(!e. e IN E1 ==> mm_fn Fp0 e IN V1 /\ mm_fn Fp1 e IN V1) /\
   (!e. e IN NA1 ==> mm_fn Fp2 e IN V1 /\ mm_fn Fp3 e IN BIGUNION (IMAGE mm_T.carrier mm_SD)) /\
   (!e. e IN EA1 ==> mm_fn Fp4 e IN E1 /\ mm_fn Fp5 e IN BIGUNION (IMAGE mm_T.carrier mm_SD))` by
    (qpat_x_assum `mm_ok mm_T _ _ _ _ _ _` mp_tac >> rpt (qpat_x_assum `mm_ok _ _ _ _ _ _ _` kall_tac) >>
     simp[mm_ok_def, PULL_EXISTS] >> metis_tac[]) >>
  `(!e. e IN E2 ==> mm_fn Fa0 e IN V2 /\ mm_fn Fa1 e IN V2) /\
   (!e. e IN NA2 ==> mm_fn Fa2 e IN V2 /\ mm_fn Fa3 e IN BIGUNION (IMAGE mm_D.carrier mm_SD)) /\
   (!e. e IN EA2 ==> mm_fn Fa4 e IN E2 /\ mm_fn Fa5 e IN BIGUNION (IMAGE mm_D.carrier mm_SD))` by
    (qpat_x_assum `mm_ok mm_D _ _ _ _ _ _` mp_tac >> rpt (qpat_x_assum `mm_ok _ _ _ _ _ _ _` kall_tac) >>
     simp[mm_ok_def, PULL_EXISTS] >> metis_tac[]) >>
  rpt (qpat_x_assum `mm_ok _ _ _ _ _ _ _` kall_tac) >>
  PURE_REWRITE_TAC[apo_def, mm_inc_def, c1016k_mor_def, pairTheory.FST, pairTheory.SND,
                   egmor_id_def, fagt_9_15_c1_aux_gr] >>
  PURE_REWRITE_TAC[fagt_9_15_c1_aux_gr] >>
  qabbrev_tac `UT = BIGUNION (IMAGE mm_T.carrier mm_SD)` >>
  qabbrev_tac `UD = BIGUNION (IMAGE mm_D.carrier mm_SD)` >>
  simp_tac (srw_ss()) [fagt_9_15_c1_aux_gr] >>
  fs[c1016k_cm_def] >>
  rpt conj_tac >> TRY (first_x_assum irule >> first_assum ACCEPT_TAC >> NO_TAC) >>
  qpat_x_assum `!S0 X Y0 Y. _` kall_tac >>
  rpt (qpat_x_assum `c1016k_pc _ _ _ _ _` kall_tac) >>
  rw[FUN_EQ_THM, fagt_9_15_c1_aux_setinv_id, fagt_9_15_c1_aux_alginv_id] >> metis_tac[]
QED

(* aux for 10.16-c2: the typed pushout of an inclusion of mm_gr graphs along c1016k_mor *)
Theorem fagt_10_16_c2_aux_W_po:
  !Fp typ Fa tya f dv V E NA EA V1 E1 NA1 EA1 V2 E2 NA2 EA2 V3 E3 NA3 EA3.
    mm_ok mm_T Fp typ V E NA EA /\ mm_ok mm_T Fp typ V1 E1 NA1 EA1 /\
    mm_ok mm_D Fa tya V2 E2 NA2 EA2 /\ mm_ok mm_D Fa tya V3 E3 NA3 EA3 /\
    is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    c1016k_cm Fp typ Fa tya f dv V1 E1 NA1 EA1 /\
    c1016k_pc f V V1 V2 V3 /\ c1016k_pc f E E1 E2 E3 /\
    c1016k_pc f NA NA1 NA2 NA3 /\ c1016k_pc f EA EA1 EA2 EA3 ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr mm_T Fp V1 E1 NA1 EA1, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp V1 E1 NA1 EA1))
      (mm_gr mm_D Fa V3 E3 NA3 EA3, mm_D) (mm_ty mm_D tya (mm_gr mm_D Fa V3 E3 NA3 EA3))
      (c1016k_mor mm_T (mm_gr mm_T Fp V1 E1 NA1 EA1) f dv) /\
    is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (((mm_gr mm_T Fp V E NA EA, mm_T), mm_ty mm_T typ (mm_gr mm_T Fp V E NA EA)),
       ((mm_gr mm_T Fp V1 E1 NA1 EA1, mm_T), mm_ty mm_T typ (mm_gr mm_T Fp V1 E1 NA1 EA1)),
       ((mm_gr mm_D Fa V2 E2 NA2 EA2, mm_D), mm_ty mm_D tya (mm_gr mm_D Fa V2 E2 NA2 EA2)),
       ((mm_gr mm_D Fa V3 E3 NA3 EA3, mm_D), mm_ty mm_D tya (mm_gr mm_D Fa V3 E3 NA3 EA3)))
      ((((mm_gr mm_T Fp V E NA EA, mm_T), mm_ty mm_T typ (mm_gr mm_T Fp V E NA EA)),
        (mm_inc mm_T (mm_gr mm_T Fp V E NA EA),
         ((mm_gr mm_T Fp V1 E1 NA1 EA1, mm_T), mm_ty mm_T typ (mm_gr mm_T Fp V1 E1 NA1 EA1)))),
       (((mm_gr mm_T Fp V E NA EA, mm_T), mm_ty mm_T typ (mm_gr mm_T Fp V E NA EA)),
        (c1016k_mor mm_T (mm_gr mm_T Fp V E NA EA) f dv,
         ((mm_gr mm_D Fa V2 E2 NA2 EA2, mm_D), mm_ty mm_D tya (mm_gr mm_D Fa V2 E2 NA2 EA2)))))
      ((((mm_gr mm_D Fa V2 E2 NA2 EA2, mm_D), mm_ty mm_D tya (mm_gr mm_D Fa V2 E2 NA2 EA2)),
        (mm_inc mm_D (mm_gr mm_D Fa V2 E2 NA2 EA2),
         ((mm_gr mm_D Fa V3 E3 NA3 EA3, mm_D), mm_ty mm_D tya (mm_gr mm_D Fa V3 E3 NA3 EA3)))),
       (((mm_gr mm_T Fp V1 E1 NA1 EA1, mm_T), mm_ty mm_T typ (mm_gr mm_T Fp V1 E1 NA1 EA1)),
        (c1016k_mor mm_T (mm_gr mm_T Fp V1 E1 NA1 EA1) f dv,
         ((mm_gr mm_D Fa V3 E3 NA3 EA3, mm_D), mm_ty mm_D tya (mm_gr mm_D Fa V3 E3 NA3 EA3)))))
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg mm_sig mm_T /\ is_alg mm_sig mm_D` by simp[fagt_9_6_u1_aux_alg] >>
  `!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (mm_T.carrier s1) (mm_T.carrier s2)` by
    simp[fagt_9_6_u1_aux_disj] >>
  `!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (mm_D.carrier s1) (mm_D.carrier s2)` by
    simp[fagt_9_6_u1_aux_disj] >>
  imp_res_tac fagt_10_16_c2_aux_W_pc >>
  `c1016k_cm Fp typ Fa tya f dv V E NA EA` by
    (irule fagt_10_16_c2_aux_W_cmsub >> metis_tac[]) >>
  `apo (mm_gr mm_T Fp V E NA EA, mm_T) (mm_gr mm_T Fp V1 E1 NA1 EA1, mm_T)
        (mm_gr mm_D Fa V2 E2 NA2 EA2, mm_D)
        (mm_inc mm_T (mm_gr mm_T Fp V E NA EA))
        (c1016k_mor mm_T (mm_gr mm_T Fp V E NA EA) f dv)
        (mm_gr mm_D Fa V3 E3 NA3 EA3, mm_D)
        (mm_inc mm_D (mm_gr mm_D Fa V2 E2 NA2 EA2))
        (c1016k_mor mm_T (mm_gr mm_T Fp V1 E1 NA1 EA1) f dv)` by
    (irule fagt_10_16_c2_aux_W_apo >> metis_tac[]) >>
  qmatch_goalsub_abbrev_tac `is_typed_attr_gmor _ _ _ _ (g1,_) t1 (g3,_) t3 m1` >>
  qmatch_goalsub_abbrev_tac `is_pushout _ (((g0,_),t0),_,((g2,_),t2),_) ((_,(i0,_)),(_,(m0,_))) ((_,(i2,_)),_)` >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG (g1,mm_T) t1 (g3,mm_D) t3 m1` by
    (unabbrev_all_tac >> irule fagt_10_16_c2_aux_W_mor >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG (g0,mm_T) t0 (g2,mm_D) t2 m0` by
    (unabbrev_all_tac >> irule fagt_10_16_c2_aux_W_mor >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_M_typed_mor mm_sig mm_SD I mm_TG (g0,mm_T) t0 (g1,mm_T) t1 i0` by
    (unabbrev_all_tac >> irule (cj 1 (SIMP_RULE bool_ss [FORALL_AND_THM, IMP_CONJ_THM] fagt_9_6_u1_aux_incl)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_M_typed_mor mm_sig mm_SD I mm_TG (g2,mm_D) t2 (g3,mm_D) t3 i2` by
    (unabbrev_all_tac >> irule (cj 1 (SIMP_RULE bool_ss [FORALL_AND_THM, IMP_CONJ_THM] fagt_9_6_u1_aux_incl)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[] >> irule (cj 2 fagt_8_12_aux_typed) >>
  fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def]
QED

(* aux for 10.16-c2: the typed attributed graph over D with the given items, maps and types *)
Definition c1016k_ob_def:
  c1016k_ob Fa ty V E NA EA =
    ((mm_gr mm_D Fa V E NA EA, mm_D), mm_ty mm_D ty (mm_gr mm_D Fa V E NA EA))
End

(* aux for 10.16-c2: a direct step on concrete graphs over D by a production made of mm_gr graphs: G = D + deleted items, H = D + new items, matched by f *)
Theorem fagt_10_16_c2_aux_W_step:
  !Fp typ Fa tya f dv VK EK NK AK VL EGL NL AL VR ER NR AR VD ED ND AD VG EG NG AG VH EH NH AH.
    (mm_T, (mm_gr mm_T Fp VL EGL NL AL, mm_ty mm_T typ (mm_gr mm_T Fp VL EGL NL AL)),
           (mm_gr mm_T Fp VK EK NK AK, mm_ty mm_T typ (mm_gr mm_T Fp VK EK NK AK)),
           (mm_gr mm_T Fp VR ER NR AR, mm_ty mm_T typ (mm_gr mm_T Fp VR ER NR AR)),
           mm_inc mm_T (mm_gr mm_T Fp VK EK NK AK), mm_inc mm_T (mm_gr mm_T Fp VK EK NK AK)) IN mm_P /\
    mm_ok mm_T Fp typ VK EK NK AK /\ mm_ok mm_T Fp typ VL EGL NL AL /\ mm_ok mm_T Fp typ VR ER NR AR /\
    mm_ok mm_D Fa tya VD ED ND AD /\ mm_ok mm_D Fa tya VG EG NG AG /\ mm_ok mm_D Fa tya VH EH NH AH /\
    is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    c1016k_cm Fp typ Fa tya f dv VL EGL NL AL /\ c1016k_cm Fp typ Fa tya f dv VR ER NR AR /\
    c1016k_pc f VK VL VD VG /\ c1016k_pc f EK EGL ED EG /\
    c1016k_pc f NK NL ND NG /\ c1016k_pc f AK AL AD AG /\
    c1016k_pc f VK VR VD VH /\ c1016k_pc f EK ER ED EH /\
    c1016k_pc f NK NR ND NH /\ c1016k_pc f AK AR AD AH ==>
    attr_gt_direct mm_sig mm_SD I mm_TG mm_P
      (c1016k_ob Fa tya VG EG NG AG) (c1016k_ob Fa tya VH EH NH AH)
Proof
  rpt strip_tac >> simp[attr_gt_direct_def] >>
  goal_assum (first_assum o mp_then Any mp_tac) >>
  `is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
      (mm_gr mm_T Fp VL EGL NL AL, mm_ty mm_T typ (mm_gr mm_T Fp VL EGL NL AL))
      (mm_gr mm_T Fp VK EK NK AK, mm_ty mm_T typ (mm_gr mm_T Fp VK EK NK AK))
      (mm_gr mm_T Fp VR ER NR AR, mm_ty mm_T typ (mm_gr mm_T Fp VR ER NR AR))
      (mm_inc mm_T (mm_gr mm_T Fp VK EK NK AK)) (mm_inc mm_T (mm_gr mm_T Fp VK EK NK AK))` by
    (imp_res_tac fagt_10_16_c2_aux_W_pc >> irule fagt_9_6_u1_aux_prod >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  simp[fagt_9_2_def, c1016k_ob_def] >>
  qspecl_then [`Fp`,`typ`,`Fa`,`tya`,`f`,`dv`,`VK`,`EK`,`NK`,`AK`,`VL`,`EGL`,`NL`,`AL`,
               `VD`,`ED`,`ND`,`AD`,`VG`,`EG`,`NG`,`AG`] mp_tac fagt_10_16_c2_aux_W_po >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qspecl_then [`Fp`,`typ`,`Fa`,`tya`,`f`,`dv`,`VK`,`EK`,`NK`,`AK`,`VR`,`ER`,`NR`,`AR`,
               `VD`,`ED`,`ND`,`AD`,`VH`,`EH`,`NH`,`AH`] mp_tac fagt_10_16_c2_aux_W_po >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rpt (goal_assum (first_assum o mp_then Any mp_tac)) >>
  fs[fagt_4_11_c8_aux_hom, fagt_8_7_mor_def]
QED

(* aux for 10.16-c2: two graphs over D with the same items, whose maps and types agree on them, are isomorphic *)
Theorem fagt_10_16_c2_aux_W_iso:
  !Fa tya Fb tyb V E NA EA.
    mm_ok mm_D Fa tya V E NA EA /\ mm_ok mm_D Fb tyb V E NA EA /\
    c1016k_cm Fa tya Fb tyb I I V E NA EA ==>
    ?i. iso (AGraphs_ATG mm_sig mm_SD I mm_TG)
          (c1016k_ob Fa tya V E NA EA) (c1016k_ob Fb tyb V E NA EA) i
Proof
  rpt strip_tac >>
  `is_alg mm_sig mm_D` by simp[fagt_9_6_u1_aux_alg] >>
  `!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (mm_D.carrier s1) (mm_D.carrier s2)` by
    simp[fagt_9_6_u1_aux_disj] >>
  `is_hom mm_sig mm_D mm_D (\s x. if x IN mm_D.carrier s then I x else ARB)` by
    simp[fagt_B_11_c1_aux_7] >>
  `c1016k_cm Fb tyb Fa tya I I V E NA EA` by
    (PairCases_on `Fa` >> PairCases_on `Fb` >> fs[c1016k_cm_def]) >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr mm_D Fa V E NA EA, mm_D) (mm_ty mm_D tya (mm_gr mm_D Fa V E NA EA))
      (mm_gr mm_D Fb V E NA EA, mm_D) (mm_ty mm_D tyb (mm_gr mm_D Fb V E NA EA))
      (c1016k_mor mm_D (mm_gr mm_D Fa V E NA EA) I I) /\
   is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr mm_D Fb V E NA EA, mm_D) (mm_ty mm_D tyb (mm_gr mm_D Fb V E NA EA))
      (mm_gr mm_D Fa V E NA EA, mm_D) (mm_ty mm_D tya (mm_gr mm_D Fa V E NA EA))
      (c1016k_mor mm_D (mm_gr mm_D Fb V E NA EA) I I)` by
    (conj_tac >> irule fagt_10_16_c2_aux_W_mor >> simp[]) >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `((mm_gr mm_D Fa V E NA EA, mm_D), mm_ty mm_D tya (mm_gr mm_D Fa V E NA EA)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
   ((mm_gr mm_D Fb V E NA EA, mm_D), mm_ty mm_D tyb (mm_gr mm_D Fb V E NA EA)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by
    (conj_tac >> irule fagt_9_6_u1_aux_obj >> simp[]) >>
  REWRITE_TAC[fagt_A_9_def, c1016k_ob_def] >>
  qexists_tac `(((mm_gr mm_D Fa V E NA EA, mm_D), mm_ty mm_D tya (mm_gr mm_D Fa V E NA EA)),
     (c1016k_mor mm_D (mm_gr mm_D Fa V E NA EA) I I,
      ((mm_gr mm_D Fb V E NA EA, mm_D), mm_ty mm_D tyb (mm_gr mm_D Fb V E NA EA))))` >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[fagt_4_11_c8_aux_hom] >>
  qexists_tac `(((mm_gr mm_D Fb V E NA EA, mm_D), mm_ty mm_D tyb (mm_gr mm_D Fb V E NA EA)),
     (c1016k_mor mm_D (mm_gr mm_D Fb V E NA EA) I I,
      ((mm_gr mm_D Fa V E NA EA, mm_D), mm_ty mm_D tya (mm_gr mm_D Fa V E NA EA))))` >>
  conj_tac >- simp[fagt_4_11_c8_aux_hom] >>
  rpt (pop_assum kall_tac) >>
  PairCases_on `Fa` >> PairCases_on `Fb` >>
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, c1016k_mor_def, egmor_comp_def, egmor_id_def,
       egmor_component_equality, FUN_EQ_THM] >>
  simp[mm_gr_def] >> rw[] >> metis_tac[]
QED

(* aux for 10.16-c2: the maps of W with the attribute edges 26, 27, 28 for noOfPars = 0, 1, 2 *)
Definition c1016k_F_def:
  c1016k_F =
    (FST c1016_WF, FST (SND c1016_WF),
     FST (SND (SND c1016_WF)) ++ [(MM_it 26,MM_it 1); (MM_it 27,MM_it 1); (MM_it 28,MM_it 1)],
     FST (SND (SND (SND c1016_WF))) ++
       [(MM_it 26,MM_val (V_nat 0)); (MM_it 27,MM_val (V_nat 1)); (MM_it 28,MM_val (V_nat 2))],
     FST (SND (SND (SND (SND c1016_WF)))), SND (SND (SND (SND (SND c1016_WF)))))
End

(* aux for 10.16-c2: the types of W with the three further noOfPars edges *)
Definition c1016k_ty_def:
  c1016k_ty = c1016_Wty ++
    [(MM_it 26,MM_ena T_noOfPars); (MM_it 27,MM_ena T_noOfPars); (MM_it 28,MM_ena T_noOfPars)]
End

(* aux for 10.16-c2: unfolding for the side conditions of the steps *)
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

(* aux for 10.16-c2: graph 0 of the derivation of W is a typed attributed graph over D *)
Theorem fagt_10_16_c2_aux_W_ok0:
  mm_ok mm_D c1016k_F c1016k_ty
    {}
    {}
    {}
    {}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: graph 1 of the derivation of W is a typed attributed graph over D *)
Theorem fagt_10_16_c2_aux_W_ok1:
  mm_ok mm_D c1016k_F c1016k_ty
    {MM_it 1}
    {}
    {MM_it 13; MM_it 26}
    {}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: graph 2 of the derivation of W is a typed attributed graph over D *)
Theorem fagt_10_16_c2_aux_W_ok2:
  mm_ok mm_D c1016k_F c1016k_ty
    {MM_it 1; MM_it 2}
    {}
    {MM_it 13; MM_it 15; MM_it 26}
    {}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: graph 3 of the derivation of W is a typed attributed graph over D *)
Theorem fagt_10_16_c2_aux_W_ok3:
  mm_ok mm_D c1016k_F c1016k_ty
    {MM_it 1; MM_it 2; MM_it 3}
    {}
    {MM_it 13; MM_it 15; MM_it 16; MM_it 26}
    {}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: graph 4 of the derivation of W is a typed attributed graph over D *)
Theorem fagt_10_16_c2_aux_W_ok4:
  mm_ok mm_D c1016k_F c1016k_ty
    {MM_it 1; MM_it 2; MM_it 3}
    {}
    {MM_it 13; MM_it 15; MM_it 16}
    {}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: graph 5 of the derivation of W is a typed attributed graph over D *)
Theorem fagt_10_16_c2_aux_W_ok5:
  mm_ok mm_D c1016k_F c1016k_ty
    {MM_it 1; MM_it 2; MM_it 3; MM_it 4}
    {MM_it 7; MM_it 10}
    {MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 20; MM_it 27}
    {MM_it 23}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: graph 6 of the derivation of W is a typed attributed graph over D *)
Theorem fagt_10_16_c2_aux_W_ok6:
  mm_ok mm_D c1016k_F c1016k_ty
    {MM_it 1; MM_it 2; MM_it 3; MM_it 4}
    {MM_it 7; MM_it 10}
    {MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 20}
    {MM_it 23}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: graph 7 of the derivation of W is a typed attributed graph over D *)
Theorem fagt_10_16_c2_aux_W_ok7:
  mm_ok mm_D c1016k_F c1016k_ty
    {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5}
    {MM_it 7; MM_it 8; MM_it 10; MM_it 11}
    {MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 20; MM_it 21; MM_it 28}
    {MM_it 23; MM_it 24}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: graph 8 of the derivation of W is a typed attributed graph over D *)
Theorem fagt_10_16_c2_aux_W_ok8:
  mm_ok mm_D c1016k_F c1016k_ty
    {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5}
    {MM_it 7; MM_it 8; MM_it 10; MM_it 11}
    {MM_it 13; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 20; MM_it 21}
    {MM_it 23; MM_it 24}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: graph 9 of the derivation of W is a typed attributed graph over D *)
Theorem fagt_10_16_c2_aux_W_ok9:
  mm_ok mm_D c1016k_F c1016k_ty
    {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6}
    {MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12}
    {MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19; MM_it 20; MM_it 21; MM_it 22}
    {MM_it 23; MM_it 24; MM_it 25}
Proof
  simp c1016k_ss
QED

(* aux for 10.16-c2: the graphs of the three productions are typed attributed graphs *)
Theorem fagt_10_16_c2_aux_W_okP:
  mm_ok mm_T mm_addMethod_F mm_addMethod_typ {} {} {} {} /\
  mm_ok mm_T mm_addMethod_F mm_addMethod_typ {MM_it 1} {} {MM_it 2; MM_it 3} {} /\
  mm_ok mm_T mm_addClass_F mm_addClass_typ {} {} {} {} /\
  mm_ok mm_T mm_addClass_F mm_addClass_typ {MM_it 1} {} {MM_it 2} {} /\
  mm_ok mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {} {} /\
  mm_ok mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {MM_it 4} {} /\
  mm_ok mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}
Proof
  rpt conj_tac >> simp c1016k_ss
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
