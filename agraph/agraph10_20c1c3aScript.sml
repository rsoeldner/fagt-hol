Theory agraph10_20c1c3a

Ancestors agraph10_20c1a agraph10_16c2j agraph10_16c2a agraph9_15c1 agraph9_11 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_9c2 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c8 hlr4_26c1 graph2_3 algB_11c1 catA_1b catA_1 list pred_set relation pair

(* aux for 10.20-c1: the componentwise pushout of an inclusion of mm_gr graphs along c1016k_mor, over any algebras *)
Theorem fagt_10_20_c1_aux_c3_apo:
  !A B Fp typ Fa tya f dv V E NA EA V1 E1 NA1 EA1 V2 E2 NA2 EA2 V3 E3 NA3 EA3.
    mm_ok A Fp typ V1 E1 NA1 EA1 /\ mm_ok B Fa tya V2 E2 NA2 EA2 /\
    c1016k_cm Fp typ Fa tya f dv V1 E1 NA1 EA1 /\
    c1016k_pc f V V1 V2 V3 /\ c1016k_pc f E E1 E2 E3 /\
    c1016k_pc f NA NA1 NA2 NA3 /\ c1016k_pc f EA EA1 EA2 EA3 ==>
    apo (mm_gr A Fp V E NA EA, A) (mm_gr A Fp V1 E1 NA1 EA1, A)
        (mm_gr B Fa V2 E2 NA2 EA2, B)
        (mm_inc A (mm_gr A Fp V E NA EA))
        (c1016k_mor A (mm_gr A Fp V E NA EA) f dv)
        (mm_gr B Fa V3 E3 NA3 EA3, B)
        (mm_inc B (mm_gr B Fa V2 E2 NA2 EA2))
        (c1016k_mor A (mm_gr A Fp V1 E1 NA1 EA1) f dv)
Proof
  rpt gen_tac >> PairCases_on `Fp` >> PairCases_on `Fa` >> strip_tac >>
  `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
   (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
  `!S0 X Y0 Y. c1016k_pc f S0 X Y0 Y ==>
     spo S0 X Y0 (\v. if v IN S0 then v else ARB) (\v. if v IN S0 then f v else ARB)
      Y (\v. if v IN Y0 then v else ARB) (\v. if v IN X then f v else ARB)` by
    (rw[c1016k_pc_def] >> irule fagt_10_16_c2_aux_W_spo >> simp[]) >>
  `(!e. e IN E1 ==> mm_fn Fp0 e IN V1 /\ mm_fn Fp1 e IN V1) /\
   (!e. e IN NA1 ==> mm_fn Fp2 e IN V1 /\ mm_fn Fp3 e IN BIGUNION (IMAGE A.carrier mm_SD)) /\
   (!e. e IN EA1 ==> mm_fn Fp4 e IN E1 /\ mm_fn Fp5 e IN BIGUNION (IMAGE A.carrier mm_SD))` by
    (qpat_x_assum `mm_ok A _ _ _ _ _ _` mp_tac >> rpt (qpat_x_assum `mm_ok _ _ _ _ _ _ _` kall_tac) >>
     simp[mm_ok_def, PULL_EXISTS] >> metis_tac[]) >>
  `(!e. e IN E2 ==> mm_fn Fa0 e IN V2 /\ mm_fn Fa1 e IN V2) /\
   (!e. e IN NA2 ==> mm_fn Fa2 e IN V2 /\ mm_fn Fa3 e IN BIGUNION (IMAGE B.carrier mm_SD)) /\
   (!e. e IN EA2 ==> mm_fn Fa4 e IN E2 /\ mm_fn Fa5 e IN BIGUNION (IMAGE B.carrier mm_SD))` by
    (qpat_x_assum `mm_ok B _ _ _ _ _ _` mp_tac >> rpt (qpat_x_assum `mm_ok _ _ _ _ _ _ _` kall_tac) >>
     simp[mm_ok_def, PULL_EXISTS] >> metis_tac[]) >>
  rpt (qpat_x_assum `mm_ok _ _ _ _ _ _ _` kall_tac) >>
  PURE_REWRITE_TAC[apo_def, mm_inc_def, c1016k_mor_def, pairTheory.FST, pairTheory.SND,
                   egmor_id_def, fagt_9_15_c1_aux_gr] >>
  PURE_REWRITE_TAC[fagt_9_15_c1_aux_gr] >>
  qabbrev_tac `UT = BIGUNION (IMAGE A.carrier mm_SD)` >>
  qabbrev_tac `UD = BIGUNION (IMAGE B.carrier mm_SD)` >>
  simp_tac (srw_ss()) [fagt_9_15_c1_aux_gr] >>
  fs[c1016k_cm_def] >>
  rpt conj_tac >> TRY (first_x_assum irule >> first_assum ACCEPT_TAC >> NO_TAC) >>
  qpat_x_assum `!S0 X Y0 Y. _` kall_tac >>
  rpt (qpat_x_assum `c1016k_pc _ _ _ _ _` kall_tac) >>
  rw[FUN_EQ_THM, fagt_9_15_c1_aux_setinv_id, fagt_9_15_c1_aux_alginv_id] >> metis_tac[]
QED

(* aux for 10.20-c1: the typed pushout of an inclusion of mm_gr graphs along c1016k_mor, over any algebras *)
Theorem fagt_10_20_c1_aux_c3_po:
  !A B Fp typ Fa tya f dv V E NA EA V1 E1 NA1 EA1 V2 E2 NA2 EA2 V3 E3 NA3 EA3.
    is_alg mm_sig A /\ is_alg mm_sig B /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (B.carrier s1) (B.carrier s2)) /\
    mm_ok A Fp typ V E NA EA /\ mm_ok A Fp typ V1 E1 NA1 EA1 /\
    mm_ok B Fa tya V2 E2 NA2 EA2 /\ mm_ok B Fa tya V3 E3 NA3 EA3 /\
    is_hom mm_sig A B (\s x. if x IN A.carrier s then dv x else ARB) /\
    c1016k_cm Fp typ Fa tya f dv V1 E1 NA1 EA1 /\
    c1016k_pc f V V1 V2 V3 /\ c1016k_pc f E E1 E2 E3 /\
    c1016k_pc f NA NA1 NA2 NA3 /\ c1016k_pc f EA EA1 EA2 EA3 ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr A Fp V1 E1 NA1 EA1, A) (mm_ty A typ (mm_gr A Fp V1 E1 NA1 EA1))
      (mm_gr B Fa V3 E3 NA3 EA3, B) (mm_ty B tya (mm_gr B Fa V3 E3 NA3 EA3))
      (c1016k_mor A (mm_gr A Fp V1 E1 NA1 EA1) f dv) /\
    is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (((mm_gr A Fp V E NA EA, A), mm_ty A typ (mm_gr A Fp V E NA EA)),
       ((mm_gr A Fp V1 E1 NA1 EA1, A), mm_ty A typ (mm_gr A Fp V1 E1 NA1 EA1)),
       ((mm_gr B Fa V2 E2 NA2 EA2, B), mm_ty B tya (mm_gr B Fa V2 E2 NA2 EA2)),
       ((mm_gr B Fa V3 E3 NA3 EA3, B), mm_ty B tya (mm_gr B Fa V3 E3 NA3 EA3)))
      ((((mm_gr A Fp V E NA EA, A), mm_ty A typ (mm_gr A Fp V E NA EA)),
        (mm_inc A (mm_gr A Fp V E NA EA),
         ((mm_gr A Fp V1 E1 NA1 EA1, A), mm_ty A typ (mm_gr A Fp V1 E1 NA1 EA1)))),
       (((mm_gr A Fp V E NA EA, A), mm_ty A typ (mm_gr A Fp V E NA EA)),
        (c1016k_mor A (mm_gr A Fp V E NA EA) f dv,
         ((mm_gr B Fa V2 E2 NA2 EA2, B), mm_ty B tya (mm_gr B Fa V2 E2 NA2 EA2)))))
      ((((mm_gr B Fa V2 E2 NA2 EA2, B), mm_ty B tya (mm_gr B Fa V2 E2 NA2 EA2)),
        (mm_inc B (mm_gr B Fa V2 E2 NA2 EA2),
         ((mm_gr B Fa V3 E3 NA3 EA3, B), mm_ty B tya (mm_gr B Fa V3 E3 NA3 EA3)))),
       (((mm_gr A Fp V1 E1 NA1 EA1, A), mm_ty A typ (mm_gr A Fp V1 E1 NA1 EA1)),
        (c1016k_mor A (mm_gr A Fp V1 E1 NA1 EA1) f dv,
         ((mm_gr B Fa V3 E3 NA3 EA3, B), mm_ty B tya (mm_gr B Fa V3 E3 NA3 EA3)))))
Proof
  rpt gen_tac >> strip_tac >>
    `!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)` by
    simp[fagt_9_6_u1_aux_disj] >>
  imp_res_tac fagt_10_16_c2_aux_W_pc >>
  `c1016k_cm Fp typ Fa tya f dv V E NA EA` by
    (irule fagt_10_16_c2_aux_W_cmsub >> metis_tac[]) >>
  `apo (mm_gr A Fp V E NA EA, A) (mm_gr A Fp V1 E1 NA1 EA1, A)
        (mm_gr B Fa V2 E2 NA2 EA2, B)
        (mm_inc A (mm_gr A Fp V E NA EA))
        (c1016k_mor A (mm_gr A Fp V E NA EA) f dv)
        (mm_gr B Fa V3 E3 NA3 EA3, B)
        (mm_inc B (mm_gr B Fa V2 E2 NA2 EA2))
        (c1016k_mor A (mm_gr A Fp V1 E1 NA1 EA1) f dv)` by
    (irule fagt_10_20_c1_aux_c3_apo >> metis_tac[]) >>
  qmatch_goalsub_abbrev_tac `is_typed_attr_gmor _ _ _ _ (g1,_) t1 (g3,_) t3 m1` >>
  qmatch_goalsub_abbrev_tac `is_pushout _ (((g0,_),t0),_,((g2,_),t2),_) ((_,(i0,_)),(_,(m0,_))) ((_,(i2,_)),_)` >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG (g1,A) t1 (g3,B) t3 m1` by
    (unabbrev_all_tac >> irule fagt_10_16_c2_aux_W_mor >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG (g0,A) t0 (g2,B) t2 m0` by
    (unabbrev_all_tac >> irule fagt_10_16_c2_aux_W_mor >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_M_typed_mor mm_sig mm_SD I mm_TG (g0,A) t0 (g1,A) t1 i0` by
    (unabbrev_all_tac >> irule (cj 1 (SIMP_RULE bool_ss [FORALL_AND_THM, IMP_CONJ_THM] fagt_9_6_u1_aux_incl)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_M_typed_mor mm_sig mm_SD I mm_TG (g2,B) t2 (g3,B) t3 i2` by
    (unabbrev_all_tac >> irule (cj 1 (SIMP_RULE bool_ss [FORALL_AND_THM, IMP_CONJ_THM] fagt_9_6_u1_aux_incl)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[] >> irule (cj 2 fagt_8_12_aux_typed) >>
  fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def]
QED

(* aux for 10.20-c1: the items of addParameter as items of checkNewParameter read backwards *)
Definition c1020_rv_def:
  c1020_rv = mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 6); (MM_it 4,MM_it 15);
                    (MM_it 5,MM_it 7); (MM_it 6,MM_it 8); (MM_it 7,MM_it 13); (MM_it 8,MM_it 11);
                    (MM_it 9,MM_it 12); (MM_it 10,MM_it 14)]
End

(* aux for 10.20-c1: the side conditions of the graphs of addParameter and checkNewParameter *)
Theorem fagt_10_20_c1_aux_c3_ok:
  mm_ok mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {} {} /\
  mm_ok mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {MM_it 4} {} /\
  mm_ok mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2; MM_it 3}
    {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10} /\
  mm_ok mm_T mm_checkNewParameter_F mm_checkNewParameter_typ
    {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10} {} /\
  mm_ok mm_T mm_checkNewParameter_F mm_checkNewParameter_typ
    {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10; MM_it 15} {} /\
  mm_ok mm_T mm_checkNewParameter_F mm_checkNewParameter_typ
    {MM_it 1; MM_it 2; MM_it 3; MM_it 6} {MM_it 4; MM_it 5; MM_it 7; MM_it 8}
    {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}
Proof
  rpt conj_tac >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms, mm_addParameter_F_def,
       mm_addParameter_typ_def, mm_checkNewParameter_F_def, mm_checkNewParameter_typ_def,
       DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: c1020_rv keeps maps, types and data *)
Theorem fagt_10_20_c1_aux_c3_cm:
  c1016k_cm mm_addParameter_F mm_addParameter_typ mm_checkNewParameter_F mm_checkNewParameter_typ
    c1020_rv (\x. x) {MM_it 1; MM_it 2} {} {MM_it 4} {} /\
  c1016k_cm mm_addParameter_F mm_addParameter_typ mm_checkNewParameter_F mm_checkNewParameter_typ
    c1020_rv (\x. x) {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6}
    {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}
Proof
  conj_tac >>
  simp[c1016k_cm_def, mm_fn_def, c1020_rv_def, mm_addParameter_F_def,
       mm_addParameter_typ_def, mm_checkNewParameter_F_def, mm_checkNewParameter_typ_def,
       DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: the item conditions of the two pushouts *)
Theorem fagt_10_20_c1_aux_c3_pc:
  c1016k_pc c1020_rv {MM_it 1; MM_it 2} {MM_it 1; MM_it 2} {MM_it 1; MM_it 2; MM_it 3}
    {MM_it 1; MM_it 2; MM_it 3} /\
  c1016k_pc c1020_rv {} {} {MM_it 4; MM_it 5} {MM_it 4; MM_it 5} /\
  c1016k_pc c1020_rv {} {MM_it 4} {MM_it 9; MM_it 10} {MM_it 9; MM_it 10; MM_it 15} /\
  c1016k_pc c1020_rv {} {} {} {} /\
  c1016k_pc c1020_rv {MM_it 1; MM_it 2} {MM_it 1; MM_it 2; MM_it 3} {MM_it 1; MM_it 2; MM_it 3}
    {MM_it 1; MM_it 2; MM_it 3; MM_it 6} /\
  c1016k_pc c1020_rv {} {MM_it 5; MM_it 6} {MM_it 4; MM_it 5}
    {MM_it 4; MM_it 5; MM_it 7; MM_it 8} /\
  c1016k_pc c1020_rv {} {MM_it 7; MM_it 8; MM_it 9} {MM_it 9; MM_it 10}
    {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} /\
  c1016k_pc c1020_rv {} {MM_it 10} {} {MM_it 14}
Proof
  rpt conj_tac >> simp[c1016k_pc_def, c1020_rv_def, mm_fn_def] >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >> gvs[] >> simp[EXTENSION] >> metis_tac[]
QED
