Theory agraph9_28c2a

Ancestors agraph9_28c1a agraph9_15c1 agraph10_4c3c agraph10_4c3a agraph9_6u1 agraph9_6u1a agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c10 agraph4_11c10b algB_11c1 algB_8 graph2_2b graph2_2 catA_1 pred_set relation

(* aux for 9.28-c2: inclusions of mm_gr graphs over c928_T *)
Definition c928_inc_def:
  c928_inc Fm ty V E NA EA V' E' NA' EA' =
    (c1043_ob c928_T Fm ty V E NA EA,
     (c1043_mor c928_T (mm_gr c928_T Fm V E NA EA) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x),
      c1043_ob c928_T Fm ty V' E' NA' EA'))
End

(* aux for 9.28-c2: the intersection of two subgraphs over c928_T is their pullback *)
Theorem fagt_9_28_c2_aux_pb:
  !Fm ty V E NA EA V1 E1 NA1 EA1 V2 E2 NA2 EA2 V0 E0 NA0 EA0.
    mm_ok c928_T Fm ty V E NA EA /\ mm_ok c928_T Fm ty V1 E1 NA1 EA1 /\
    mm_ok c928_T Fm ty V2 E2 NA2 EA2 /\ mm_ok c928_T Fm ty V0 E0 NA0 EA0 /\
    V1 SUBSET V /\ E1 SUBSET E /\ NA1 SUBSET NA /\ EA1 SUBSET EA /\
    V2 SUBSET V /\ E2 SUBSET E /\ NA2 SUBSET NA /\ EA2 SUBSET EA /\
    V0 = V1 INTER V2 /\ E0 = E1 INTER E2 /\ NA0 = NA1 INTER NA2 /\ EA0 = EA1 INTER EA2 ==>
    is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (c1043_ob c928_T Fm ty V0 E0 NA0 EA0, c1043_ob c928_T Fm ty V1 E1 NA1 EA1,
       c1043_ob c928_T Fm ty V2 E2 NA2 EA2, c1043_ob c928_T Fm ty V E NA EA)
      (c928_inc Fm ty V2 E2 NA2 EA2 V E NA EA, c928_inc Fm ty V1 E1 NA1 EA1 V E NA EA)
      (c928_inc Fm ty V0 E0 NA0 EA0 V1 E1 NA1 EA1, c928_inc Fm ty V0 E0 NA0 EA0 V2 E2 NA2 EA2)
Proof
  rpt gen_tac >> strip_tac >>
  `?sG tG sNA tNA sEA tEA. Fm = (sG,tG,sNA,tNA,sEA,tEA)` by metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `is_alg mm_sig c928_T` by simp[fagt_9_28_c1_aux_alg] >>
  `is_hom mm_sig c928_T c928_T (\s x. if x IN c928_T.carrier s then x else ARB)` by
    simp[fagt_B_11_c1_aux_7] >>
  `V1 INTER V2 SUBSET V1 /\ E1 INTER E2 SUBSET E1 /\ NA1 INTER NA2 SUBSET NA1 /\
   EA1 INTER EA2 SUBSET EA1 /\ V1 INTER V2 SUBSET V2 /\ E1 INTER E2 SUBSET E2 /\
   NA1 INTER NA2 SUBSET NA2 /\ EA1 INTER EA2 SUBSET EA2` by simp[INTER_SUBSET] >>
  `!V E NA EA V' E' NA' EA'.
     mm_ok c928_T (sG,tG,sNA,tNA,sEA,tEA) ty V E NA EA /\
     mm_ok c928_T (sG,tG,sNA,tNA,sEA,tEA) ty V' E' NA' EA' /\
     V SUBSET V' /\ E SUBSET E' /\ NA SUBSET NA' /\ EA SUBSET EA' ==>
     is_typed_attr_gmor mm_sig mm_SD I mm_TG
       (mm_gr c928_T (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, c928_T)
       (mm_ty c928_T ty (mm_gr c928_T (sG,tG,sNA,tNA,sEA,tEA) V E NA EA))
       (mm_gr c928_T (sG,tG,sNA,tNA,sEA,tEA) V' E' NA' EA', c928_T)
       (mm_ty c928_T ty (mm_gr c928_T (sG,tG,sNA,tNA,sEA,tEA) V' E' NA' EA'))
       (c1043_mor c928_T (mm_gr c928_T (sG,tG,sNA,tNA,sEA,tEA) V E NA EA)
          (\v. v) (\e. e) (\e. e) (\e. e) (\x. x))` by
    (rpt strip_tac >> irule fagt_10_4_c3_aux_mor >>
     simp[fagt_9_28_c1_aux_alg] >> fs[SUBSET_DEF, mm_ok_def]) >>
  REWRITE_TAC[c928_inc_def, c1043_ob_def] >>
  `!V E NA EA V' E' NA' EA'.
     mm_ok c928_T (sG,tG,sNA,tNA,sEA,tEA) ty V E NA EA /\
     mm_ok c928_T (sG,tG,sNA,tNA,sEA,tEA) ty V' E' NA' EA' /\
     V SUBSET V' /\ E SUBSET E' /\ NA SUBSET NA' /\ EA SUBSET EA' ==>
     c1043_mor c928_T (mm_gr c928_T (sG,tG,sNA,tNA,sEA,tEA) V E NA EA)
       (\v. v) (\e. e) (\e. e) (\e. e) (\x. x) IN
     (AGraphs mm_sig mm_SD).hom (mm_gr c928_T (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, c928_T)
       (mm_gr c928_T (sG,tG,sNA,tNA,sEA,tEA) V' E' NA' EA', c928_T)` by
    (rpt strip_tac >> first_x_assum drule_all >> simp[fagt_8_7_mor_def]) >>
  `!X Y Z. X SUBSET Z /\ Y SUBSET Z ==>
     is_pullback Sets (X INTER Y, X, Y, Z)
      ((\x. if x IN Y then x else ARB), (\x. if x IN X then x else ARB))
      ((\x. if x IN X INTER Y then x else ARB), (\x. if x IN X INTER Y then x else ARB))` by
    metis_tac[fagt_10_4_c3_aux_spb] >>
  `!(U : mm_el set). is_pullback Sets (U, U, U, U)
      ((\x. if x IN U then x else ARB), (\x. if x IN U then x else ARB))
      ((\x. if x IN U then x else ARB), (\x. if x IN U then x else ARB))` by
    (gen_tac >> qspecl_then [`U`,`U`,`U`] mp_tac fagt_10_4_c3_aux_spb >> simp[]) >>
  irule fagt_4_11_c10_aux_36 >>
  rpt conj_tac >> TRY (first_assum irule >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC >> NO_TAC) >>
  irule fagt_4_11_c10_aux_57 >>
  rpt conj_tac >>
  TRY (first_assum irule >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC >> NO_TAC) >>
  TRY (simp[fagt_8_6_def, egmor_comp_def, c1043_mor_def, mm_gr_def, FUN_EQ_THM] >>
       rw[] >> fs[] >> NO_TAC) >>
  SIMP_TAC (srw_ss()) [c1043_mor_def, mm_gr_def] >>
  TRY (irule fagt_10_4_c3_aux_spb2 >> ASM_REWRITE_TAC[] >> NO_TAC) >>
  first_assum (qspec_then `BIGUNION (IMAGE c928_T.carrier mm_SD)` mp_tac) >>
  SIMP_TAC (srw_ss()) []
QED

(* aux for 9.28-c2: the componentwise pushout over any two data algebras At, Aa *)
Theorem fagt_9_28_c2_aux_apo:
  !(At : (mm_el, dsig_op, mm_el) alg) (Aa : (mm_el, dsig_op, mm_el) alg) sGp tGp sNAp tNAp sEAp tEAp typ VK EK NAK EAK VR ER NAR EAR
     sGa tGa sNAa tNAa sEAa tEAa tya V E NA EA
     sGh tGh sNAh tNAh sEAh tEAh VH EH NAH EAH fV fE fNA fEA dv.
    is_alg mm_sig At /\ is_alg mm_sig Aa /\ mm_ok At (sGp,tGp,sNAp,tNAp,sEAp,tEAp) typ VR ER NAR EAR /\
    VK SUBSET VR /\ EK SUBSET ER /\ NAK SUBSET NAR /\ EAK SUBSET EAR /\
    mm_ok Aa (sGa,tGa,sNAa,tNAa,sEAa,tEAa) tya V E NA EA /\
    (!x y. x IN VR /\ y IN VR /\ fV x = fV y ==> x = y) /\
    (!x y. x IN ER /\ y IN ER /\ fE x = fE y ==> x = y) /\
    (!x y. x IN NAR /\ y IN NAR /\ fNA x = fNA y ==> x = y) /\
    (!x y. x IN EAR /\ y IN EAR /\ fEA x = fEA y ==> x = y) /\
    (!x. x IN VK ==> fV x IN V) /\ (!x. x IN VR /\ x NOTIN VK ==> fV x NOTIN V) /\
    (!x. x IN EK ==> fE x IN E) /\ (!x. x IN ER /\ x NOTIN EK ==> fE x NOTIN E) /\
    (!x. x IN NAK ==> fNA x IN NA) /\ (!x. x IN NAR /\ x NOTIN NAK ==> fNA x NOTIN NA) /\
    (!x. x IN EAK ==> fEA x IN EA) /\ (!x. x IN EAR /\ x NOTIN EAK ==> fEA x NOTIN EA) /\
    VH = V UNION IMAGE fV (VR DIFF VK) /\ EH = E UNION IMAGE fE (ER DIFF EK) /\
    NAH = NA UNION IMAGE fNA (NAR DIFF NAK) /\ EAH = EA UNION IMAGE fEA (EAR DIFF EAK) /\
    (!e. e IN ER ==> mm_fn sGh (fE e) = fV (mm_fn sGp e) /\ mm_fn tGh (fE e) = fV (mm_fn tGp e)) /\
    (!e. e IN NAR ==> mm_fn sNAh (fNA e) = fV (mm_fn sNAp e) /\
                      mm_fn tNAh (fNA e) = dv (mm_fn tNAp e)) /\
    (!e. e IN EAR ==> mm_fn sEAh (fEA e) = fE (mm_fn sEAp e) /\
                      mm_fn tEAh (fEA e) = dv (mm_fn tEAp e)) /\
    (!e. e IN E ==> mm_fn sGh e = mm_fn sGa e /\ mm_fn tGh e = mm_fn tGa e) /\
    (!e. e IN NA ==> mm_fn sNAh e = mm_fn sNAa e /\ mm_fn tNAh e = mm_fn tNAa e) /\
    (!e. e IN EA ==> mm_fn sEAh e = mm_fn sEAa e /\ mm_fn tEAh e = mm_fn tEAa e) ==>
    apo (mm_gr At (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK, At)
        (mm_gr At (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR ER NAR EAR, At)
        (mm_gr Aa (sGa,tGa,sNAa,tNAa,sEAa,tEAa) V E NA EA, Aa)
        (mm_inc At (mm_gr At (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK))
        (c1043_mor At (mm_gr At (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK) fV fE fNA fEA dv)
        (mm_gr Aa (sGh,tGh,sNAh,tNAh,sEAh,tEAh) VH EH NAH EAH, Aa)
        (c1043_mor Aa (mm_gr Aa (sGa,tGa,sNAa,tNAa,sEAa,tEAa) V E NA EA)
           (\v. v) (\e. e) (\e. e) (\e. e) (\x. x))
        (c1043_mor At (mm_gr At (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR ER NAR EAR) fV fE fNA fEA dv)
Proof
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
   (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
  `spo VK VR V (\x. if x IN VK then x else ARB) (\x. if x IN VK then fV x else ARB)
     (V UNION IMAGE fV (VR DIFF VK)) (\c. if c IN V then c else ARB)
     (\b. if b IN VR then fV b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `spo EK ER E (\x. if x IN EK then x else ARB) (\x. if x IN EK then fE x else ARB)
     (E UNION IMAGE fE (ER DIFF EK)) (\c. if c IN E then c else ARB)
     (\b. if b IN ER then fE b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `spo NAK NAR NA (\x. if x IN NAK then x else ARB) (\x. if x IN NAK then fNA x else ARB)
     (NA UNION IMAGE fNA (NAR DIFF NAK)) (\c. if c IN NA then c else ARB)
     (\b. if b IN NAR then fNA b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `spo EAK EAR EA (\x. if x IN EAK then x else ARB) (\x. if x IN EAK then fEA x else ARB)
     (EA UNION IMAGE fEA (EAR DIFF EAK)) (\c. if c IN EA then c else ARB)
     (\b. if b IN EAR then fEA b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `(!e. e IN ER ==> mm_fn sGp e IN VR /\ mm_fn tGp e IN VR) /\
   (!e. e IN NAR ==> mm_fn sNAp e IN VR /\
                     mm_fn tNAp e IN BIGUNION (IMAGE At.carrier mm_SD)) /\
   (!e. e IN EAR ==> mm_fn sEAp e IN ER /\
                     mm_fn tEAp e IN BIGUNION (IMAGE At.carrier mm_SD))` by
    (qpat_x_assum `mm_ok At _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[mm_ok_def] >> strip_tac >>
     simp_tac std_ss [IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]) >>
  `(!e. e IN E ==> mm_fn sGa e IN V /\ mm_fn tGa e IN V) /\
   (!e. e IN NA ==> mm_fn sNAa e IN V /\
                    mm_fn tNAa e IN BIGUNION (IMAGE Aa.carrier mm_SD)) /\
   (!e. e IN EA ==> mm_fn sEAa e IN E /\
                    mm_fn tEAa e IN BIGUNION (IMAGE Aa.carrier mm_SD))` by
    (qpat_x_assum `mm_ok Aa _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[mm_ok_def] >> strip_tac >>
     simp_tac std_ss [IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]) >>
  PURE_REWRITE_TAC[apo_def, mm_inc_def, c1043_mor_def, pairTheory.FST, pairTheory.SND,
                   egmor_id_def, fagt_9_15_c1_aux_gr] >>
  qabbrev_tac `UT = BIGUNION (IMAGE At.carrier mm_SD)` >>
  qabbrev_tac `UD = BIGUNION (IMAGE Aa.carrier mm_SD)` >>
  simp_tac (srw_ss()) [fagt_9_15_c1_aux_gr] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt (qpat_x_assum `spo _ _ _ _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `mm_ok _ _ _ _ _ _ _` kall_tac) >>
  TRY (simp_tac std_ss [FUN_EQ_THM] >>
       FIRST [MATCH_ACCEPT_TAC fagt_10_4_c3_aux_inv1, MATCH_ACCEPT_TAC fagt_10_4_c3_aux_inv2]) >>
  rpt strip_tac >> IF_CASES_TAC >> metis_tac[]
QED
