Theory agraph9_28c1b

Ancestors agraph10_4c3a agraph9_19u1 agraph10_2 agraph9_15c1 agraph9_14 agraph9_12 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c8 hlr5_1 hlr4_27 hlr4_11c6 graph2_2b graph2_2 algB_16 algB_15 algB_14 algB_11c1 algB_8 graph2_3 catA_1 alist list pred_set relation

(* aux for 9.28-c1: the componentwise pushout over any data algebra B of R <- K -> D, K a subgraph of R, adding the image of R - K to D *)
Theorem fagt_9_28_c1_aux_apo:
  !(B : (mm_el, dsig_op, mm_el) alg) sGp tGp sNAp tNAp sEAp tEAp typ VK EK NAK EAK VR ER NAR EAR
     sGa tGa sNAa tNAa sEAa tEAa tya V E NA EA
     sGh tGh sNAh tNAh sEAh tEAh VH EH NAH EAH fV fE fNA fEA dv.
    mm_ok mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) typ VR ER NAR EAR /\
    VK SUBSET VR /\ EK SUBSET ER /\ NAK SUBSET NAR /\ EAK SUBSET EAR /\
    mm_ok B (sGa,tGa,sNAa,tNAa,sEAa,tEAa) tya V E NA EA /\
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
    apo (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK, mm_T)
        (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR ER NAR EAR, mm_T)
        (mm_gr B (sGa,tGa,sNAa,tNAa,sEAa,tEAa) V E NA EA, B)
        (mm_inc mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK))
        (c1043_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK) fV fE fNA fEA dv)
        (mm_gr B (sGh,tGh,sNAh,tNAh,sEAh,tEAh) VH EH NAH EAH, B)
        (c1043_mor B (mm_gr B (sGa,tGa,sNAa,tNAa,sEAa,tEAa) V E NA EA)
           (\v. v) (\e. e) (\e. e) (\e. e) (\x. x))
        (c1043_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR ER NAR EAR) fV fE fNA fEA dv)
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
                     mm_fn tNAp e IN BIGUNION (IMAGE mm_T.carrier mm_SD)) /\
   (!e. e IN EAR ==> mm_fn sEAp e IN ER /\
                     mm_fn tEAp e IN BIGUNION (IMAGE mm_T.carrier mm_SD))` by
    (qpat_x_assum `mm_ok mm_T _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[mm_ok_def] >> strip_tac >>
     simp_tac std_ss [IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]) >>
  `(!e. e IN E ==> mm_fn sGa e IN V /\ mm_fn tGa e IN V) /\
   (!e. e IN NA ==> mm_fn sNAa e IN V /\
                    mm_fn tNAa e IN BIGUNION (IMAGE B.carrier mm_SD)) /\
   (!e. e IN EA ==> mm_fn sEAa e IN E /\
                    mm_fn tEAa e IN BIGUNION (IMAGE B.carrier mm_SD))` by
    (qpat_x_assum `mm_ok B _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[mm_ok_def] >> strip_tac >>
     simp_tac std_ss [IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]) >>
  PURE_REWRITE_TAC[apo_def, mm_inc_def, c1043_mor_def, pairTheory.FST, pairTheory.SND,
                   egmor_id_def, fagt_9_15_c1_aux_gr] >>
  qabbrev_tac `UT = BIGUNION (IMAGE mm_T.carrier mm_SD)` >>
  qabbrev_tac `UD = BIGUNION (IMAGE B.carrier mm_SD)` >>
  simp_tac (srw_ss()) [fagt_9_15_c1_aux_gr] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt (qpat_x_assum `spo _ _ _ _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `mm_ok _ _ _ _ _ _ _` kall_tac) >>
  TRY (simp_tac std_ss [FUN_EQ_THM] >>
       FIRST [MATCH_ACCEPT_TAC fagt_10_4_c3_aux_inv1, MATCH_ACCEPT_TAC fagt_10_4_c3_aux_inv2]) >>
  rpt strip_tac >> IF_CASES_TAC >> metis_tac[]
QED

(* aux for 9.28-c1: a componentwise pushout along an M-morphism, with typed legs, is a pushout of AGraphs_ATG *)
Theorem fagt_9_28_c1_aux_po:
  !(SIG : ('o,'s) alg_sig) Sd zc TG (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     t0 AG1 t1 AG2 t2 AG3 t3 f g f' g'.
    is_M_typed_mor SIG Sd zc TG AG0 t0 AG1 t1 f /\
    is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 g /\
    is_typed_attr_gmor SIG Sd zc TG AG2 t2 AG3 t3 f' /\
    is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG3 t3 g' /\
    apo AG0 AG1 AG2 f g AG3 f' g' ==>
    is_pushout (AGraphs_ATG SIG Sd zc TG)
      ((AG0,t0),(AG1,t1),(AG2,t2),(AG3,t3))
      (((AG0,t0),(f,(AG1,t1))), ((AG0,t0),(g,(AG2,t2))))
      (((AG2,t2),(f',(AG3,t3))), ((AG1,t1),(g',(AG3,t3))))
Proof
  rpt strip_tac >> irule (cj 2 fagt_8_12_aux_typed) >> fs[fagt_8_7_mor_def, fagt_8_7_def] >>
  metis_tac[]
QED

(* aux for 9.28-c1: a typed attributed production over mm_TG is a production of AGraphs_ATG with ag919_M *)
Theorem fagt_9_28_c1_aux_prod:
  !Alg GL tL GK tK GR tR l r.
    is_typed_attr_production mm_sig mm_SD I mm_TG Alg (GL,tL) (GK,tK) (GR,tR) l r ==>
    is_production (AGraphs_ATG mm_sig mm_SD I mm_TG) (ag919_M mm_sig mm_SD I mm_TG)
      ((GL,Alg),tL) ((GK,Alg),tK) ((GR,Alg),tR)
      (((GK,Alg),tK),(l,((GL,Alg),tL))) (((GK,Alg),tK),(r,((GR,Alg),tR)))
Proof
  rpt strip_tac >> `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  fs[fagt_9_1_def, fagt_8_10_typed_def] >>
  simp[fagt_5_1_def, ag919_M_def, fagt_4_11_c8_aux_hom, fagt_8_10_typed_def] >>
  fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_8_def, fagt_A_5_def]
QED
