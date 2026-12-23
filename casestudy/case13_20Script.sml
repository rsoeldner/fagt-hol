Theory case13_20

Ancestors case13_18 case13_17 case13_16 case13_15c1 case13_14 case13_13 case13_11 case13_8 case13_1 agraph9_8 agraph8_6 agraph8_4 agraph8_1 graph2_2 catA_1 relation pred_set

(* aux for 13.20: t_L = type_G o m is a concrete clan morphism *)
Theorem fagt_13_20_aux_tL:
  !SIG Sd TG Ig A L K G m tyG.
    m IN (AGraphs SIG Sd).hom L G /\
    is_concrete_clan_morphism SIG Sd TG Ig A (FST G) (SND G) tyG ==>
    is_concrete_clan_morphism SIG Sd TG Ig A (FST L) (SND L)
      (egmor_comp (FST L) tyG (FST m))
Proof
  rpt strip_tac >>
  Cases_on `L` >> Cases_on `G` >> fs[] >>
  mp_tac (Q.SPECL [`SIG`,`Sd`,`TG`,`Ig`,`A`,`q`,`r`,`q'`,`r'`,`m`,`tyG`] fagt_13_11) >>
  simp[] >> strip_tac >> pop_assum mp_tac >> simp[] >>
  fs[fagt_13_8_concrete_def] >> metis_tac[]
QED

(* aux for 13.20: t_K = t_L o l is a concrete clan morphism *)
Theorem fagt_13_20_aux_tK:
  !SIG Sd TG Ig A L K G l m tyG.
    l IN (AGraphs SIG Sd).hom K L /\
    m IN (AGraphs SIG Sd).hom L G /\
    is_concrete_clan_morphism SIG Sd TG Ig A (FST G) (SND G) tyG ==>
    is_concrete_clan_morphism SIG Sd TG Ig A (FST K) (SND K)
      (egmor_comp (FST K) (egmor_comp (FST L) tyG (FST m)) (FST l))
Proof
  rpt strip_tac >>
  `is_concrete_clan_morphism SIG Sd TG Ig A (FST L) (SND L)
      (egmor_comp (FST L) tyG (FST m))` by metis_tac[fagt_13_20_aux_tL] >>
  metis_tac[fagt_13_20_aux_tL]
QED

(* aux for 13.20: the typing t_R of the right-hand side *)
Definition fagt_13_20_tR_def:
  fagt_13_20_tR Kg R rG tK tyR =
    <| fVG := (\x. if x IN R.VG then
                     (if x IN IMAGE rG.fVG Kg.VG
                      then tK.fVG (@x'. x' IN Kg.VG /\ rG.fVG x' = x)
                      else tyR.fVG x)
                   else ARB);
       fVD := (\x. if x IN R.VD then tyR.fVD x else ARB);
       fEG := (\x. if x IN R.EG then tyR.fEG x else ARB);
       fENA := (\x. if x IN R.ENA then tyR.fENA x else ARB);
       fEEA := (\x. if x IN R.EEA then tyR.fEEA x else ARB) |>
End

(* aux for 13.20: the concrete conditions NAC-bar *)
Definition fagt_13_20_NACbar_def:
  fagt_13_20_NACbar SIG Sd TG Ig A L tL NAC =
    {(N,DN,(nG,nD),tN) |
       ?tyN. (N,DN,(nG,nD),tyN) IN NAC /\
             is_concrete_clan_morphism SIG Sd TG Ig A N DN tN /\
             egmor_comp L tN nG = tL /\
             fagt_13_14 SIG Sd TG Ig A N DN tN tyN}
End

(* aux for 13.20: conditions of Def 13.16 in the shape Def 13.17, 13.18 use *)
Definition fagt_13_20_nacs_def:
  fagt_13_20_nacs NAC = {((N,DN),n,tN) | (N,DN,n,tN) IN NAC}
End

(* aux for 13.20: t_R o r = t_K on graph nodes *)
Theorem fagt_13_20_aux_1:
  !Kg R rG tK tyR k.
    (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
             tK.fVG x1 = tK.fVG x2) /\
    (!x. x IN Kg.VG ==> rG.fVG x IN R.VG) /\ k IN Kg.VG ==>
    (fagt_13_20_tR Kg R rG tK tyR).fVG (rG.fVG k) = tK.fVG k
Proof
  rpt strip_tac >> simp[fagt_13_20_tR_def] >>
  `?x'. rG.fVG k = rG.fVG x' /\ x' IN Kg.VG` by metis_tac[] >>
  IF_CASES_TAC >- (SELECT_ELIM_TAC >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 13.20: clans are reflexive and transitive *)
Theorem fagt_13_20_aux_2:
  !Ig a b c.
    (a IN Ig.V ==> a IN clan Ig a) /\
    (a IN clan Ig b /\ b IN clan Ig c ==> a IN clan Ig c)
Proof
  rw[fagt_13_1_clan_def] >> metis_tac[RTC_RTC]
QED

(* aux for 13.20: t_R refines type_R on graph nodes *)
Theorem fagt_13_20_aux_3:
  !SIG Sd TG Ig A Kg DK R DR rG tK tyK tyR.
    is_clan_morphism SIG Sd TG Ig A R DR tyR /\
    fagt_13_14 SIG Sd TG Ig A Kg DK tK tyK /\
    egmor_comp Kg tyR rG = tyK /\ is_egmor Kg R rG /\
    (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
             tK.fVG x1 = tK.fVG x2) ==>
    !v. v IN R.VG ==>
        (fagt_13_20_tR Kg R rG tK tyR).fVG v IN clan Ig (tyR.fVG v)
Proof
  rpt strip_tac >> Cases_on `v IN IMAGE rG.fVG Kg.VG`
  >- (fs[IN_IMAGE] >> rename1 `k IN Kg.VG` >>
      `(fagt_13_20_tR Kg R rG tK tyR).fVG (rG.fVG k) = tK.fVG k` by
        (irule fagt_13_20_aux_1 >> fs[fagt_8_1_egmor_def]) >>
      `tyK.fVG k = tyR.fVG (rG.fVG k)` by
        (qpat_x_assum `egmor_comp _ _ _ = _` (SUBST1_TAC o SYM) >>
         simp[egmor_comp_def]) >>
      fs[fagt_13_14_def] >> metis_tac[]) >>
  `(fagt_13_20_tR Kg R rG tK tyR).fVG v = tyR.fVG v` by
    (simp[fagt_13_20_tR_def] >> fs[IN_IMAGE] >> metis_tac[]) >>
  `tyR.fVG v IN Ig.V` by fs[fagt_13_8_def, fagt_13_1_def] >>
  metis_tac[fagt_13_20_aux_2]
QED

(* aux for 13.20: t_R is a clan morphism *)
Theorem fagt_13_20_aux_4:
  !SIG Sd TG Ig A Kg DK R DR rG tK tyK tyR.
    is_clan_morphism SIG Sd TG Ig A R DR tyR /\
    fagt_13_14 SIG Sd TG Ig A Kg DK tK tyK /\
    egmor_comp Kg tyR rG = tyK /\ is_egmor Kg R rG /\
    (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
             tK.fVG x1 = tK.fVG x2) ==>
    is_clan_morphism SIG Sd TG Ig A R DR (fagt_13_20_tR Kg R rG tK tyR)
Proof
  rpt strip_tac >>
  `!v. v IN R.VG ==>
       (fagt_13_20_tR Kg R rG tK tyR).fVG v IN clan Ig (tyR.fVG v)` by
    metis_tac[fagt_13_20_aux_3] >>
  qabbrev_tac `t = fagt_13_20_tR Kg R rG tK tyR` >>
  `(!x. x IN R.VD ==> t.fVD x = tyR.fVD x) /\
   (!x. x IN R.EG ==> t.fEG x = tyR.fEG x) /\
   (!x. x IN R.ENA ==> t.fENA x = tyR.fENA x) /\
   (!x. x IN R.EEA ==> t.fEEA x = tyR.fEEA x)` by
    simp[Abbr `t`, fagt_13_20_tR_def] >>
  `is_atgi SIG Sd TG Ig A /\ is_attr_graph SIG Sd R DR` by fs[fagt_13_8_def] >>
  `wf_egraph R /\ R.VD = BIGUNION (IMAGE DR.carrier Sd)` by fs[fagt_8_4_def] >>
  `!s d. s IN Sd /\ d IN DR.carrier s ==> d IN R.VD` by
    (rw[] >> metis_tac[]) >>
  `Ig.V = TG.VG` by fs[fagt_13_1_def] >>
  `!a b. a IN clan Ig b ==> a IN TG.VG` by rw[fagt_13_1_clan_def] >>
  qpat_x_assum `wf_egraph R` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `is_clan_morphism _ _ _ _ _ R DR tyR`
    (strip_assume_tac o REWRITE_RULE [fagt_13_8_def]) >>
  simp[fagt_13_8_def] >> rpt conj_tac >> rpt strip_tac >>
  metis_tac[fagt_13_20_aux_2]
QED

(* aux for 13.20: t_R o r = t_K *)
Theorem fagt_13_20_aux_5:
  !SIG Sd TG Ig A L DL Kg DK R DR lG lD rG rD tyL tyK tyR NAC tL.
    fagt_13_16 SIG Sd TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC /\
    fagt_13_14 SIG Sd TG Ig A L DL tL tyL /\
    (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
             (egmor_comp Kg tL lG).fVG x1 = (egmor_comp Kg tL lG).fVG x2) ==>
    egmor_comp Kg (fagt_13_20_tR Kg R rG (egmor_comp Kg tL lG) tyR) rG =
    egmor_comp Kg tL lG
Proof
  rpt strip_tac >>
  `is_egmor Kg L lG /\ is_egmor Kg R rG /\
   egmor_comp Kg tyL lG = egmor_comp Kg tyR rG` by
    fs[fagt_13_16, fagt_8_4_mor_def] >>
  drule fagt_13_13_aux_ceq2 >> strip_tac >>
  `(!x. x IN Kg.VG ==> rG.fVG x IN R.VG) /\
   (!x. x IN Kg.VD ==> rG.fVD x IN R.VD) /\
   (!x. x IN Kg.EG ==> rG.fEG x IN R.EG) /\
   (!x. x IN Kg.ENA ==> rG.fENA x IN R.ENA) /\
   (!x. x IN Kg.EEA ==> rG.fEEA x IN R.EEA) /\
   (!x. x IN Kg.VG ==> lG.fVG x IN L.VG) /\
   (!x. x IN Kg.VD ==> lG.fVD x IN L.VD) /\
   (!x. x IN Kg.EG ==> lG.fEG x IN L.EG) /\
   (!x. x IN Kg.ENA ==> lG.fENA x IN L.ENA) /\
   (!x. x IN Kg.EEA ==> lG.fEEA x IN L.EEA)` by fs[fagt_8_1_egmor_def] >>
  `(!v. v IN L.VD ==> tL.fVD v = tyL.fVD v) /\
   (!e. e IN L.EG ==> tL.fEG e = tyL.fEG e) /\
   (!e. e IN L.ENA ==> tL.fENA e = tyL.fENA e) /\
   (!e. e IN L.EEA ==> tL.fEEA e = tyL.fEEA e)` by fs[fagt_13_14_def] >>
  simp[fagt_13_13_aux_ceq, fagt_13_13_aux_comparb] >>
  conj_tac
  >- (rpt strip_tac >> irule fagt_13_20_aux_1 >> simp[]) >>
  simp[fagt_13_20_tR_def, egmor_comp_def]
QED

(* aux for 13.20: item 1, p_t is a concrete production of p *)
Theorem fagt_13_20_aux_6:
  !SIG Sd TG Ig A (L : ('eea,'eg,'ena,'vd,'vg) egraph) DL
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK R DR lG lD rG rD tyL tyK tyR NAC tL.
    fagt_13_16 SIG Sd TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC /\
    is_concrete_clan_morphism SIG Sd TG Ig A L DL tL /\
    fagt_13_14 SIG Sd TG Ig A L DL tL tyL /\
    (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
             (egmor_comp Kg tL lG).fVG x1 = (egmor_comp Kg tL lG).fVG x2) ==>
    fagt_13_16_concrete SIG Sd TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC
      (tL, egmor_comp Kg tL lG,
       fagt_13_20_tR Kg R rG (egmor_comp Kg tL lG) tyR)
      (fagt_13_20_NACbar SIG Sd TG Ig A L tL NAC)
Proof
  rpt strip_tac >>
  qabbrev_tac `tK = egmor_comp Kg tL lG` >>
  `egmor_comp Kg (fagt_13_20_tR Kg R rG tK tyR) rG = tK` by
    (qunabbrev_tac `tK` >>
     qspecl_then [`SIG`,`Sd`,`TG`,`Ig`,`A`,`L`,`DL`,`Kg`,`DK`,`R`,`DR`,`lG`,`lD`,
                  `rG`,`rD`,`tyL`,`tyK`,`tyR`,`NAC`,`tL`] mp_tac fagt_13_20_aux_5 >>
     simp[]) >>
  `is_attr_gmor SIG Sd Kg DK L DL lG lD /\ is_attr_gmor SIG Sd Kg DK R DR rG rD /\
   egmor_comp Kg tyL lG = tyK /\ egmor_comp Kg tyR rG = tyK /\
   is_clan_morphism SIG Sd TG Ig A R DR tyR /\
   (!v. v IN R.VG /\ v NOTIN IMAGE rG.fVG Kg.VG ==> tyR.fVG v NOTIN A)` by
    fs[fagt_13_16] >>
  `(lG,lD) IN (AGraphs SIG Sd).hom (Kg,DK) (L,DL)` by simp[fagt_8_6_def] >>
  `is_concrete_clan_morphism SIG Sd TG Ig A Kg DK tK` by
    (qunabbrev_tac `tK` >>
     qspecl_then [`SIG`,`Sd`,`TG`,`Ig`,`A`,`Kg`,`DK`,`L`,`DL`,`(lG,lD)`,`tL`]
       mp_tac fagt_13_11 >> fs[fagt_13_8_concrete_def]) >>
  `fagt_13_14 SIG Sd TG Ig A Kg DK tK tyK` by
    (qspecl_then [`SIG`,`Sd`,`TG`,`Ig`,`A`,`Kg`,`DK`,`L`,`DL`,`(lG,lD)`,`tyL`,`tL`]
       mp_tac fagt_13_15_c1 >> simp[Abbr `tK`]) >>
  `is_egmor Kg R rG` by fs[fagt_8_4_mor_def] >>
  `!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
           tK.fVG x1 = tK.fVG x2` by metis_tac[] >>
  `is_clan_morphism SIG Sd TG Ig A R DR (fagt_13_20_tR Kg R rG tK tyR)` by
    (qspecl_then [`SIG`,`Sd`,`TG`,`Ig`,`A`,`Kg`,`DK`,`R`,`DR`,`rG`,`tK`,`tyK`,`tyR`]
       mp_tac fagt_13_20_aux_4 >> simp[]) >>
  `!v. v IN R.VG ==>
       (fagt_13_20_tR Kg R rG tK tyR).fVG v IN clan Ig (tyR.fVG v)` by
    (qspecl_then [`SIG`,`Sd`,`TG`,`Ig`,`A`,`Kg`,`DK`,`R`,`DR`,`rG`,`tK`,`tyK`,`tyR`]
       mp_tac fagt_13_20_aux_3 >> simp[]) >>
  `!v. v IN R.VG /\ v NOTIN IMAGE rG.fVG Kg.VG ==>
       (fagt_13_20_tR Kg R rG tK tyR).fVG v = tyR.fVG v` by
    (rpt strip_tac >> simp[fagt_13_20_tR_def] >> fs[IN_IMAGE] >> metis_tac[]) >>
  `!v. v IN R.VG ==> (fagt_13_20_tR Kg R rG tK tyR).fVG v NOTIN A` by
    (rpt strip_tac >> Cases_on `v IN IMAGE rG.fVG Kg.VG`
     >- (fs[IN_IMAGE] >> rename1 `k IN Kg.VG` >>
         `(fagt_13_20_tR Kg R rG tK tyR).fVG (rG.fVG k) = tK.fVG k` by
           (irule fagt_13_20_aux_1 >> fs[fagt_8_1_egmor_def]) >>
         fs[fagt_13_8_concrete_def] >> metis_tac[]) >>
     metis_tac[]) >>
  `fagt_13_14 SIG Sd TG Ig A R DR (fagt_13_20_tR Kg R rG tK tyR) tyR` by
    (simp[fagt_13_14_def] >> simp[fagt_13_20_tR_def]) >>
  simp[fagt_13_16_concrete, fagt_13_8_concrete_def] >>
  simp[fagt_13_20_NACbar_def, fagt_13_8_concrete_def]
QED

(* aux for 13.20: t_R is ARB off the carriers of R *)
Theorem fagt_13_20_aux_7:
  !Kg R rG tK tyR.
    (!v. v NOTIN R.VG ==> (fagt_13_20_tR Kg R rG tK tyR).fVG v = ARB) /\ (!v. v NOTIN R.VD ==> (fagt_13_20_tR Kg R rG tK tyR).fVD v = ARB) /\
    (!e. e NOTIN R.EG ==> (fagt_13_20_tR Kg R rG tK tyR).fEG e = ARB) /\ (!e. e NOTIN R.ENA ==> (fagt_13_20_tR Kg R rG tK tyR).fENA e = ARB) /\
    (!e. e NOTIN R.EEA ==> (fagt_13_20_tR Kg R rG tK tyR).fEEA e = ARB)
Proof
  simp[fagt_13_20_tR_def]
QED

(* aux for 13.20: item 1, p_t is the only concrete production with t_L *)
Theorem fagt_13_20_aux_8:
  !SIG Sd TG Ig A (L : ('eea,'eg,'ena,'vd,'vg) egraph) DL
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK R DR lG lD rG rD tyL tyK tyR NAC
     tL tK' tR' NACbar'.
    fagt_13_16_concrete SIG Sd TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC (tL,tK',tR') NACbar' /\
    (!v. v NOTIN R.VG ==> tR'.fVG v = ARB) /\ (!v. v NOTIN R.VD ==> tR'.fVD v = ARB) /\
    (!e. e NOTIN R.EG ==> tR'.fEG e = ARB) /\ (!e. e NOTIN R.ENA ==> tR'.fENA e = ARB) /\
    (!e. e NOTIN R.EEA ==> tR'.fEEA e = ARB) /\
    (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
             (egmor_comp Kg tL lG).fVG x1 = (egmor_comp Kg tL lG).fVG x2) ==>
    tK' = egmor_comp Kg tL lG /\
    tR' = fagt_13_20_tR Kg R rG (egmor_comp Kg tL lG) tyR /\
    NACbar' = fagt_13_20_NACbar SIG Sd TG Ig A L tL NAC
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `fagt_13_16_concrete _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_13_16_concrete]) >>
  conj_tac >- simp[] >>
  reverse conj_tac
  >- (simp[EXTENSION, fagt_13_20_NACbar_def] >> PairCases >> simp[]) >>
  `is_egmor Kg R rG` by fs[fagt_13_16, fagt_8_4_mor_def] >>
  `!x. x IN Kg.VG ==> rG.fVG x IN R.VG` by fs[fagt_8_1_egmor_def] >>
  `!k. k IN Kg.VG ==> tR'.fVG (rG.fVG k) = (egmor_comp Kg tL lG).fVG k` by
    (rpt strip_tac >>
     qpat_x_assum `egmor_comp Kg tR' rG = tK'` mp_tac >>
     qpat_x_assum `egmor_comp Kg tL lG = tK'` (SUBST1_TAC o SYM) >>
     disch_then (SUBST1_TAC o SYM) >> simp[egmor_comp_def]) >>
  `(!v. v IN R.VD ==> tR'.fVD v = tyR.fVD v) /\
   (!e. e IN R.EG ==> tR'.fEG e = tyR.fEG e) /\
   (!e. e IN R.ENA ==> tR'.fENA e = tyR.fENA e) /\
   (!e. e IN R.EEA ==> tR'.fEEA e = tyR.fEEA e)` by fs[fagt_13_14_def] >>
  simp[agraph8_1Theory.egmor_component_equality, FUN_EQ_THM] >>
  reverse (rpt conj_tac) >> gen_tac
  >- (Cases_on `x IN R.EEA` >> simp[fagt_13_20_tR_def])
  >- (Cases_on `x IN R.ENA` >> simp[fagt_13_20_tR_def])
  >- (Cases_on `x IN R.EG` >> simp[fagt_13_20_tR_def])
  >- (Cases_on `x IN R.VD` >> simp[fagt_13_20_tR_def]) >>
  Cases_on `x IN R.VG` >- (
    Cases_on `x IN IMAGE rG.fVG Kg.VG`
    >- (fs[IN_IMAGE] >> rename1 `k IN Kg.VG` >>
        `(fagt_13_20_tR Kg R rG (egmor_comp Kg tL lG) tyR).fVG (rG.fVG k) =
         (egmor_comp Kg tL lG).fVG k` by (irule fagt_13_20_aux_1 >> simp[]) >>
        metis_tac[]) >>
    `tR'.fVG x = tyR.fVG x` by metis_tac[] >>
    simp[fagt_13_20_tR_def] >> fs[IN_IMAGE] >> metis_tac[]) >>
  simp[fagt_13_20_tR_def]
QED

(* aux for 13.20: item 2, m is a consistent match for p_t *)
Theorem fagt_13_20_aux_9:
  !SIG Sd TG Ig A Mp (L : ('eea,'eg,'ena,'vd,'vg) egraph) DL
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK
     (R : ('eea,'eg,'ena,'vd,'vg) egraph) DR l r tyL NAC
     (G : ('eea,'eg,'ena,'vd,'vg) egraph) DG tyG m.
    fagt_13_18 SIG Sd TG Ig A Mp (L,DL) (Kg,DK) (R,DR) l r tyL
      (fagt_13_20_nacs NAC) (G,DG) tyG m ==>
    fagt_13_17 SIG Sd TG Ig A Mp (L,DL) (Kg,DK) (R,DR) l r
      (egmor_comp L tyG (FST m))
      (fagt_13_20_nacs
         (fagt_13_20_NACbar SIG Sd TG Ig A L (egmor_comp L tyG (FST m)) NAC))
      (G,DG) tyG m
Proof
  rpt gen_tac >> simp[fagt_13_18_def, fagt_13_17_def] >> strip_tac >>
  rpt gen_tac >> simp[fagt_13_20_nacs_def, fagt_13_20_NACbar_def] >>
  spose_not_then strip_assume_tac >> gvs[] >>
  first_x_assum (qspecl_then [`(N',DN)`,`(nG,nD)`,`tyN`,`o'`] mp_tac) >>
  simp[fagt_13_20_nacs_def]
QED
