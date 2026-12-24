Theory case13_20

Ancestors case13_18 case13_17 case13_16 case13_15c1 case13_14 case13_13 case13_11 case13_8 case13_1 agraph9_8 graph2_3 agraph8_6 agraph8_4 agraph8_1 graph2_2 catA_1 relation pred_set

(* aux for 13.20: t_L = type_G o m is a concrete clan morphism *)
Theorem fagt_13_20_aux_tL:
  !SIG Sd zc TG Ig A L K G m tyG.
    m IN (AGraphs SIG Sd).hom L G /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG ==>
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST L) (SND L)
      (egmor_comp (FST L) tyG (FST m))
Proof
  rpt strip_tac >>
  Cases_on `L` >> Cases_on `G` >> fs[] >>
  mp_tac (Q.SPECL [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`q`,`r`,`q'`,`r'`,`m`,`tyG`] fagt_13_11) >>
  simp[] >> strip_tac >> pop_assum mp_tac >> simp[] >>
  fs[fagt_13_8_concrete_def] >> metis_tac[]
QED

(* aux for 13.20: t_K = t_L o l is a concrete clan morphism *)
Theorem fagt_13_20_aux_tK:
  !SIG Sd zc TG Ig A L K G l m tyG.
    l IN (AGraphs SIG Sd).hom K L /\
    m IN (AGraphs SIG Sd).hom L G /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG ==>
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST K) (SND K)
      (egmor_comp (FST K) (egmor_comp (FST L) tyG (FST m)) (FST l))
Proof
  rpt strip_tac >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST L) (SND L)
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
  fagt_13_20_NACbar SIG Sd zc TG Ig A L tL NAC =
    {(N,DN,(nG,nD),tN) |
       ?tyN. (N,DN,(nG,nD),tyN) IN NAC /\
             is_concrete_clan_morphism SIG Sd zc TG Ig A N DN tN /\
             egmor_comp L tN nG = tL /\
             fagt_13_14 SIG Sd zc TG Ig A N DN tN tyN}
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
  !SIG Sd zc TG Ig A Kg DK R DR rG tK tyK tyR.
    is_clan_morphism SIG Sd zc TG Ig A R DR tyR /\
    fagt_13_14 SIG Sd zc TG Ig A Kg DK tK tyK /\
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
  !SIG Sd zc TG Ig A Kg DK R DR rG tK tyK tyR.
    is_clan_morphism SIG Sd zc TG Ig A R DR tyR /\
    fagt_13_14 SIG Sd zc TG Ig A Kg DK tK tyK /\
    egmor_comp Kg tyR rG = tyK /\ is_egmor Kg R rG /\
    (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
             tK.fVG x1 = tK.fVG x2) ==>
    is_clan_morphism SIG Sd zc TG Ig A R DR (fagt_13_20_tR Kg R rG tK tyR)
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
  `is_atgi SIG Sd zc TG Ig A /\ is_attr_graph SIG Sd R DR` by fs[fagt_13_8_def] >>
  `wf_egraph R /\ R.VD = BIGUNION (IMAGE DR.carrier Sd)` by fs[fagt_8_4_def] >>
  `!s d. s IN Sd /\ d IN DR.carrier s ==> d IN R.VD` by
    (rw[] >> metis_tac[]) >>
  `Ig.V = TG.VG` by fs[fagt_13_1_def] >>
  `!a b. a IN clan Ig b ==> a IN TG.VG` by rw[fagt_13_1_clan_def] >>
  qpat_x_assum `wf_egraph R` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `is_clan_morphism _ _ _ _ _ _ R DR tyR`
    (strip_assume_tac o REWRITE_RULE [fagt_13_8_def]) >>
  simp[fagt_13_8_def] >> rpt conj_tac >> rpt strip_tac >>
  metis_tac[fagt_13_20_aux_2]
QED

(* aux for 13.20: t_R o r = t_K *)
Theorem fagt_13_20_aux_5:
  !SIG Sd zc TG Ig A L DL Kg DK R DR lG lD rG rD tyL tyK tyR NAC tL.
    fagt_13_16 SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC /\
    fagt_13_14 SIG Sd zc TG Ig A L DL tL tyL /\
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
  !SIG Sd zc TG Ig A (L : ('eea,'eg,'ena,'vd,'vg) egraph) DL
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK R DR lG lD rG rD tyL tyK tyR NAC tL.
    fagt_13_16 SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A L DL tL /\
    fagt_13_14 SIG Sd zc TG Ig A L DL tL tyL /\
    (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
             (egmor_comp Kg tL lG).fVG x1 = (egmor_comp Kg tL lG).fVG x2) ==>
    fagt_13_16_concrete SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC
      (tL, egmor_comp Kg tL lG,
       fagt_13_20_tR Kg R rG (egmor_comp Kg tL lG) tyR)
      (fagt_13_20_NACbar SIG Sd zc TG Ig A L tL NAC)
Proof
  rpt strip_tac >>
  qabbrev_tac `tK = egmor_comp Kg tL lG` >>
  `egmor_comp Kg (fagt_13_20_tR Kg R rG tK tyR) rG = tK` by
    (qunabbrev_tac `tK` >>
     qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`L`,`DL`,`Kg`,`DK`,`R`,`DR`,`lG`,`lD`,
                  `rG`,`rD`,`tyL`,`tyK`,`tyR`,`NAC`,`tL`] mp_tac fagt_13_20_aux_5 >>
     simp[]) >>
  `is_attr_gmor SIG Sd Kg DK L DL lG lD /\ is_attr_gmor SIG Sd Kg DK R DR rG rD /\
   egmor_comp Kg tyL lG = tyK /\ egmor_comp Kg tyR rG = tyK /\
   is_clan_morphism SIG Sd zc TG Ig A R DR tyR /\
   (!v. v IN R.VG /\ v NOTIN IMAGE rG.fVG Kg.VG ==> tyR.fVG v NOTIN A)` by
    fs[fagt_13_16] >>
  `(lG,lD) IN (AGraphs SIG Sd).hom (Kg,DK) (L,DL)` by simp[fagt_8_6_def] >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A Kg DK tK` by
    (qunabbrev_tac `tK` >>
     qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Kg`,`DK`,`L`,`DL`,`(lG,lD)`,`tL`]
       mp_tac fagt_13_11 >> fs[fagt_13_8_concrete_def]) >>
  `fagt_13_14 SIG Sd zc TG Ig A Kg DK tK tyK` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Kg`,`DK`,`L`,`DL`,`(lG,lD)`,`tyL`,`tL`]
       mp_tac fagt_13_15_c1 >> simp[Abbr `tK`]) >>
  `is_egmor Kg R rG` by fs[fagt_8_4_mor_def] >>
  `!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
           tK.fVG x1 = tK.fVG x2` by metis_tac[] >>
  `is_clan_morphism SIG Sd zc TG Ig A R DR (fagt_13_20_tR Kg R rG tK tyR)` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Kg`,`DK`,`R`,`DR`,`rG`,`tK`,`tyK`,`tyR`]
       mp_tac fagt_13_20_aux_4 >> simp[]) >>
  `!v. v IN R.VG ==>
       (fagt_13_20_tR Kg R rG tK tyR).fVG v IN clan Ig (tyR.fVG v)` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Kg`,`DK`,`R`,`DR`,`rG`,`tK`,`tyK`,`tyR`]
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
  `fagt_13_14 SIG Sd zc TG Ig A R DR (fagt_13_20_tR Kg R rG tK tyR) tyR` by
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
  !SIG Sd zc TG Ig A (L : ('eea,'eg,'ena,'vd,'vg) egraph) DL
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK R DR lG lD rG rD tyL tyK tyR NAC
     tL tK' tR' NACbar'.
    fagt_13_16_concrete SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC (tL,tK',tR') NACbar' /\
    (!v. v NOTIN R.VG ==> tR'.fVG v = ARB) /\ (!v. v NOTIN R.VD ==> tR'.fVD v = ARB) /\
    (!e. e NOTIN R.EG ==> tR'.fEG e = ARB) /\ (!e. e NOTIN R.ENA ==> tR'.fENA e = ARB) /\
    (!e. e NOTIN R.EEA ==> tR'.fEEA e = ARB) /\
    (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
             (egmor_comp Kg tL lG).fVG x1 = (egmor_comp Kg tL lG).fVG x2) ==>
    tK' = egmor_comp Kg tL lG /\
    tR' = fagt_13_20_tR Kg R rG (egmor_comp Kg tL lG) tyR /\
    NACbar' = fagt_13_20_NACbar SIG Sd zc TG Ig A L tL NAC
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `fagt_13_16_concrete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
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
  !SIG Sd zc TG Ig A Mp (L : ('eea,'eg,'ena,'vd,'vg) egraph) DL
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK
     (R : ('eea,'eg,'ena,'vd,'vg) egraph) DR l r tyL NAC
     (G : ('eea,'eg,'ena,'vd,'vg) egraph) DG tyG m.
    fagt_13_18 SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) l r tyL
      (fagt_13_20_nacs NAC) (G,DG) tyG m ==>
    fagt_13_17 SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) l r
      (egmor_comp L tyG (FST m))
      (fagt_13_20_nacs
         (fagt_13_20_NACbar SIG Sd zc TG Ig A L (egmor_comp L tyG (FST m)) NAC))
      (G,DG) tyG m
Proof
  rpt gen_tac >> simp[fagt_13_18_def, fagt_13_17_def] >> strip_tac >>
  rpt gen_tac >> simp[fagt_13_20_nacs_def, fagt_13_20_NACbar_def] >>
  spose_not_then strip_assume_tac >> gvs[] >>
  first_x_assum (qspecl_then [`(N',DN)`,`(nG,nD)`,`tyN`,`o'`] mp_tac) >>
  simp[fagt_13_20_nacs_def]
QED

(* aux for 13.20: a composite equation, pointwise *)
Theorem fagt_13_20_aux_10:
  !G f g h.
    egmor_comp G f g = h ==>
    (!v. v IN G.VG ==> f.fVG (g.fVG v) = h.fVG v) /\
    (!v. v IN G.VD ==> f.fVD (g.fVD v) = h.fVD v) /\
    (!e. e IN G.EG ==> f.fEG (g.fEG e) = h.fEG e) /\
    (!e. e IN G.ENA ==> f.fENA (g.fENA e) = h.fENA e) /\
    (!e. e IN G.EEA ==> f.fEEA (g.fEEA e) = h.fEEA e)
Proof
  rpt gen_tac >> disch_then (SUBST1_TAC o SYM) >> simp[egmor_comp_def]
QED

(* aux for 13.20: graph parts of morphisms and of commuting squares in AGraphs *)
Theorem fagt_13_20_aux_12:
  !SIG Sd A B Cc D f g h k.
    (f IN (AGraphs SIG Sd).hom A B ==> is_egmor (FST A) (FST B) (FST f)) /\
    ((AGraphs SIG Sd).comp A B D g f = (AGraphs SIG Sd).comp A Cc D k h ==>
     egmor_comp (FST A) (FST g) (FST f) = egmor_comp (FST A) (FST k) (FST h))
Proof
  simp[fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 13.20: a set pushout object is covered by its two legs *)
Theorem fagt_13_20_aux_13:
  !A B C f g D f' g'.
    spo A B C f g D f' g' ==>
    !x. x IN D ==> x IN IMAGE f' C \/ x IN IMAGE g' B
Proof
  rw[spo_def, IN_IMAGE] >> metis_tac[]
QED

(* aux for 13.20: off r'(D) the typing type_H agrees with type_R *)
Theorem fagt_13_20_aux_14:
  !Kg R D rG dG rG' mG' tyH tR tyR.
    is_egmor Kg D dG /\
    egmor_comp Kg rG' dG = egmor_comp Kg mG' rG /\
    egmor_comp R tyH mG' = tR ==>
    (!v. v IN R.VG /\ v NOTIN IMAGE rG.fVG Kg.VG ==> tR.fVG v = tyR.fVG v) /\
    (!x. x IN R.VD ==> tR.fVD x = tyR.fVD x) /\
    (!x. x IN R.EG ==> tR.fEG x = tyR.fEG x) /\
    (!x. x IN R.ENA ==> tR.fENA x = tyR.fENA x) /\
    (!x. x IN R.EEA ==> tR.fEEA x = tyR.fEEA x) ==>
    (!x''. x'' IN R.VG /\ mG'.fVG x'' NOTIN IMAGE rG'.fVG D.VG ==>
           tyH.fVG (mG'.fVG x'') = tyR.fVG x'') /\
    (!x''. x'' IN R.VD /\ mG'.fVD x'' NOTIN IMAGE rG'.fVD D.VD ==>
           tyH.fVD (mG'.fVD x'') = tyR.fVD x'') /\
    (!x''. x'' IN R.EG /\ mG'.fEG x'' NOTIN IMAGE rG'.fEG D.EG ==>
           tyH.fEG (mG'.fEG x'') = tyR.fEG x'') /\
    (!x''. x'' IN R.ENA /\ mG'.fENA x'' NOTIN IMAGE rG'.fENA D.ENA ==>
           tyH.fENA (mG'.fENA x'') = tyR.fENA x'') /\
    (!x''. x'' IN R.EEA /\ mG'.fEEA x'' NOTIN IMAGE rG'.fEEA D.EEA ==>
           tyH.fEEA (mG'.fEEA x'') = tyR.fEEA x'')
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_13_20_aux_10 >>
  qpat_x_assum `egmor_comp R tyH mG' = tR` kall_tac >> strip_tac >>
  drule fagt_13_13_aux_ceq2 >> strip_tac >>
  `!k. k IN Kg.VG ==> dG.fVG k IN D.VG` by fs[fagt_8_1_egmor_def] >>
  rpt conj_tac >> rpt strip_tac >> TRY (metis_tac[] >> NO_TAC) >>
  `x'' NOTIN IMAGE rG.fVG Kg.VG` by
    (strip_tac >> fs[IN_IMAGE] >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 13.20: items 2 and 3 over a double pushout *)
Theorem fagt_13_20_aux_11:
  !SIG Sd zc TG Ig A Mp (L : ('eea,'eg,'ena,'vd,'vg) egraph) (DL : ('vd,'o,'s) alg)
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK
     (R : ('eea,'eg,'ena,'vd,'vg) egraph) DR lG lD rG rD tyL tyK tyR NAC
     (G : ('eea,'eg,'ena,'vd,'vg) egraph) DG tyG mG mD AD AH d l' r' m'.
    fagt_13_16 SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A G DG tyG /\
    fagt_13_18 SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD) tyL
      (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD) /\
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
       INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
       is_pushout (AGraphs SIG Sd) ((Kg,DK),(L,DL),AD,(G,DG)) ((lG,lD),d) (l',(mG,mD)) /\
       is_pushout (AGraphs SIG Sd) ((Kg,DK),(R,DR),AD,AH) ((rG,rD),d) (r',m') ==>
    ?tyH.
    (* 2 *)
    fagt_13_17_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (egmor_comp L tyG mG) (egmor_comp Kg (egmor_comp L tyG mG) lG) (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR)
      (fagt_13_20_nacs (fagt_13_20_NACbar SIG Sd zc TG Ig A L (egmor_comp L tyG mG) NAC))
      (G,DG) tyG (mG,mD) AD AH d l' r' m' (egmor_comp (FST AD) tyG (FST l')) tyH /\
    (!v. v NOTIN (FST AH).VG ==> tyH.fVG v = ARB) /\ (!v. v NOTIN (FST AH).VD ==> tyH.fVD v = ARB) /\
        (!e. e NOTIN (FST AH).EG ==> tyH.fEG e = ARB) /\ (!e. e NOTIN (FST AH).ENA ==> tyH.fENA e = ARB) /\
        (!e. e NOTIN (FST AH).EEA ==> tyH.fEEA e = ARB) /\
    (!x'. x' IN (FST AD).VG ==> tyH.fVG ((FST r').fVG x') = (egmor_comp (FST AD) tyG (FST l')).fVG x') /\
    (!x''. x'' IN R.VG ==> tyH.fVG ((FST m').fVG x'') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR).fVG x'') /\
    (!x'. x' IN (FST AD).VD ==> tyH.fVD ((FST r').fVD x') = (egmor_comp (FST AD) tyG (FST l')).fVD x') /\
    (!x''. x'' IN R.VD ==> tyH.fVD ((FST m').fVD x'') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR).fVD x'') /\
    (!x'. x' IN (FST AD).EG ==> tyH.fEG ((FST r').fEG x') = (egmor_comp (FST AD) tyG (FST l')).fEG x') /\
    (!x''. x'' IN R.EG ==> tyH.fEG ((FST m').fEG x'') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR).fEG x'') /\
    (!x'. x' IN (FST AD).ENA ==> tyH.fENA ((FST r').fENA x') = (egmor_comp (FST AD) tyG (FST l')).fENA x') /\
    (!x''. x'' IN R.ENA ==> tyH.fENA ((FST m').fENA x'') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR).fENA x'') /\
    (!x'. x' IN (FST AD).EEA ==> tyH.fEEA ((FST r').fEEA x') = (egmor_comp (FST AD) tyG (FST l')).fEEA x') /\
    (!x''. x'' IN R.EEA ==> tyH.fEEA ((FST m').fEEA x'') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR).fEEA x'') /\
    (!x. x IN (FST AH).VG ==> x IN IMAGE (FST r').fVG (FST AD).VG \/ x IN IMAGE (FST m').fVG R.VG) /\
    (!x. x IN (FST AH).EG ==> x IN IMAGE (FST r').fEG (FST AD).EG \/ x IN IMAGE (FST m').fEG R.EG) /\
    (!x. x IN (FST AH).ENA ==> x IN IMAGE (FST r').fENA (FST AD).ENA \/ x IN IMAGE (FST m').fENA R.ENA) /\
    (!x. x IN (FST AH).EEA ==> x IN IMAGE (FST r').fEEA (FST AD).EEA \/ x IN IMAGE (FST m').fEEA R.EEA) /\
    (!tyH'. is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AH) (SND AH) tyH' /\
       (!v. v NOTIN (FST AH).VG ==> tyH'.fVG v = ARB) /\ (!v. v NOTIN (FST AH).VD ==> tyH'.fVD v = ARB) /\
        (!e. e NOTIN (FST AH).EG ==> tyH'.fEG e = ARB) /\ (!e. e NOTIN (FST AH).ENA ==> tyH'.fENA e = ARB) /\
        (!e. e NOTIN (FST AH).EEA ==> tyH'.fEEA e = ARB) /\
       egmor_comp (FST AD) tyH' (FST r') = (egmor_comp (FST AD) tyG (FST l')) /\
       egmor_comp R tyH' (FST m') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR) ==> tyH' = tyH) /\
    (* 3 *)
    fagt_13_18_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      tyL tyR (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD) AD AH d l' r' m'
      (egmor_comp (FST AD) tyG (FST l')) tyH /\
    (egmor_comp (FST AD) tyG (FST l')) = egmor_comp (FST AD) tyH (FST r') /\
    fagt_13_14 SIG Sd zc TG Ig A L DL (egmor_comp L tyG mG) tyL /\
    fagt_13_14 SIG Sd zc TG Ig A Kg DK (egmor_comp Kg (egmor_comp (FST AD) tyG (FST l')) (FST d)) tyK /\
    fagt_13_14 SIG Sd zc TG Ig A R DR (egmor_comp R tyH (FST m')) tyR
Proof
  rpt gen_tac >> strip_tac >>
  `fagt_13_14 SIG Sd zc TG Ig A L DL (egmor_comp L tyG mG) tyL /\
   (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
            (egmor_comp Kg (egmor_comp L tyG mG) lG).fVG x1 =
            (egmor_comp Kg (egmor_comp L tyG mG) lG).fVG x2) /\
   (mG,mD) IN (AGraphs SIG Sd).hom (L,DL) (G,DG)` by
    fs[fagt_13_18_def, fagt_9_8_def] >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A L DL (egmor_comp L tyG mG)` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`(L,DL)`,`(Kg,DK)`,`(G,DG)`,`(mG,mD)`,`tyG`]
       mp_tac fagt_13_20_aux_tL >> simp[]) >>
  (* 8 *)
  `fagt_13_17 SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (egmor_comp L tyG mG)
      (fagt_13_20_nacs
         (fagt_13_20_NACbar SIG Sd zc TG Ig A L (egmor_comp L tyG mG) NAC))
      (G,DG) tyG (mG,mD)` by
    (drule fagt_13_20_aux_9 >> simp[]) >>
  `fagt_13_16_concrete SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC
      ((egmor_comp L tyG mG), egmor_comp Kg (egmor_comp L tyG mG) lG,
       fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR)
      (fagt_13_20_NACbar SIG Sd zc TG Ig A L (egmor_comp L tyG mG) NAC)` by
    (irule fagt_13_20_aux_6 >> simp[]) >>
  qabbrev_tac `tK = egmor_comp Kg (egmor_comp L tyG mG) lG` >>
  qabbrev_tac `tR = fagt_13_20_tR Kg R rG tK tyR` >>
  pop_assum (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `(!v. v NOTIN R.VG ==> tR.fVG v = ARB) /\ (!v. v NOTIN R.VD ==> tR.fVD v = ARB) /\
   (!e. e NOTIN R.EG ==> tR.fEG e = ARB) /\ (!e. e NOTIN R.ENA ==> tR.fENA e = ARB) /\
   (!e. e NOTIN R.EEA ==> tR.fEEA e = ARB)` by
    (pop_assum SUBST1_TAC >> REWRITE_TAC [fagt_13_20_aux_7]) >>
  `(!x. x IN R.VD ==> tR.fVD x = tyR.fVD x) /\
   (!x. x IN R.EG ==> tR.fEG x = tyR.fEG x) /\
   (!x. x IN R.ENA ==> tR.fENA x = tyR.fENA x) /\
   (!x. x IN R.EEA ==> tR.fEEA x = tyR.fEEA x)` by
    (qpat_x_assum `tR = _` SUBST1_TAC >> simp[fagt_13_20_tR_def]) >>
  qpat_x_assum `tR = _` kall_tac >>
  qpat_x_assum `fagt_13_16_concrete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_13_16_concrete]) >>
  (* 9 *)
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`(Kg,DK)`,`(L,DL)`,`(R,DR)`,`(G,DG)`,`AD`,`AH`,
               `(lG,lD)`,`(rG,rD)`,`(mG,mD)`,`d`,`m'`,`l'`,`r'`,`egmor_comp L tyG mG`,`tK`,`tR`,`tyG`]
    mp_tac fagt_13_13_2 >>
  impl_tac
  >- (ASM_REWRITE_TAC [pairTheory.FST, pairTheory.SND]) >>
  REWRITE_TAC [pairTheory.FST, pairTheory.SND] >> strip_tac >>
  qpat_x_assum `?!tyH. _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _`
    (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  qpat_x_assum `?!tyD. _` kall_tac >>
  qabbrev_tac `tyD = egmor_comp (FST AD) tyG (FST l')` >>
  `(lG,lD) IN (AGraphs SIG Sd).hom (Kg,DK) (L,DL) /\
   (rG,rD) IN (AGraphs SIG Sd).hom (Kg,DK) (R,DR) /\
   d IN (AGraphs SIG Sd).hom (Kg,DK) AD /\
   l' IN (AGraphs SIG Sd).hom AD (G,DG) /\
   r' IN (AGraphs SIG Sd).hom AD AH /\
   m' IN (AGraphs SIG Sd).hom (R,DR) AH /\
   (AGraphs SIG Sd).comp (Kg,DK) AD (G,DG) l' d =
   (AGraphs SIG Sd).comp (Kg,DK) (L,DL) (G,DG) (mG,mD) (lG,lD) /\
   (AGraphs SIG Sd).comp (Kg,DK) AD AH r' d =
   (AGraphs SIG Sd).comp (Kg,DK) (R,DR) AH m' (rG,rD)` by
    (qpat_x_assum `is_pushout _ (_,_,_,AH) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
     qpat_x_assum `is_pushout _ (_,_,_,(G,DG)) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_egmor Kg L lG /\ is_egmor Kg (FST AD) (FST d) /\ is_egmor Kg R rG` by
    (rpt conj_tac >>
     FIRST (map (fn q => qpat_x_assum q
                   (ACCEPT_TAC o REWRITE_RULE [pairTheory.FST] o
                    MATCH_MP (cj 1 fagt_13_20_aux_12)))
              [`(lG,lD) IN _`, `d IN _`, `(rG,rD) IN _`])) >>
  `egmor_comp Kg (FST l') (FST d) = egmor_comp Kg mG lG /\
   egmor_comp Kg (FST r') (FST d) = egmor_comp Kg (FST m') rG` by
    (conj_tac >>
     FIRST (map (fn q => qpat_x_assum q
                   (ACCEPT_TAC o REWRITE_RULE [pairTheory.FST] o
                    MATCH_MP (cj 2 fagt_13_20_aux_12)))
              [`(AGraphs SIG Sd).comp _ _ _ l' d = _`,
               `(AGraphs SIG Sd).comp _ _ _ r' d = _`])) >>
  `egmor_comp Kg tyD (FST d) = tK` by
    (qunabbrev_tac `tyD` >>
     `egmor_comp Kg (egmor_comp (FST AD) tyG (FST l')) (FST d) =
      egmor_comp Kg tyG (egmor_comp Kg (FST l') (FST d))` by
       (irule fagt_13_13_aux_assoc >> first_assum ACCEPT_TAC) >>
     `egmor_comp Kg (egmor_comp L tyG mG) lG =
      egmor_comp Kg tyG (egmor_comp Kg mG lG)` by
       (irule fagt_13_13_aux_assoc >> first_assum ACCEPT_TAC) >>
     metis_tac[]) >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AD) (SND AD) tyD` by
    (qunabbrev_tac `tyD` >>
     qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`FST AD`,`SND AD`,`G`,`DG`,`l'`,`tyG`]
       mp_tac fagt_13_11 >>
     impl_tac
     >- (conj_tac >- ASM_REWRITE_TAC [pairTheory.PAIR] >>
         qpat_x_assum `is_concrete_clan_morphism _ _ _ _ _ _ G DG tyG` mp_tac >>
         simp[fagt_13_8_concrete_def]) >>
     strip_tac >> pop_assum irule >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `egmor_comp (FST AD) tyH (FST r') = tyD`
    (fn th => assume_tac th >> strip_assume_tac (MATCH_MP fagt_13_20_aux_10 th)) >>
  qpat_x_assum `egmor_comp R tyH (FST m') = tR`
    (fn th => assume_tac th >> strip_assume_tac (MATCH_MP fagt_13_20_aux_10 th)) >>
  qspecl_then [`SIG`,`Sd`,`(Kg,DK)`,`(R,DR)`,`AD`,`AH`,`(rG,rD)`,`d`,`m'`,`r'`]
    mp_tac fagt_13_13_aux_spo >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  REWRITE_TAC [pairTheory.FST, pairTheory.SND] >> strip_tac >>
  imp_res_tac fagt_13_20_aux_13 >>
  `egmor_comp (FST AD) tyG (FST l') = tyD` by (qunabbrev_tac `tyD` >> REFL_TAC) >>
  qexists `tyH` >>
  `fagt_13_17_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
     (egmor_comp L tyG mG) tK tR
     (fagt_13_20_nacs (fagt_13_20_NACbar SIG Sd zc TG Ig A L (egmor_comp L tyG mG) NAC))
     (G,DG) tyG (mG,mD) AD AH d l' r' m' tyD tyH` by
    ASM_REWRITE_TAC [fagt_13_17_trans_def, pairTheory.FST, pairTheory.SND] >>
  `!tyH'. is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AH) (SND AH) tyH' /\
     (!v. v NOTIN (FST AH).VG ==> tyH'.fVG v = ARB) /\
     (!v. v NOTIN (FST AH).VD ==> tyH'.fVD v = ARB) /\
     (!e. e NOTIN (FST AH).EG ==> tyH'.fEG e = ARB) /\
     (!e. e NOTIN (FST AH).ENA ==> tyH'.fENA e = ARB) /\
     (!e. e NOTIN (FST AH).EEA ==> tyH'.fEEA e = ARB) /\
     egmor_comp (FST AD) tyH' (FST r') = tyD /\
     egmor_comp R tyH' (FST m') = tR ==> tyH' = tyH` by
    (rpt strip_tac >>
     qpat_x_assum `!x y. _ ==> x = y` (qspecl_then [`tyH'`,`tyH`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC [] >>
     disch_then ACCEPT_TAC) >>
  (* 11 *)
  qpat_assum `egmor_comp R tyH (FST m') = tR` (fn th3 =>
    qpat_assum `egmor_comp Kg (FST r') (FST d) = _` (fn th2 =>
      qpat_assum `is_egmor Kg (FST AD) (FST d)` (fn th1 =>
        mp_tac (Q.SPEC `tyR` (MATCH_MP fagt_13_20_aux_14
                                (CONJ th1 (CONJ th2 th3))))))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `fagt_13_18_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
     tyL tyR (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD) AD AH d l' r' m'
     tyD tyH` by
    ASM_REWRITE_TAC [fagt_13_18_trans_def, pairTheory.FST, pairTheory.SND] >>
  (* 12 *)
  ASM_REWRITE_TAC [pairTheory.FST, pairTheory.SND]
QED

(* Lem 13.20 p275 l36 | deps: Def 13.16, Def 13.17, Def 13.18, Def 13.14, Claim 13.15-c1, Fact 13.11, Def 13.8, Lem 13.13, Def 13.1, Def 9.8 | proof: book *)
Theorem fagt_13_20:
  !SIG Sd zc TG Ig A Mp (L : ('eea,'eg,'ena,'vd,'vg) egraph) (DL : ('vd,'o,'s) alg)
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK
     (R : ('eea,'eg,'ena,'vd,'vg) egraph) DR lG lD rG rD tyL tyK tyR NAC
     (G : ('eea,'eg,'ena,'vd,'vg) egraph) DG tyG mG mD.
    fagt_13_16 SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A G DG tyG /\
    fagt_13_18 SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD) tyL
      (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD) ==>
    (* 1 *)
    fagt_13_16_concrete SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC
      ((egmor_comp L tyG mG), (egmor_comp Kg (egmor_comp L tyG mG) lG),
       (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR))
      (fagt_13_20_NACbar SIG Sd zc TG Ig A L (egmor_comp L tyG mG) NAC) /\
    (!tK' tR' NACbar'.
       fagt_13_16_concrete SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
         (tyL,tyK,tyR) NAC ((egmor_comp L tyG mG),tK',tR') NACbar' /\
       (!v. v NOTIN R.VG ==> tR'.fVG v = ARB) /\ (!v. v NOTIN R.VD ==> tR'.fVD v = ARB) /\
    (!e. e NOTIN R.EG ==> tR'.fEG e = ARB) /\ (!e. e NOTIN R.ENA ==> tR'.fENA e = ARB) /\
    (!e. e NOTIN R.EEA ==> tR'.fEEA e = ARB) ==>
       tK' = (egmor_comp Kg (egmor_comp L tyG mG) lG) /\
       tR' = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR) /\
       NACbar' = (fagt_13_20_NACbar SIG Sd zc TG Ig A L (egmor_comp L tyG mG) NAC)) /\
    (!AD AH d l' r' m'.
       INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
       INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
       is_pushout (AGraphs SIG Sd) ((Kg,DK),(L,DL),AD,(G,DG)) ((lG,lD),d) (l',(mG,mD)) /\
       is_pushout (AGraphs SIG Sd) ((Kg,DK),(R,DR),AD,AH) ((rG,rD),d) (r',m') ==>
       ?tyH.
       (* 2 *)
       fagt_13_17_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
         (egmor_comp L tyG mG) (egmor_comp Kg (egmor_comp L tyG mG) lG) (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR)
         (fagt_13_20_nacs (fagt_13_20_NACbar SIG Sd zc TG Ig A L (egmor_comp L tyG mG) NAC))
         (G,DG) tyG (mG,mD) AD AH d l' r' m' (egmor_comp (FST AD) tyG (FST l')) tyH /\
       (!v. v NOTIN (FST AH).VG ==> tyH.fVG v = ARB) /\ (!v. v NOTIN (FST AH).VD ==> tyH.fVD v = ARB) /\
           (!e. e NOTIN (FST AH).EG ==> tyH.fEG e = ARB) /\ (!e. e NOTIN (FST AH).ENA ==> tyH.fENA e = ARB) /\
           (!e. e NOTIN (FST AH).EEA ==> tyH.fEEA e = ARB) /\
       (!x'. x' IN (FST AD).VG ==> tyH.fVG ((FST r').fVG x') = (egmor_comp (FST AD) tyG (FST l')).fVG x') /\
       (!x''. x'' IN R.VG ==> tyH.fVG ((FST m').fVG x'') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR).fVG x'') /\
       (!x'. x' IN (FST AD).VD ==> tyH.fVD ((FST r').fVD x') = (egmor_comp (FST AD) tyG (FST l')).fVD x') /\
       (!x''. x'' IN R.VD ==> tyH.fVD ((FST m').fVD x'') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR).fVD x'') /\
       (!x'. x' IN (FST AD).EG ==> tyH.fEG ((FST r').fEG x') = (egmor_comp (FST AD) tyG (FST l')).fEG x') /\
       (!x''. x'' IN R.EG ==> tyH.fEG ((FST m').fEG x'') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR).fEG x'') /\
       (!x'. x' IN (FST AD).ENA ==> tyH.fENA ((FST r').fENA x') = (egmor_comp (FST AD) tyG (FST l')).fENA x') /\
       (!x''. x'' IN R.ENA ==> tyH.fENA ((FST m').fENA x'') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR).fENA x'') /\
       (!x'. x' IN (FST AD).EEA ==> tyH.fEEA ((FST r').fEEA x') = (egmor_comp (FST AD) tyG (FST l')).fEEA x') /\
       (!x''. x'' IN R.EEA ==> tyH.fEEA ((FST m').fEEA x'') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR).fEEA x'') /\
       (!x. x IN (FST AH).VG ==> x IN IMAGE (FST r').fVG (FST AD).VG \/ x IN IMAGE (FST m').fVG R.VG) /\
       (!x. x IN (FST AH).EG ==> x IN IMAGE (FST r').fEG (FST AD).EG \/ x IN IMAGE (FST m').fEG R.EG) /\
       (!x. x IN (FST AH).ENA ==> x IN IMAGE (FST r').fENA (FST AD).ENA \/ x IN IMAGE (FST m').fENA R.ENA) /\
       (!x. x IN (FST AH).EEA ==> x IN IMAGE (FST r').fEEA (FST AD).EEA \/ x IN IMAGE (FST m').fEEA R.EEA) /\
       (!tyH'. is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AH) (SND AH) tyH' /\
          (!v. v NOTIN (FST AH).VG ==> tyH'.fVG v = ARB) /\ (!v. v NOTIN (FST AH).VD ==> tyH'.fVD v = ARB) /\
           (!e. e NOTIN (FST AH).EG ==> tyH'.fEG e = ARB) /\ (!e. e NOTIN (FST AH).ENA ==> tyH'.fENA e = ARB) /\
           (!e. e NOTIN (FST AH).EEA ==> tyH'.fEEA e = ARB) /\
          egmor_comp (FST AD) tyH' (FST r') = (egmor_comp (FST AD) tyG (FST l')) /\
          egmor_comp R tyH' (FST m') = (fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR) ==> tyH' = tyH) /\
       (* 3 *)
       fagt_13_18_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
         tyL tyR (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD) AD AH d l' r' m'
         (egmor_comp (FST AD) tyG (FST l')) tyH /\
       (egmor_comp (FST AD) tyG (FST l')) = egmor_comp (FST AD) tyH (FST r') /\
       fagt_13_14 SIG Sd zc TG Ig A L DL (egmor_comp L tyG mG) tyL /\
       fagt_13_14 SIG Sd zc TG Ig A Kg DK (egmor_comp Kg (egmor_comp (FST AD) tyG (FST l')) (FST d)) tyK /\
       fagt_13_14 SIG Sd zc TG Ig A R DR (egmor_comp R tyH (FST m')) tyR)
Proof
  rpt gen_tac >> strip_tac >>
  `fagt_13_14 SIG Sd zc TG Ig A L DL (egmor_comp L tyG mG) tyL /\
   (!x1 x2. x1 IN Kg.VG /\ x2 IN Kg.VG /\ rG.fVG x1 = rG.fVG x2 ==>
            (egmor_comp Kg (egmor_comp L tyG mG) lG).fVG x1 = (egmor_comp Kg (egmor_comp L tyG mG) lG).fVG x2) /\
   (mG,mD) IN (AGraphs SIG Sd).hom (L,DL) (G,DG)` by
    fs[fagt_13_18_def, fagt_9_8_def] >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A L DL (egmor_comp L tyG mG)` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`(L,DL)`,`(Kg,DK)`,`(G,DG)`,`(mG,mD)`,`tyG`]
       mp_tac fagt_13_20_aux_tL >> simp[]) >>
  (* 1 *)
  conj_tac
  >- (irule fagt_13_20_aux_6 >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> irule fagt_13_20_aux_8 >> metis_tac[]) >>
  (* 8 *)
  rpt gen_tac >> strip_tac >> irule fagt_13_20_aux_11 >> simp[] >> metis_tac[]
QED
