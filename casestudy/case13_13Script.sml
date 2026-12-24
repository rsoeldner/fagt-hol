Theory case13_13

Ancestors case13_12 case13_11 case13_8 case13_4 case13_1 agraph8_12 agraph8_11c1 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_3 graph2_2 catA_1 algB_11 algB_11on algB_8 pred_set

(* aux for 13.13: test graph T, set pushouts of the graph parts, data of AG3 *)
Definition tpo_def:
  tpo (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (AG2 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (AG3 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (g1 : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (g2 : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (g1' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (g2' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (TG3 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (t1 : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (t2 : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) <=>
    spo (FST AG0).VG (FST AG1).VG (FST AG2).VG (FST g1).fVG (FST g2).fVG
        (FST TG3).VG (FST t2).fVG (FST t1).fVG /\
    spo (FST AG0).EG (FST AG1).EG (FST AG2).EG (FST g1).fEG (FST g2).fEG
        (FST TG3).EG (FST t2).fEG (FST t1).fEG /\
    spo (FST AG0).ENA (FST AG1).ENA (FST AG2).ENA (FST g1).fENA (FST g2).fENA
        (FST TG3).ENA (FST t2).fENA (FST t1).fENA /\
    spo (FST AG0).EEA (FST AG1).EEA (FST AG2).EEA (FST g1).fEEA (FST g2).fEEA
        (FST TG3).EEA (FST t2).fEEA (FST t1).fEEA /\
    (FST TG3).VD = (FST AG3).VD /\ SND TG3 = SND AG3 /\
    (FST t1).fVD = (FST g1').fVD /\ (FST t2).fVD = (FST g2').fVD /\
    SND t1 = SND g1' /\ SND t2 = SND g2' /\
    (!e. e IN (FST AG1).EG ==>
         (FST TG3).sourceG ((FST t1).fEG e) = (FST t1).fVG ((FST AG1).sourceG e) /\
         (FST TG3).targetG ((FST t1).fEG e) = (FST t1).fVG ((FST AG1).targetG e)) /\
    (!e. e IN (FST AG2).EG ==>
         (FST TG3).sourceG ((FST t2).fEG e) = (FST t2).fVG ((FST AG2).sourceG e) /\
         (FST TG3).targetG ((FST t2).fEG e) = (FST t2).fVG ((FST AG2).targetG e)) /\
    (!e. e IN (FST AG1).ENA ==>
         (FST TG3).sourceNA ((FST t1).fENA e) = (FST t1).fVG ((FST AG1).sourceNA e) /\
         (FST TG3).targetNA ((FST t1).fENA e) = (FST t1).fVD ((FST AG1).targetNA e)) /\
    (!e. e IN (FST AG2).ENA ==>
         (FST TG3).sourceNA ((FST t2).fENA e) = (FST t2).fVG ((FST AG2).sourceNA e) /\
         (FST TG3).targetNA ((FST t2).fENA e) = (FST t2).fVD ((FST AG2).targetNA e)) /\
    (!e. e IN (FST AG1).EEA ==>
         (FST TG3).sourceEA ((FST t1).fEEA e) = (FST t1).fEG ((FST AG1).sourceEA e) /\
         (FST TG3).targetEA ((FST t1).fEEA e) = (FST t1).fVD ((FST AG1).targetEA e)) /\
    (!e. e IN (FST AG2).EEA ==>
         (FST TG3).sourceEA ((FST t2).fEEA e) = (FST t2).fEG ((FST AG2).sourceEA e) /\
         (FST TG3).targetEA ((FST t2).fEEA e) = (FST t2).fVD ((FST AG2).targetEA e))
End

(* aux for 13.13: the test graph T exists *)
Theorem fagt_13_13_aux_ex:
  !(AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3 g1 g2 g1' g2'.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    wf_egraph (FST AG0) /\
    is_egmor (FST AG0) (FST AG1) (FST g1) /\ is_egmor (FST AG0) (FST AG2) (FST g2) /\
    (!a. a IN (FST AG0).VD ==>
         (FST g1').fVD ((FST g1).fVD a) = (FST g2').fVD ((FST g2).fVD a)) ==>
    ?TG3 t1 t2. tpo AG0 AG1 AG2 AG3 g1 g2 g1' g2' TG3 t1 t2
Proof
  rpt gen_tac >> strip_tac >>
  `?DV fV gV. spo (FST AG0).VG (FST AG1).VG (FST AG2).VG (FST g1).fVG (FST g2).fVG DV fV gV` by
    metis_tac[spo_exists] >>
  `?DE fE gE. spo (FST AG0).EG (FST AG1).EG (FST AG2).EG (FST g1).fEG (FST g2).fEG DE fE gE` by
    metis_tac[spo_exists] >>
  `?DN fN gN. spo (FST AG0).ENA (FST AG1).ENA (FST AG2).ENA (FST g1).fENA (FST g2).fENA DN fN gN` by
    metis_tac[spo_exists] >>
  `?DA fA gA. spo (FST AG0).EEA (FST AG1).EEA (FST AG2).EEA (FST g1).fEEA (FST g2).fEEA DA fA gA` by
    metis_tac[spo_exists] >>
  qabbrev_tac `fD = (FST g2').fVD` >>
  qabbrev_tac `gD = (FST g1').fVD` >>
  fs[fagt_8_1_egmor_def, fagt_8_1_def] >>
  `!a. a IN (FST AG0).VG ==> gV ((FST g1).fVG a) = fV ((FST g2).fVG a)` by
    metis_tac[spo_comm] >>
  `!a. a IN (FST AG0).EG ==> gE ((FST g1).fEG a) = fE ((FST g2).fEG a)` by
    metis_tac[spo_comm] >>
  `!a. a IN (FST AG0).ENA ==> gN ((FST g1).fENA a) = fN ((FST g2).fENA a)` by
    metis_tac[spo_comm] >>
  `!a. a IN (FST AG0).EEA ==> gA ((FST g1).fEEA a) = fA ((FST g2).fEEA a)` by
    metis_tac[spo_comm] >>
  `!a. a IN (FST AG0).EG ==>
       gV ((FST AG1).sourceG ((FST g1).fEG a)) = fV ((FST AG2).sourceG ((FST g2).fEG a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).EG`, `(FST AG1).EG`, `(FST AG2).EG`, `(FST g1).fEG`, `(FST g2).fEG`,
               `DE`, `fE`, `gE`, `\e. gV ((FST AG1).sourceG e)`, `\e. fV ((FST AG2).sourceG e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  `!a. a IN (FST AG0).EG ==>
       gV ((FST AG1).targetG ((FST g1).fEG a)) = fV ((FST AG2).targetG ((FST g2).fEG a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).EG`, `(FST AG1).EG`, `(FST AG2).EG`, `(FST g1).fEG`, `(FST g2).fEG`,
               `DE`, `fE`, `gE`, `\e. gV ((FST AG1).targetG e)`, `\e. fV ((FST AG2).targetG e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  `!a. a IN (FST AG0).ENA ==>
       gV ((FST AG1).sourceNA ((FST g1).fENA a)) = fV ((FST AG2).sourceNA ((FST g2).fENA a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).ENA`, `(FST AG1).ENA`, `(FST AG2).ENA`, `(FST g1).fENA`, `(FST g2).fENA`,
               `DN`, `fN`, `gN`, `\e. gV ((FST AG1).sourceNA e)`, `\e. fV ((FST AG2).sourceNA e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  `!a. a IN (FST AG0).ENA ==>
       gD ((FST AG1).targetNA ((FST g1).fENA a)) = fD ((FST AG2).targetNA ((FST g2).fENA a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).ENA`, `(FST AG1).ENA`, `(FST AG2).ENA`, `(FST g1).fENA`, `(FST g2).fENA`,
               `DN`, `fN`, `gN`, `\e. gD ((FST AG1).targetNA e)`, `\e. fD ((FST AG2).targetNA e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  `!a. a IN (FST AG0).EEA ==>
       gE ((FST AG1).sourceEA ((FST g1).fEEA a)) = fE ((FST AG2).sourceEA ((FST g2).fEEA a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).EEA`, `(FST AG1).EEA`, `(FST AG2).EEA`, `(FST g1).fEEA`, `(FST g2).fEEA`,
               `DA`, `fA`, `gA`, `\e. gE ((FST AG1).sourceEA e)`, `\e. fE ((FST AG2).sourceEA e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  `!a. a IN (FST AG0).EEA ==>
       gD ((FST AG1).targetEA ((FST g1).fEEA a)) = fD ((FST AG2).targetEA ((FST g2).fEEA a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).EEA`, `(FST AG1).EEA`, `(FST AG2).EEA`, `(FST g1).fEEA`, `(FST g2).fEEA`,
               `DA`, `fA`, `gA`, `\e. gD ((FST AG1).targetEA e)`, `\e. fD ((FST AG2).targetEA e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  qexistsl_tac [`(<| VG := DV; EG := DE; VD := (FST AG3).VD; ENA := DN; EEA := DA;
       sourceG := po_med (FST AG1).EG (FST AG2).EG DE fE gE (\e. fV ((FST AG2).sourceG e)) (\e. gV ((FST AG1).sourceG e));
       targetG := po_med (FST AG1).EG (FST AG2).EG DE fE gE (\e. fV ((FST AG2).targetG e)) (\e. gV ((FST AG1).targetG e));
       sourceNA := po_med (FST AG1).ENA (FST AG2).ENA DN fN gN (\e. fV ((FST AG2).sourceNA e)) (\e. gV ((FST AG1).sourceNA e));
       targetNA := po_med (FST AG1).ENA (FST AG2).ENA DN fN gN (\e. fD ((FST AG2).targetNA e)) (\e. gD ((FST AG1).targetNA e));
       sourceEA := po_med (FST AG1).EEA (FST AG2).EEA DA fA gA (\e. fE ((FST AG2).sourceEA e)) (\e. gE ((FST AG1).sourceEA e));
       targetEA := po_med (FST AG1).EEA (FST AG2).EEA DA fA gA (\e. fD ((FST AG2).targetEA e)) (\e. gD ((FST AG1).targetEA e)) |>, SND AG3)`,
    `(<| fVG := gV; fVD := gD; fEG := gE; fENA := gN; fEEA := gA |>, SND g1')`,
    `(<| fVG := fV; fVD := fD; fEG := fE; fENA := fN; fEEA := fA |>, SND g2')`] >>
  simp[tpo_def] >> rpt conj_tac >> rpt strip_tac >> fs[] >>
  unabbrev_all_tac >> simp[]
QED

(* aux for 13.13: a retract of a set pushout over the same legs is a set pushout *)
Theorem fagt_13_13_aux_set:
  !A B C f g D f' g' D' t2 t1 p q.
    spo A B C f g D' t2 t1 /\
    (!c. c IN C ==> f' c IN D) /\ (!b. b IN B ==> g' b IN D) /\
    (!c. c NOTIN C ==> f' c = ARB) /\ (!b. b NOTIN B ==> g' b = ARB) /\
    (!a. a IN A ==> g' (f a) = f' (g a)) /\
    (!b. b IN B ==> p (g' b) = t1 b) /\ (!c. c IN C ==> p (f' c) = t2 c) /\
    (!b. b IN B ==> q (t1 b) = g' b) /\ (!c. c IN C ==> q (t2 c) = f' c) /\
    (!x. x IN D ==> p x IN D' /\ q (p x) = x) ==>
    spo A B C f g D f' g'
Proof
  rpt strip_tac >>
  `!z. z IN D' ==> (?b. b IN B /\ t1 b = z) \/ (?c. c IN C /\ t2 c = z)` by
    fs[spo_def] >>
  `!x. po_ok B C x ==> po_val t2 t1 x = p (po_val f' g' x)` by
    (Cases >> simp[po_ok_def, po_val_def]) >>
  simp[spo_def] >> rpt conj_tac
  >- (rpt strip_tac >> `p z IN D'` by metis_tac[] >> metis_tac[])
  >> rpt strip_tac >> eq_tac
  >- (strip_tac >>
      `po_val t2 t1 u = po_val t2 t1 v` by metis_tac[] >>
      fs[spo_def] >> metis_tac[])
  >> strip_tac >> irule spo_aux_1 >> qexists_tac `A` >> simp[] >> metis_tac[]
QED

(* aux for 13.13: the test graph is an attributed graph *)
Theorem fagt_13_13_aux_obj:
  !SIG Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3
     g1 g2 g1' g2' TG3 t1 t2.
    tpo AG0 AG1 AG2 AG3 g1 g2 g1' g2' TG3 t1 t2 /\
    g1' IN (AGraphs SIG Sd).hom AG1 AG3 /\ g2' IN (AGraphs SIG Sd).hom AG2 AG3 ==>
    TG3 IN (AGraphs SIG Sd).obj
Proof
  rpt gen_tac >> strip_tac >>
  `is_attr_graph SIG Sd (FST AG1) (SND AG1) /\ is_attr_graph SIG Sd (FST AG2) (SND AG2) /\
   is_attr_graph SIG Sd (FST AG3) (SND AG3) /\
   is_egmor (FST AG1) (FST AG3) (FST g1') /\ is_egmor (FST AG2) (FST AG3) (FST g2')` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `wf_egraph (FST AG1) /\ wf_egraph (FST AG2)` by fs[fagt_8_4_def] >>
  qpat_x_assum `tpo _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [tpo_def]) >>
  imp_res_tac fagt_8_12_aux_spo >>
  qpat_x_assum `is_egmor (FST AG1) _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_egmor (FST AG2) _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  simp[fagt_8_6_def] >>
  `wf_egraph (FST TG3)` suffices_by (strip_tac >> fs[fagt_8_4_def]) >>
  qpat_x_assum `wf_egraph (FST AG1)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `wf_egraph (FST AG2)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  rewrite_tac[fagt_8_1_def] >> rpt conj_tac >> rpt strip_tac
  >- (qpat_x_assum `!z. z IN (FST TG3).EG ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
  >- (qpat_x_assum `!z. z IN (FST TG3).EG ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
  >- (qpat_x_assum `!z. z IN (FST TG3).ENA ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
  >- (qpat_x_assum `!z. z IN (FST TG3).ENA ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
  >- (qpat_x_assum `!z. z IN (FST TG3).EEA ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
  >> qpat_x_assum `!z. z IN (FST TG3).EEA ==> _` (drule_then strip_assume_tac) >>
  rw[] >> metis_tac[]
QED

(* aux for 13.13: the legs t1, t2 of the test graph are morphisms *)
Theorem fagt_13_13_aux_thom:
  !SIG Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3
     g1 g2 g1' g2' TG3 t1 t2.
    tpo AG0 AG1 AG2 AG3 g1 g2 g1' g2' TG3 t1 t2 /\
    g1' IN (AGraphs SIG Sd).hom AG1 AG3 /\ g2' IN (AGraphs SIG Sd).hom AG2 AG3 ==>
    t1 IN (AGraphs SIG Sd).hom AG1 TG3 /\ t2 IN (AGraphs SIG Sd).hom AG2 TG3
Proof
  rpt gen_tac >> strip_tac >>
  `TG3 IN (AGraphs SIG Sd).obj` by metis_tac[fagt_13_13_aux_obj] >>
  `is_attr_gmor SIG Sd (FST AG1) (SND AG1) (FST AG3) (SND AG3) (FST g1') (SND g1') /\
   is_attr_gmor SIG Sd (FST AG2) (SND AG2) (FST AG3) (SND AG3) (FST g2') (SND g2')` by
    fs[fagt_8_6_def] >>
  `is_attr_graph SIG Sd (FST TG3) (SND TG3)` by fs[fagt_8_6_def] >>
  qpat_x_assum `is_attr_gmor _ _ (FST AG1) _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_x_assum `is_attr_gmor _ _ (FST AG2) _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  `wf_egraph (FST AG1) /\ wf_egraph (FST AG2)` by fs[fagt_8_4_def] >>
  qpat_x_assum `tpo _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [tpo_def]) >>
  imp_res_tac fagt_8_12_aux_spo >>
  qpat_x_assum `is_egmor (FST AG1) _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_egmor (FST AG2) _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `wf_egraph (FST AG1)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `wf_egraph (FST AG2)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  conj_tac >> irule fagt_8_12_aux_homI >> ASM_REWRITE_TAC [] >>
  rpt conj_tac >> rpt strip_tac >> fs[fagt_8_1_egmor_def]
QED

(* aux for 13.13: the test square commutes *)
Theorem fagt_13_13_aux_tcomm:
  !SIG Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3
     g1 g2 g1' g2' TG3 t1 t2.
    tpo AG0 AG1 AG2 AG3 g1 g2 g1' g2' TG3 t1 t2 /\
    g1 IN (AGraphs SIG Sd).hom AG0 AG1 /\ g2 IN (AGraphs SIG Sd).hom AG0 AG2 /\
    (AGraphs SIG Sd).comp AG0 AG2 AG3 g2' g2 = (AGraphs SIG Sd).comp AG0 AG1 AG3 g1' g1 ==>
    (AGraphs SIG Sd).comp AG0 AG2 TG3 t2 g2 = (AGraphs SIG Sd).comp AG0 AG1 TG3 t1 g1
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `_.comp AG0 AG2 AG3 _ _ = _` (strip_assume_tac o MATCH_MP fagt_8_12_aux_commpt) >>
  `is_egmor (FST AG0) (FST AG1) (FST g1) /\ is_egmor (FST AG0) (FST AG2) (FST g2)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  qpat_x_assum `is_egmor (FST AG0) (FST AG1) _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_egmor (FST AG0) (FST AG2) _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `tpo _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [tpo_def]) >>
  `!a. a IN (FST AG0).VG ==> (FST t2).fVG ((FST g2).fVG a) = (FST t1).fVG ((FST g1).fVG a)` by
    (rpt strip_tac >> irule spo_comm >>
     qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!a. a IN (FST AG0).EG ==> (FST t2).fEG ((FST g2).fEG a) = (FST t1).fEG ((FST g1).fEG a)` by
    (rpt strip_tac >> irule spo_comm >>
     qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!a. a IN (FST AG0).ENA ==> (FST t2).fENA ((FST g2).fENA a) = (FST t1).fENA ((FST g1).fENA a)` by
    (rpt strip_tac >> irule spo_comm >>
     qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!a. a IN (FST AG0).EEA ==> (FST t2).fEEA ((FST g2).fEEA a) = (FST t1).fEEA ((FST g1).fEEA a)` by
    (rpt strip_tac >> irule spo_comm >>
     qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  simp[fagt_8_6_def, egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >> rw[]
QED

(* aux for 13.13: the morphism back from the test graph to AG3 *)
Definition tback_def:
  tback (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) (AG2 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) (AG3 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) (TG3 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
        (g1' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) (g2' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
        (t1 : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) (t2 : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) =
    (<| fVG := po_med (FST AG1).VG (FST AG2).VG (FST TG3).VG (FST t2).fVG (FST t1).fVG
                 (FST g2').fVG (FST g1').fVG;
        fVD := (\v. if v IN (FST AG3).VD then v else ARB);
        fEG := po_med (FST AG1).EG (FST AG2).EG (FST TG3).EG (FST t2).fEG (FST t1).fEG
                 (FST g2').fEG (FST g1').fEG;
        fENA := po_med (FST AG1).ENA (FST AG2).ENA (FST TG3).ENA (FST t2).fENA (FST t1).fENA
                 (FST g2').fENA (FST g1').fENA;
        fEEA := po_med (FST AG1).EEA (FST AG2).EEA (FST TG3).EEA (FST t2).fEEA (FST t1).fEEA
                 (FST g2').fEEA (FST g1').fEEA |>,
     (\s x. if x IN (SND AG3).carrier s then x else ARB))
End

(* aux for 13.13: tback is a morphism and splits t1, t2 back to g1', g2' *)
Theorem fagt_13_13_aux_back:
  !SIG Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3
     g1 g2 g1' g2' TG3 t1 t2.
    tpo AG0 AG1 AG2 AG3 g1 g2 g1' g2' TG3 t1 t2 /\
    g1 IN (AGraphs SIG Sd).hom AG0 AG1 /\ g2 IN (AGraphs SIG Sd).hom AG0 AG2 /\
    g1' IN (AGraphs SIG Sd).hom AG1 AG3 /\ g2' IN (AGraphs SIG Sd).hom AG2 AG3 /\
    (AGraphs SIG Sd).comp AG0 AG2 AG3 g2' g2 = (AGraphs SIG Sd).comp AG0 AG1 AG3 g1' g1 ==>
    tback AG1 AG2 AG3 TG3 g1' g2' t1 t2 IN (AGraphs SIG Sd).hom TG3 AG3 /\
    (AGraphs SIG Sd).comp AG1 TG3 AG3 (tback AG1 AG2 AG3 TG3 g1' g2' t1 t2) t1 = g1' /\
    (AGraphs SIG Sd).comp AG2 TG3 AG3 (tback AG1 AG2 AG3 TG3 g1' g2' t1 t2) t2 = g2'
Proof
  rpt gen_tac >> strip_tac >>
  `TG3 IN (AGraphs SIG Sd).obj` by metis_tac[fagt_13_13_aux_obj] >>
  `t1 IN (AGraphs SIG Sd).hom AG1 TG3 /\ t2 IN (AGraphs SIG Sd).hom AG2 TG3` by
    metis_tac[fagt_13_13_aux_thom] >>
  imp_res_tac fagt_8_12_aux_homarb >>
  qpat_x_assum `_.comp AG0 AG2 AG3 g2' g2 = _` (strip_assume_tac o MATCH_MP fagt_8_12_aux_commpt) >>
  `is_attr_gmor SIG Sd (FST AG1) (SND AG1) (FST AG3) (SND AG3) (FST g1') (SND g1') /\
   is_attr_gmor SIG Sd (FST AG2) (SND AG2) (FST AG3) (SND AG3) (FST g2') (SND g2') /\
   is_attr_gmor SIG Sd (FST AG0) (SND AG0) (FST AG1) (SND AG1) (FST g1) (SND g1) /\
   is_attr_gmor SIG Sd (FST AG0) (SND AG0) (FST AG2) (SND AG2) (FST g2) (SND g2)` by
    fs[fagt_8_6_def] >>
  `is_attr_graph SIG Sd (FST TG3) (SND TG3) /\ is_attr_graph SIG Sd (FST AG3) (SND AG3)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  qpat_x_assum `tpo _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [tpo_def]) >>
  `!b. b IN (FST AG1).VG ==>
       po_med (FST AG1).VG (FST AG2).VG (FST TG3).VG (FST t2).fVG (FST t1).fVG (FST g2').fVG (FST g1').fVG
         ((FST t1).fVG b) = (FST g1').fVG b` by
    (rpt strip_tac >> irule spo_med_INL >>
     qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG2).VG ==>
       po_med (FST AG1).VG (FST AG2).VG (FST TG3).VG (FST t2).fVG (FST t1).fVG (FST g2').fVG (FST g1').fVG
         ((FST t2).fVG b) = (FST g2').fVG b` by
    (rpt strip_tac >> irule spo_med_INR >>
     qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG1).EG ==>
       po_med (FST AG1).EG (FST AG2).EG (FST TG3).EG (FST t2).fEG (FST t1).fEG (FST g2').fEG (FST g1').fEG
         ((FST t1).fEG b) = (FST g1').fEG b` by
    (rpt strip_tac >> irule spo_med_INL >>
     qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG2).EG ==>
       po_med (FST AG1).EG (FST AG2).EG (FST TG3).EG (FST t2).fEG (FST t1).fEG (FST g2').fEG (FST g1').fEG
         ((FST t2).fEG b) = (FST g2').fEG b` by
    (rpt strip_tac >> irule spo_med_INR >>
     qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG1).ENA ==>
       po_med (FST AG1).ENA (FST AG2).ENA (FST TG3).ENA (FST t2).fENA (FST t1).fENA (FST g2').fENA (FST g1').fENA
         ((FST t1).fENA b) = (FST g1').fENA b` by
    (rpt strip_tac >> irule spo_med_INL >>
     qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG2).ENA ==>
       po_med (FST AG1).ENA (FST AG2).ENA (FST TG3).ENA (FST t2).fENA (FST t1).fENA (FST g2').fENA (FST g1').fENA
         ((FST t2).fENA b) = (FST g2').fENA b` by
    (rpt strip_tac >> irule spo_med_INR >>
     qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG1).EEA ==>
       po_med (FST AG1).EEA (FST AG2).EEA (FST TG3).EEA (FST t2).fEEA (FST t1).fEEA (FST g2').fEEA (FST g1').fEEA
         ((FST t1).fEEA b) = (FST g1').fEEA b` by
    (rpt strip_tac >> irule spo_med_INL >>
     qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG2).EEA ==>
       po_med (FST AG1).EEA (FST AG2).EEA (FST TG3).EEA (FST t2).fEEA (FST t1).fEEA (FST g2').fEEA (FST g1').fEEA
         ((FST t2).fEEA b) = (FST g2').fEEA b` by
    (rpt strip_tac >> irule spo_med_INR >>
     qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `wf_egraph (FST AG1) /\ wf_egraph (FST AG2) /\ is_alg SIG (SND AG3)` by
    fs[fagt_8_4_mor_def, fagt_8_4_def] >>
  qpat_x_assum `wf_egraph (FST AG1)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `wf_egraph (FST AG2)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_assum `is_attr_gmor _ _ (FST AG1) _ (FST AG3) _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def, fagt_8_1_egmor_def]) >>
  qpat_assum `is_attr_gmor _ _ (FST AG2) _ (FST AG3) _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def, fagt_8_1_egmor_def]) >>
  rpt conj_tac
  >- (`is_attr_graph SIG Sd (FST TG3) (SND AG3)` by metis_tac[] >>
      irule fagt_8_12_aux_homI >>
      REWRITE_TAC [tback_def, pairTheory.FST, pairTheory.SND, fagt_8_1_egmor_def] >>
      qpat_assum `SND TG3 = _` (fn th => REWRITE_TAC [th]) >>
      qpat_assum `(FST TG3).VD = _` (fn th => REWRITE_TAC [th]) >>
      simp_tac (srw_ss()) [] >> rpt conj_tac >>
      FIRST [
        first_assum ACCEPT_TAC,
        irule fagt_8_12_aux_idhom >> first_assum ACCEPT_TAC,
        (qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) ORELSE
            qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) ORELSE
            qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) ORELSE
            qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover)) >>
          conj_tac >> rpt strip_tac >> asm_simp_tac (srw_ss()) [] >> NO_TAC,
        (qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) ORELSE
            qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover)) >>
          conj_tac >> rpt strip_tac >> asm_simp_tac (srw_ss()) [] >>
          `!v. v IN (FST AG1).VD ==> (FST g1').fVD v IN (FST AG3).VD` by metis_tac[] >>
          `!v. v IN (FST AG2).VD ==> (FST g2').fVD v IN (FST AG3).VD` by metis_tac[] >>
          rw[] >> metis_tac[] >> NO_TAC,
        rpt strip_tac >> rw[po_med_def] >> NO_TAC,
        rpt strip_tac >> rfs[] >> NO_TAC,
        rpt strip_tac >>
          `(FST AG3).VD = BIGUNION (IMAGE (SND AG3).carrier Sd)` by fs[fagt_8_4_def] >>
          `x IN (FST AG3).VD` by
            (qpat_assum `(FST AG3).VD = _` (fn th => REWRITE_TAC [th]) >>
             REWRITE_TAC [IN_BIGUNION_IMAGE] >> qexists_tac `s` >> ASM_REWRITE_TAC []) >>
          ASM_REWRITE_TAC []])
  >- (qspecl_then [`SIG`,`Sd`,`AG1`,`TG3`,`AG3`,`tback AG1 AG2 AG3 TG3 g1' g2' t1 t2`,`t1`,`g1'`]
        mp_tac fagt_8_12_aux_comp >>
      impl_tac >- ASM_REWRITE_TAC [] >>
      disch_then (fn th => REWRITE_TAC [th]) >> simp[tback_def] >>
      fs[fagt_B_8_def])
  >> qspecl_then [`SIG`,`Sd`,`AG2`,`TG3`,`AG3`,`tback AG1 AG2 AG3 TG3 g1' g2' t1 t2`,`t2`,`g2'`]
       mp_tac fagt_8_12_aux_comp >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (fn th => REWRITE_TAC [th]) >> simp[tback_def] >>
  fs[fagt_B_8_def]
QED

(* aux for 13.13: identity and closure laws of AGraphs *)
Theorem fagt_13_13_aux_catlaw:
  !SIG Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B C f g.
    A IN (AGraphs SIG Sd).obj /\ B IN (AGraphs SIG Sd).obj /\ C IN (AGraphs SIG Sd).obj /\
    f IN (AGraphs SIG Sd).hom A B /\ g IN (AGraphs SIG Sd).hom B C ==>
    (AGraphs SIG Sd).comp A B B ((AGraphs SIG Sd).id B) f = f /\
    (AGraphs SIG Sd).comp A B C g f IN (AGraphs SIG Sd).hom A C /\
    (AGraphs SIG Sd).id A IN (AGraphs SIG Sd).hom A A
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`] mp_tac fagt_8_12_aux_cat >>
  rewrite_tac[fagt_2_10_def] >> strip_tac >> metis_tac[]
QED

(* aux for 13.13: each graph part of a pushout in AGraphs is a pushout of sets *)
Theorem fagt_13_13_aux_spo:
  !SIG Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3 g1 g2 g1' g2'.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (g1,g2) (g2',g1') ==>
    spo (FST AG0).VG (FST AG1).VG (FST AG2).VG (FST g1).fVG (FST g2).fVG
        (FST AG3).VG (FST g2').fVG (FST g1').fVG /\
    spo (FST AG0).EG (FST AG1).EG (FST AG2).EG (FST g1).fEG (FST g2).fEG
        (FST AG3).EG (FST g2').fEG (FST g1').fEG /\
    spo (FST AG0).ENA (FST AG1).ENA (FST AG2).ENA (FST g1).fENA (FST g2).fENA
        (FST AG3).ENA (FST g2').fENA (FST g1').fENA /\
    spo (FST AG0).EEA (FST AG1).EEA (FST AG2).EEA (FST g1).fEEA (FST g2).fEEA
        (FST AG3).EEA (FST g2').fEEA (FST g1').fEEA
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  `is_category (AGraphs SIG Sd)` by simp[fagt_8_12_aux_cat] >>
  qpat_assum `is_category _` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `wf_egraph (FST AG0) /\ is_egmor (FST AG0) (FST AG1) (FST g1) /\
   is_egmor (FST AG0) (FST AG2) (FST g2)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  qpat_assum `_.comp AG0 AG2 AG3 g2' g2 = _` (strip_assume_tac o MATCH_MP fagt_8_12_aux_commpt) >>
  qspecl_then [`AG0`,`AG1`,`AG2`,`AG3`,`g1`,`g2`,`g1'`,`g2'`] mp_tac fagt_13_13_aux_ex >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`TG3`,`t1`,`t2`] assume_tac) >>
  `TG3 IN (AGraphs SIG Sd).obj` by metis_tac[fagt_13_13_aux_obj] >>
  `t1 IN (AGraphs SIG Sd).hom AG1 TG3 /\ t2 IN (AGraphs SIG Sd).hom AG2 TG3` by
    metis_tac[fagt_13_13_aux_thom] >>
  `(AGraphs SIG Sd).comp AG0 AG2 TG3 t2 g2 = (AGraphs SIG Sd).comp AG0 AG1 TG3 t1 g1` by
    metis_tac[fagt_13_13_aux_tcomm] >>
  qabbrev_tac `b = tback AG1 AG2 AG3 TG3 g1' g2' t1 t2` >>
  `b IN (AGraphs SIG Sd).hom TG3 AG3 /\
   (AGraphs SIG Sd).comp AG1 TG3 AG3 b t1 = g1' /\
   (AGraphs SIG Sd).comp AG2 TG3 AG3 b t2 = g2'` by
    (simp[Abbr `b`] >> irule fagt_13_13_aux_back >> simp[] >> metis_tac[]) >>
  `?u. u IN (AGraphs SIG Sd).hom AG3 TG3 /\
       (AGraphs SIG Sd).comp AG1 AG3 TG3 u g1' = t1 /\
       (AGraphs SIG Sd).comp AG2 AG3 TG3 u g2' = t2` by
    (first_x_assum (qspecl_then [`TG3`,`t1`,`t2`] mp_tac) >> simp[EXISTS_UNIQUE_THM] >>
     metis_tac[]) >>
  `(AGraphs SIG Sd).comp AG3 TG3 AG3 b u = (AGraphs SIG Sd).id AG3` by
    (qpat_x_assum `!X h k. _` (qspecl_then [`AG3`,`g1'`,`g2'`] mp_tac) >>
     impl_tac >- simp[] >>
     simp[EXISTS_UNIQUE_THM] >> strip_tac >> first_x_assum irule >>
     `(AGraphs SIG Sd).comp AG1 AG3 AG3 ((AGraphs SIG Sd).comp AG3 TG3 AG3 b u) g1' =
      (AGraphs SIG Sd).comp AG1 TG3 AG3 b ((AGraphs SIG Sd).comp AG1 AG3 TG3 u g1')` by
       (irule fagt_8_11_c1_aux_comp_assoc >> simp[]) >>
     `(AGraphs SIG Sd).comp AG2 AG3 AG3 ((AGraphs SIG Sd).comp AG3 TG3 AG3 b u) g2' =
      (AGraphs SIG Sd).comp AG2 TG3 AG3 b ((AGraphs SIG Sd).comp AG2 AG3 TG3 u g2')` by
       (irule fagt_8_11_c1_aux_comp_assoc >> simp[]) >>
     `(AGraphs SIG Sd).comp AG1 AG3 AG3 ((AGraphs SIG Sd).id AG3) g1' = g1' /\
      (AGraphs SIG Sd).comp AG2 AG3 AG3 ((AGraphs SIG Sd).id AG3) g2' = g2' /\
      (AGraphs SIG Sd).comp AG3 TG3 AG3 b u IN (AGraphs SIG Sd).hom AG3 AG3 /\
      (AGraphs SIG Sd).id AG3 IN (AGraphs SIG Sd).hom AG3 AG3` by
       metis_tac[fagt_13_13_aux_catlaw] >>
     ASM_REWRITE_TAC []) >>
  imp_res_tac fagt_8_12_aux_homarb >>
  qspecl_then [`SIG`,`Sd`,`AG3`,`TG3`,`AG3`,`b`,`u`,`(AGraphs SIG Sd).id AG3`]
    mp_tac fagt_8_12_aux_comp >>
  impl_tac >- simp[fagt_8_6_def, egmor_id_def] >>
  ASM_REWRITE_TAC [] >> simp[fagt_8_6_def, egmor_id_def] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`AG1`,`AG3`,`TG3`,`u`,`g1'`,`t1`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- ASM_REWRITE_TAC [] >> ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`AG2`,`AG3`,`TG3`,`u`,`g2'`,`t2`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- ASM_REWRITE_TAC [] >> ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`AG1`,`TG3`,`AG3`,`b`,`t1`,`g1'`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- ASM_REWRITE_TAC [] >> ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`AG2`,`TG3`,`AG3`,`b`,`t2`,`g2'`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- ASM_REWRITE_TAC [] >> ASM_REWRITE_TAC [] >> strip_tac >>
  `is_egmor (FST AG1) (FST AG3) (FST g1') /\ is_egmor (FST AG2) (FST AG3) (FST g2') /\
   is_egmor (FST AG3) (FST TG3) (FST u)` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  fs[fagt_8_1_egmor_def] >>
  qpat_x_assum `tpo _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [tpo_def]) >>
  qpat_x_assum `Abbrev (b = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `!A B Cc D f g h. _` kall_tac >> qpat_x_assum `!A B Cc g f. _` kall_tac >>
  qpat_x_assum `!A B f. _` kall_tac >> qpat_x_assum `!A. _` kall_tac >>
  qpat_x_assum `!X h k. _` kall_tac >> qpat_x_assum `b = _` kall_tac >>
  rpt conj_tac
  >- (qspecl_then [`(FST AG0).VG`,`(FST AG1).VG`,`(FST AG2).VG`,`(FST g1).fVG`,`(FST g2).fVG`,
                       `(FST AG3).VG`,`(FST g2').fVG`,`(FST g1').fVG`,`(FST TG3).VG`,
                       `(FST t2).fVG`,`(FST t1).fVG`,`(FST u).fVG`,`(FST b).fVG`] irule fagt_13_13_aux_set >>
      rpt conj_tac >>
      TRY (map_every qexists_tac [`TG3`,`b`,`t1`,`t2`,`u`] >> rpt conj_tac) >>
      rpt strip_tac >> TRY conj_tac >>
      FIRST [FIRST_ASSUM ACCEPT_TAC,
             FIRST_ASSUM (fn th => MATCH_MP_TAC th >> FIRST_ASSUM ACCEPT_TAC),
             res_tac >> ASM_REWRITE_TAC [] >> NO_TAC])
  >- (qspecl_then [`(FST AG0).EG`,`(FST AG1).EG`,`(FST AG2).EG`,`(FST g1).fEG`,`(FST g2).fEG`,
                       `(FST AG3).EG`,`(FST g2').fEG`,`(FST g1').fEG`,`(FST TG3).EG`,
                       `(FST t2).fEG`,`(FST t1).fEG`,`(FST u).fEG`,`(FST b).fEG`] irule fagt_13_13_aux_set >>
      rpt conj_tac >>
      TRY (map_every qexists_tac [`TG3`,`b`,`t1`,`t2`,`u`] >> rpt conj_tac) >>
      rpt strip_tac >> TRY conj_tac >>
      FIRST [FIRST_ASSUM ACCEPT_TAC,
             FIRST_ASSUM (fn th => MATCH_MP_TAC th >> FIRST_ASSUM ACCEPT_TAC),
             res_tac >> ASM_REWRITE_TAC [] >> NO_TAC])
  >- (qspecl_then [`(FST AG0).ENA`,`(FST AG1).ENA`,`(FST AG2).ENA`,`(FST g1).fENA`,`(FST g2).fENA`,
                       `(FST AG3).ENA`,`(FST g2').fENA`,`(FST g1').fENA`,`(FST TG3).ENA`,
                       `(FST t2).fENA`,`(FST t1).fENA`,`(FST u).fENA`,`(FST b).fENA`] irule fagt_13_13_aux_set >>
      rpt conj_tac >>
      TRY (map_every qexists_tac [`TG3`,`b`,`t1`,`t2`,`u`] >> rpt conj_tac) >>
      rpt strip_tac >> TRY conj_tac >>
      FIRST [FIRST_ASSUM ACCEPT_TAC,
             FIRST_ASSUM (fn th => MATCH_MP_TAC th >> FIRST_ASSUM ACCEPT_TAC),
             res_tac >> ASM_REWRITE_TAC [] >> NO_TAC])
  >- (qspecl_then [`(FST AG0).EEA`,`(FST AG1).EEA`,`(FST AG2).EEA`,`(FST g1).fEEA`,`(FST g2).fEEA`,
                       `(FST AG3).EEA`,`(FST g2').fEEA`,`(FST g1').fEEA`,`(FST TG3).EEA`,
                       `(FST t2).fEEA`,`(FST t1).fEEA`,`(FST u).fEEA`,`(FST b).fEEA`] irule fagt_13_13_aux_set >>
      rpt conj_tac >>
      TRY (map_every qexists_tac [`TG3`,`b`,`t1`,`t2`,`u`] >> rpt conj_tac) >>
      rpt strip_tac >> TRY conj_tac >>
      FIRST [FIRST_ASSUM ACCEPT_TAC,
             FIRST_ASSUM (fn th => MATCH_MP_TAC th >> FIRST_ASSUM ACCEPT_TAC),
             res_tac >> ASM_REWRITE_TAC [] >> NO_TAC])
QED

(* aux for 13.13: equation f o g = h of egraph morphisms, pointwise *)
Theorem fagt_13_13_aux_ceq:
  !G f g h.
    (!v. v NOTIN G.VG ==> h.fVG v = ARB) /\ (!v. v NOTIN G.VD ==> h.fVD v = ARB) /\
    (!e. e NOTIN G.EG ==> h.fEG e = ARB) /\ (!e. e NOTIN G.ENA ==> h.fENA e = ARB) /\
    (!e. e NOTIN G.EEA ==> h.fEEA e = ARB) ==>
    (egmor_comp G f g = h <=>
     (!v. v IN G.VG ==> f.fVG (g.fVG v) = h.fVG v) /\
     (!v. v IN G.VD ==> f.fVD (g.fVD v) = h.fVD v) /\
     (!e. e IN G.EG ==> f.fEG (g.fEG e) = h.fEG e) /\
     (!e. e IN G.ENA ==> f.fENA (g.fENA e) = h.fENA e) /\
     (!e. e IN G.EEA ==> f.fEEA (g.fEEA e) = h.fEEA e))
Proof
  rpt strip_tac >>
  simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  eq_tac >> rpt strip_tac >> rw[] >> fs[] >>
  rpt (first_x_assum (qspec_then `v` mp_tac) >> simp[] >> NO_TAC) >>
  rpt (first_x_assum (qspec_then `e` mp_tac) >> simp[] >> NO_TAC) >>
  metis_tac[]
QED

(* aux for 13.13: equal composites agree pointwise *)
Theorem fagt_13_13_aux_ceq2:
  !G f g f' g'.
    egmor_comp G f g = egmor_comp G f' g' ==>
    (!v. v IN G.VG ==> f.fVG (g.fVG v) = f'.fVG (g'.fVG v)) /\
    (!v. v IN G.VD ==> f.fVD (g.fVD v) = f'.fVD (g'.fVD v)) /\
    (!e. e IN G.EG ==> f.fEG (g.fEG e) = f'.fEG (g'.fEG e)) /\
    (!e. e IN G.ENA ==> f.fENA (g.fENA e) = f'.fENA (g'.fENA e)) /\
    (!e. e IN G.EEA ==> f.fEEA (g.fEEA e) = f'.fEEA (g'.fEEA e))
Proof
  rw[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  rpt (first_x_assum (qspec_then `v` mp_tac) >> simp[] >> NO_TAC) >>
  rpt (first_x_assum (qspec_then `e` mp_tac) >> simp[] >> NO_TAC)
QED

(* aux for 13.13: the data node x of an attributed graph has a unique sort *)
Theorem fagt_13_13_aux_sort:
  !SIG Sd G D s x.
    is_attr_graph SIG Sd G D /\ s IN Sd /\ x IN D.carrier s ==>
    (@s'. s' IN Sd /\ x IN D.carrier s') = s
Proof
  rpt strip_tac >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> spose_not_then assume_tac >>
  fs[fagt_8_4_def] >> first_x_assum (qspecl_then [`x'`,`s`] mp_tac) >>
  simp[DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 13.13: the candidate clan morphism out of the pushout object *)
Definition tmed_def:
  tmed Sd zc (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
       (AG2 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
       (AG3 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
       (g1' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
       (g2' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
       f1 f2 =
    <| fVG := po_med (FST AG1).VG (FST AG2).VG (FST AG3).VG (FST g2').fVG (FST g1').fVG
                f2.fVG f1.fVG;
       fVD := (\v. if v IN (FST AG3).VD then zc (@s. s IN Sd /\ v IN (SND AG3).carrier s)
                   else ARB);
       fEG := po_med (FST AG1).EG (FST AG2).EG (FST AG3).EG (FST g2').fEG (FST g1').fEG
                f2.fEG f1.fEG;
       fENA := po_med (FST AG1).ENA (FST AG2).ENA (FST AG3).ENA (FST g2').fENA (FST g1').fENA
                f2.fENA f1.fENA;
       fEEA := po_med (FST AG1).EEA (FST AG2).EEA (FST AG3).EEA (FST g2').fEEA (FST g1').fEEA
                f2.fEEA f1.fEEA |>
End

(* aux for 13.13: a data node goes to its sort *)
Theorem fagt_13_13_aux_vdpt:
  !SIG Sd zc TG Ig A G1 D1 G3 D3 gG gD f1 x.
    is_attr_gmor SIG Sd G1 D1 G3 D3 gG gD /\
    is_clan_morphism SIG Sd zc TG Ig A G1 D1 f1 /\ x IN G1.VD ==>
    (if gG.fVD x IN G3.VD then zc (@s. s IN Sd /\ gG.fVD x IN D3.carrier s) else ARB) =
    f1.fVD x
Proof
  rpt strip_tac >>
  `is_attr_graph SIG Sd G1 D1 /\ is_attr_graph SIG Sd G3 D3 /\ is_egmor G1 G3 gG /\
   is_hom SIG D1 D3 gD /\ !s x. s IN Sd /\ x IN D1.carrier s ==> gG.fVD x = gD s x` by
    fs[fagt_8_4_mor_def] >>
  `?s. s IN Sd /\ x IN D1.carrier s` by
    (qpat_x_assum `is_attr_graph SIG Sd G1 D1` mp_tac >> simp[fagt_8_4_def] >>
     strip_tac >> qpat_x_assum `x IN G1.VD` mp_tac >> simp[] >> metis_tac[]) >>
  `gG.fVD x IN G3.VD` by fs[fagt_8_1_egmor_def] >>
  `gG.fVD x IN D3.carrier s` by (fs[fagt_B_8_def] >> metis_tac[]) >>
  `f1.fVD x = zc s` by fs[fagt_13_8_def] >>
  simp[] >> metis_tac[fagt_13_13_aux_sort]
QED

(* aux for 13.13: tmed composed with g1', g2' is f1, f2, pointwise *)
Theorem fagt_13_13_aux_medpt:
  !SIG Sd zc TG Ig A (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3
     g1 g2 g1' g2' f1 f2.
    spo (FST AG0).VG (FST AG1).VG (FST AG2).VG (FST g1).fVG (FST g2).fVG
        (FST AG3).VG (FST g2').fVG (FST g1').fVG /\
    spo (FST AG0).EG (FST AG1).EG (FST AG2).EG (FST g1).fEG (FST g2).fEG
        (FST AG3).EG (FST g2').fEG (FST g1').fEG /\
    spo (FST AG0).ENA (FST AG1).ENA (FST AG2).ENA (FST g1).fENA (FST g2).fENA
        (FST AG3).ENA (FST g2').fENA (FST g1').fENA /\
    spo (FST AG0).EEA (FST AG1).EEA (FST AG2).EEA (FST g1).fEEA (FST g2).fEEA
        (FST AG3).EEA (FST g2').fEEA (FST g1').fEEA /\
    g1' IN (AGraphs SIG Sd).hom AG1 AG3 /\ g2' IN (AGraphs SIG Sd).hom AG2 AG3 /\
    is_clan_morphism SIG Sd zc TG Ig A (FST AG1) (SND AG1) f1 /\
    is_clan_morphism SIG Sd zc TG Ig A (FST AG2) (SND AG2) f2 /\
    egmor_comp (FST AG0) f1 (FST g1) = egmor_comp (FST AG0) f2 (FST g2) ==>
    (!x. x IN (FST AG1).VG ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fVG ((FST g1').fVG x) = f1.fVG x) /\
    (!x. x IN (FST AG1).EG ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fEG ((FST g1').fEG x) = f1.fEG x) /\
    (!x. x IN (FST AG1).ENA ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fENA ((FST g1').fENA x) = f1.fENA x) /\
    (!x. x IN (FST AG1).EEA ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fEEA ((FST g1').fEEA x) = f1.fEEA x) /\
    (!x. x IN (FST AG1).VD ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fVD ((FST g1').fVD x) = f1.fVD x) /\
    (!x. x IN (FST AG2).VG ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fVG ((FST g2').fVG x) = f2.fVG x) /\
    (!x. x IN (FST AG2).EG ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fEG ((FST g2').fEG x) = f2.fEG x) /\
    (!x. x IN (FST AG2).ENA ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fENA ((FST g2').fENA x) = f2.fENA x) /\
    (!x. x IN (FST AG2).EEA ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fEEA ((FST g2').fEEA x) = f2.fEEA x) /\
    (!x. x IN (FST AG2).VD ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fVD ((FST g2').fVD x) = f2.fVD x)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `egmor_comp _ _ _ = _` (strip_assume_tac o MATCH_MP fagt_13_13_aux_ceq2) >>
  rpt conj_tac >> rpt strip_tac >>
  FIRST [
    simp[tmed_def] >> irule spo_med_INL >> simp[] >> metis_tac[] >> NO_TAC,
    simp[tmed_def] >> irule spo_med_INR >> simp[] >> metis_tac[] >> NO_TAC,
    simp[tmed_def] >> irule fagt_13_13_aux_vdpt >> fs[fagt_8_6_def] >> metis_tac[] >> NO_TAC]
QED

(* aux for 13.13: tmed is a clan morphism *)
Theorem fagt_13_13_aux_medclan:
  !SIG Sd zc TG Ig A (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3
     g1 g2 g1' g2' f1 f2.
    spo (FST AG0).VG (FST AG1).VG (FST AG2).VG (FST g1).fVG (FST g2).fVG
        (FST AG3).VG (FST g2').fVG (FST g1').fVG /\
    spo (FST AG0).EG (FST AG1).EG (FST AG2).EG (FST g1).fEG (FST g2).fEG
        (FST AG3).EG (FST g2').fEG (FST g1').fEG /\
    spo (FST AG0).ENA (FST AG1).ENA (FST AG2).ENA (FST g1).fENA (FST g2).fENA
        (FST AG3).ENA (FST g2').fENA (FST g1').fENA /\
    spo (FST AG0).EEA (FST AG1).EEA (FST AG2).EEA (FST g1).fEEA (FST g2).fEEA
        (FST AG3).EEA (FST g2').fEEA (FST g1').fEEA /\
    g1' IN (AGraphs SIG Sd).hom AG1 AG3 /\ g2' IN (AGraphs SIG Sd).hom AG2 AG3 /\
    is_clan_morphism SIG Sd zc TG Ig A (FST AG1) (SND AG1) f1 /\
    is_clan_morphism SIG Sd zc TG Ig A (FST AG2) (SND AG2) f2 /\
    egmor_comp (FST AG0) f1 (FST g1) = egmor_comp (FST AG0) f2 (FST g2) ==>
    is_clan_morphism SIG Sd zc TG Ig A (FST AG3) (SND AG3) (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_13_13_aux_medpt >> strip_tac >>
  qabbrev_tac `t = tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2` >>
  `is_attr_gmor SIG Sd (FST AG1) (SND AG1) (FST AG3) (SND AG3) (FST g1') (SND g1') /\
   is_attr_gmor SIG Sd (FST AG2) (SND AG2) (FST AG3) (SND AG3) (FST g2') (SND g2')` by
    fs[fagt_8_6_def] >>
  `is_attr_graph SIG Sd (FST AG3) (SND AG3) /\ is_attr_graph SIG Sd (FST AG1) (SND AG1) /\
   is_attr_graph SIG Sd (FST AG2) (SND AG2) /\
   is_egmor (FST AG1) (FST AG3) (FST g1') /\ is_egmor (FST AG2) (FST AG3) (FST g2')` by
    fs[fagt_8_4_mor_def] >>
  `wf_egraph (FST AG1) /\ wf_egraph (FST AG2)` by fs[fagt_8_4_def] >>
  `!s d. s IN Sd /\ d IN (SND AG3).carrier s ==> t.fVD d = zc s` by
    (rpt strip_tac >> `d IN (FST AG3).VD` by (fs[fagt_8_4_def] >> metis_tac[]) >>
     simp[Abbr `t`, tmed_def] >> metis_tac[fagt_13_13_aux_sort]) >>
  `!x. x IN (FST AG3).VD ==> ?s. s IN Sd /\ x IN (SND AG3).carrier s` by
    (fs[fagt_8_4_def] >> metis_tac[]) >>
  `is_atgi SIG Sd zc TG Ig A` by fs[fagt_13_8_def] >>
  `!s. s IN Sd ==> zc s IN TG.VD` by
    (fs[fagt_13_1_def, fagt_8_7_atg_def, fagt_8_4_def, fagt_B_11_def] >> rpt strip_tac >>
     simp[PULL_EXISTS] >> qexists_tac `s` >> fs[SUBSET_DEF, final_alg_on_carrier]) >>
  qpat_x_assum `is_clan_morphism _ _ _ _ _ _ (FST AG1) _ _` (strip_assume_tac o REWRITE_RULE [fagt_13_8_def]) >>
  qpat_x_assum `is_clan_morphism _ _ _ _ _ _ (FST AG2) _ _` (strip_assume_tac o REWRITE_RULE [fagt_13_8_def]) >>
  fs[fagt_8_1_egmor_def, fagt_8_1_def] >>
  simp[fagt_13_8_def] >> rpt conj_tac >>
  TRY (FIRST [
       qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover),
       qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover),
       qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover),
       qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover)] >>
       conj_tac) >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 13.13: tmed is ARB off the carriers of AG3 *)
Theorem fagt_13_13_aux_medarb:
  !Sd zc AG1 AG2 AG3 g1' g2' f1 f2.
    (!v. v NOTIN (FST AG3).VG ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fVG v = ARB) /\
    (!v. v NOTIN (FST AG3).VD ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fVD v = ARB) /\
    (!e. e NOTIN (FST AG3).EG ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fEG e = ARB) /\
    (!e. e NOTIN (FST AG3).ENA ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fENA e = ARB) /\
    (!e. e NOTIN (FST AG3).EEA ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fEEA e = ARB)
Proof
  rw[tmed_def, po_med_def]
QED

(* aux for 13.13: a clan morphism out of the pushout object is fixed by its composites *)
Theorem fagt_13_13_aux_uniq:
  !SIG Sd zc TG Ig A (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3
     g1 g2 g1' g2' h h'.
    spo (FST AG0).VG (FST AG1).VG (FST AG2).VG (FST g1).fVG (FST g2).fVG
        (FST AG3).VG (FST g2').fVG (FST g1').fVG /\
    spo (FST AG0).EG (FST AG1).EG (FST AG2).EG (FST g1).fEG (FST g2).fEG
        (FST AG3).EG (FST g2').fEG (FST g1').fEG /\
    spo (FST AG0).ENA (FST AG1).ENA (FST AG2).ENA (FST g1).fENA (FST g2).fENA
        (FST AG3).ENA (FST g2').fENA (FST g1').fENA /\
    spo (FST AG0).EEA (FST AG1).EEA (FST AG2).EEA (FST g1).fEEA (FST g2).fEEA
        (FST AG3).EEA (FST g2').fEEA (FST g1').fEEA /\
    is_clan_morphism SIG Sd zc TG Ig A (FST AG3) (SND AG3) h /\
    is_clan_morphism SIG Sd zc TG Ig A (FST AG3) (SND AG3) h' /\
    (!v. v NOTIN (FST AG3).VG ==> h.fVG v = ARB) /\ (!v. v NOTIN (FST AG3).VD ==> h.fVD v = ARB) /\
    (!e. e NOTIN (FST AG3).EG ==> h.fEG e = ARB) /\ (!e. e NOTIN (FST AG3).ENA ==> h.fENA e = ARB) /\
    (!e. e NOTIN (FST AG3).EEA ==> h.fEEA e = ARB) /\
    (!v. v NOTIN (FST AG3).VG ==> h'.fVG v = ARB) /\ (!v. v NOTIN (FST AG3).VD ==> h'.fVD v = ARB) /\
    (!e. e NOTIN (FST AG3).EG ==> h'.fEG e = ARB) /\ (!e. e NOTIN (FST AG3).ENA ==> h'.fENA e = ARB) /\
    (!e. e NOTIN (FST AG3).EEA ==> h'.fEEA e = ARB) /\
    egmor_comp (FST AG1) h (FST g1') = egmor_comp (FST AG1) h' (FST g1') /\
    egmor_comp (FST AG2) h (FST g2') = egmor_comp (FST AG2) h' (FST g2') ==>
    h = h'
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `egmor_comp (FST AG1) _ _ = _` (strip_assume_tac o MATCH_MP fagt_13_13_aux_ceq2) >>
  qpat_x_assum `egmor_comp (FST AG2) _ _ = _` (strip_assume_tac o MATCH_MP fagt_13_13_aux_ceq2) >>
  `is_attr_graph SIG Sd (FST AG3) (SND AG3)` by fs[fagt_13_8_def] >>
  `!x. x IN (FST AG3).VD ==> ?s. s IN Sd /\ x IN (SND AG3).carrier s` by
    (fs[fagt_8_4_def] >> metis_tac[]) >>
  simp[egmor_component_equality, FUN_EQ_THM] >> rpt conj_tac >> gen_tac >>
  FIRST [
    Cases_on `x IN (FST AG3).VD` >> simp[] >> fs[fagt_13_8_def] >> metis_tac[] >> NO_TAC,
    Cases_on `x IN (FST AG3).VG` >> simp[] >>
      qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (mp_tac o MATCH_MP fagt_8_12_aux_cover) >>
      disch_then (qspec_then `\z. h.fVG z = h'.fVG z` mp_tac) >> simp[] >> NO_TAC,
    Cases_on `x IN (FST AG3).EG` >> simp[] >>
      qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (mp_tac o MATCH_MP fagt_8_12_aux_cover) >>
      disch_then (qspec_then `\z. h.fEG z = h'.fEG z` mp_tac) >> simp[] >> NO_TAC,
    Cases_on `x IN (FST AG3).ENA` >> simp[] >>
      qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (mp_tac o MATCH_MP fagt_8_12_aux_cover) >>
      disch_then (qspec_then `\z. h.fENA z = h'.fENA z` mp_tac) >> simp[] >> NO_TAC,
    Cases_on `x IN (FST AG3).EEA` >> simp[] >>
      qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (mp_tac o MATCH_MP fagt_8_12_aux_cover) >>
      disch_then (qspec_then `\z. h.fEEA z = h'.fEEA z` mp_tac) >> simp[] >> NO_TAC]
QED

(* aux for 13.13: the mediating clan morphism exists and is unique *)
Theorem fagt_13_13_aux_part1:
  !SIG Sd zc TG Ig A (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3
     g1 g2 g1' g2' f1 f2.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (g1,g2) (g2',g1') /\
    is_clan_morphism SIG Sd zc TG Ig A (FST AG1) (SND AG1) f1 /\
    is_clan_morphism SIG Sd zc TG Ig A (FST AG2) (SND AG2) f2 /\
    (!v. v NOTIN (FST AG1).VG ==> f1.fVG v = ARB) /\ (!v. v NOTIN (FST AG1).VD ==> f1.fVD v = ARB) /\
    (!e. e NOTIN (FST AG1).EG ==> f1.fEG e = ARB) /\ (!e. e NOTIN (FST AG1).ENA ==> f1.fENA e = ARB) /\
    (!e. e NOTIN (FST AG1).EEA ==> f1.fEEA e = ARB) /\
    (!v. v NOTIN (FST AG2).VG ==> f2.fVG v = ARB) /\ (!v. v NOTIN (FST AG2).VD ==> f2.fVD v = ARB) /\
    (!e. e NOTIN (FST AG2).EG ==> f2.fEG e = ARB) /\ (!e. e NOTIN (FST AG2).ENA ==> f2.fENA e = ARB) /\
    (!e. e NOTIN (FST AG2).EEA ==> f2.fEEA e = ARB) /\
    egmor_comp (FST AG0) f1 (FST g1) = egmor_comp (FST AG0) f2 (FST g2) ==>
    is_clan_morphism SIG Sd zc TG Ig A (FST AG3) (SND AG3) (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2) /\
    egmor_comp (FST AG1) (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2) (FST g1') = f1 /\
    egmor_comp (FST AG2) (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2) (FST g2') = f2 /\
    (!f. is_clan_morphism SIG Sd zc TG Ig A (FST AG3) (SND AG3) f /\
         (!v. v NOTIN (FST AG3).VG ==> f.fVG v = ARB) /\ (!v. v NOTIN (FST AG3).VD ==> f.fVD v = ARB) /\
    (!e. e NOTIN (FST AG3).EG ==> f.fEG e = ARB) /\ (!e. e NOTIN (FST AG3).ENA ==> f.fENA e = ARB) /\
    (!e. e NOTIN (FST AG3).EEA ==> f.fEEA e = ARB) /\
         egmor_comp (FST AG1) f (FST g1') = f1 /\
         egmor_comp (FST AG2) f (FST g2') = f2 ==>
         f = tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2) /\
    ((!n. n IN (FST AG1).VG ==> f1.fVG n NOTIN A) /\
     (!n. n IN (FST AG2).VG ==> f2.fVG n NOTIN A) ==>
     !n. n IN (FST AG3).VG ==> (tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2).fVG n NOTIN A)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_13_13_aux_spo >> strip_tac >>
  `g1' IN (AGraphs SIG Sd).hom AG1 AG3 /\ g2' IN (AGraphs SIG Sd).hom AG2 AG3` by
    fs[fagt_2_16_def] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`AG0`,`AG1`,`AG2`,`AG3`,`g1`,`g2`,`g1'`,`g2'`,`f1`,`f2`]
    mp_tac fagt_13_13_aux_medpt >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`AG0`,`AG1`,`AG2`,`AG3`,`g1`,`g2`,`g1'`,`g2'`,`f1`,`f2`]
    mp_tac fagt_13_13_aux_medclan >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qabbrev_tac `t = tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2` >>
  `egmor_comp (FST AG1) t (FST g1') = f1 /\ egmor_comp (FST AG2) t (FST g2') = f2` by
    (conj_tac >> irule (iffRL fagt_13_13_aux_ceq) >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  ASM_REWRITE_TAC [] >> conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`AG0`,`AG1`,`AG2`,`AG3`,`g1`,`g2`,`g1'`,`g2'`,`f`,`t`]
        mp_tac fagt_13_13_aux_uniq >>
      impl_tac >- (ASM_REWRITE_TAC [] >> simp[Abbr `t`, fagt_13_13_aux_medarb]) >>
      simp[])
  >> strip_tac >>
  qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) >>
  metis_tac[]
QED

(* Lem 13.13(1) p269 l35 | deps: Thm 13.12, Fact 13.11, Fact 13.10, Def 13.9, Def 13.8, Def 13.4, Def 13.1, Def 8.6 | proof: own *)
Theorem fagt_13_13_1:
  !SIG Sd zc TG Ig A (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 AG3
     g1 g2 g1' g2' f1 f2.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (g1,g2) (g2',g1') /\
    is_clan_morphism SIG Sd zc TG Ig A (FST AG1) (SND AG1) f1 /\
    is_clan_morphism SIG Sd zc TG Ig A (FST AG2) (SND AG2) f2 /\
    (!v. v NOTIN (FST AG1).VG ==> f1.fVG v = ARB) /\ (!v. v NOTIN (FST AG1).VD ==> f1.fVD v = ARB) /\
    (!e. e NOTIN (FST AG1).EG ==> f1.fEG e = ARB) /\ (!e. e NOTIN (FST AG1).ENA ==> f1.fENA e = ARB) /\
    (!e. e NOTIN (FST AG1).EEA ==> f1.fEEA e = ARB) /\
    (!v. v NOTIN (FST AG2).VG ==> f2.fVG v = ARB) /\ (!v. v NOTIN (FST AG2).VD ==> f2.fVD v = ARB) /\
    (!e. e NOTIN (FST AG2).EG ==> f2.fEG e = ARB) /\ (!e. e NOTIN (FST AG2).ENA ==> f2.fENA e = ARB) /\
    (!e. e NOTIN (FST AG2).EEA ==> f2.fEEA e = ARB) /\
    egmor_comp (FST AG0) f1 (FST g1) = egmor_comp (FST AG0) f2 (FST g2) ==>
    (?!f. is_clan_morphism SIG Sd zc TG Ig A (FST AG3) (SND AG3) f /\
          (!v. v NOTIN (FST AG3).VG ==> f.fVG v = ARB) /\ (!v. v NOTIN (FST AG3).VD ==> f.fVD v = ARB) /\
    (!e. e NOTIN (FST AG3).EG ==> f.fEG e = ARB) /\ (!e. e NOTIN (FST AG3).ENA ==> f.fENA e = ARB) /\
    (!e. e NOTIN (FST AG3).EEA ==> f.fEEA e = ARB) /\
          egmor_comp (FST AG1) f (FST g1') = f1 /\
          egmor_comp (FST AG2) f (FST g2') = f2) /\
    (is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AG1) (SND AG1) f1 /\
     is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AG2) (SND AG2) f2 ==>
     ?!f. is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AG3) (SND AG3) f /\
          (!v. v NOTIN (FST AG3).VG ==> f.fVG v = ARB) /\ (!v. v NOTIN (FST AG3).VD ==> f.fVD v = ARB) /\
    (!e. e NOTIN (FST AG3).EG ==> f.fEG e = ARB) /\ (!e. e NOTIN (FST AG3).ENA ==> f.fENA e = ARB) /\
    (!e. e NOTIN (FST AG3).EEA ==> f.fEEA e = ARB) /\
          egmor_comp (FST AG1) f (FST g1') = f1 /\
          egmor_comp (FST AG2) f (FST g2') = f2)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_13_13_aux_part1 >> strip_tac >>
  conj_tac
  >- (simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2` >>
          ASM_REWRITE_TAC [fagt_13_13_aux_medarb])
      >> rpt strip_tac >> res_tac >> ASM_REWRITE_TAC [])
  >> REWRITE_TAC [fagt_13_8_concrete_def] >> strip_tac >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `tmed Sd zc AG1 AG2 AG3 g1' g2' f1 f2` >>
      ASM_REWRITE_TAC [fagt_13_13_aux_medarb] >>
      qpat_x_assum `_ /\ _ ==> !n. _ ==> _ NOTIN A` MATCH_MP_TAC >>
      conj_tac >> FIRST_ASSUM ACCEPT_TAC)
  >> rpt strip_tac >> res_tac >> ASM_REWRITE_TAC []
QED

(* aux for 13.13: composition with an egraph morphism associates *)
Theorem fagt_13_13_aux_assoc:
  !K D d t l.
    is_egmor K D d ==>
    egmor_comp K (egmor_comp D t l) d = egmor_comp K t (egmor_comp K l d)
Proof
  rw[egmor_comp_def, fagt_8_1_egmor_def, FUN_EQ_THM] >> rw[] >> fs[]
QED

(* aux for 13.13: type_D o d = type_R o r, from (1') and (3')-(5') *)
Theorem fagt_13_13_aux_comm:
  !K L D l d m l' r tyG tyL tyK tyR.
    is_egmor K L l /\ is_egmor K D d /\
    egmor_comp K l' d = egmor_comp K m l /\
    egmor_comp L tyG m = tyL /\ egmor_comp K tyL l = tyK /\
    egmor_comp K tyR r = tyK ==>
    egmor_comp K (egmor_comp D tyG l') d = egmor_comp K tyR r
Proof
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  metis_tac[fagt_13_13_aux_assoc]
QED

(* aux for 13.13: a composite egraph morphism is ARB off its domain *)
Theorem fagt_13_13_aux_comparb:
  !G f g. (!v. v NOTIN G.VG ==> (egmor_comp G f g).fVG v = ARB) /\ (!v. v NOTIN G.VD ==> (egmor_comp G f g).fVD v = ARB) /\
    (!e. e NOTIN G.EG ==> (egmor_comp G f g).fEG e = ARB) /\ (!e. e NOTIN G.ENA ==> (egmor_comp G f g).fENA e = ARB) /\
    (!e. e NOTIN G.EEA ==> (egmor_comp G f g).fEEA e = ARB)
Proof
  rw[egmor_comp_def]
QED

(* Lem 13.13(2) p270 l1 | deps: Lem 13.13(1), Fact 13.11, Def 13.8, Def 8.6 | proof: book *)
Theorem fagt_13_13_2:
  !SIG Sd zc TG Ig A (AK : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AL AR AG AD AH
     l r m d m' l' r' tyL tyK tyR tyG.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (AK,AL,AD,AG) (l,d) (l',m) /\
    is_pushout (AGraphs SIG Sd) (AK,AR,AD,AH) (r,d) (r',m') /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AL) (SND AL) tyL /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AK) (SND AK) tyK /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AR) (SND AR) tyR /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AG) (SND AG) tyG /\
    (!v. v NOTIN (FST AR).VG ==> tyR.fVG v = ARB) /\ (!v. v NOTIN (FST AR).VD ==> tyR.fVD v = ARB) /\
    (!e. e NOTIN (FST AR).EG ==> tyR.fEG e = ARB) /\ (!e. e NOTIN (FST AR).ENA ==> tyR.fENA e = ARB) /\
    (!e. e NOTIN (FST AR).EEA ==> tyR.fEEA e = ARB) /\
    egmor_comp (FST AK) tyL (FST l) = tyK /\
    egmor_comp (FST AK) tyR (FST r) = tyK /\
    egmor_comp (FST AL) tyG (FST m) = tyL ==>
    (?!tyD. is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AD) (SND AD) tyD /\
            egmor_comp (FST AD) tyG (FST l') = tyD) /\
    (?!tyH. is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AH) (SND AH) tyH /\
            (!v. v NOTIN (FST AH).VG ==> tyH.fVG v = ARB) /\ (!v. v NOTIN (FST AH).VD ==> tyH.fVD v = ARB) /\
    (!e. e NOTIN (FST AH).EG ==> tyH.fEG e = ARB) /\ (!e. e NOTIN (FST AH).ENA ==> tyH.fENA e = ARB) /\
    (!e. e NOTIN (FST AH).EEA ==> tyH.fEEA e = ARB) /\
            egmor_comp (FST AR) tyH (FST m') = tyR /\
            egmor_comp (FST AD) tyH (FST r') = egmor_comp (FST AD) tyG (FST l'))
Proof
  rpt gen_tac >> strip_tac >>
  (* 7 *)
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AD) (SND AD) (egmor_comp (FST AD) tyG (FST l'))` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`FST AD`,`SND AD`,`FST AG`,`SND AG`,`l'`,`tyG`]
       mp_tac fagt_13_11 >>
     impl_tac >- fs[fagt_2_16_def, fagt_13_8_concrete_def] >> simp[]) >>
  conj_tac >- (simp_tac bool_ss [EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  (* 8 *)
  `l IN (AGraphs SIG Sd).hom AK AL /\ d IN (AGraphs SIG Sd).hom AK AD /\
   (AGraphs SIG Sd).comp AK AD AG l' d = (AGraphs SIG Sd).comp AK AL AG m l` by
    fs[fagt_2_16_def] >>
  `is_egmor (FST AK) (FST AL) (FST l) /\ is_egmor (FST AK) (FST AD) (FST d)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `egmor_comp (FST AK) (FST l') (FST d) = egmor_comp (FST AK) (FST m) (FST l)` by
    (qpat_x_assum `(AGraphs SIG Sd).comp _ _ _ _ _ = _` mp_tac >> simp[fagt_8_6_def]) >>
  `egmor_comp (FST AK) tyR (FST r) =
   egmor_comp (FST AK) (egmor_comp (FST AD) tyG (FST l')) (FST d)` by
    metis_tac[fagt_13_13_aux_comm] >>
  (* 9 *)
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`AK`,`AR`,`AD`,`AH`,`r`,`d`,`m'`,`r'`,
               `tyR`,`egmor_comp (FST AD) tyG (FST l')`] mp_tac fagt_13_13_1 >>
  impl_tac
  >- (ASM_REWRITE_TAC [fagt_13_13_aux_comparb] >> fs[fagt_13_8_concrete_def]) >>
  strip_tac >>
  qpat_x_assum `_ /\ _ ==> ?!f. _` MATCH_MP_TAC >> conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED
