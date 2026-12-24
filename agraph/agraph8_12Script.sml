Theory agraph8_12

Ancestors agraph8_11c4 agraph8_11c3 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 catA_19 catA_1b catA_3 catA_1 graph2_3 graph2_2 algB_11 algB_9 algB_8 algB_7 algB_1 pred_set relation list

(* aux for 8.12: the componentwise construction a)-d) of AG3, f', g' *)
Definition apo_def:
  apo (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (AG2 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (g : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (AG3 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (f' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (g' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) <=>
    spo (FST AG0).VG (FST AG1).VG (FST AG2).VG (FST f).fVG (FST g).fVG
        (FST AG3).VG (FST f').fVG (FST g').fVG /\
    spo (FST AG0).EG (FST AG1).EG (FST AG2).EG (FST f).fEG (FST g).fEG
        (FST AG3).EG (FST f').fEG (FST g').fEG /\
    spo (FST AG0).ENA (FST AG1).ENA (FST AG2).ENA (FST f).fENA (FST g).fENA
        (FST AG3).ENA (FST f').fENA (FST g').fENA /\
    spo (FST AG0).EEA (FST AG1).EEA (FST AG2).EEA (FST f).fEEA (FST g).fEEA
        (FST AG3).EEA (FST f').fEEA (FST g').fEEA /\
    (FST AG3).VD = (FST AG2).VD /\
    (FST f').fVD = (\v. if v IN (FST AG2).VD then v else ARB) /\
    (FST g').fVD = (\v. if v IN (FST AG1).VD
                        then (FST g).fVD (set_inv (FST AG0).VD (FST AG1).VD (FST f).fVD v)
                        else ARB) /\
    SND AG3 = SND AG2 /\
    SND f' = (\s x. if x IN (SND AG2).carrier s then x else ARB) /\
    SND g' = (\s x. if x IN (SND AG1).carrier s
                    then SND g s (alg_inv (SND AG0) (SND AG1) (SND f) s x) else ARB) /\
    (!e. e IN (FST AG1).EG ==>
         (FST AG3).sourceG ((FST g').fEG e) = (FST g').fVG ((FST AG1).sourceG e) /\
         (FST AG3).targetG ((FST g').fEG e) = (FST g').fVG ((FST AG1).targetG e)) /\
    (!e. e IN (FST AG2).EG ==>
         (FST AG3).sourceG ((FST f').fEG e) = (FST f').fVG ((FST AG2).sourceG e) /\
         (FST AG3).targetG ((FST f').fEG e) = (FST f').fVG ((FST AG2).targetG e)) /\
    (!e. e IN (FST AG1).ENA ==>
         (FST AG3).sourceNA ((FST g').fENA e) = (FST g').fVG ((FST AG1).sourceNA e) /\
         (FST AG3).targetNA ((FST g').fENA e) = (FST g').fVD ((FST AG1).targetNA e)) /\
    (!e. e IN (FST AG2).ENA ==>
         (FST AG3).sourceNA ((FST f').fENA e) = (FST f').fVG ((FST AG2).sourceNA e) /\
         (FST AG3).targetNA ((FST f').fENA e) = (FST f').fVD ((FST AG2).targetNA e)) /\
    (!e. e IN (FST AG1).EEA ==>
         (FST AG3).sourceEA ((FST g').fEEA e) = (FST g').fEG ((FST AG1).sourceEA e) /\
         (FST AG3).targetEA ((FST g').fEEA e) = (FST g').fVD ((FST AG1).targetEA e)) /\
    (!e. e IN (FST AG2).EEA ==>
         (FST AG3).sourceEA ((FST f').fEEA e) = (FST f').fEG ((FST AG2).sourceEA e) /\
         (FST AG3).targetEA ((FST f').fEEA e) = (FST f').fVD ((FST AG2).targetEA e))
End

(* aux for 8.12: set_inv inverts a bijection *)
Theorem fagt_8_12_aux_setinv:
  !f A B. BIJ f A B ==>
    (!y. y IN B ==> set_inv A B f y IN A /\ f (set_inv A B f y) = y) /\
    (!x. x IN A ==> set_inv A B f (f x) = x)
Proof
  rpt gen_tac >> strip_tac >> fs[BIJ_DEF, INJ_DEF, SURJ_DEF] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> simp[set_inv_def]
  >- (SELECT_ELIM_TAC >> metis_tac[])
  >- (SELECT_ELIM_TAC >> metis_tac[])
  >> `f x IN B` by metis_tac[] >> simp[] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for 8.12: the data parts of an M-morphism are bijections *)
Theorem fagt_8_12_aux_vd:
  !(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 f.
    is_M_attr_mor SIG Sd AG0 AG1 f ==>
    BIJ (FST f).fVD (FST AG0).VD (FST AG1).VD /\
    (!s. BIJ (SND f s) ((SND AG0).carrier s) ((SND AG1).carrier s))
Proof
  rpt gen_tac >> strip_tac >>
  `INJ (FST f).fVD (FST AG0).VD (FST AG1).VD` by metis_tac[fagt_8_11_c1_aux_inj_vd] >>
  qpat_x_assum `is_M_attr_mor _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  `!s. BIJ (SND f s) ((SND AG0).carrier s) ((SND AG1).carrier s)` by
    (gen_tac >> Cases_on `s IN SIG.sorts` >> simp[] >>
     fs[fagt_B_7_def] >> metis_tac[BIJ_EMPTY]) >>
  simp[BIJ_DEF, SURJ_DEF] >> conj_tac >- fs[INJ_DEF] >>
  rw[IN_BIGUNION_IMAGE, PULL_EXISTS] >>
  `?z. z IN (SND AG0).carrier x' /\ SND f x' z = x` by metis_tac[BIJ_DEF, SURJ_DEF] >>
  qexists_tac `z` >> qexists_tac `x'` >> metis_tac[]
QED

(* aux for 8.12: po_med on both legs, with the mediated maps as arguments *)
Theorem fagt_8_12_aux_med:
  !A B C f g D f' g' kB kC.
    spo A B C f g D f' g' /\ (!a. a IN A ==> kB (f a) = kC (g a)) ==>
    (!b. b IN B ==> po_med B C D f' g' kC kB (g' b) = kB b) /\
    (!c. c IN C ==> po_med B C D f' g' kC kB (f' c) = kC c)
Proof
  metis_tac[spo_med_INL, spo_med_INR]
QED

(* aux for 8.12: the construction a)-d) exists *)
Theorem fagt_8_12_aux_ex:
  !(AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 f g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    wf_egraph (FST AG0) /\ wf_egraph (FST AG1) /\ wf_egraph (FST AG2) /\
    is_egmor (FST AG0) (FST AG1) (FST f) /\ is_egmor (FST AG0) (FST AG2) (FST g) /\
    BIJ (FST f).fVD (FST AG0).VD (FST AG1).VD ==>
    ?AG3 f' g'. apo AG0 AG1 AG2 f g AG3 f' g'
Proof
  rpt gen_tac >> strip_tac >>
  `?DV fV gV. spo (FST AG0).VG (FST AG1).VG (FST AG2).VG (FST f).fVG (FST g).fVG DV fV gV` by
    metis_tac[spo_exists] >>
  `?DE fE gE. spo (FST AG0).EG (FST AG1).EG (FST AG2).EG (FST f).fEG (FST g).fEG DE fE gE` by
    metis_tac[spo_exists] >>
  `?DN fN gN. spo (FST AG0).ENA (FST AG1).ENA (FST AG2).ENA (FST f).fENA (FST g).fENA DN fN gN` by
    metis_tac[spo_exists] >>
  `?DA fA gA. spo (FST AG0).EEA (FST AG1).EEA (FST AG2).EEA (FST f).fEEA (FST g).fEEA DA fA gA` by
    metis_tac[spo_exists] >>
  qabbrev_tac `fD = \v. if v IN (FST AG2).VD then v else ARB` >>
  qabbrev_tac `gD = \v. if v IN (FST AG1).VD
                       then (FST g).fVD (set_inv (FST AG0).VD (FST AG1).VD (FST f).fVD v) else ARB` >>
  drule fagt_8_12_aux_setinv >> strip_tac >>
  fs[fagt_8_1_egmor_def, fagt_8_1_def] >>
  `!a. a IN (FST AG0).VG ==> gV ((FST f).fVG a) = fV ((FST g).fVG a)` by
    metis_tac[spo_comm] >>
  `!a. a IN (FST AG0).EG ==> gE ((FST f).fEG a) = fE ((FST g).fEG a)` by
    metis_tac[spo_comm] >>
  `!a. a IN (FST AG0).ENA ==> gN ((FST f).fENA a) = fN ((FST g).fENA a)` by
    metis_tac[spo_comm] >>
  `!a. a IN (FST AG0).EEA ==> gA ((FST f).fEEA a) = fA ((FST g).fEEA a)` by
    metis_tac[spo_comm] >>
  `!a. a IN (FST AG0).VD ==> gD ((FST f).fVD a) = fD ((FST g).fVD a)` by
    (rw[Abbr `fD`, Abbr `gD`] >> metis_tac[]) >>
  `!a. a IN (FST AG0).EG ==>
       gV ((FST AG1).sourceG ((FST f).fEG a)) = fV ((FST AG2).sourceG ((FST g).fEG a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).EG`, `(FST AG1).EG`, `(FST AG2).EG`, `(FST f).fEG`, `(FST g).fEG`,
               `DE`, `fE`, `gE`, `\e. gV ((FST AG1).sourceG e)`, `\e. fV ((FST AG2).sourceG e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  `!a. a IN (FST AG0).EG ==>
       gV ((FST AG1).targetG ((FST f).fEG a)) = fV ((FST AG2).targetG ((FST g).fEG a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).EG`, `(FST AG1).EG`, `(FST AG2).EG`, `(FST f).fEG`, `(FST g).fEG`,
               `DE`, `fE`, `gE`, `\e. gV ((FST AG1).targetG e)`, `\e. fV ((FST AG2).targetG e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  `!a. a IN (FST AG0).ENA ==>
       gV ((FST AG1).sourceNA ((FST f).fENA a)) = fV ((FST AG2).sourceNA ((FST g).fENA a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).ENA`, `(FST AG1).ENA`, `(FST AG2).ENA`, `(FST f).fENA`, `(FST g).fENA`,
               `DN`, `fN`, `gN`, `\e. gV ((FST AG1).sourceNA e)`, `\e. fV ((FST AG2).sourceNA e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  `!a. a IN (FST AG0).ENA ==>
       gD ((FST AG1).targetNA ((FST f).fENA a)) = fD ((FST AG2).targetNA ((FST g).fENA a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).ENA`, `(FST AG1).ENA`, `(FST AG2).ENA`, `(FST f).fENA`, `(FST g).fENA`,
               `DN`, `fN`, `gN`, `\e. gD ((FST AG1).targetNA e)`, `\e. fD ((FST AG2).targetNA e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  `!a. a IN (FST AG0).EEA ==>
       gE ((FST AG1).sourceEA ((FST f).fEEA a)) = fE ((FST AG2).sourceEA ((FST g).fEEA a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).EEA`, `(FST AG1).EEA`, `(FST AG2).EEA`, `(FST f).fEEA`, `(FST g).fEEA`,
               `DA`, `fA`, `gA`, `\e. gE ((FST AG1).sourceEA e)`, `\e. fE ((FST AG2).sourceEA e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  `!a. a IN (FST AG0).EEA ==>
       gD ((FST AG1).targetEA ((FST f).fEEA a)) = fD ((FST AG2).targetEA ((FST g).fEEA a))` by
    metis_tac[] >>
  qspecl_then [`(FST AG0).EEA`, `(FST AG1).EEA`, `(FST AG2).EEA`, `(FST f).fEEA`, `(FST g).fEEA`,
               `DA`, `fA`, `gA`, `\e. gD ((FST AG1).targetEA e)`, `\e. fD ((FST AG2).targetEA e)`]
    mp_tac fagt_8_12_aux_med >>
  impl_tac >- simp[] >> strip_tac >>
  qexistsl_tac [`(<| VG := DV; EG := DE; VD := (FST AG2).VD; ENA := DN; EEA := DA;
       sourceG := po_med (FST AG1).EG (FST AG2).EG DE fE gE (\e. fV ((FST AG2).sourceG e)) (\e. gV ((FST AG1).sourceG e));
       targetG := po_med (FST AG1).EG (FST AG2).EG DE fE gE (\e. fV ((FST AG2).targetG e)) (\e. gV ((FST AG1).targetG e));
       sourceNA := po_med (FST AG1).ENA (FST AG2).ENA DN fN gN (\e. fV ((FST AG2).sourceNA e)) (\e. gV ((FST AG1).sourceNA e));
       targetNA := po_med (FST AG1).ENA (FST AG2).ENA DN fN gN (\e. fD ((FST AG2).targetNA e)) (\e. gD ((FST AG1).targetNA e));
       sourceEA := po_med (FST AG1).EEA (FST AG2).EEA DA fA gA (\e. fE ((FST AG2).sourceEA e)) (\e. gE ((FST AG1).sourceEA e));
       targetEA := po_med (FST AG1).EEA (FST AG2).EEA DA fA gA (\e. fD ((FST AG2).targetEA e)) (\e. gD ((FST AG1).targetEA e)) |>, SND AG2)`,
    `(<| fVG := fV; fVD := fD; fEG := fE; fENA := fN; fEEA := fA |>,
      \s x. if x IN (SND AG2).carrier s then x else ARB)`,
    `(<| fVG := gV; fVD := gD; fEG := gE; fENA := gN; fEEA := gA |>,
      \s x. if x IN (SND AG1).carrier s
             then SND g s (alg_inv (SND AG0) (SND AG1) (SND f) s x) else ARB)`] >>
  simp[apo_def] >> rpt conj_tac >> rpt strip_tac >> fs[] >>
  unabbrev_all_tac >> simp[]
QED

(* aux for 8.12: the parts of spo used below *)
Theorem fagt_8_12_aux_spo:
  !A B C f g D f' g'.
    spo A B C f g D f' g' ==>
    (!c. c IN C ==> f' c IN D) /\ (!b. b IN B ==> g' b IN D) /\
    (!c. c NOTIN C ==> f' c = ARB) /\ (!b. b NOTIN B ==> g' b = ARB) /\
    (!z. z IN D ==> (?b. b IN B /\ g' b = z) \/ (?c. c IN C /\ f' c = z))
Proof
  rw[spo_def]
QED

(* aux for 8.12: a data value of sort s in Sd is a data node *)
Theorem fagt_8_12_aux_vdmem:
  !G D Sd x s.
    G.VD = BIGUNION (IMAGE D.carrier Sd) /\ s IN Sd /\ x IN D.carrier s ==> x IN G.VD
Proof
  rw[IN_BIGUNION_IMAGE] >> metis_tac[]
QED

(* aux for 8.12: introduction rule for morphisms of AGraphs *)
Theorem fagt_8_12_aux_homI:
  !SIG Sd P Q h.
    is_attr_graph SIG Sd (FST P) (SND P) /\ is_attr_graph SIG Sd (FST Q) (SND Q) /\
    is_egmor (FST P) (FST Q) (FST h) /\ is_hom SIG (SND P) (SND Q) (SND h) /\
    (!s x. s IN Sd /\ x IN (SND P).carrier s ==> (FST h).fVD x = SND h s x) ==>
    h IN (AGraphs SIG Sd).hom P Q
Proof
  rw[fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 8.12: in a pushout of sets, f injective gives f' injective *)
Theorem fagt_8_12_aux_spoinj:
  !A B C f g D f' g'.
    spo A B C f g D f' g' /\ INJ f A B ==> INJ f' C D
Proof
  rpt strip_tac >> simp[INJ_DEF] >> conj_tac
  >- fs[spo_def]
  >> rpt strip_tac >> irule spo_inj_f' >> fs[INJ_DEF] >> metis_tac[]
QED

(* aux for 8.12: AG3 is an attributed graph *)
Theorem fagt_8_12_aux_obj:
  !(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 f g AG3 f' g'.
    is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2 /\
    apo AG0 AG1 AG2 f g AG3 f' g' ==>
    AG3 IN (AGraphs SIG Sd).obj
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_8_12_aux_vd >> strip_tac >>
  drule fagt_8_12_aux_setinv >> strip_tac >>
  `is_attr_graph SIG Sd (FST AG1) (SND AG1) /\ is_attr_graph SIG Sd (FST AG2) (SND AG2) /\
   is_egmor (FST AG0) (FST AG2) (FST g)` by
    fs[fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  `wf_egraph (FST AG1) /\ wf_egraph (FST AG2)` by fs[fagt_8_4_def] >>
  qpat_x_assum `apo _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [apo_def]) >>
  `!v. v IN (FST AG1).VD ==> (FST g').fVD v IN (FST AG3).VD` by
    (rw[] >> fs[fagt_8_1_egmor_def] >> metis_tac[]) >>
  `!v. v IN (FST AG2).VD ==> (FST f').fVD v IN (FST AG3).VD` by rw[] >>
  `!v. v IN (FST AG1).VD ==>
       (FST g).fVD (set_inv (FST AG0).VD (FST AG1).VD (FST f).fVD v) IN (FST AG2).VD` by
    (rw[] >> fs[fagt_8_1_egmor_def] >> metis_tac[]) >>
  `!x. x IN (FST AG1).VG ==> (FST g').fVG x IN (FST AG3).VG` by metis_tac[fagt_8_12_aux_spo] >>
  `!x. x IN (FST AG2).VG ==> (FST f').fVG x IN (FST AG3).VG` by metis_tac[fagt_8_12_aux_spo] >>
  `!x. x IN (FST AG1).EG ==> (FST g').fEG x IN (FST AG3).EG` by metis_tac[fagt_8_12_aux_spo] >>
  `!x. x IN (FST AG2).EG ==> (FST f').fEG x IN (FST AG3).EG` by metis_tac[fagt_8_12_aux_spo] >>
  simp[fagt_8_6_def] >>
  `wf_egraph (FST AG3)` suffices_by (strip_tac >> fs[fagt_8_4_def]) >>
  qpat_x_assum `wf_egraph (FST AG1)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `wf_egraph (FST AG2)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  rewrite_tac[fagt_8_1_def] >> rpt conj_tac >> rpt strip_tac
  >- (qpat_x_assum `spo (FST AG0).EG _ _ _ _ _ _ _`
        (strip_assume_tac o MATCH_MP fagt_8_12_aux_spo) >>
      qpat_x_assum `!z. z IN (FST AG3).EG ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
  >- (qpat_x_assum `spo (FST AG0).EG _ _ _ _ _ _ _`
        (strip_assume_tac o MATCH_MP fagt_8_12_aux_spo) >>
      qpat_x_assum `!z. z IN (FST AG3).EG ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
  >- (qpat_x_assum `spo (FST AG0).ENA _ _ _ _ _ _ _`
        (strip_assume_tac o MATCH_MP fagt_8_12_aux_spo) >>
      qpat_x_assum `!z. z IN (FST AG3).ENA ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
  >- (qpat_x_assum `spo (FST AG0).ENA _ _ _ _ _ _ _`
        (strip_assume_tac o MATCH_MP fagt_8_12_aux_spo) >>
      qpat_x_assum `!z. z IN (FST AG3).ENA ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
  >- (qpat_x_assum `spo (FST AG0).EEA _ _ _ _ _ _ _`
        (strip_assume_tac o MATCH_MP fagt_8_12_aux_spo) >>
      qpat_x_assum `!z. z IN (FST AG3).EEA ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
  >- (qpat_x_assum `spo (FST AG0).EEA _ _ _ _ _ _ _`
        (strip_assume_tac o MATCH_MP fagt_8_12_aux_spo) >>
      qpat_x_assum `!z. z IN (FST AG3).EEA ==> _` (drule_then strip_assume_tac) >>
      rw[] >> metis_tac[])
QED

(* aux for 8.12: an equation with a composite in AGraphs, pointwise *)
Theorem fagt_8_12_aux_comp:
  !(SIG : ('o,'s) alg_sig) Sd (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q R a b h.
    (!v. v NOTIN (FST P).VG ==> (FST h).fVG v = ARB) /\
    (!v. v NOTIN (FST P).VD ==> (FST h).fVD v = ARB) /\
    (!v. v NOTIN (FST P).EG ==> (FST h).fEG v = ARB) /\
    (!v. v NOTIN (FST P).ENA ==> (FST h).fENA v = ARB) /\
    (!v. v NOTIN (FST P).EEA ==> (FST h).fEEA v = ARB) /\
    (!s x. x NOTIN (SND P).carrier s ==> SND h s x = ARB) ==>
    ((AGraphs SIG Sd).comp P Q R a b = h <=>
     (!v. v IN (FST P).VG ==> (FST a).fVG ((FST b).fVG v) = (FST h).fVG v) /\
     (!v. v IN (FST P).VD ==> (FST a).fVD ((FST b).fVD v) = (FST h).fVD v) /\
     (!v. v IN (FST P).EG ==> (FST a).fEG ((FST b).fEG v) = (FST h).fEG v) /\
     (!v. v IN (FST P).ENA ==> (FST a).fENA ((FST b).fENA v) = (FST h).fENA v) /\
     (!v. v IN (FST P).EEA ==> (FST a).fEEA ((FST b).fEEA v) = (FST h).fEEA v) /\
     (!s x. x IN (SND P).carrier s ==> SND a s (SND b s x) = SND h s x))
Proof
  rpt gen_tac >> strip_tac >> Cases_on `h` >> fs[] >>
  simp[fagt_8_6_def, egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  eq_tac >> strip_tac >> rpt conj_tac >> rpt gen_tac >> TRY strip_tac
  >- (qpat_x_assum `!x. (if x IN (FST P).VG then _ else _) = _` (qspec_then `v` mp_tac) >> simp[])
  >- (qpat_x_assum `!x. (if x IN (FST P).VD then _ else _) = _` (qspec_then `v` mp_tac) >> simp[])
  >- (qpat_x_assum `!x. (if x IN (FST P).EG then _ else _) = _` (qspec_then `v` mp_tac) >> simp[])
  >- (qpat_x_assum `!x. (if x IN (FST P).ENA then _ else _) = _` (qspec_then `v` mp_tac) >> simp[])
  >- (qpat_x_assum `!x. (if x IN (FST P).EEA then _ else _) = _` (qspec_then `v` mp_tac) >> simp[])
  >- (qpat_x_assum `!s x. (if x IN (SND P).carrier s then _ else _) = _` (qspecl_then [`s`, `x`] mp_tac) >> simp[])
  >> rw[] >> metis_tac[]
QED

(* aux for 8.12: identities of Alg(SIG) *)
Theorem fagt_8_12_aux_idhom:
  !SIG A. is_alg SIG A ==> is_hom SIG A A (\s x. if x IN A.carrier s then x else ARB)
Proof
  rpt strip_tac >> qspec_then `SIG` mp_tac fagt_A_3_c6 >>
  simp[fagt_2_10_def, fagt_B_9_def] >> strip_tac >> first_x_assum irule >> simp[]
QED

(* aux for 8.12: AGraphs is a category *)
Theorem fagt_8_12_aux_cat:
  !(SIG : ('o,'s) alg_sig) Sd.
    is_category (AGraphs SIG Sd : (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd),
       ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) cat)
Proof
  rpt gen_tac >> rewrite_tac[fagt_2_10_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (fs[fagt_8_6_def] >>
      `is_egmor (FST A) (FST A) (egmor_id (FST A))` by
        (`wf_egraph (FST A)` by fs[fagt_8_4_def] >>
         fs[fagt_8_1_def] >> simp[fagt_8_1_egmor_def, egmor_id_def] >> rw[]) >>
      `is_hom SIG (SND A) (SND A) (\s x. if x IN (SND A).carrier s then x else ARB)` by
        (irule fagt_8_12_aux_idhom >> fs[fagt_8_4_def]) >>
      simp[fagt_8_4_mor_def] >> rpt strip_tac >>
      `x IN (FST A).VD` by (fs[fagt_8_4_def] >> metis_tac[IN_BIGUNION_IMAGE]) >>
      simp[egmor_id_def])
  >- (fs[fagt_8_6_def, fagt_8_4_mor_def] >>
      `is_egmor (FST A) (FST Cc) (egmor_comp (FST A) (FST g) (FST f))` by
        metis_tac[fagt_8_11_c1_aux_egmor, fagt_8_4_def] >>
      `is_hom SIG (SND A) (SND Cc)
         (\s x. if x IN (SND A).carrier s then SND g s (SND f s x) else ARB)` by
        metis_tac[fagt_8_11_c1_aux_hom] >>
      simp[] >> rpt strip_tac >>
      `x IN (FST A).VD` by (fs[fagt_8_4_def] >> metis_tac[IN_BIGUNION_IMAGE]) >>
      `SND f s x IN (SND B).carrier s` by fs[fagt_B_8_def] >>
      simp[egmor_comp_def] >> metis_tac[])
  >- metis_tac[fagt_8_11_c1_aux_comp_assoc]
  >> Cases_on `f` >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def] >>
  simp[egmor_comp_def, egmor_id_def, egmor_component_equality, FUN_EQ_THM] >>
  rw[] >> metis_tac[]
QED

(* aux for 8.12: f' is an M-morphism *)
Theorem fagt_8_12_aux_fhom:
  !(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 f g AG3 f' g'.
    is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2 /\
    apo AG0 AG1 AG2 f g AG3 f' g' ==>
    f' IN (AGraphs SIG Sd).hom AG2 AG3 /\ is_M_attr_mor SIG Sd AG2 AG3 f'
Proof
  rpt gen_tac >> strip_tac >>
  `AG3 IN (AGraphs SIG Sd).obj` by metis_tac[fagt_8_12_aux_obj] >>
  drule fagt_8_12_aux_vd >> strip_tac >>
  drule fagt_8_12_aux_setinv >> strip_tac >>
  `is_attr_gmor SIG Sd (FST AG0) (SND AG0) (FST AG1) (SND AG1) (FST f) (SND f) /\
   INJ (FST f).fVG (FST AG0).VG (FST AG1).VG /\ INJ (FST f).fEG (FST AG0).EG (FST AG1).EG /\
   INJ (FST f).fENA (FST AG0).ENA (FST AG1).ENA /\ INJ (FST f).fEEA (FST AG0).EEA (FST AG1).EEA` by
    fs[fagt_8_10_def, fagt_8_6_def] >>
  `is_attr_gmor SIG Sd (FST AG0) (SND AG0) (FST AG2) (SND AG2) (FST g) (SND g)` by
    fs[fagt_8_6_def] >>
  `is_attr_graph SIG Sd (FST AG3) (SND AG3)` by fs[fagt_8_6_def] >>
  qpat_x_assum `is_attr_gmor _ _ _ _ (FST AG1) _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_x_assum `is_attr_gmor _ _ _ _ (FST AG2) _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  `wf_egraph (FST AG0) /\ wf_egraph (FST AG1) /\ wf_egraph (FST AG2) /\
   is_alg SIG (SND AG0) /\ is_alg SIG (SND AG1) /\ is_alg SIG (SND AG2) /\
   (FST AG0).VD = BIGUNION (IMAGE (SND AG0).carrier Sd) /\
   (FST AG1).VD = BIGUNION (IMAGE (SND AG1).carrier Sd) /\
   (FST AG2).VD = BIGUNION (IMAGE (SND AG2).carrier Sd)` by fs[fagt_8_4_def] >>
  `is_hom SIG (SND AG1) (SND AG0) (alg_inv (SND AG0) (SND AG1) (SND f)) /\
   (!s x. x IN (SND AG0).carrier s ==>
          alg_inv (SND AG0) (SND AG1) (SND f) s (SND f s x) = x) /\
   (!s y. y IN (SND AG1).carrier s ==>
          SND f s (alg_inv (SND AG0) (SND AG1) (SND f) s y) = y)` by
    metis_tac[fagt_8_11_c4] >>
  `!s y. y IN (SND AG1).carrier s ==>
         alg_inv (SND AG0) (SND AG1) (SND f) s y IN (SND AG0).carrier s` by
    fs[fagt_B_8_def] >>
  qpat_x_assum `apo _ _ _ _ _ _ _ _` (fn th => assume_tac th >>
    strip_assume_tac (REWRITE_RULE [apo_def] th)) >>
  imp_res_tac fagt_8_12_aux_spo >>
  qpat_x_assum `is_egmor (FST AG0) (FST AG1) _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_egmor (FST AG0) (FST AG2) _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `wf_egraph (FST AG1)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `wf_egraph (FST AG2)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  `is_egmor (FST AG2) (FST AG3) (FST f')` by
    (rewrite_tac[fagt_8_1_egmor_def] >> rpt conj_tac >> rpt strip_tac >> fs[] >>
     rw[] >> gvs[] >> metis_tac[]) >>
  `is_hom SIG (SND AG2) (SND AG3) (SND f')` by
    (simp[] >> irule fagt_8_12_aux_idhom >> simp[]) >>
  `f' IN (AGraphs SIG Sd).hom AG2 AG3` by
    (irule fagt_8_12_aux_homI >> ASM_REWRITE_TAC [] >> rpt strip_tac >>
     `x IN (FST AG2).VD` by
       (qpat_assum `(FST AG2).VD = _` (fn th => REWRITE_TAC [th]) >> REWRITE_TAC [IN_BIGUNION_IMAGE] >> qexists_tac `s` >> ASM_REWRITE_TAC []) >>
     qpat_x_assum `(FST f').fVD = _` SUBST1_TAC >>
     qpat_x_assum `SND f' = _` SUBST1_TAC >>
     `x IN BIGUNION (IMAGE (SND AG2).carrier Sd)` by
       (REWRITE_TAC [IN_BIGUNION_IMAGE] >> qexists_tac `s` >> ASM_REWRITE_TAC []) >>
     BETA_TAC >> qpat_assum `x IN BIGUNION _` (fn th => REWRITE_TAC [th]) >>
     qpat_assum `x IN (FST AG2).VD` (fn th => REWRITE_TAC [th]) >>
     qpat_assum `x IN (SND AG2).carrier s` (fn th => REWRITE_TAC [th])) >>
  simp[fagt_8_10_def] >> rpt conj_tac
  >- (irule fagt_8_12_aux_spoinj >> first_assum (irule_at Any) >> first_assum ACCEPT_TAC)
  >- (irule fagt_8_12_aux_spoinj >> first_assum (irule_at Any) >> first_assum ACCEPT_TAC)
  >- (irule fagt_8_12_aux_spoinj >> first_assum (irule_at Any) >> first_assum ACCEPT_TAC)
  >- (irule fagt_8_12_aux_spoinj >> first_assum (irule_at Any) >> first_assum ACCEPT_TAC)
  >> rpt strip_tac >> simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 8.12: g' is a morphism *)
Theorem fagt_8_12_aux_ghom:
  !(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 f g AG3 f' g'.
    is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2 /\
    apo AG0 AG1 AG2 f g AG3 f' g' ==>
    g' IN (AGraphs SIG Sd).hom AG1 AG3
Proof
  rpt gen_tac >> strip_tac >>
  `AG3 IN (AGraphs SIG Sd).obj` by metis_tac[fagt_8_12_aux_obj] >>
  drule fagt_8_12_aux_vd >> strip_tac >>
  drule fagt_8_12_aux_setinv >> strip_tac >>
  `is_attr_gmor SIG Sd (FST AG0) (SND AG0) (FST AG1) (SND AG1) (FST f) (SND f) /\
   INJ (FST f).fVG (FST AG0).VG (FST AG1).VG /\ INJ (FST f).fEG (FST AG0).EG (FST AG1).EG /\
   INJ (FST f).fENA (FST AG0).ENA (FST AG1).ENA /\ INJ (FST f).fEEA (FST AG0).EEA (FST AG1).EEA` by
    fs[fagt_8_10_def, fagt_8_6_def] >>
  `is_attr_gmor SIG Sd (FST AG0) (SND AG0) (FST AG2) (SND AG2) (FST g) (SND g)` by
    fs[fagt_8_6_def] >>
  `is_attr_graph SIG Sd (FST AG3) (SND AG3)` by fs[fagt_8_6_def] >>
  qpat_x_assum `is_attr_gmor _ _ _ _ (FST AG1) _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_x_assum `is_attr_gmor _ _ _ _ (FST AG2) _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  `wf_egraph (FST AG0) /\ wf_egraph (FST AG1) /\ wf_egraph (FST AG2) /\
   is_alg SIG (SND AG0) /\ is_alg SIG (SND AG1) /\ is_alg SIG (SND AG2) /\
   (FST AG0).VD = BIGUNION (IMAGE (SND AG0).carrier Sd) /\
   (FST AG1).VD = BIGUNION (IMAGE (SND AG1).carrier Sd) /\
   (FST AG2).VD = BIGUNION (IMAGE (SND AG2).carrier Sd)` by fs[fagt_8_4_def] >>
  `is_hom SIG (SND AG1) (SND AG0) (alg_inv (SND AG0) (SND AG1) (SND f)) /\
   (!s x. x IN (SND AG0).carrier s ==>
          alg_inv (SND AG0) (SND AG1) (SND f) s (SND f s x) = x) /\
   (!s y. y IN (SND AG1).carrier s ==>
          SND f s (alg_inv (SND AG0) (SND AG1) (SND f) s y) = y)` by
    metis_tac[fagt_8_11_c4] >>
  `!s y. y IN (SND AG1).carrier s ==>
         alg_inv (SND AG0) (SND AG1) (SND f) s y IN (SND AG0).carrier s` by
    fs[fagt_B_8_def] >>
  qpat_x_assum `apo _ _ _ _ _ _ _ _` (fn th => assume_tac th >>
    strip_assume_tac (REWRITE_RULE [apo_def] th)) >>
  imp_res_tac fagt_8_12_aux_spo >>
  qpat_x_assum `is_egmor (FST AG0) (FST AG1) _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_egmor (FST AG0) (FST AG2) _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `wf_egraph (FST AG1)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `wf_egraph (FST AG2)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  `!v. v IN (FST AG1).VD ==>
       (FST g).fVD (set_inv (FST AG0).VD (FST AG1).VD (FST f).fVD v) IN (FST AG2).VD` by
    metis_tac[] >>
  `is_egmor (FST AG1) (FST AG3) (FST g')` by
    (rewrite_tac[fagt_8_1_egmor_def] >> rpt conj_tac >> rpt strip_tac >> fs[] >>
     rw[] >> gvs[] >> metis_tac[]) >>
  `is_hom SIG (SND AG1) (SND AG3) (SND g')` by
    (simp[] >> irule fagt_8_11_c1_aux_hom >> qexists_tac `SND AG0` >> simp[]) >>
  irule fagt_8_12_aux_homI >> ASM_REWRITE_TAC [] >> rpt strip_tac >>
  `x IN (FST AG1).VD` by
    (qpat_assum `(FST AG1).VD = _` (fn th => REWRITE_TAC [th]) >> REWRITE_TAC [IN_BIGUNION_IMAGE] >> qexists_tac `s` >> ASM_REWRITE_TAC []) >>
  qabbrev_tac `y = alg_inv (SND AG0) (SND AG1) (SND f) s x` >>
  `y IN (SND AG0).carrier s /\ SND f s y = x` by metis_tac[] >>
  `y IN (FST AG0).VD` by
    (qpat_assum `(FST AG0).VD = _` (fn th => REWRITE_TAC [th]) >> REWRITE_TAC [IN_BIGUNION_IMAGE] >> qexists_tac `s` >> ASM_REWRITE_TAC []) >>
  `(FST f).fVD y = x` by metis_tac[] >>
  qpat_x_assum `(FST g').fVD = _` SUBST1_TAC >>
  qpat_x_assum `SND g' = _` SUBST1_TAC >>
  `x IN BIGUNION (IMAGE (SND AG1).carrier Sd)` by
    (REWRITE_TAC [IN_BIGUNION_IMAGE] >> qexists_tac `s` >> ASM_REWRITE_TAC []) >>
  BETA_TAC >> qpat_assum `x IN BIGUNION _` (fn th => REWRITE_TAC [th]) >>
  qpat_assum `x IN (FST AG1).VD` (fn th => REWRITE_TAC [th]) >>
  qpat_assum `x IN (SND AG1).carrier s` (fn th => REWRITE_TAC [th]) >> metis_tac[]
QED

(* aux for 8.12: the square (1) commutes *)
Theorem fagt_8_12_aux_comm:
  !(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 f g AG3 f' g'.
    is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2 /\
    apo AG0 AG1 AG2 f g AG3 f' g' ==>
    (AGraphs SIG Sd).comp AG0 AG2 AG3 f' g = (AGraphs SIG Sd).comp AG0 AG1 AG3 g' f
Proof
  rpt gen_tac >> strip_tac >>
  `AG3 IN (AGraphs SIG Sd).obj` by metis_tac[fagt_8_12_aux_obj] >>
  drule fagt_8_12_aux_vd >> strip_tac >>
  drule fagt_8_12_aux_setinv >> strip_tac >>
  `is_attr_gmor SIG Sd (FST AG0) (SND AG0) (FST AG1) (SND AG1) (FST f) (SND f) /\
   INJ (FST f).fVG (FST AG0).VG (FST AG1).VG /\ INJ (FST f).fEG (FST AG0).EG (FST AG1).EG /\
   INJ (FST f).fENA (FST AG0).ENA (FST AG1).ENA /\ INJ (FST f).fEEA (FST AG0).EEA (FST AG1).EEA` by
    fs[fagt_8_10_def, fagt_8_6_def] >>
  `is_attr_gmor SIG Sd (FST AG0) (SND AG0) (FST AG2) (SND AG2) (FST g) (SND g)` by
    fs[fagt_8_6_def] >>
  `is_attr_graph SIG Sd (FST AG3) (SND AG3)` by fs[fagt_8_6_def] >>
  qpat_x_assum `is_attr_gmor _ _ _ _ (FST AG1) _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_x_assum `is_attr_gmor _ _ _ _ (FST AG2) _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  `wf_egraph (FST AG0) /\ wf_egraph (FST AG1) /\ wf_egraph (FST AG2) /\
   is_alg SIG (SND AG0) /\ is_alg SIG (SND AG1) /\ is_alg SIG (SND AG2) /\
   (FST AG0).VD = BIGUNION (IMAGE (SND AG0).carrier Sd) /\
   (FST AG1).VD = BIGUNION (IMAGE (SND AG1).carrier Sd) /\
   (FST AG2).VD = BIGUNION (IMAGE (SND AG2).carrier Sd)` by fs[fagt_8_4_def] >>
  `is_hom SIG (SND AG1) (SND AG0) (alg_inv (SND AG0) (SND AG1) (SND f)) /\
   (!s x. x IN (SND AG0).carrier s ==>
          alg_inv (SND AG0) (SND AG1) (SND f) s (SND f s x) = x) /\
   (!s y. y IN (SND AG1).carrier s ==>
          SND f s (alg_inv (SND AG0) (SND AG1) (SND f) s y) = y)` by
    metis_tac[fagt_8_11_c4] >>
  `!s y. y IN (SND AG1).carrier s ==>
         alg_inv (SND AG0) (SND AG1) (SND f) s y IN (SND AG0).carrier s` by
    fs[fagt_B_8_def] >>
  qpat_x_assum `apo _ _ _ _ _ _ _ _` (fn th => assume_tac th >>
    strip_assume_tac (REWRITE_RULE [apo_def] th)) >>
  imp_res_tac fagt_8_12_aux_spo >>
  qpat_x_assum `is_egmor (FST AG0) (FST AG1) _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_egmor (FST AG0) (FST AG2) _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `wf_egraph (FST AG1)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `wf_egraph (FST AG2)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  `!a. a IN (FST AG0).VG ==> (FST f').fVG ((FST g).fVG a) = (FST g').fVG ((FST f).fVG a)` by
    (rpt strip_tac >> irule spo_comm >>
     qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!a. a IN (FST AG0).EG ==> (FST f').fEG ((FST g).fEG a) = (FST g').fEG ((FST f).fEG a)` by
    (rpt strip_tac >> irule spo_comm >>
     qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!a. a IN (FST AG0).ENA ==> (FST f').fENA ((FST g).fENA a) = (FST g').fENA ((FST f).fENA a)` by
    (rpt strip_tac >> irule spo_comm >>
     qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!a. a IN (FST AG0).EEA ==> (FST f').fEEA ((FST g).fEEA a) = (FST g').fEEA ((FST f).fEEA a)` by
    (rpt strip_tac >> irule spo_comm >>
     qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!a. a IN (FST AG0).VD ==> (FST f').fVD ((FST g).fVD a) = (FST g').fVD ((FST f).fVD a)` by
    (rpt strip_tac >> res_tac >>
     qpat_assum `(FST f').fVD = _` (fn th => REWRITE_TAC [th]) >>
     qpat_assum `(FST g').fVD = _` (fn th => REWRITE_TAC [th]) >>
     BETA_TAC >> ASM_REWRITE_TAC []) >>
  `!s a. a IN (SND AG0).carrier s ==> SND f' s (SND g s a) = SND g' s (SND f s a)` by
    fs[fagt_B_8_def] >>
  qpat_x_assum `(FST f').fVD = _` kall_tac >> qpat_x_assum `(FST g').fVD = _` kall_tac >>
  qpat_x_assum `SND f' = _` kall_tac >> qpat_x_assum `SND g' = _` kall_tac >>
  simp[fagt_8_6_def, egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >> rw[]
QED

(* aux for 8.12: morphisms of AGraphs are ARB outside their domain *)
Theorem fagt_8_12_aux_homarb:
  !SIG Sd P Q h. h IN (AGraphs SIG Sd).hom P Q ==>
    (!v. v NOTIN (FST P).VG ==> (FST h).fVG v = ARB) /\
    (!v. v NOTIN (FST P).VD ==> (FST h).fVD v = ARB) /\
    (!v. v NOTIN (FST P).EG ==> (FST h).fEG v = ARB) /\
    (!v. v NOTIN (FST P).ENA ==> (FST h).fENA v = ARB) /\
    (!v. v NOTIN (FST P).EEA ==> (FST h).fEEA v = ARB) /\
    (!s x. x NOTIN (SND P).carrier s ==> SND h s x = ARB)
Proof
  rw[fagt_8_6_def] >> fs[fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def]
QED

(* aux for 8.12: equal composites agree pointwise *)
Theorem fagt_8_12_aux_commpt:
  !SIG Sd P Q Q' R a b a' b'.
    (AGraphs SIG Sd).comp P Q R a b = (AGraphs SIG Sd).comp P Q' R a' b' ==>
    (!v. v IN (FST P).VG ==> (FST a).fVG ((FST b).fVG v) = (FST a').fVG ((FST b').fVG v)) /\
    (!v. v IN (FST P).VD ==> (FST a).fVD ((FST b).fVD v) = (FST a').fVD ((FST b').fVD v)) /\
    (!v. v IN (FST P).EG ==> (FST a).fEG ((FST b).fEG v) = (FST a').fEG ((FST b').fEG v)) /\
    (!v. v IN (FST P).ENA ==> (FST a).fENA ((FST b).fENA v) = (FST a').fENA ((FST b').fENA v)) /\
    (!v. v IN (FST P).EEA ==> (FST a).fEEA ((FST b).fEEA v) = (FST a').fEEA ((FST b').fEEA v)) /\
    (!s x. x IN (SND P).carrier s ==> SND a s (SND b s x) = SND a' s (SND b' s x))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`P`,`Q`,`R`,`a`,`b`,`(AGraphs SIG Sd).comp P Q' R a' b'`]
    mp_tac fagt_8_12_aux_comp >>
  impl_tac >- simp[fagt_8_6_def, egmor_comp_def] >>
  ASM_REWRITE_TAC [] >> simp[fagt_8_6_def, egmor_comp_def]
QED

(* aux for 8.12: an element of a set pushout comes from one of the two sides *)
Theorem fagt_8_12_aux_cover:
  !A B C f g D f' g'.
    spo A B C f g D f' g' ==>
    !P. (!b. b IN B ==> P (g' b)) /\ (!c. c IN C ==> P (f' c)) ==> !z. z IN D ==> P z
Proof
  rpt strip_tac >> imp_res_tac fagt_8_12_aux_spo >> metis_tac[]
QED

(* aux for 8.12: the mediating morphism out of the constructed pushout *)
Definition apo_med_def:
  apo_med AG1 AG2 AG3 f' g' h k =
    (<| fVG := po_med (FST AG1).VG (FST AG2).VG (FST AG3).VG (FST f').fVG (FST g').fVG
                 (FST k).fVG (FST h).fVG;
        fVD := (FST k).fVD;
        fEG := po_med (FST AG1).EG (FST AG2).EG (FST AG3).EG (FST f').fEG (FST g').fEG
                 (FST k).fEG (FST h).fEG;
        fENA := po_med (FST AG1).ENA (FST AG2).ENA (FST AG3).ENA (FST f').fENA (FST g').fENA
                 (FST k).fENA (FST h).fENA;
        fEEA := po_med (FST AG1).EEA (FST AG2).EEA (FST AG3).EEA (FST f').fEEA (FST g').fEEA
                 (FST k).fEEA (FST h).fEEA |>,
     SND k)
End

(* aux for 8.12: two morphisms out of the constructed pushout that agree after f' and g' are equal *)
Theorem fagt_8_12_aux_uniq:
  !(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    AG1 AG2 f g AG3 f' g' X y y'.
    apo AG0 AG1 AG2 f g AG3 f' g' /\
    y IN (AGraphs SIG Sd).hom AG3 X /\ y' IN (AGraphs SIG Sd).hom AG3 X /\
    (AGraphs SIG Sd).comp AG1 AG3 X y g' = (AGraphs SIG Sd).comp AG1 AG3 X y' g' /\
    (AGraphs SIG Sd).comp AG2 AG3 X y f' = (AGraphs SIG Sd).comp AG2 AG3 X y' f' ==>
    y = y'
Proof
  rpt strip_tac >>
  imp_res_tac fagt_8_12_aux_homarb >>
  qpat_x_assum `_.comp AG1 AG3 X y g' = _` (strip_assume_tac o MATCH_MP fagt_8_12_aux_commpt) >>
  qpat_x_assum `_.comp AG2 AG3 X y f' = _` (strip_assume_tac o MATCH_MP fagt_8_12_aux_commpt) >>
  qpat_x_assum `apo _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [apo_def]) >>
  `FST y = FST y'` by
    (simp[egmor_component_equality, FUN_EQ_THM] >> rpt conj_tac >> gen_tac
     >- (Cases_on `x IN (FST AG3).VG` >- (irule spo_uniq >>
           qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >> fs[])
     >- (Cases_on `x IN (FST AG2).VD` >- metis_tac[] >>
         `x NOTIN (FST AG3).VD` by metis_tac[] >> metis_tac[])
     >- (Cases_on `x IN (FST AG3).EG` >- (irule spo_uniq >>
           qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >> fs[])
     >- (Cases_on `x IN (FST AG3).ENA` >- (irule spo_uniq >>
           qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >> fs[])
     >> Cases_on `x IN (FST AG3).EEA` >- (irule spo_uniq >>
           qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >> fs[]) >>
  `SND y = SND y'` by
    (simp[FUN_EQ_THM] >> qx_genl_tac [`s`,`v`] >>
     Cases_on `v IN (SND AG2).carrier s` >- metis_tac[] >>
     `v NOTIN (SND AG3).carrier s` by metis_tac[] >> metis_tac[]) >>
  simp[pairTheory.PAIR_FST_SND_EQ]
QED

(* aux for 8.12: the mediating morphism exists *)
Theorem fagt_8_12_aux_medex:
  !(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    AG1 AG2 f g AG3 f' g' X h k.
    is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2 /\
    apo AG0 AG1 AG2 f g AG3 f' g' /\ X IN (AGraphs SIG Sd).obj /\
    h IN (AGraphs SIG Sd).hom AG1 X /\ k IN (AGraphs SIG Sd).hom AG2 X /\
    (AGraphs SIG Sd).comp AG0 AG2 X k g = (AGraphs SIG Sd).comp AG0 AG1 X h f ==>
    apo_med AG1 AG2 AG3 f' g' h k IN (AGraphs SIG Sd).hom AG3 X /\
    (AGraphs SIG Sd).comp AG1 AG3 X (apo_med AG1 AG2 AG3 f' g' h k) g' = h /\
    (AGraphs SIG Sd).comp AG2 AG3 X (apo_med AG1 AG2 AG3 f' g' h k) f' = k
Proof
  rpt gen_tac >> strip_tac >>
  `AG3 IN (AGraphs SIG Sd).obj` by metis_tac[fagt_8_12_aux_obj] >>
  drule fagt_8_12_aux_vd >> strip_tac >>
  drule fagt_8_12_aux_setinv >> strip_tac >>
  `is_attr_gmor SIG Sd (FST AG0) (SND AG0) (FST AG1) (SND AG1) (FST f) (SND f)` by
    fs[fagt_8_10_def, fagt_8_6_def] >>
  `is_attr_gmor SIG Sd (FST AG1) (SND AG1) (FST X) (SND X) (FST h) (SND h) /\
   is_attr_gmor SIG Sd (FST AG2) (SND AG2) (FST X) (SND X) (FST k) (SND k)` by
    fs[fagt_8_6_def] >>
  imp_res_tac fagt_8_12_aux_homarb >>
  qpat_x_assum `_.comp AG0 AG2 X k g = _` (strip_assume_tac o MATCH_MP fagt_8_12_aux_commpt) >>
  `is_hom SIG (SND AG1) (SND AG0) (alg_inv (SND AG0) (SND AG1) (SND f)) /\
   (!s y. y IN (SND AG1).carrier s ==>
          SND f s (alg_inv (SND AG0) (SND AG1) (SND f) s y) = y)` by
    metis_tac[fagt_8_11_c4, fagt_8_4_mor_def] >>
  `!s y. y IN (SND AG1).carrier s ==>
         alg_inv (SND AG0) (SND AG1) (SND f) s y IN (SND AG0).carrier s` by
    fs[fagt_B_8_def] >>
  qpat_x_assum `apo _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [apo_def]) >>
  `!v. v IN (FST AG1).VD ==> (FST k).fVD ((FST g').fVD v) = (FST h).fVD v` by
    (rpt strip_tac >> res_tac >> ASM_REWRITE_TAC [] >> BETA_TAC >> ASM_REWRITE_TAC [] >>
     metis_tac[]) >>
  `!v. v IN (FST AG2).VD ==> (FST k).fVD ((FST f').fVD v) = (FST k).fVD v` by
    (rpt strip_tac >> ASM_REWRITE_TAC [] >> BETA_TAC >> ASM_REWRITE_TAC []) >>
  `!s x. x IN (SND AG1).carrier s ==> SND k s (SND g' s x) = SND h s x` by
    (rpt strip_tac >> res_tac >> ASM_REWRITE_TAC [] >> BETA_TAC >> ASM_REWRITE_TAC [] >>
     metis_tac[]) >>
  `!s x. x IN (SND AG2).carrier s ==> SND k s (SND f' s x) = SND k s x` by
    (rpt strip_tac >> ASM_REWRITE_TAC [] >> BETA_TAC >> ASM_REWRITE_TAC []) >>
  qpat_x_assum `(FST f').fVD = _` kall_tac >> qpat_x_assum `(FST g').fVD = _` kall_tac >>
  qpat_x_assum `SND f' = _` kall_tac >> qpat_x_assum `SND g' = _` kall_tac >>
  `!b. b IN (FST AG1).VG ==>
       po_med (FST AG1).VG (FST AG2).VG (FST AG3).VG (FST f').fVG (FST g').fVG (FST k).fVG (FST h).fVG
         ((FST g').fVG b) = (FST h).fVG b` by
    (rpt strip_tac >> irule spo_med_INL >>
     qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG2).VG ==>
       po_med (FST AG1).VG (FST AG2).VG (FST AG3).VG (FST f').fVG (FST g').fVG (FST k).fVG (FST h).fVG
         ((FST f').fVG b) = (FST k).fVG b` by
    (rpt strip_tac >> irule spo_med_INR >>
     qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG1).EG ==>
       po_med (FST AG1).EG (FST AG2).EG (FST AG3).EG (FST f').fEG (FST g').fEG (FST k).fEG (FST h).fEG
         ((FST g').fEG b) = (FST h).fEG b` by
    (rpt strip_tac >> irule spo_med_INL >>
     qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG2).EG ==>
       po_med (FST AG1).EG (FST AG2).EG (FST AG3).EG (FST f').fEG (FST g').fEG (FST k).fEG (FST h).fEG
         ((FST f').fEG b) = (FST k).fEG b` by
    (rpt strip_tac >> irule spo_med_INR >>
     qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG1).ENA ==>
       po_med (FST AG1).ENA (FST AG2).ENA (FST AG3).ENA (FST f').fENA (FST g').fENA (FST k).fENA (FST h).fENA
         ((FST g').fENA b) = (FST h).fENA b` by
    (rpt strip_tac >> irule spo_med_INL >>
     qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG2).ENA ==>
       po_med (FST AG1).ENA (FST AG2).ENA (FST AG3).ENA (FST f').fENA (FST g').fENA (FST k).fENA (FST h).fENA
         ((FST f').fENA b) = (FST k).fENA b` by
    (rpt strip_tac >> irule spo_med_INR >>
     qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG1).EEA ==>
       po_med (FST AG1).EEA (FST AG2).EEA (FST AG3).EEA (FST f').fEEA (FST g').fEEA (FST k).fEEA (FST h).fEEA
         ((FST g').fEEA b) = (FST h).fEEA b` by
    (rpt strip_tac >> irule spo_med_INL >>
     qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  `!b. b IN (FST AG2).EEA ==>
       po_med (FST AG1).EEA (FST AG2).EEA (FST AG3).EEA (FST f').fEEA (FST g').fEEA (FST k).fEEA (FST h).fEEA
         ((FST f').fEEA b) = (FST k).fEEA b` by
    (rpt strip_tac >> irule spo_med_INR >>
     qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  rpt conj_tac
  >- (irule fagt_8_12_aux_homI >>
      `is_attr_graph SIG Sd (FST AG3) (SND AG3) /\ is_attr_graph SIG Sd (FST X) (SND X)` by
        fs[fagt_8_6_def] >>
      `wf_egraph (FST AG1) /\ wf_egraph (FST AG2)` by fs[fagt_8_4_mor_def, fagt_8_4_def] >>
      qpat_x_assum `wf_egraph (FST AG1)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
      qpat_x_assum `wf_egraph (FST AG2)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
      qpat_assum `is_attr_gmor _ _ (FST AG1) _ (FST X) _ _ _`
        (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def, fagt_8_1_egmor_def]) >>
      qpat_assum `is_attr_gmor _ _ (FST AG2) _ (FST X) _ _ _`
        (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def, fagt_8_1_egmor_def]) >>
      REWRITE_TAC [apo_med_def, pairTheory.FST, pairTheory.SND, fagt_8_1_egmor_def] >>
      qpat_assum `SND AG3 = _` (fn th => REWRITE_TAC [th]) >>
      simp_tac (srw_ss()) [] >> rpt conj_tac >>
      FIRST [
        first_assum ACCEPT_TAC,
        (qpat_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) ORELSE
            qpat_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) ORELSE
            qpat_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) ORELSE
            qpat_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover)) >>
          conj_tac >> rpt strip_tac >> asm_simp_tac (srw_ss()) [] >> NO_TAC,
        rpt strip_tac >> rw[po_med_def] >> NO_TAC,
        rpt strip_tac >> rfs[] >> NO_TAC,
        rpt strip_tac >> metis_tac[]])
  >- (qspecl_then [`SIG`,`Sd`,`AG1`,`AG3`,`X`,`apo_med AG1 AG2 AG3 f' g' h k`,`g'`,`h`]
        mp_tac fagt_8_12_aux_comp >>
      impl_tac >- ASM_REWRITE_TAC [] >>
      disch_then (fn th => REWRITE_TAC [th]) >> simp[apo_med_def])
  >> qspecl_then [`SIG`,`Sd`,`AG2`,`AG3`,`X`,`apo_med AG1 AG2 AG3 f' g' h k`,`f'`,`k`]
       mp_tac fagt_8_12_aux_comp >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (fn th => REWRITE_TAC [th]) >> simp[apo_med_def]
QED

(* aux for 8.12: the construction is a pushout in AGraphs *)
Theorem fagt_8_12_aux_po:
  !(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    AG1 AG2 f g AG3 f' g'.
    is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2 /\
    apo AG0 AG1 AG2 f g AG3 f' g' ==>
    is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f,g) (f',g')
Proof
  rpt strip_tac >>
  `AG3 IN (AGraphs SIG Sd).obj` by metis_tac[fagt_8_12_aux_obj] >>
  `f' IN (AGraphs SIG Sd).hom AG2 AG3` by metis_tac[fagt_8_12_aux_fhom] >>
  `g' IN (AGraphs SIG Sd).hom AG1 AG3` by metis_tac[fagt_8_12_aux_ghom] >>
  `(AGraphs SIG Sd).comp AG0 AG2 AG3 f' g = (AGraphs SIG Sd).comp AG0 AG1 AG3 g' f` by
    metis_tac[fagt_8_12_aux_comm] >>
  `f IN (AGraphs SIG Sd).hom AG0 AG1` by fs[fagt_8_10_def] >>
  `AG0 IN (AGraphs SIG Sd).obj /\ AG1 IN (AGraphs SIG Sd).obj /\ AG2 IN (AGraphs SIG Sd).obj` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  ASM_REWRITE_TAC [fagt_A_17_def] >> rpt strip_tac >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `apo_med AG1 AG2 AG3 f' g' h k` >> metis_tac[fagt_8_12_aux_medex])
  >> rpt strip_tac >> irule fagt_8_12_aux_uniq >> simp[] >>
  metis_tac[]
QED

(* aux for 8.12: sources and targets of the construction are determined *)
Theorem fagt_8_12_aux_st:
  !(AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     AG1 AG2 f g AG3 AG3' f' g'.
     apo AG0 AG1 AG2 f g AG3 f' g' /\ apo AG0 AG1 AG2 f g AG3' f' g' ==>
     (!e. e IN (FST AG3).EG ==>
          (FST AG3').sourceG e = (FST AG3).sourceG e /\
          (FST AG3').targetG e = (FST AG3).targetG e) /\
     (!e. e IN (FST AG3).ENA ==>
          (FST AG3').sourceNA e = (FST AG3).sourceNA e /\
          (FST AG3').targetNA e = (FST AG3).targetNA e) /\
     (!e. e IN (FST AG3).EEA ==>
          (FST AG3').sourceEA e = (FST AG3).sourceEA e /\
          (FST AG3').targetEA e = (FST AG3).targetEA e)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `apo _ _ _ _ _ AG3 _ _` (strip_assume_tac o REWRITE_RULE [apo_def]) >>
  qpat_x_assum `apo _ _ _ _ _ AG3' _ _` (strip_assume_tac o REWRITE_RULE [apo_def]) >>
  rpt conj_tac
  >- (qpat_assum `spo (FST AG0).EG _ _ _ _ (FST AG3).EG _ _`
        (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) >> simp[])
  >- (qpat_assum `spo (FST AG0).ENA _ _ _ _ (FST AG3).ENA _ _`
        (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) >> simp[])
  >> qpat_assum `spo (FST AG0).EEA _ _ _ _ (FST AG3).EEA _ _`
       (ho_match_mp_tac o MATCH_MP fagt_8_12_aux_cover) >> simp[]
QED

(* aux for 8.12: part 2, the typing morphism and the slice pushout *)
Theorem fagt_8_12_aux_typed:
  !(SIG : ('o,'s) alg_sig) Sd zc TG (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     t0 AG1 t1 AG2 t2 f g AG3 f' g'.
     is_M_typed_mor SIG Sd zc TG AG0 t0 AG1 t1 f /\
     is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 g /\
     apo AG0 AG1 AG2 f g AG3 f' g' ==>
     (?!t3. t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg_on zc SIG) /\
            (AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg_on zc SIG) t3 g' = t1 /\
            (AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg_on zc SIG) t3 f' = t2) /\
     (!t3. t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg_on zc SIG) /\
           (AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg_on zc SIG) t3 g' = t1 /\
           (AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg_on zc SIG) t3 f' = t2 ==>
           is_pushout (AGraphs_ATG SIG Sd zc TG)
             ((AG0,t0),(AG1,t1),(AG2,t2),(AG3,t3))
             (((AG0,t0),(f,(AG1,t1))), ((AG0,t0),(g,(AG2,t2))))
             (((AG2,t2),(f',(AG3,t3))), ((AG1,t1),(g',(AG3,t3)))))
Proof
  rpt gen_tac >> strip_tac >>
  `is_M_attr_mor SIG Sd AG0 AG1 f /\ is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG1 t1 f` by
    fs[fagt_8_10_typed_def] >>
  `g IN (AGraphs SIG Sd).hom AG0 AG2 /\ f IN (AGraphs SIG Sd).hom AG0 AG1 /\
   (AGraphs SIG Sd).comp AG0 AG2 (TG, final_alg_on zc SIG) t2 g = t0 /\
   (AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f = t0 /\
   t0 IN (AGraphs SIG Sd).hom AG0 (TG, final_alg_on zc SIG) /\
   t1 IN (AGraphs SIG Sd).hom AG1 (TG, final_alg_on zc SIG) /\
   t2 IN (AGraphs SIG Sd).hom AG2 (TG, final_alg_on zc SIG) /\
   (TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
    (fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >> simp[fagt_8_6_def]) >>
  `is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f,g) (f',g')` by
    metis_tac[fagt_8_12_aux_po] >>
  `(AGraphs SIG Sd).comp AG0 AG2 (TG, final_alg_on zc SIG) t2 g =
   (AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f` by simp[] >>
  `?!t3. t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg_on zc SIG) /\
         (AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg_on zc SIG) t3 g' = t1 /\
         (AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg_on zc SIG) t3 f' = t2` by
    (qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     first_x_assum irule >> simp[]) >>
  simp[] >> rpt strip_tac >>
  qspecl_then [`AGraphs SIG Sd`,`(TG, final_alg_on zc SIG)`,`AG0`,`AG1`,`AG2`,`AG3`,`f`,`g`,`g'`,`f'`,
               `t0`,`t1`,`t2`] mp_tac fagt_A_19_aux_slice >>
  impl_tac >- simp[fagt_8_12_aux_cat] >>
  strip_tac >>
  `d = t3` by
    (qpat_x_assum `?!t3. _` (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
     metis_tac[]) >>
  fs[fagt_8_8_def]
QED

(* Fact 8.12 p177 l32 | deps: Def 8.10, Def 8.4, Def 8.1, Def 8.6, Def 8.7, Def 8.8, Fact 2.17, Fact A.19, Def A.17, Def A.5, Def B.9, Claim A.19-c1, Claim A.19-c2 | proof: own *)
Theorem fagt_8_12:
  (* 1: the construction a)-d) exists *)
  (!(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     AG1 AG2 f g.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2 ==>
     ?AG3 f' g'. apo AG0 AG1 AG2 f g AG3 f' g') /\
  (* 1: it is a pushout in AGraphs, and f' is in M *)
  (!(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     AG1 AG2 f g AG3 f' g'.
     is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2 /\
     apo AG0 AG1 AG2 f g AG3 f' g' ==>
     is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f,g) (f',g') /\
     is_M_attr_mor SIG Sd AG2 AG3 f') /\
  (* 1d: sources and targets of G3 are determined by the pushouts of a) *)
  (!(AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     AG1 AG2 f g AG3 AG3' f' g'.
     apo AG0 AG1 AG2 f g AG3 f' g' /\ apo AG0 AG1 AG2 f g AG3' f' g' ==>
     (!e. e IN (FST AG3).EG ==>
          (FST AG3').sourceG e = (FST AG3).sourceG e /\
          (FST AG3').targetG e = (FST AG3).targetG e) /\
     (!e. e IN (FST AG3).ENA ==>
          (FST AG3').sourceNA e = (FST AG3).sourceNA e /\
          (FST AG3').targetNA e = (FST AG3).targetNA e) /\
     (!e. e IN (FST AG3).EEA ==>
          (FST AG3').sourceEA e = (FST AG3).sourceEA e /\
          (FST AG3').targetEA e = (FST AG3).targetEA e)) /\
  (* 1: AG3 is unique up to isomorphism *)
  (!(SIG : ('o,'s) alg_sig) Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     AG1 AG2 f g AG3 f' g' X k h.
     is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2 /\
     apo AG0 AG1 AG2 f g AG3 f' g' /\
     is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,X) (f,g) (k,h) ==>
     ?i. iso (AGraphs SIG Sd) AG3 X i /\
         (AGraphs SIG Sd).comp AG2 AG3 X i f' = k /\
         (AGraphs SIG Sd).comp AG1 AG3 X i g' = h) /\
  (* 2: in AGraphs_ATG, with t3 uniquely induced by t1 and t2 *)
  (!(SIG : ('o,'s) alg_sig) Sd zc TG (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     t0 AG1 t1 AG2 t2 f g AG3 f' g'.
     is_M_typed_mor SIG Sd zc TG AG0 t0 AG1 t1 f /\
     is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 g /\
     apo AG0 AG1 AG2 f g AG3 f' g' ==>
     ?!t3. t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg_on zc SIG) /\
           (AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg_on zc SIG) t3 g' = t1 /\
           (AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg_on zc SIG) t3 f' = t2) /\
  (!(SIG : ('o,'s) alg_sig) Sd zc TG (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     t0 AG1 t1 AG2 t2 f g AG3 f' g' t3.
     is_M_typed_mor SIG Sd zc TG AG0 t0 AG1 t1 f /\
     is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 g /\
     apo AG0 AG1 AG2 f g AG3 f' g' /\
     t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg_on zc SIG) /\
     (AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg_on zc SIG) t3 g' = t1 /\
     (AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg_on zc SIG) t3 f' = t2 ==>
     is_pushout (AGraphs_ATG SIG Sd zc TG)
       ((AG0,t0),(AG1,t1),(AG2,t2),(AG3,t3))
       (((AG0,t0),(f,(AG1,t1))), ((AG0,t0),(g,(AG2,t2))))
       (((AG2,t2),(f',(AG3,t3))), ((AG1,t1),(g',(AG3,t3)))))
Proof
  rpt conj_tac
  >- (rpt strip_tac >> irule fagt_8_12_aux_ex >>
      drule fagt_8_12_aux_vd >> strip_tac >>
      fs[fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def])
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- (irule fagt_8_12_aux_po >> metis_tac[])
      >> metis_tac[fagt_8_12_aux_fhom])
  >- (rpt gen_tac >> strip_tac >> irule fagt_8_12_aux_st >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      `is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f,g) (f',g')` by
        metis_tac[fagt_8_12_aux_po] >>
      qspecl_then [`AGraphs SIG Sd`,`AG0`,`AG1`,`AG2`,`AG3`,`X`,`f`,`g`,`f'`,`g'`,`k`,`h`]
        mp_tac (CONJUNCT1 fagt_A_18_c1) >>
      impl_tac >- simp[fagt_8_12_aux_cat] >>
      disch_then (qx_choose_then `i` strip_assume_tac o CONJUNCT1 o
                  CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
      qexists_tac `i` >> ASM_REWRITE_TAC [])
  >- (rpt gen_tac >> strip_tac >> metis_tac[fagt_8_12_aux_typed])
  >> rpt gen_tac >> strip_tac >> metis_tac[fagt_8_12_aux_typed]
QED
