Theory agraph8_14

Ancestors agraph8_14Med agraph8_14Aux agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_11c1
  agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1
  catA_23 catA_1b catA_1 catA_3 graph2_2b graph2_2
  algB_11 algB_9 algB_8 algB_7 algB_1 pred_set pair list


(* aux for 8.14: uniqueness of a mediating morphism into the pullback *)
Theorem fagt_8_14_aux_uniq:
  !(SIG : ('o,'s) alg_sig) Sd
    (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    AG2 AG3 f' g' AG0 f g X x y.
    apb AG1 AG2 AG3 f' g' AG0 f g /\
    X IN (AGraphs SIG Sd).obj /\
    x IN (AGraphs SIG Sd).hom X AG0 /\
    y IN (AGraphs SIG Sd).hom X AG0 /\
    (AGraphs SIG Sd).comp X AG0 AG1 f x =
      (AGraphs SIG Sd).comp X AG0 AG1 f y /\
    (AGraphs SIG Sd).comp X AG0 AG2 g x =
      (AGraphs SIG Sd).comp X AG0 AG2 g y ==>
    x = y
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `apb AG1 AG2 AG3 f' g' AG0 f g`
    (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [apb_def, epb_def] th)) >>
  qpat_x_assum `(AGraphs SIG Sd).comp X AG0 AG1 f x =
                (AGraphs SIG Sd).comp X AG0 AG1 f y`
    (strip_assume_tac o MATCH_MP fagt_8_12_aux_commpt) >>
  qpat_x_assum `(AGraphs SIG Sd).comp X AG0 AG2 g x =
                (AGraphs SIG Sd).comp X AG0 AG2 g y`
    (strip_assume_tac o MATCH_MP fagt_8_12_aux_commpt) >>
  imp_res_tac fagt_8_12_aux_homarb >>
  `is_attr_gmor SIG Sd (FST X) (SND X) (FST AG0) (SND AG0) (FST x) (SND x) /\
   is_attr_gmor SIG Sd (FST X) (SND X) (FST AG0) (SND AG0) (FST y) (SND y)` by
    fs[fagt_8_6_def] >>
  qpat_x_assum `is_attr_gmor SIG Sd (FST X) (SND X) (FST AG0) (SND AG0) (FST x) (SND x)`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_x_assum `is_attr_gmor SIG Sd (FST X) (SND X) (FST AG0) (SND AG0) (FST y) (SND y)`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_x_assum `is_egmor (FST X) (FST AG0) (FST x)`
    (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_egmor (FST X) (FST AG0) (FST y)`
    (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_hom SIG (SND X) (SND AG0) (SND x)`
    (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  qpat_x_assum `is_hom SIG (SND X) (SND AG0) (SND y)`
    (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  `FST x = FST y` by
    (simp[egmor_component_equality, FUN_EQ_THM] >> rpt conj_tac
     >- (Q.X_GEN_TAC `v:'vg` >>
         Cases_on `v IN (FST X).VG`
         >- (`(FST x).fVG v IN (FST AG0).VG` by
               (qpat_assum `!v. v IN (FST X).VG ==> (FST x).fVG v IN (FST AG0).VG`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST y).fVG v IN (FST AG0).VG` by
               (qpat_assum `!v. v IN (FST X).VG ==> (FST y).fVG v IN (FST AG0).VG`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST f).fVG ((FST x).fVG v) = (FST f).fVG ((FST y).fVG v)` by
               (qpat_assum `!v. v IN (FST X).VG ==>
                    (FST f).fVG ((FST x).fVG v) = (FST f).fVG ((FST y).fVG v)`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST g).fVG ((FST x).fVG v) = (FST g).fVG ((FST y).fVG v)` by
               (qpat_assum `!v. v IN (FST X).VG ==>
                    (FST g).fVG ((FST x).fVG v) = (FST g).fVG ((FST y).fVG v)`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             qspecl_then [`(FST AG0).VG`, `(FST AG1).VG`, `(FST AG2).VG`, `(FST AG3).VG`,
                          `(FST f').fVG`, `(FST g').fVG`, `(FST f).fVG`, `(FST g).fVG`,
                          `(FST x).fVG v`, `(FST y).fVG v`]
               mp_tac fagt_8_14_aux_pb_inj >>
             impl_tac >- (rpt conj_tac
               >- (qpat_assum `is_pullback Sets ((FST AG0).VG,(FST AG1).VG,(FST AG2).VG,(FST AG3).VG)
                      ((FST f').fVG,(FST g').fVG) ((FST f).fVG,(FST g).fVG)`
                      (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST x).fVG v IN (FST AG0).VG` (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST y).fVG v IN (FST AG0).VG` (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST f).fVG ((FST x).fVG v) = (FST f).fVG ((FST y).fVG v)`
                      (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST g).fVG ((FST x).fVG v) = (FST g).fVG ((FST y).fVG v)`
                      (fn th => ACCEPT_TAC th))) >>
             strip_tac >> ASM_REWRITE_TAC [])
         >- (qpat_assum `!v. v NOTIN (FST X).VG ==> (FST x).fVG v = ARB`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `~(v IN (FST X).VG)` (fn th => ACCEPT_TAC th)) >>
             strip_tac >>
             qpat_assum `!v. v NOTIN (FST X).VG ==> (FST y).fVG v = ARB`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `~(v IN (FST X).VG)` (fn th => ACCEPT_TAC th)) >>
             strip_tac >> ASM_REWRITE_TAC []))
     >- (Q.X_GEN_TAC `v:'vd` >>
         Cases_on `v IN (FST X).VD`
         >- (`(FST x).fVD v IN (FST AG0).VD` by
               (qpat_assum `!v. v IN (FST X).VD ==> (FST x).fVD v IN (FST AG0).VD`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).VD` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST y).fVD v IN (FST AG0).VD` by
               (qpat_assum `!v. v IN (FST X).VD ==> (FST y).fVD v IN (FST AG0).VD`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).VD` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST x).fVD v IN (FST AG1).VD` by
               (qpat_assum `(FST AG0).VD = (FST AG1).VD` (fn th => REWRITE_TAC [GSYM th]) >>
                qpat_assum `(FST x).fVD v IN (FST AG0).VD` (fn th => ACCEPT_TAC th)) >>
             `(FST y).fVD v IN (FST AG1).VD` by
               (qpat_assum `(FST AG0).VD = (FST AG1).VD` (fn th => REWRITE_TAC [GSYM th]) >>
                qpat_assum `(FST y).fVD v IN (FST AG0).VD` (fn th => ACCEPT_TAC th)) >>
             `(FST f).fVD ((FST x).fVD v) = (FST x).fVD v` by
               (qpat_assum `(FST f).fVD = _` (fn th => REWRITE_TAC [th]) >> BETA_TAC >>
                qpat_assum `(FST x).fVD v IN (FST AG1).VD`
                  (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >> SIMP_TAC bool_ss []) >>
             `(FST f).fVD ((FST y).fVD v) = (FST y).fVD v` by
               (qpat_assum `(FST f).fVD = _` (fn th => REWRITE_TAC [th]) >> BETA_TAC >>
                qpat_assum `(FST y).fVD v IN (FST AG1).VD`
                  (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >> SIMP_TAC bool_ss []) >>
             `(FST f).fVD ((FST x).fVD v) = (FST f).fVD ((FST y).fVD v)` by
               (qpat_assum `!v. v IN (FST X).VD ==>
                    (FST f).fVD ((FST x).fVD v) = (FST f).fVD ((FST y).fVD v)`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).VD` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             qpat_assum `(FST f).fVD ((FST x).fVD v) = (FST x).fVD v`
               (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
             qpat_assum `(FST f).fVD ((FST y).fVD v) = (FST y).fVD v`
               (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
             qpat_assum `(FST f).fVD ((FST x).fVD v) = (FST f).fVD ((FST y).fVD v)`
               (fn th => ACCEPT_TAC th))
         >- (qpat_assum `!v. v NOTIN (FST X).VD ==> (FST x).fVD v = ARB`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `~(v IN (FST X).VD)` (fn th => ACCEPT_TAC th)) >>
             strip_tac >>
             qpat_assum `!v. v NOTIN (FST X).VD ==> (FST y).fVD v = ARB`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `~(v IN (FST X).VD)` (fn th => ACCEPT_TAC th)) >>
             strip_tac >> ASM_REWRITE_TAC []))
     >- (Q.X_GEN_TAC `v:'eg` >>
         Cases_on `v IN (FST X).EG`
         >- (`(FST x).fEG v IN (FST AG0).EG` by
               (qpat_assum `!v. v IN (FST X).EG ==> (FST x).fEG v IN (FST AG0).EG`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST y).fEG v IN (FST AG0).EG` by
               (qpat_assum `!v. v IN (FST X).EG ==> (FST y).fEG v IN (FST AG0).EG`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST f).fEG ((FST x).fEG v) = (FST f).fEG ((FST y).fEG v)` by
               (qpat_assum `!v. v IN (FST X).EG ==>
                    (FST f).fEG ((FST x).fEG v) = (FST f).fEG ((FST y).fEG v)`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST g).fEG ((FST x).fEG v) = (FST g).fEG ((FST y).fEG v)` by
               (qpat_assum `!v. v IN (FST X).EG ==>
                    (FST g).fEG ((FST x).fEG v) = (FST g).fEG ((FST y).fEG v)`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             qspecl_then [`(FST AG0).EG`, `(FST AG1).EG`, `(FST AG2).EG`, `(FST AG3).EG`,
                          `(FST f').fEG`, `(FST g').fEG`, `(FST f).fEG`, `(FST g).fEG`,
                          `(FST x).fEG v`, `(FST y).fEG v`]
               mp_tac fagt_8_14_aux_pb_inj >>
             impl_tac >- (rpt conj_tac
               >- (qpat_assum `is_pullback Sets ((FST AG0).EG,(FST AG1).EG,(FST AG2).EG,(FST AG3).EG)
                      ((FST f').fEG,(FST g').fEG) ((FST f).fEG,(FST g).fEG)`
                      (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST x).fEG v IN (FST AG0).EG` (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST y).fEG v IN (FST AG0).EG` (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST f).fEG ((FST x).fEG v) = (FST f).fEG ((FST y).fEG v)`
                      (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST g).fEG ((FST x).fEG v) = (FST g).fEG ((FST y).fEG v)`
                      (fn th => ACCEPT_TAC th))) >>
             strip_tac >> ASM_REWRITE_TAC [])
         >- (qpat_assum `!v. v NOTIN (FST X).EG ==> (FST x).fEG v = ARB`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `~(v IN (FST X).EG)` (fn th => ACCEPT_TAC th)) >>
             strip_tac >>
             qpat_assum `!v. v NOTIN (FST X).EG ==> (FST y).fEG v = ARB`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `~(v IN (FST X).EG)` (fn th => ACCEPT_TAC th)) >>
             strip_tac >> ASM_REWRITE_TAC []))
     >- (Q.X_GEN_TAC `v:'ena` >>
         Cases_on `v IN (FST X).ENA`
         >- (`(FST x).fENA v IN (FST AG0).ENA` by
               (qpat_assum `!v. v IN (FST X).ENA ==> (FST x).fENA v IN (FST AG0).ENA`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).ENA` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST y).fENA v IN (FST AG0).ENA` by
               (qpat_assum `!v. v IN (FST X).ENA ==> (FST y).fENA v IN (FST AG0).ENA`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).ENA` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST f).fENA ((FST x).fENA v) = (FST f).fENA ((FST y).fENA v)` by
               (qpat_assum `!v. v IN (FST X).ENA ==>
                    (FST f).fENA ((FST x).fENA v) = (FST f).fENA ((FST y).fENA v)`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).ENA` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST g).fENA ((FST x).fENA v) = (FST g).fENA ((FST y).fENA v)` by
               (qpat_assum `!v. v IN (FST X).ENA ==>
                    (FST g).fENA ((FST x).fENA v) = (FST g).fENA ((FST y).fENA v)`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).ENA` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             qspecl_then [`(FST AG0).ENA`, `(FST AG1).ENA`, `(FST AG2).ENA`, `(FST AG3).ENA`,
                          `(FST f').fENA`, `(FST g').fENA`, `(FST f).fENA`, `(FST g).fENA`,
                          `(FST x).fENA v`, `(FST y).fENA v`]
               mp_tac fagt_8_14_aux_pb_inj >>
             impl_tac >- (rpt conj_tac
               >- (qpat_assum `is_pullback Sets ((FST AG0).ENA,(FST AG1).ENA,(FST AG2).ENA,(FST AG3).ENA)
                      ((FST f').fENA,(FST g').fENA) ((FST f).fENA,(FST g).fENA)`
                      (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST x).fENA v IN (FST AG0).ENA` (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST y).fENA v IN (FST AG0).ENA` (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST f).fENA ((FST x).fENA v) = (FST f).fENA ((FST y).fENA v)`
                      (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST g).fENA ((FST x).fENA v) = (FST g).fENA ((FST y).fENA v)`
                      (fn th => ACCEPT_TAC th))) >>
             strip_tac >> ASM_REWRITE_TAC [])
         >- (qpat_assum `!v. v NOTIN (FST X).ENA ==> (FST x).fENA v = ARB`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `~(v IN (FST X).ENA)` (fn th => ACCEPT_TAC th)) >>
             strip_tac >>
             qpat_assum `!v. v NOTIN (FST X).ENA ==> (FST y).fENA v = ARB`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `~(v IN (FST X).ENA)` (fn th => ACCEPT_TAC th)) >>
             strip_tac >> ASM_REWRITE_TAC []))
     >- (Q.X_GEN_TAC `v:'eea` >>
         Cases_on `v IN (FST X).EEA`
         >- (`(FST x).fEEA v IN (FST AG0).EEA` by
               (qpat_assum `!v. v IN (FST X).EEA ==> (FST x).fEEA v IN (FST AG0).EEA`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).EEA` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST y).fEEA v IN (FST AG0).EEA` by
               (qpat_assum `!v. v IN (FST X).EEA ==> (FST y).fEEA v IN (FST AG0).EEA`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).EEA` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST f).fEEA ((FST x).fEEA v) = (FST f).fEEA ((FST y).fEEA v)` by
               (qpat_assum `!v. v IN (FST X).EEA ==>
                    (FST f).fEEA ((FST x).fEEA v) = (FST f).fEEA ((FST y).fEEA v)`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).EEA` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             `(FST g).fEEA ((FST x).fEEA v) = (FST g).fEEA ((FST y).fEEA v)` by
               (qpat_assum `!v. v IN (FST X).EEA ==>
                    (FST g).fEEA ((FST x).fEEA v) = (FST g).fEEA ((FST y).fEEA v)`
                  (fn th => qspecl_then [`v`] mp_tac th) >>
                impl_tac >- (qpat_assum `v IN (FST X).EEA` (fn th => ACCEPT_TAC th)) >>
                strip_tac >> ASM_REWRITE_TAC []) >>
             qspecl_then [`(FST AG0).EEA`, `(FST AG1).EEA`, `(FST AG2).EEA`, `(FST AG3).EEA`,
                          `(FST f').fEEA`, `(FST g').fEEA`, `(FST f).fEEA`, `(FST g).fEEA`,
                          `(FST x).fEEA v`, `(FST y).fEEA v`]
               mp_tac fagt_8_14_aux_pb_inj >>
             impl_tac >- (rpt conj_tac
               >- (qpat_assum `is_pullback Sets ((FST AG0).EEA,(FST AG1).EEA,(FST AG2).EEA,(FST AG3).EEA)
                      ((FST f').fEEA,(FST g').fEEA) ((FST f).fEEA,(FST g).fEEA)`
                      (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST x).fEEA v IN (FST AG0).EEA` (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST y).fEEA v IN (FST AG0).EEA` (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST f).fEEA ((FST x).fEEA v) = (FST f).fEEA ((FST y).fEEA v)`
                      (fn th => ACCEPT_TAC th))
               >- (qpat_assum `(FST g).fEEA ((FST x).fEEA v) = (FST g).fEEA ((FST y).fEEA v)`
                      (fn th => ACCEPT_TAC th))) >>
             strip_tac >> ASM_REWRITE_TAC [])
         >- (qpat_assum `!v. v NOTIN (FST X).EEA ==> (FST x).fEEA v = ARB`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `~(v IN (FST X).EEA)` (fn th => ACCEPT_TAC th)) >>
             strip_tac >>
             qpat_assum `!v. v NOTIN (FST X).EEA ==> (FST y).fEEA v = ARB`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `~(v IN (FST X).EEA)` (fn th => ACCEPT_TAC th)) >>
             strip_tac >> ASM_REWRITE_TAC []))) >>
  `SND x = SND y` by
    (simp[FUN_EQ_THM] >> qx_genl_tac [`s`, `v`] >>
     Cases_on `v IN (SND X).carrier s`
     >- (`(SND x) s v IN (SND AG0).carrier s` by
           (qpat_assum `!s a. a IN (SND X).carrier s ==> (SND x) s a IN (SND AG0).carrier s`
              (fn th => qspecl_then [`s`, `v`] mp_tac th) >>
            impl_tac >- (qpat_assum `v IN (SND X).carrier s` (fn th => ACCEPT_TAC th)) >>
            strip_tac >> ASM_REWRITE_TAC []) >>
         `(SND y) s v IN (SND AG0).carrier s` by
           (qpat_assum `!s a. a IN (SND X).carrier s ==> (SND y) s a IN (SND AG0).carrier s`
              (fn th => qspecl_then [`s`, `v`] mp_tac th) >>
            impl_tac >- (qpat_assum `v IN (SND X).carrier s` (fn th => ACCEPT_TAC th)) >>
            strip_tac >> ASM_REWRITE_TAC []) >>
         `(SND x) s v IN (SND AG1).carrier s` by
           (qpat_assum `SND AG0 = SND AG1` (fn th => REWRITE_TAC [GSYM th]) >>
            qpat_assum `(SND x) s v IN (SND AG0).carrier s` (fn th => ACCEPT_TAC th)) >>
         `(SND y) s v IN (SND AG1).carrier s` by
           (qpat_assum `SND AG0 = SND AG1` (fn th => REWRITE_TAC [GSYM th]) >>
            qpat_assum `(SND y) s v IN (SND AG0).carrier s` (fn th => ACCEPT_TAC th)) >>
         `(SND f) s ((SND x) s v) = (SND x) s v` by
           (qpat_assum `SND f = _` (fn th => REWRITE_TAC [th]) >> BETA_TAC >>
            qpat_assum `(SND x) s v IN (SND AG1).carrier s`
              (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >> SIMP_TAC bool_ss []) >>
         `(SND f) s ((SND y) s v) = (SND y) s v` by
           (qpat_assum `SND f = _` (fn th => REWRITE_TAC [th]) >> BETA_TAC >>
            qpat_assum `(SND y) s v IN (SND AG1).carrier s`
              (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >> SIMP_TAC bool_ss []) >>
         `(SND f) s ((SND x) s v) = (SND f) s ((SND y) s v)` by
           (qpat_assum `!s a. a IN (SND X).carrier s ==>
                (SND f) s ((SND x) s a) = (SND f) s ((SND y) s a)`
              (fn th => qspecl_then [`s`, `v`] mp_tac th) >>
            impl_tac >- (qpat_assum `v IN (SND X).carrier s` (fn th => ACCEPT_TAC th)) >>
            strip_tac >> ASM_REWRITE_TAC []) >>
         qpat_assum `(SND f) s ((SND x) s v) = (SND x) s v`
           (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
         qpat_assum `(SND f) s ((SND y) s v) = (SND y) s v`
           (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
         qpat_assum `(SND f) s ((SND x) s v) = (SND f) s ((SND y) s v)`
           (fn th => ACCEPT_TAC th))
     >- (qpat_assum `!s a. a NOTIN (SND X).carrier s ==> (SND x) s a = ARB`
           (fn th => qspecl_then [`s`, `v`] mp_tac th) >>
         impl_tac >- (qpat_assum `~(v IN (SND X).carrier s)` (fn th => ACCEPT_TAC th)) >>
         strip_tac >>
         qpat_assum `!s a. a NOTIN (SND X).carrier s ==> (SND y) s a = ARB`
           (fn th => qspecl_then [`s`, `v`] mp_tac th) >>
         impl_tac >- (qpat_assum `~(v IN (SND X).carrier s)` (fn th => ACCEPT_TAC th)) >>
         strip_tac >> ASM_REWRITE_TAC [])) >>
  simp[pairTheory.PAIR_FST_SND_EQ]
QED

(* aux for 8.14: the constructed square is a pullback in AGraphs *)
Theorem fagt_8_14_aux_pb:
  !(SIG : ('o,'s) alg_sig) Sd
    (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    AG2 AG3 f' g' AG0 f g.
    is_M_attr_mor SIG Sd AG2 AG3 f' /\
    g' IN (AGraphs SIG Sd).hom AG1 AG3 /\
    apb AG1 AG2 AG3 f' g' AG0 f g ==>
    is_pullback (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f',g') (f,g)
Proof
  rpt gen_tac >> strip_tac >>
  `AG0 IN (AGraphs SIG Sd).obj /\
   f IN (AGraphs SIG Sd).hom AG0 AG1 /\
   g IN (AGraphs SIG Sd).hom AG0 AG2 /\
   (AGraphs SIG Sd).comp AG0 AG1 AG3 g' f =
   (AGraphs SIG Sd).comp AG0 AG2 AG3 f' g /\
   is_M_attr_mor SIG Sd AG0 AG1 f` by
    metis_tac[fagt_8_14_aux_iss] >>
  `f' IN (AGraphs SIG Sd).hom AG2 AG3` by fs[fagt_8_10_def] >>
  `AG1 IN (AGraphs SIG Sd).obj /\
   AG2 IN (AGraphs SIG Sd).obj /\
   AG3 IN (AGraphs SIG Sd).obj` by
    fs[fagt_8_6_def, fagt_8_10_def, fagt_8_4_mor_def] >>
  REWRITE_TAC [fagt_A_22_def] >> rpt conj_tac
  >- (qpat_assum `AG0 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
  >- (qpat_assum `AG1 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
  >- (qpat_assum `AG2 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
  >- (qpat_assum `AG3 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
  >- (qpat_assum `f' IN (AGraphs SIG Sd).hom AG2 AG3` (fn th => ACCEPT_TAC th))
  >- (qpat_assum `g' IN (AGraphs SIG Sd).hom AG1 AG3` (fn th => ACCEPT_TAC th))
  >- (qpat_assum `f IN (AGraphs SIG Sd).hom AG0 AG1` (fn th => ACCEPT_TAC th))
  >- (qpat_assum `g IN (AGraphs SIG Sd).hom AG0 AG2` (fn th => ACCEPT_TAC th))
  >- (qpat_assum `(AGraphs SIG Sd).comp AG0 AG1 AG3 g' f =
                   (AGraphs SIG Sd).comp AG0 AG2 AG3 f' g`
        (fn th => ACCEPT_TAC th))
  >> (rpt strip_tac >> CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
      >- (qspecl_then [`SIG`,`Sd`,`AG1`,`AG2`,`AG3`,`f'`,`g'`,`AG0`,`f`,`g`,`X`,`h`,`k`]
            mp_tac fagt_8_14_aux_med_ex >>
          impl_tac >- (rpt conj_tac
            >- (qpat_assum `is_M_attr_mor SIG Sd AG2 AG3 f'` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `g' IN (AGraphs SIG Sd).hom AG1 AG3` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `apb AG1 AG2 AG3 f' g' AG0 f g` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `X IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `h IN (AGraphs SIG Sd).hom X AG1` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `k IN (AGraphs SIG Sd).hom X AG2` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `(AGraphs SIG Sd).comp X AG2 AG3 f' k =
                             (AGraphs SIG Sd).comp X AG1 AG3 g' h`
                  (fn th => ACCEPT_TAC th))) >>
          disch_then ACCEPT_TAC)
      >> (rpt strip_tac >>
          `(AGraphs SIG Sd).comp X AG0 AG1 f x =
           (AGraphs SIG Sd).comp X AG0 AG1 f x'` by ASM_REWRITE_TAC [] >>
          `(AGraphs SIG Sd).comp X AG0 AG2 g x =
           (AGraphs SIG Sd).comp X AG0 AG2 g x'` by ASM_REWRITE_TAC [] >>
          qspecl_then [`SIG`,`Sd`,`AG1`,`AG2`,`AG3`,`f'`,`g'`,`AG0`,`f`,`g`,`X`,`x`,`x'`]
            mp_tac fagt_8_14_aux_uniq >>
          impl_tac >- (rpt conj_tac
            >- (qpat_assum `apb AG1 AG2 AG3 f' g' AG0 f g` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `X IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `x IN (AGraphs SIG Sd).hom X AG0` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `x' IN (AGraphs SIG Sd).hom X AG0` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `(AGraphs SIG Sd).comp X AG0 AG1 f x =
                             (AGraphs SIG Sd).comp X AG0 AG1 f x'` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `(AGraphs SIG Sd).comp X AG0 AG2 g x =
                             (AGraphs SIG Sd).comp X AG0 AG2 g x'` (fn th => ACCEPT_TAC th))) >>
          disch_then ACCEPT_TAC))
QED

(* aux for 8.14: closure of hom-sets under composition *)
Theorem fagt_8_14_aux_cat_comp:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    g IN C.hom B Cc /\ f IN C.hom A B ==> C.comp A B Cc g f IN C.hom A Cc
Proof
  rw[fagt_2_10_def]
QED

(* aux for 8.14: associativity of composition *)
Theorem fagt_8_14_aux_cat_assoc:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)
Proof
  rw[fagt_2_10_def]
QED

(* aux for 8.14: compatibility of the induced typings *)
Theorem fagt_8_14_aux_typed_comp:
  !(SIG : ('o,'s) alg_sig) Sd zc TG
    (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) t1
    AG2 t2 AG3 t3 f' g' AG0 f g.
    is_category (AGraphs SIG Sd) /\
    AG0 IN (AGraphs SIG Sd).obj /\ AG1 IN (AGraphs SIG Sd).obj /\
    AG2 IN (AGraphs SIG Sd).obj /\ AG3 IN (AGraphs SIG Sd).obj /\
    (TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj /\
    f IN (AGraphs SIG Sd).hom AG0 AG1 /\
    g IN (AGraphs SIG Sd).hom AG0 AG2 /\
    f' IN (AGraphs SIG Sd).hom AG2 AG3 /\
    g' IN (AGraphs SIG Sd).hom AG1 AG3 /\
    t1 IN (AGraphs SIG Sd).hom AG1 (TG, final_alg_on zc SIG) /\
    t2 IN (AGraphs SIG Sd).hom AG2 (TG, final_alg_on zc SIG) /\
    t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg_on zc SIG) /\
    (AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg_on zc SIG) t3 f' = t2 /\
    (AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg_on zc SIG) t3 g' = t1 /\
    (AGraphs SIG Sd).comp AG0 AG1 AG3 g' f =
    (AGraphs SIG Sd).comp AG0 AG2 AG3 f' g ==>
    (AGraphs SIG Sd).comp AG0 AG2 (TG, final_alg_on zc SIG) t2 g =
    (AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f
Proof
  rpt strip_tac >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  qspecl_then [`AGraphs SIG Sd`, `AG0`, `AG1`, `AG3`, `(TG, final_alg_on zc SIG)`,
               `f`, `g'`, `t3`] mp_tac fagt_8_14_aux_cat_assoc >>
  impl_tac >- (rpt conj_tac
    >- (irule fagt_8_12_aux_cat)
    >- (qpat_assum `AG0 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `AG1 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `AG3 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `f IN (AGraphs SIG Sd).hom AG0 AG1` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `g' IN (AGraphs SIG Sd).hom AG1 AG3` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg_on zc SIG)` (fn th => ACCEPT_TAC th))) >>
  strip_tac >>
  `(AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f =
   (AGraphs SIG Sd).comp AG0 AG3 (TG, final_alg_on zc SIG) t3
     ((AGraphs SIG Sd).comp AG0 AG1 AG3 g' f)` by
    (qpat_assum `(AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg_on zc SIG) t3 g' = t1`
       (fn th => REWRITE_TAC [GSYM th]) >>
     qpat_assum `(AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG)
        ((AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg_on zc SIG) t3 g') f =
      (AGraphs SIG Sd).comp AG0 AG3 (TG, final_alg_on zc SIG) t3
        ((AGraphs SIG Sd).comp AG0 AG1 AG3 g' f)` (fn th => ACCEPT_TAC th)) >>
  qspecl_then [`AGraphs SIG Sd`, `AG0`, `AG2`, `AG3`, `(TG, final_alg_on zc SIG)`,
               `g`, `f'`, `t3`] mp_tac fagt_8_14_aux_cat_assoc >>
  impl_tac >- (rpt conj_tac
    >- (irule fagt_8_12_aux_cat)
    >- (qpat_assum `AG0 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `AG2 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `AG3 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `g IN (AGraphs SIG Sd).hom AG0 AG2` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `f' IN (AGraphs SIG Sd).hom AG2 AG3` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg_on zc SIG)` (fn th => ACCEPT_TAC th))) >>
  strip_tac >>
  `(AGraphs SIG Sd).comp AG0 AG2 (TG, final_alg_on zc SIG) t2 g =
   (AGraphs SIG Sd).comp AG0 AG3 (TG, final_alg_on zc SIG) t3
     ((AGraphs SIG Sd).comp AG0 AG2 AG3 f' g)` by
    (qpat_assum `(AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg_on zc SIG) t3 f' = t2`
       (fn th => REWRITE_TAC [GSYM th]) >>
     qpat_assum `(AGraphs SIG Sd).comp AG0 AG2 (TG, final_alg_on zc SIG)
        ((AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg_on zc SIG) t3 f') g =
      (AGraphs SIG Sd).comp AG0 AG3 (TG, final_alg_on zc SIG) t3
        ((AGraphs SIG Sd).comp AG0 AG2 AG3 f' g)` (fn th => ACCEPT_TAC th)) >>
  qpat_assum `(AGraphs SIG Sd).comp AG0 AG2 (TG, final_alg_on zc SIG) t2 g =
             (AGraphs SIG Sd).comp AG0 AG3 (TG, final_alg_on zc SIG) t3
               ((AGraphs SIG Sd).comp AG0 AG2 AG3 f' g)`
    (fn th => REWRITE_TAC [th]) >>
  qpat_assum `(AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f =
             (AGraphs SIG Sd).comp AG0 AG3 (TG, final_alg_on zc SIG) t3
               ((AGraphs SIG Sd).comp AG0 AG1 AG3 g' f)`
    (fn th => REWRITE_TAC [th]) >>
  qpat_assum `(AGraphs SIG Sd).comp AG0 AG1 AG3 g' f =
             (AGraphs SIG Sd).comp AG0 AG2 AG3 f' g`
    (fn th => REWRITE_TAC [th]) >>
  SIMP_TAC bool_ss []
QED

(* aux for 8.14: induced typing is a morphism into the type graph *)
Theorem fagt_8_14_aux_typed_mem:
  !(SIG : ('o,'s) alg_sig) Sd zc TG
    (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) t1
    AG0 f.
    is_category (AGraphs SIG Sd) /\
    AG0 IN (AGraphs SIG Sd).obj /\ AG1 IN (AGraphs SIG Sd).obj /\
    (TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj /\
    f IN (AGraphs SIG Sd).hom AG0 AG1 /\
    t1 IN (AGraphs SIG Sd).hom AG1 (TG, final_alg_on zc SIG) ==>
    (AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f IN
    (AGraphs SIG Sd).hom AG0 (TG, final_alg_on zc SIG)
Proof
  rpt strip_tac >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  qspecl_then [`AGraphs SIG Sd`, `AG0`, `AG1`, `(TG, final_alg_on zc SIG)`, `t1`, `f`]
    mp_tac fagt_8_14_aux_cat_comp >>
  impl_tac >- (rpt conj_tac
    >- (irule fagt_8_12_aux_cat)
    >- (qpat_assum `AG0 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `AG1 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `t1 IN (AGraphs SIG Sd).hom AG1 (TG, final_alg_on zc SIG)` (fn th => ACCEPT_TAC th))
    >- (qpat_assum `f IN (AGraphs SIG Sd).hom AG0 AG1` (fn th => ACCEPT_TAC th))) >>
  disch_then ACCEPT_TAC
QED

(* Fact 8.14 p180 l3 | deps: Def 8.10, Def 8.4, Def 8.1, Def 8.6, Def 8.7, Def 8.8, Fact 2.23, Fact A.23, Def A.5, Def B.9 | proof: own *)
Theorem fagt_8_14:
  (!(SIG : ('o,'s) alg_sig) Sd
    (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    AG2 AG3 f' g'.
    is_M_attr_mor SIG Sd AG2 AG3 f' /\
    g' IN (AGraphs SIG Sd).hom AG1 AG3 ==>
    ?AG0 f g. apb AG1 AG2 AG3 f' g' AG0 f g /\
      is_M_attr_mor SIG Sd AG0 AG1 f /\
      is_pullback (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f',g') (f,g)) /\
  (!(SIG : ('o,'s) alg_sig) Sd zc TG
    (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) t1
    AG2 t2 AG3 t3 f' g'.
    is_M_typed_mor SIG Sd zc TG AG2 t2 AG3 t3 f' /\
    is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG3 t3 g' ==>
    ?AG0 f g t0.
      apb AG1 AG2 AG3 f' g' AG0 f g /\
      is_M_attr_mor SIG Sd AG0 AG1 f /\
      is_pullback (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f',g') (f,g) /\
      is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG1 t1 f /\
      is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 g /\
      t0 = (AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f /\
      t0 = (AGraphs SIG Sd).comp AG0 AG2 (TG, final_alg_on zc SIG) t2 g /\
      is_pullback (AGraphs_ATG SIG Sd zc TG)
        ((AG0,t0),(AG1,t1),(AG2,t2),(AG3,t3))
        (((AG2,t2),(f',(AG3,t3))), ((AG1,t1),(g',(AG3,t3))))
        (((AG0,t0),(f,(AG1,t1))), ((AG0,t0),(g,(AG2,t2)))))
Proof
  rpt conj_tac
  >- (rpt strip_tac >>
      `?AG0 f g. apb AG1 AG2 AG3 f' g' AG0 f g` by
        metis_tac[fagt_8_14_aux_ex] >>
      `is_M_attr_mor SIG Sd AG0 AG1 f` by metis_tac[fagt_8_14_aux_iss] >>
      `is_pullback (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f',g') (f,g)` by
        metis_tac[fagt_8_14_aux_pb] >>
      qexistsl_tac [`AG0`,`f`,`g`] >> ASM_REWRITE_TAC [])
  >> (rpt strip_tac >>
      `is_M_attr_mor SIG Sd AG2 AG3 f' /\
       is_typed_attr_gmor SIG Sd zc TG AG2 t2 AG3 t3 f' /\
       is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG3 t3 g' /\
       g' IN (AGraphs SIG Sd).hom AG1 AG3` by
        fs[fagt_8_10_typed_def, fagt_8_7_mor_def] >>
      `is_attr_type_graph SIG Sd zc TG /\
       is_typed_attr_graph SIG Sd zc TG AG1 t1 /\
       is_typed_attr_graph SIG Sd zc TG AG2 t2 /\
       is_typed_attr_graph SIG Sd zc TG AG3 t3 /\
       t1 IN (AGraphs SIG Sd).hom AG1 (TG, final_alg_on zc SIG) /\
       t2 IN (AGraphs SIG Sd).hom AG2 (TG, final_alg_on zc SIG) /\
       t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg_on zc SIG) /\
       (AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg_on zc SIG) t3 f' = t2 /\
       (AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg_on zc SIG) t3 g' = t1` by
        fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
      `is_attr_graph SIG Sd TG (final_alg_on zc SIG)` by
        (qpat_assum `is_attr_type_graph SIG Sd zc TG`
           (strip_assume_tac o REWRITE_RULE [fagt_8_7_atg_def]) >> first_assum ACCEPT_TAC) >>
      `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by fs[fagt_8_6_def] >>
      `?AG0 f g. apb AG1 AG2 AG3 f' g' AG0 f g` by
        metis_tac[fagt_8_14_aux_ex] >>
      `AG0 IN (AGraphs SIG Sd).obj /\
       f IN (AGraphs SIG Sd).hom AG0 AG1 /\
       g IN (AGraphs SIG Sd).hom AG0 AG2 /\
       (AGraphs SIG Sd).comp AG0 AG1 AG3 g' f =
       (AGraphs SIG Sd).comp AG0 AG2 AG3 f' g /\
       is_M_attr_mor SIG Sd AG0 AG1 f` by
        metis_tac[fagt_8_14_aux_iss] >>
      `is_pullback (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f',g') (f,g)` by
        metis_tac[fagt_8_14_aux_pb] >>
      `f' IN (AGraphs SIG Sd).hom AG2 AG3` by fs[fagt_8_10_def] >>
      `AG1 IN (AGraphs SIG Sd).obj /\
       AG2 IN (AGraphs SIG Sd).obj /\
       AG3 IN (AGraphs SIG Sd).obj` by
        fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_7_def] >>
      `is_category (AGraphs SIG Sd)` by metis_tac[fagt_8_12_aux_cat] >>
      `(AGraphs SIG Sd).comp AG0 AG2 (TG, final_alg_on zc SIG) t2 g =
       (AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f` by
        metis_tac[fagt_8_14_aux_typed_comp] >>
      `(AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f IN
       (AGraphs SIG Sd).hom AG0 (TG, final_alg_on zc SIG)` by
        metis_tac[fagt_8_14_aux_typed_mem] >>
      `is_typed_attr_graph SIG Sd zc TG AG0
         ((AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f)` by
        (REWRITE_TAC [fagt_8_7_def] >> rpt conj_tac
         >- (qpat_assum `is_attr_type_graph SIG Sd zc TG` (fn th => ACCEPT_TAC th))
         >- (qpat_assum `AG0 IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
         >- (qpat_assum `(AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f IN
                        (AGraphs SIG Sd).hom AG0 (TG, final_alg_on zc SIG)`
               (fn th => ACCEPT_TAC th))) >>
      `is_typed_attr_gmor SIG Sd zc TG AG0
         ((AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f) AG1 t1 f` by
        fs[fagt_8_7_mor_def] >>
      `is_typed_attr_gmor SIG Sd zc TG AG0
         ((AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f) AG2 t2 g` by
        fs[fagt_8_7_mor_def] >>
      qexistsl_tac [`AG0`,`f`,`g`,
        `(AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f`] >>
      rpt conj_tac
      >- (qpat_assum `apb AG1 AG2 AG3 f' g' AG0 f g` (fn th => ACCEPT_TAC th))
      >- (qpat_assum `is_M_attr_mor SIG Sd AG0 AG1 f` (fn th => ACCEPT_TAC th))
      >- (qpat_assum `is_pullback (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f',g') (f,g)`
            (fn th => ACCEPT_TAC th))
      >- (qpat_assum `is_typed_attr_gmor SIG Sd zc TG AG0
            ((AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f) AG1 t1 f`
            (fn th => ACCEPT_TAC th))
      >- (qpat_assum `is_typed_attr_gmor SIG Sd zc TG AG0
            ((AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f) AG2 t2 g`
            (fn th => ACCEPT_TAC th))
      >- (SIMP_TAC (srw_ss()) [])
      >- (qpat_assum `(AGraphs SIG Sd).comp AG0 AG2 (TG, final_alg_on zc SIG) t2 g =
                      (AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 f`
            (fn th => ACCEPT_TAC (SYM th)))
      >> (REWRITE_TAC [fagt_8_8_def] >>
          qspecl_then [`AGraphs SIG Sd`, `(TG, final_alg_on zc SIG)`,
            `AG0`, `AG1`, `AG2`, `AG3`, `f'`, `g'`, `f`, `g`, `t1`, `t2`, `t3`]
            mp_tac fagt_A_23_aux_slice >>
          impl_tac >- (rpt conj_tac
            >- (irule fagt_8_12_aux_cat)
            >- (qpat_assum `is_pullback (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (f',g') (f,g)`
                  (fn th => ACCEPT_TAC th))
            >- (qpat_assum `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `t1 IN (AGraphs SIG Sd).hom AG1 (TG, final_alg_on zc SIG)` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `t2 IN (AGraphs SIG Sd).hom AG2 (TG, final_alg_on zc SIG)` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg_on zc SIG)` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `(AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg_on zc SIG) t3 f' = t2`
                  (fn th => ACCEPT_TAC th))
            >- (qpat_assum `(AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg_on zc SIG) t3 g' = t1`
                  (fn th => ACCEPT_TAC th))) >>
          disch_then ACCEPT_TAC))
QED
