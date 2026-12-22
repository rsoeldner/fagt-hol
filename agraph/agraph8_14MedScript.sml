Theory agraph8_14Med

Ancestors agraph8_14Aux agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_11c1
  agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1
  catA_23 catA_1b catA_1 catA_3 graph2_2b graph2_2
  algB_11 algB_9 algB_8 algB_7 algB_1 pred_set pair list

(* aux for 8.14: the universal property of the pullback in AGraphs *)
Theorem fagt_8_14_aux_med_ex:
  !(SIG : ('o,'s) alg_sig) Sd (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     AG2 AG3 f' g' AG0 f g X h k.
    is_M_attr_mor SIG Sd AG2 AG3 f' /\
    g' IN (AGraphs SIG Sd).hom AG1 AG3 /\
    apb AG1 AG2 AG3 f' g' AG0 f g /\
    X IN (AGraphs SIG Sd).obj /\
    h IN (AGraphs SIG Sd).hom X AG1 /\
    k IN (AGraphs SIG Sd).hom X AG2 /\
    (AGraphs SIG Sd).comp X AG2 AG3 f' k =
    (AGraphs SIG Sd).comp X AG1 AG3 g' h ==>
    ?x. x IN (AGraphs SIG Sd).hom X AG0 /\
        (AGraphs SIG Sd).comp X AG0 AG1 f x = h /\
        (AGraphs SIG Sd).comp X AG0 AG2 g x = k
Proof
  rpt gen_tac >> strip_tac >>
  `AG0 IN (AGraphs SIG Sd).obj /\
   f IN (AGraphs SIG Sd).hom AG0 AG1 /\
   g IN (AGraphs SIG Sd).hom AG0 AG2 /\
   is_M_attr_mor SIG Sd AG0 AG1 f` by
    metis_tac[fagt_8_14_aux_iss] >>
  qpat_assum `is_M_attr_mor SIG Sd AG2 AG3 f'`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_8_10_def] th)) >>
  qpat_assum `f' IN (AGraphs SIG Sd).hom AG2 AG3`
    (fn th => assume_tac th >>
              strip_assume_tac (SIMP_RULE (srw_ss()) [fagt_8_6_def] th)) >>
  qpat_assum `is_attr_gmor SIG Sd (FST AG2) (SND AG2) (FST AG3) (SND AG3) (FST f') (SND f')`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_8_4_mor_def] th)) >>
  qpat_assum `is_attr_graph SIG Sd (FST AG2) (SND AG2)`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
  qpat_assum `is_attr_graph SIG Sd (FST AG3) (SND AG3)`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
  `!s. BIJ ((SND f') s) ((SND AG2).carrier s) ((SND AG3).carrier s)` by
    (rpt gen_tac >> Cases_on `s IN SIG.sorts`
     >- (qpat_assum `!s. s IN SIG.sorts ==>
                BIJ ((SND f') s) ((SND AG2).carrier s) ((SND AG3).carrier s)`
           (fn th => qspecl_then [`s`] mp_tac th) >>
         impl_tac >- (qpat_assum `s IN SIG.sorts` (fn th => ACCEPT_TAC th)) >>
         SIMP_TAC bool_ss [])
     >- (qpat_x_assum `is_alg SIG (SND AG2)`
           (fn th => strip_assume_tac (REWRITE_RULE [fagt_B_7_def] th)) >>
         qpat_x_assum `is_alg SIG (SND AG3)`
           (fn th => strip_assume_tac (REWRITE_RULE [fagt_B_7_def] th)) >>
         `(SND AG2).carrier s = EMPTY` by
           (qpat_assum `!s. s NOTIN SIG.sorts ==> (SND AG2).carrier s = EMPTY`
              (fn th => qspecl_then [`s`] mp_tac th) >>
            impl_tac >- (qpat_assum `~(s IN SIG.sorts)` (fn th => ACCEPT_TAC th)) >>
            SIMP_TAC bool_ss []) >>
         `(SND AG3).carrier s = EMPTY` by
           (qpat_assum `!s. s NOTIN SIG.sorts ==> (SND AG3).carrier s = EMPTY`
              (fn th => qspecl_then [`s`] mp_tac th) >>
            impl_tac >- (qpat_assum `~(s IN SIG.sorts)` (fn th => ACCEPT_TAC th)) >>
            SIMP_TAC bool_ss []) >>
         qpat_x_assum `(SND AG2).carrier s = EMPTY` (fn th => REWRITE_TAC [th]) >>
         qpat_x_assum `(SND AG3).carrier s = EMPTY` (fn th => REWRITE_TAC [th]) >>
         metis_tac[BIJ_EMPTY])) >>
  `is_hom SIG (SND AG3) (SND AG2) (alg_inv (SND AG2) (SND AG3) (SND f')) /\
   (!s x. x IN (SND AG2).carrier s ==>
          alg_inv (SND AG2) (SND AG3) (SND f') s ((SND f') s x) = x) /\
   (!s y. y IN (SND AG3).carrier s ==>
          (SND f') s (alg_inv (SND AG2) (SND AG3) (SND f') s y) = y)` by
    (qspecl_then [`SIG`, `SND AG2`, `SND AG3`, `SND f'`]
       mp_tac fagt_8_11_c4 >>
     impl_tac >- (rpt conj_tac
                  >- (qpat_assum `is_hom SIG (SND AG2) (SND AG3) (SND f')`
                        (fn th => ACCEPT_TAC th))
                  >- (qpat_assum `!s. BIJ ((SND f') s) ((SND AG2).carrier s) ((SND AG3).carrier s)`
                        (fn th => ACCEPT_TAC th))) >>
     SIMP_TAC bool_ss []) >>
  `is_attr_graph SIG Sd (FST X) (SND X) /\
   is_attr_graph SIG Sd (FST AG0) (SND AG0)` by
    fs[fagt_8_6_def] >>
  qpat_assum `is_attr_graph SIG Sd (FST X) (SND X)`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_8_4_def, fagt_8_1_def] th)) >>
  qpat_assum `is_attr_graph SIG Sd (FST AG0) (SND AG0)`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_8_4_def, fagt_8_1_def] th)) >>
  `is_attr_gmor SIG Sd (FST X) (SND X) (FST AG1) (SND AG1) (FST h) (SND h) /\
   is_attr_gmor SIG Sd (FST X) (SND X) (FST AG2) (SND AG2) (FST k) (SND k)` by
    fs[fagt_8_6_def] >>
  qpat_assum `is_attr_gmor SIG Sd (FST X) (SND X) (FST AG1) (SND AG1) (FST h) (SND h)`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_8_4_mor_def, fagt_8_1_egmor_def] th)) >>
  qpat_assum `is_attr_gmor SIG Sd (FST X) (SND X) (FST AG2) (SND AG2) (FST k) (SND k)`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_8_4_mor_def, fagt_8_1_egmor_def] th)) >>
  qpat_assum `is_hom SIG (SND X) (SND AG1) (SND h)`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_B_8_def] th)) >>
  qpat_assum `is_hom SIG (SND X) (SND AG2) (SND k)`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_B_8_def] th)) >>
  imp_res_tac fagt_8_12_aux_homarb >>
  qpat_x_assum `(AGraphs SIG Sd).comp X AG2 AG3 f' k =
                (AGraphs SIG Sd).comp X AG1 AG3 g' h`
    (fn th => strip_assume_tac (MATCH_MP fagt_8_12_aux_commpt th)) >>
  qpat_x_assum `apb AG1 AG2 AG3 f' g' AG0 f g`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [apb_def, epb_def] th)) >>
  `BIJ (FST f').fVD (FST AG2).VD (FST AG3).VD` by
    metis_tac[fagt_8_12_aux_vd] >>
  `(!y. y IN (FST AG3).VD ==>
        set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD y IN (FST AG2).VD /\
        (FST f').fVD (set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD y) = y) /\
   (!x. x IN (FST AG2).VD ==>
        set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST f').fVD x) = x)` by
    metis_tac[fagt_8_12_aux_setinv] >>
  `!v. v IN (FST X).VD ==>
       (FST f).fVD ((FST h).fVD v) = (FST h).fVD v` by
    (rpt strip_tac >>
     `(FST h).fVD v IN (FST AG1).VD` by metis_tac[] >>
     qpat_assum `(FST f).fVD = _` (fn th => REWRITE_TAC [th]) >>
     BETA_TAC >>
     qpat_assum `(FST h).fVD v IN (FST AG1).VD`
       (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
     SIMP_TAC bool_ss []) >>
  `!v. v IN (FST X).VD ==>
       (FST g).fVD ((FST h).fVD v) = (FST k).fVD v` by
    (rpt strip_tac >>
     `(FST h).fVD v IN (FST AG1).VD` by metis_tac[] >>
     `(FST k).fVD v IN (FST AG2).VD` by metis_tac[] >>
     `(FST g').fVD ((FST h).fVD v) = (FST f').fVD ((FST k).fVD v)` by metis_tac[] >>
     qpat_assum `(FST g).fVD = _` (fn th => REWRITE_TAC [th]) >>
     BETA_TAC >>
     qpat_assum `(FST h).fVD v IN (FST AG1).VD`
       (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
     qpat_x_assum `(FST g').fVD ((FST h).fVD v) = (FST f').fVD ((FST k).fVD v)`
       (fn th => REWRITE_TAC [th]) >>
     qpat_assum `!x. x IN (FST AG2).VD ==>
                  set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST f').fVD x) = x`
       (fn th => qspecl_then [`(FST k).fVD v`] mp_tac th) >>
     impl_tac >- (qpat_assum `(FST k).fVD v IN (FST AG2).VD` (fn th => ACCEPT_TAC th)) >>
     SIMP_TAC bool_ss []) >>
  `!s x. x IN (SND X).carrier s ==>
       (SND f) s ((SND h) s x) = (SND h) s x /\
       (SND g) s ((SND h) s x) = (SND k) s x` by
    (rpt strip_tac >>
     rpt conj_tac
     >- (qpat_assum `SND f = _` (fn th => REWRITE_TAC [th]) >>
         BETA_TAC >>
         `(SND h) s x IN (SND AG1).carrier s` by metis_tac[] >>
         qpat_assum `(SND h) s x IN (SND AG1).carrier s`
           (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
         SIMP_TAC bool_ss [])
     >- (qpat_assum `SND g = _` (fn th => REWRITE_TAC [th]) >>
         BETA_TAC >>
         `(SND h) s x IN (SND AG1).carrier s` by metis_tac[] >>
         `(SND k) s x IN (SND AG2).carrier s` by metis_tac[] >>
         `(SND f') s ((SND k) s x) = (SND g') s ((SND h) s x)` by metis_tac[] >>
         qpat_assum `(SND h) s x IN (SND AG1).carrier s`
           (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
         qpat_x_assum `(SND f') s ((SND k) s x) = (SND g') s ((SND h) s x)`
           (fn th => REWRITE_TAC [GSYM th]) >>
         qpat_assum `!s x. x IN (SND AG2).carrier s ==>
                      alg_inv (SND AG2) (SND AG3) (SND f') s ((SND f') s x) = x`
           (fn th => qspecl_then [`s`, `(SND k) s x`] mp_tac th) >>
         impl_tac >- (qpat_assum `(SND k) s x IN (SND AG2).carrier s`
                        (fn th => ACCEPT_TAC th)) >>
         SIMP_TAC bool_ss [])) >>
  `?xVG. (!z. z IN (FST X).VG ==> xVG z IN (FST AG0).VG) /\
         (!z. z NOTIN (FST X).VG ==> xVG z = ARB) /\
         (!z. z IN (FST X).VG ==> (FST f).fVG (xVG z) = (FST h).fVG z) /\
         (!z. z IN (FST X).VG ==> (FST g).fVG (xVG z) = (FST k).fVG z)` by
    (qspecl_then [`(FST AG0).VG`, `(FST AG1).VG`, `(FST AG2).VG`, `(FST AG3).VG`,
                   `(FST f').fVG`, `(FST g').fVG`, `(FST f).fVG`, `(FST g).fVG`,
                   `(FST X).VG`, `(FST h).fVG`, `(FST k).fVG`]
       mp_tac fagt_8_14_aux_smed >>
     impl_tac >-
       (rpt conj_tac
        >- (qpat_assum `is_pullback Sets ((FST AG0).VG,(FST AG1).VG,(FST AG2).VG,(FST AG3).VG)
              ((FST f').fVG,(FST g').fVG) ((FST f).fVG,(FST g).fVG)`
              (fn th => ACCEPT_TAC th))
        >- (rpt strip_tac >> metis_tac[])
        >- (rpt strip_tac >> metis_tac[])
        >- (rpt strip_tac >> metis_tac[])) >>
     disch_then (qx_choose_then `xVG` (fn th => assume_tac (SIMP_RULE bool_ss [] th))) >>
     qexists_tac `xVG` >> pop_assum ACCEPT_TAC) >>
  `?xEG. (!z. z IN (FST X).EG ==> xEG z IN (FST AG0).EG) /\
         (!z. z NOTIN (FST X).EG ==> xEG z = ARB) /\
         (!z. z IN (FST X).EG ==> (FST f).fEG (xEG z) = (FST h).fEG z) /\
         (!z. z IN (FST X).EG ==> (FST g).fEG (xEG z) = (FST k).fEG z)` by
    (qspecl_then [`(FST AG0).EG`, `(FST AG1).EG`, `(FST AG2).EG`, `(FST AG3).EG`,
                   `(FST f').fEG`, `(FST g').fEG`, `(FST f).fEG`, `(FST g).fEG`,
                   `(FST X).EG`, `(FST h).fEG`, `(FST k).fEG`]
       mp_tac fagt_8_14_aux_smed >>
     impl_tac >-
       (rpt conj_tac
        >- (qpat_assum `is_pullback Sets ((FST AG0).EG,(FST AG1).EG,(FST AG2).EG,(FST AG3).EG)
              ((FST f').fEG,(FST g').fEG) ((FST f).fEG,(FST g).fEG)`
              (fn th => ACCEPT_TAC th))
        >- (rpt strip_tac >> metis_tac[])
        >- (rpt strip_tac >> metis_tac[])
        >- (rpt strip_tac >> metis_tac[])) >>
     disch_then (qx_choose_then `xEG` (fn th => assume_tac (SIMP_RULE bool_ss [] th))) >>
     qexists_tac `xEG` >> pop_assum ACCEPT_TAC) >>
  `?xENA. (!z. z IN (FST X).ENA ==> xENA z IN (FST AG0).ENA) /\
         (!z. z NOTIN (FST X).ENA ==> xENA z = ARB) /\
         (!z. z IN (FST X).ENA ==> (FST f).fENA (xENA z) = (FST h).fENA z) /\
         (!z. z IN (FST X).ENA ==> (FST g).fENA (xENA z) = (FST k).fENA z)` by
    (qspecl_then [`(FST AG0).ENA`, `(FST AG1).ENA`, `(FST AG2).ENA`, `(FST AG3).ENA`,
                   `(FST f').fENA`, `(FST g').fENA`, `(FST f).fENA`, `(FST g).fENA`,
                   `(FST X).ENA`, `(FST h).fENA`, `(FST k).fENA`]
       mp_tac fagt_8_14_aux_smed >>
     impl_tac >-
       (rpt conj_tac
        >- (qpat_assum `is_pullback Sets ((FST AG0).ENA,(FST AG1).ENA,(FST AG2).ENA,(FST AG3).ENA)
              ((FST f').fENA,(FST g').fENA) ((FST f).fENA,(FST g).fENA)`
              (fn th => ACCEPT_TAC th))
        >- (rpt strip_tac >> metis_tac[])
        >- (rpt strip_tac >> metis_tac[])
        >- (rpt strip_tac >> metis_tac[])) >>
     disch_then (qx_choose_then `xENA` (fn th => assume_tac (SIMP_RULE bool_ss [] th))) >>
     qexists_tac `xENA` >> pop_assum ACCEPT_TAC) >>
  `?xEEA. (!z. z IN (FST X).EEA ==> xEEA z IN (FST AG0).EEA) /\
         (!z. z NOTIN (FST X).EEA ==> xEEA z = ARB) /\
         (!z. z IN (FST X).EEA ==> (FST f).fEEA (xEEA z) = (FST h).fEEA z) /\
         (!z. z IN (FST X).EEA ==> (FST g).fEEA (xEEA z) = (FST k).fEEA z)` by
    (qspecl_then [`(FST AG0).EEA`, `(FST AG1).EEA`, `(FST AG2).EEA`, `(FST AG3).EEA`,
                   `(FST f').fEEA`, `(FST g').fEEA`, `(FST f).fEEA`, `(FST g).fEEA`,
                   `(FST X).EEA`, `(FST h).fEEA`, `(FST k).fEEA`]
       mp_tac fagt_8_14_aux_smed >>
     impl_tac >-
       (rpt conj_tac
        >- (qpat_assum `is_pullback Sets ((FST AG0).EEA,(FST AG1).EEA,(FST AG2).EEA,(FST AG3).EEA)
              ((FST f').fEEA,(FST g').fEEA) ((FST f).fEEA,(FST g).fEEA)`
              (fn th => ACCEPT_TAC th))
        >- (rpt strip_tac >> metis_tac[])
        >- (rpt strip_tac >> metis_tac[])
        >- (rpt strip_tac >> metis_tac[])) >>
     disch_then (qx_choose_then `xEEA` (fn th => assume_tac (SIMP_RULE bool_ss [] th))) >>
     qexists_tac `xEEA` >> pop_assum ACCEPT_TAC) >>
  `!e. e IN (FST X).EG ==> xVG ((FST X).sourceG e) = (FST AG0).sourceG (xEG e)` by
    (rpt strip_tac >>
     `(FST X).sourceG e IN (FST X).VG` by
       (qpat_assum `!e. e IN (FST X).EG ==> (FST X).sourceG e IN (FST X).VG`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `xVG ((FST X).sourceG e) IN (FST AG0).VG` by
       (qpat_assum `!z. z IN (FST X).VG ==> xVG z IN (FST AG0).VG`
          (fn th => qspecl_then [`(FST X).sourceG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).sourceG e IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `xEG e IN (FST AG0).EG` by
       (qpat_assum `!z. z IN (FST X).EG ==> xEG z IN (FST AG0).EG`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST AG0).sourceG (xEG e) IN (FST AG0).VG` by
       (qpat_assum `!e. e IN (FST AG0).EG ==> (FST AG0).sourceG e IN (FST AG0).VG`
          (fn th => qspecl_then [`xEG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xEG e IN (FST AG0).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fVG (xVG ((FST X).sourceG e)) = (FST h).fVG ((FST X).sourceG e)` by
       (qpat_assum `!z. z IN (FST X).VG ==> (FST f).fVG (xVG z) = (FST h).fVG z`
          (fn th => qspecl_then [`(FST X).sourceG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).sourceG e IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST h).fVG ((FST X).sourceG e) = (FST AG1).sourceG ((FST h).fEG e)` by
       (qpat_assum `!e. e IN (FST X).EG ==> (FST h).fVG ((FST X).sourceG e) = (FST AG1).sourceG ((FST h).fEG e)`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST h).fEG e = (FST f).fEG (xEG e)` by
       (qpat_assum `!z. z IN (FST X).EG ==> (FST f).fEG (xEG z) = (FST h).fEG z`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fVG ((FST AG0).sourceG (xEG e)) = (FST AG1).sourceG ((FST f).fEG (xEG e))` by
       (qpat_assum `!e. e IN (FST AG0).EG ==> (FST AG0).sourceG e IN (FST AG0).VG /\
            (FST f).fVG ((FST AG0).sourceG e) = (FST AG1).sourceG ((FST f).fEG e) /\
            (FST g).fVG ((FST AG0).sourceG e) = (FST AG2).sourceG ((FST g).fEG e)`
          (fn th => qspecl_then [`xEG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xEG e IN (FST AG0).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST g).fVG (xVG ((FST X).sourceG e)) = (FST k).fVG ((FST X).sourceG e)` by
       (qpat_assum `!z. z IN (FST X).VG ==> (FST g).fVG (xVG z) = (FST k).fVG z`
          (fn th => qspecl_then [`(FST X).sourceG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).sourceG e IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST k).fVG ((FST X).sourceG e) = (FST AG2).sourceG ((FST k).fEG e)` by
       (qpat_assum `!e. e IN (FST X).EG ==> (FST k).fVG ((FST X).sourceG e) = (FST AG2).sourceG ((FST k).fEG e)`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST k).fEG e = (FST g).fEG (xEG e)` by
       (qpat_assum `!z. z IN (FST X).EG ==> (FST g).fEG (xEG z) = (FST k).fEG z`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST g).fVG ((FST AG0).sourceG (xEG e)) = (FST AG2).sourceG ((FST g).fEG (xEG e))` by
       (qpat_assum `!e. e IN (FST AG0).EG ==> (FST AG0).sourceG e IN (FST AG0).VG /\
            (FST f).fVG ((FST AG0).sourceG e) = (FST AG1).sourceG ((FST f).fEG e) /\
            (FST g).fVG ((FST AG0).sourceG e) = (FST AG2).sourceG ((FST g).fEG e)`
          (fn th => qspecl_then [`xEG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xEG e IN (FST AG0).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fVG (xVG ((FST X).sourceG e)) = (FST f).fVG ((FST AG0).sourceG (xEG e))` by
       (qpat_assum `(FST f).fVG (xVG ((FST X).sourceG e)) = (FST h).fVG ((FST X).sourceG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST h).fVG ((FST X).sourceG e) = (FST AG1).sourceG ((FST h).fEG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST h).fEG e = (FST f).fEG (xEG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST f).fVG ((FST AG0).sourceG (xEG e)) = (FST AG1).sourceG ((FST f).fEG (xEG e))`
          (fn th => ACCEPT_TAC (SYM th))) >>
     `(FST g).fVG (xVG ((FST X).sourceG e)) = (FST g).fVG ((FST AG0).sourceG (xEG e))` by
       (qpat_assum `(FST g).fVG (xVG ((FST X).sourceG e)) = (FST k).fVG ((FST X).sourceG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST k).fVG ((FST X).sourceG e) = (FST AG2).sourceG ((FST k).fEG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST k).fEG e = (FST g).fEG (xEG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST g).fVG ((FST AG0).sourceG (xEG e)) = (FST AG2).sourceG ((FST g).fEG (xEG e))`
          (fn th => ACCEPT_TAC (SYM th))) >>
     qspecl_then [`(FST AG0).VG`, `(FST AG1).VG`, `(FST AG2).VG`, `(FST AG3).VG`,
                  `(FST f').fVG`, `(FST g').fVG`, `(FST f).fVG`, `(FST g).fVG`,
                  `xVG ((FST X).sourceG e)`, `(FST AG0).sourceG (xEG e)`]
       mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac >- (rpt conj_tac
       >- (qpat_assum `is_pullback Sets ((FST AG0).VG,(FST AG1).VG,(FST AG2).VG,(FST AG3).VG)
              ((FST f').fVG,(FST g').fVG) ((FST f).fVG,(FST g).fVG)`
              (fn th => ACCEPT_TAC th))
       >- (qpat_assum `xVG ((FST X).sourceG e) IN (FST AG0).VG` (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST AG0).sourceG (xEG e) IN (FST AG0).VG` (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST f).fVG (xVG ((FST X).sourceG e)) = (FST f).fVG ((FST AG0).sourceG (xEG e))`
              (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST g).fVG (xVG ((FST X).sourceG e)) = (FST g).fVG ((FST AG0).sourceG (xEG e))`
              (fn th => ACCEPT_TAC th))) >>
     disch_then ACCEPT_TAC) >>
  `!e. e IN (FST X).EG ==> xVG ((FST X).targetG e) = (FST AG0).targetG (xEG e)` by
    (rpt strip_tac >>
     `(FST X).targetG e IN (FST X).VG` by
       (qpat_assum `!e. e IN (FST X).EG ==> (FST X).targetG e IN (FST X).VG`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `xVG ((FST X).targetG e) IN (FST AG0).VG` by
       (qpat_assum `!z. z IN (FST X).VG ==> xVG z IN (FST AG0).VG`
          (fn th => qspecl_then [`(FST X).targetG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).targetG e IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `xEG e IN (FST AG0).EG` by
       (qpat_assum `!z. z IN (FST X).EG ==> xEG z IN (FST AG0).EG`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST AG0).targetG (xEG e) IN (FST AG0).VG` by
       (qpat_assum `!e. e IN (FST AG0).EG ==> (FST AG0).targetG e IN (FST AG0).VG`
          (fn th => qspecl_then [`xEG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xEG e IN (FST AG0).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fVG (xVG ((FST X).targetG e)) = (FST h).fVG ((FST X).targetG e)` by
       (qpat_assum `!z. z IN (FST X).VG ==> (FST f).fVG (xVG z) = (FST h).fVG z`
          (fn th => qspecl_then [`(FST X).targetG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).targetG e IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST h).fVG ((FST X).targetG e) = (FST AG1).targetG ((FST h).fEG e)` by
       (qpat_assum `!e. e IN (FST X).EG ==> (FST h).fVG ((FST X).targetG e) = (FST AG1).targetG ((FST h).fEG e)`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST h).fEG e = (FST f).fEG (xEG e)` by
       (qpat_assum `!z. z IN (FST X).EG ==> (FST f).fEG (xEG z) = (FST h).fEG z`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fVG ((FST AG0).targetG (xEG e)) = (FST AG1).targetG ((FST f).fEG (xEG e))` by
       (qpat_assum `!e. e IN (FST AG0).EG ==> (FST AG0).targetG e IN (FST AG0).VG /\
            (FST f).fVG ((FST AG0).targetG e) = (FST AG1).targetG ((FST f).fEG e) /\
            (FST g).fVG ((FST AG0).targetG e) = (FST AG2).targetG ((FST g).fEG e)`
          (fn th => qspecl_then [`xEG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xEG e IN (FST AG0).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST g).fVG (xVG ((FST X).targetG e)) = (FST k).fVG ((FST X).targetG e)` by
       (qpat_assum `!z. z IN (FST X).VG ==> (FST g).fVG (xVG z) = (FST k).fVG z`
          (fn th => qspecl_then [`(FST X).targetG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).targetG e IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST k).fVG ((FST X).targetG e) = (FST AG2).targetG ((FST k).fEG e)` by
       (qpat_assum `!e. e IN (FST X).EG ==> (FST k).fVG ((FST X).targetG e) = (FST AG2).targetG ((FST k).fEG e)`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST k).fEG e = (FST g).fEG (xEG e)` by
       (qpat_assum `!z. z IN (FST X).EG ==> (FST g).fEG (xEG z) = (FST k).fEG z`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST g).fVG ((FST AG0).targetG (xEG e)) = (FST AG2).targetG ((FST g).fEG (xEG e))` by
       (qpat_assum `!e. e IN (FST AG0).EG ==> (FST AG0).targetG e IN (FST AG0).VG /\
            (FST f).fVG ((FST AG0).targetG e) = (FST AG1).targetG ((FST f).fEG e) /\
            (FST g).fVG ((FST AG0).targetG e) = (FST AG2).targetG ((FST g).fEG e)`
          (fn th => qspecl_then [`xEG e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xEG e IN (FST AG0).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fVG (xVG ((FST X).targetG e)) = (FST f).fVG ((FST AG0).targetG (xEG e))` by
       (qpat_assum `(FST f).fVG (xVG ((FST X).targetG e)) = (FST h).fVG ((FST X).targetG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST h).fVG ((FST X).targetG e) = (FST AG1).targetG ((FST h).fEG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST h).fEG e = (FST f).fEG (xEG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST f).fVG ((FST AG0).targetG (xEG e)) = (FST AG1).targetG ((FST f).fEG (xEG e))`
          (fn th => ACCEPT_TAC (SYM th))) >>
     `(FST g).fVG (xVG ((FST X).targetG e)) = (FST g).fVG ((FST AG0).targetG (xEG e))` by
       (qpat_assum `(FST g).fVG (xVG ((FST X).targetG e)) = (FST k).fVG ((FST X).targetG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST k).fVG ((FST X).targetG e) = (FST AG2).targetG ((FST k).fEG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST k).fEG e = (FST g).fEG (xEG e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST g).fVG ((FST AG0).targetG (xEG e)) = (FST AG2).targetG ((FST g).fEG (xEG e))`
          (fn th => ACCEPT_TAC (SYM th))) >>
     qspecl_then [`(FST AG0).VG`, `(FST AG1).VG`, `(FST AG2).VG`, `(FST AG3).VG`,
                  `(FST f').fVG`, `(FST g').fVG`, `(FST f).fVG`, `(FST g).fVG`,
                  `xVG ((FST X).targetG e)`, `(FST AG0).targetG (xEG e)`]
       mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac >- (rpt conj_tac
       >- (qpat_assum `is_pullback Sets ((FST AG0).VG,(FST AG1).VG,(FST AG2).VG,(FST AG3).VG)
              ((FST f').fVG,(FST g').fVG) ((FST f).fVG,(FST g).fVG)`
              (fn th => ACCEPT_TAC th))
       >- (qpat_assum `xVG ((FST X).targetG e) IN (FST AG0).VG` (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST AG0).targetG (xEG e) IN (FST AG0).VG` (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST f).fVG (xVG ((FST X).targetG e)) = (FST f).fVG ((FST AG0).targetG (xEG e))`
              (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST g).fVG (xVG ((FST X).targetG e)) = (FST g).fVG ((FST AG0).targetG (xEG e))`
              (fn th => ACCEPT_TAC th))) >>
     disch_then ACCEPT_TAC) >>
  `!e. e IN (FST X).ENA ==> xVG ((FST X).sourceNA e) = (FST AG0).sourceNA (xENA e)` by
    (rpt strip_tac >>
     `(FST X).sourceNA e IN (FST X).VG` by
       (qpat_assum `!e. e IN (FST X).ENA ==> (FST X).sourceNA e IN (FST X).VG`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).ENA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `xVG ((FST X).sourceNA e) IN (FST AG0).VG` by
       (qpat_assum `!z. z IN (FST X).VG ==> xVG z IN (FST AG0).VG`
          (fn th => qspecl_then [`(FST X).sourceNA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).sourceNA e IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `xENA e IN (FST AG0).ENA` by
       (qpat_assum `!z. z IN (FST X).ENA ==> xENA z IN (FST AG0).ENA`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).ENA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST AG0).sourceNA (xENA e) IN (FST AG0).VG` by
       (qpat_assum `!e. e IN (FST AG0).ENA ==> (FST AG0).sourceNA e IN (FST AG0).VG`
          (fn th => qspecl_then [`xENA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xENA e IN (FST AG0).ENA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fVG (xVG ((FST X).sourceNA e)) = (FST h).fVG ((FST X).sourceNA e)` by
       (qpat_assum `!z. z IN (FST X).VG ==> (FST f).fVG (xVG z) = (FST h).fVG z`
          (fn th => qspecl_then [`(FST X).sourceNA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).sourceNA e IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST h).fVG ((FST X).sourceNA e) = (FST AG1).sourceNA ((FST h).fENA e)` by
       (qpat_assum `!e. e IN (FST X).ENA ==> (FST h).fVG ((FST X).sourceNA e) = (FST AG1).sourceNA ((FST h).fENA e)`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).ENA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST h).fENA e = (FST f).fENA (xENA e)` by
       (qpat_assum `!z. z IN (FST X).ENA ==> (FST f).fENA (xENA z) = (FST h).fENA z`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).ENA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fVG ((FST AG0).sourceNA (xENA e)) = (FST AG1).sourceNA ((FST f).fENA (xENA e))` by
       (qpat_assum `!e. e IN (FST AG0).ENA ==> (FST AG0).sourceNA e IN (FST AG0).VG /\
            (FST f).fVG ((FST AG0).sourceNA e) = (FST AG1).sourceNA ((FST f).fENA e) /\
            (FST g).fVG ((FST AG0).sourceNA e) = (FST AG2).sourceNA ((FST g).fENA e)`
          (fn th => qspecl_then [`xENA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xENA e IN (FST AG0).ENA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST g).fVG (xVG ((FST X).sourceNA e)) = (FST k).fVG ((FST X).sourceNA e)` by
       (qpat_assum `!z. z IN (FST X).VG ==> (FST g).fVG (xVG z) = (FST k).fVG z`
          (fn th => qspecl_then [`(FST X).sourceNA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).sourceNA e IN (FST X).VG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST k).fVG ((FST X).sourceNA e) = (FST AG2).sourceNA ((FST k).fENA e)` by
       (qpat_assum `!e. e IN (FST X).ENA ==> (FST k).fVG ((FST X).sourceNA e) = (FST AG2).sourceNA ((FST k).fENA e)`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).ENA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST k).fENA e = (FST g).fENA (xENA e)` by
       (qpat_assum `!z. z IN (FST X).ENA ==> (FST g).fENA (xENA z) = (FST k).fENA z`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).ENA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST g).fVG ((FST AG0).sourceNA (xENA e)) = (FST AG2).sourceNA ((FST g).fENA (xENA e))` by
       (qpat_assum `!e. e IN (FST AG0).ENA ==> (FST AG0).sourceNA e IN (FST AG0).VG /\
            (FST f).fVG ((FST AG0).sourceNA e) = (FST AG1).sourceNA ((FST f).fENA e) /\
            (FST g).fVG ((FST AG0).sourceNA e) = (FST AG2).sourceNA ((FST g).fENA e)`
          (fn th => qspecl_then [`xENA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xENA e IN (FST AG0).ENA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fVG (xVG ((FST X).sourceNA e)) = (FST f).fVG ((FST AG0).sourceNA (xENA e))` by
       (qpat_assum `(FST f).fVG (xVG ((FST X).sourceNA e)) = (FST h).fVG ((FST X).sourceNA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST h).fVG ((FST X).sourceNA e) = (FST AG1).sourceNA ((FST h).fENA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST h).fENA e = (FST f).fENA (xENA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST f).fVG ((FST AG0).sourceNA (xENA e)) = (FST AG1).sourceNA ((FST f).fENA (xENA e))`
          (fn th => ACCEPT_TAC (SYM th))) >>
     `(FST g).fVG (xVG ((FST X).sourceNA e)) = (FST g).fVG ((FST AG0).sourceNA (xENA e))` by
       (qpat_assum `(FST g).fVG (xVG ((FST X).sourceNA e)) = (FST k).fVG ((FST X).sourceNA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST k).fVG ((FST X).sourceNA e) = (FST AG2).sourceNA ((FST k).fENA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST k).fENA e = (FST g).fENA (xENA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST g).fVG ((FST AG0).sourceNA (xENA e)) = (FST AG2).sourceNA ((FST g).fENA (xENA e))`
          (fn th => ACCEPT_TAC (SYM th))) >>
     qspecl_then [`(FST AG0).VG`, `(FST AG1).VG`, `(FST AG2).VG`, `(FST AG3).VG`,
                  `(FST f').fVG`, `(FST g').fVG`, `(FST f).fVG`, `(FST g).fVG`,
                  `xVG ((FST X).sourceNA e)`, `(FST AG0).sourceNA (xENA e)`]
       mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac >- (rpt conj_tac
       >- (qpat_assum `is_pullback Sets ((FST AG0).VG,(FST AG1).VG,(FST AG2).VG,(FST AG3).VG)
              ((FST f').fVG,(FST g').fVG) ((FST f).fVG,(FST g).fVG)`
              (fn th => ACCEPT_TAC th))
       >- (qpat_assum `xVG ((FST X).sourceNA e) IN (FST AG0).VG` (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST AG0).sourceNA (xENA e) IN (FST AG0).VG` (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST f).fVG (xVG ((FST X).sourceNA e)) = (FST f).fVG ((FST AG0).sourceNA (xENA e))`
              (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST g).fVG (xVG ((FST X).sourceNA e)) = (FST g).fVG ((FST AG0).sourceNA (xENA e))`
              (fn th => ACCEPT_TAC th))) >>
     disch_then ACCEPT_TAC) >>
  `!e. e IN (FST X).ENA ==> (FST h).fVD ((FST X).targetNA e) = (FST AG0).targetNA (xENA e)` by
    (rpt strip_tac >> metis_tac[]) >>
  `!e. e IN (FST X).EEA ==> xEG ((FST X).sourceEA e) = (FST AG0).sourceEA (xEEA e)` by
    (rpt strip_tac >>
     `(FST X).sourceEA e IN (FST X).EG` by
       (qpat_assum `!e. e IN (FST X).EEA ==> (FST X).sourceEA e IN (FST X).EG`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EEA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `xEG ((FST X).sourceEA e) IN (FST AG0).EG` by
       (qpat_assum `!z. z IN (FST X).EG ==> xEG z IN (FST AG0).EG`
          (fn th => qspecl_then [`(FST X).sourceEA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).sourceEA e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `xEEA e IN (FST AG0).EEA` by
       (qpat_assum `!z. z IN (FST X).EEA ==> xEEA z IN (FST AG0).EEA`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EEA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST AG0).sourceEA (xEEA e) IN (FST AG0).EG` by
       (qpat_assum `!e. e IN (FST AG0).EEA ==> (FST AG0).sourceEA e IN (FST AG0).EG`
          (fn th => qspecl_then [`xEEA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xEEA e IN (FST AG0).EEA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fEG (xEG ((FST X).sourceEA e)) = (FST h).fEG ((FST X).sourceEA e)` by
       (qpat_assum `!z. z IN (FST X).EG ==> (FST f).fEG (xEG z) = (FST h).fEG z`
          (fn th => qspecl_then [`(FST X).sourceEA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).sourceEA e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST h).fEG ((FST X).sourceEA e) = (FST AG1).sourceEA ((FST h).fEEA e)` by
       (qpat_assum `!e. e IN (FST X).EEA ==> (FST h).fEG ((FST X).sourceEA e) = (FST AG1).sourceEA ((FST h).fEEA e)`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EEA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST h).fEEA e = (FST f).fEEA (xEEA e)` by
       (qpat_assum `!z. z IN (FST X).EEA ==> (FST f).fEEA (xEEA z) = (FST h).fEEA z`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EEA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fEG ((FST AG0).sourceEA (xEEA e)) = (FST AG1).sourceEA ((FST f).fEEA (xEEA e))` by
       (qpat_assum `!e. e IN (FST AG0).EEA ==> (FST AG0).sourceEA e IN (FST AG0).EG /\
            (FST f).fEG ((FST AG0).sourceEA e) = (FST AG1).sourceEA ((FST f).fEEA e) /\
            (FST g).fEG ((FST AG0).sourceEA e) = (FST AG2).sourceEA ((FST g).fEEA e)`
          (fn th => qspecl_then [`xEEA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xEEA e IN (FST AG0).EEA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST g).fEG (xEG ((FST X).sourceEA e)) = (FST k).fEG ((FST X).sourceEA e)` by
       (qpat_assum `!z. z IN (FST X).EG ==> (FST g).fEG (xEG z) = (FST k).fEG z`
          (fn th => qspecl_then [`(FST X).sourceEA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST X).sourceEA e IN (FST X).EG` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST k).fEG ((FST X).sourceEA e) = (FST AG2).sourceEA ((FST k).fEEA e)` by
       (qpat_assum `!e. e IN (FST X).EEA ==> (FST k).fEG ((FST X).sourceEA e) = (FST AG2).sourceEA ((FST k).fEEA e)`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EEA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST k).fEEA e = (FST g).fEEA (xEEA e)` by
       (qpat_assum `!z. z IN (FST X).EEA ==> (FST g).fEEA (xEEA z) = (FST k).fEEA z`
          (fn th => qspecl_then [`e`] mp_tac th) >>
        impl_tac >- (qpat_assum `e IN (FST X).EEA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST g).fEG ((FST AG0).sourceEA (xEEA e)) = (FST AG2).sourceEA ((FST g).fEEA (xEEA e))` by
       (qpat_assum `!e. e IN (FST AG0).EEA ==> (FST AG0).sourceEA e IN (FST AG0).EG /\
            (FST f).fEG ((FST AG0).sourceEA e) = (FST AG1).sourceEA ((FST f).fEEA e) /\
            (FST g).fEG ((FST AG0).sourceEA e) = (FST AG2).sourceEA ((FST g).fEEA e)`
          (fn th => qspecl_then [`xEEA e`] mp_tac th) >>
        impl_tac >- (qpat_assum `xEEA e IN (FST AG0).EEA` (fn th => ACCEPT_TAC th)) >>
        strip_tac >> ASM_REWRITE_TAC []) >>
     `(FST f).fEG (xEG ((FST X).sourceEA e)) = (FST f).fEG ((FST AG0).sourceEA (xEEA e))` by
       (qpat_assum `(FST f).fEG (xEG ((FST X).sourceEA e)) = (FST h).fEG ((FST X).sourceEA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST h).fEG ((FST X).sourceEA e) = (FST AG1).sourceEA ((FST h).fEEA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST h).fEEA e = (FST f).fEEA (xEEA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST f).fEG ((FST AG0).sourceEA (xEEA e)) = (FST AG1).sourceEA ((FST f).fEEA (xEEA e))`
          (fn th => ACCEPT_TAC (SYM th))) >>
     `(FST g).fEG (xEG ((FST X).sourceEA e)) = (FST g).fEG ((FST AG0).sourceEA (xEEA e))` by
       (qpat_assum `(FST g).fEG (xEG ((FST X).sourceEA e)) = (FST k).fEG ((FST X).sourceEA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST k).fEG ((FST X).sourceEA e) = (FST AG2).sourceEA ((FST k).fEEA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST k).fEEA e = (FST g).fEEA (xEEA e)`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(FST g).fEG ((FST AG0).sourceEA (xEEA e)) = (FST AG2).sourceEA ((FST g).fEEA (xEEA e))`
          (fn th => ACCEPT_TAC (SYM th))) >>
     qspecl_then [`(FST AG0).EG`, `(FST AG1).EG`, `(FST AG2).EG`, `(FST AG3).EG`,
                  `(FST f').fEG`, `(FST g').fEG`, `(FST f).fEG`, `(FST g).fEG`,
                  `xEG ((FST X).sourceEA e)`, `(FST AG0).sourceEA (xEEA e)`]
       mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac >- (rpt conj_tac
       >- (qpat_assum `is_pullback Sets ((FST AG0).EG,(FST AG1).EG,(FST AG2).EG,(FST AG3).EG)
              ((FST f').fEG,(FST g').fEG) ((FST f).fEG,(FST g).fEG)`
              (fn th => ACCEPT_TAC th))
       >- (qpat_assum `xEG ((FST X).sourceEA e) IN (FST AG0).EG` (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST AG0).sourceEA (xEEA e) IN (FST AG0).EG` (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST f).fEG (xEG ((FST X).sourceEA e)) = (FST f).fEG ((FST AG0).sourceEA (xEEA e))`
              (fn th => ACCEPT_TAC th))
       >- (qpat_assum `(FST g).fEG (xEG ((FST X).sourceEA e)) = (FST g).fEG ((FST AG0).sourceEA (xEEA e))`
              (fn th => ACCEPT_TAC th))) >>
     disch_then ACCEPT_TAC) >>
  `!e. e IN (FST X).EEA ==> (FST h).fVD ((FST X).targetEA e) = (FST AG0).targetEA (xEEA e)` by
    (rpt strip_tac >> metis_tac[]) >>
  qabbrev_tac `xG = <| fVG := xVG; fVD := (FST h).fVD;
                        fEG := xEG; fENA := xENA; fEEA := xEEA |>` >>
  qexists_tac `(xG, SND h)` >>
  rpt conj_tac
  >- (qspecl_then [`SIG`,`Sd`,`X`,`AG0`,`(xG, SND h)`] mp_tac fagt_8_12_aux_homI >>
      impl_tac >-
        (rpt conj_tac
         >- fs[fagt_8_6_def]
         >- fs[fagt_8_6_def]
         >- (SIMP_TAC (srw_ss()) [fagt_8_1_egmor_def, Abbr `xG`] >>
             rpt conj_tac
             >- (qpat_assum `!z. z IN (FST X).VG ==> xVG z IN (FST AG0).VG`
                   (fn th => ACCEPT_TAC th))
             >- (rpt strip_tac >>
                 `(FST h).fVD v IN (FST AG1).VD` by
                   (qpat_assum `!v. v IN (FST X).VD ==> (FST h).fVD v IN (FST AG1).VD`
                      (fn th => qspecl_then [`v`] mp_tac th) >>
                    impl_tac >- (qpat_assum `v IN (FST X).VD` (fn th => ACCEPT_TAC th)) >>
                    strip_tac >> ASM_REWRITE_TAC []) >>
                 qpat_assum `(FST AG0).VD = (FST AG1).VD`
                   (fn th => REWRITE_TAC [th]) >>
                 qpat_assum `(FST h).fVD v IN (FST AG1).VD` (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!z. z IN (FST X).EG ==> xEG z IN (FST AG0).EG`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!z. z IN (FST X).ENA ==> xENA z IN (FST AG0).ENA`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!z. z IN (FST X).EEA ==> xEEA z IN (FST AG0).EEA`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!z. z NOTIN (FST X).VG ==> xVG z = ARB`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!v. v NOTIN (FST X).VD ==> (FST h).fVD v = ARB`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!z. z NOTIN (FST X).EG ==> xEG z = ARB`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!z. z NOTIN (FST X).ENA ==> xENA z = ARB`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!z. z NOTIN (FST X).EEA ==> xEEA z = ARB`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!e. e IN (FST X).EG ==> xVG ((FST X).sourceG e) = (FST AG0).sourceG (xEG e)`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!e. e IN (FST X).EG ==> xVG ((FST X).targetG e) = (FST AG0).targetG (xEG e)`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!e. e IN (FST X).ENA ==> xVG ((FST X).sourceNA e) = (FST AG0).sourceNA (xENA e)`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!e. e IN (FST X).ENA ==> (FST h).fVD ((FST X).targetNA e) = (FST AG0).targetNA (xENA e)`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!e. e IN (FST X).EEA ==> xEG ((FST X).sourceEA e) = (FST AG0).sourceEA (xEEA e)`
                   (fn th => ACCEPT_TAC th))
             >- (qpat_assum `!e. e IN (FST X).EEA ==> (FST h).fVD ((FST X).targetEA e) = (FST AG0).targetEA (xEEA e)`
                   (fn th => ACCEPT_TAC th)))
         >- (qpat_assum `SND AG0 = SND AG1` (fn th => REWRITE_TAC [th]) >>
             qpat_assum `is_hom SIG (SND X) (SND AG1) (SND h)`
               (fn th => ACCEPT_TAC th))
         >- (SIMP_TAC (srw_ss()) [Abbr `xG`] >>
             qpat_assum `!s x. s IN Sd /\ x IN (SND X).carrier s ==> (FST h).fVD x = SND h s x`
               (fn th => ACCEPT_TAC th))) >>
      strip_tac >> ASM_REWRITE_TAC [])
  >- (qspecl_then [`SIG`,`Sd`,`X`,`AG0`,`AG1`,`f`,`(xG, SND h)`,`h`]
        mp_tac fagt_8_12_aux_comp >>
      impl_tac >- metis_tac[] >>
      disch_then (fn th => REWRITE_TAC [th]) >>
      SIMP_TAC (srw_ss()) [Abbr `xG`] >>
      rpt conj_tac
      >- (qpat_assum `!z. z IN (FST X).VG ==> (FST f).fVG (xVG z) = (FST h).fVG z`
            (fn th => ACCEPT_TAC th))
      >- (qpat_assum `!v. v IN (FST X).VD ==> (FST f).fVD ((FST h).fVD v) = (FST h).fVD v`
            (fn th => ACCEPT_TAC th))
      >- (qpat_assum `!z. z IN (FST X).EG ==> (FST f).fEG (xEG z) = (FST h).fEG z`
            (fn th => ACCEPT_TAC th))
      >- (qpat_assum `!z. z IN (FST X).ENA ==> (FST f).fENA (xENA z) = (FST h).fENA z`
            (fn th => ACCEPT_TAC th))
      >- (qpat_assum `!z. z IN (FST X).EEA ==> (FST f).fEEA (xEEA z) = (FST h).fEEA z`
            (fn th => ACCEPT_TAC th))
      >- (rpt strip_tac >>
          qpat_assum `!s x. x IN (SND X).carrier s ==>
            (SND f) s ((SND h) s x) = (SND h) s x /\
            (SND g) s ((SND h) s x) = (SND k) s x`
            (fn th => qspecl_then [`s`, `x`] mp_tac th) >>
          impl_tac >- (qpat_assum `x IN (SND X).carrier s` (fn th => ACCEPT_TAC th)) >>
          disch_then (fn th => ACCEPT_TAC (CONJUNCT1 th))))
  >> (qspecl_then [`SIG`,`Sd`,`X`,`AG0`,`AG2`,`g`,`(xG, SND h)`,`k`]
        mp_tac fagt_8_12_aux_comp >>
      impl_tac >- metis_tac[] >>
      disch_then (fn th => REWRITE_TAC [th]) >>
      SIMP_TAC (srw_ss()) [Abbr `xG`] >>
      rpt conj_tac
      >- (qpat_assum `!z. z IN (FST X).VG ==> (FST g).fVG (xVG z) = (FST k).fVG z`
            (fn th => ACCEPT_TAC th))
      >- (qpat_assum `!v. v IN (FST X).VD ==> (FST g).fVD ((FST h).fVD v) = (FST k).fVD v`
            (fn th => ACCEPT_TAC th))
      >- (qpat_assum `!z. z IN (FST X).EG ==> (FST g).fEG (xEG z) = (FST k).fEG z`
            (fn th => ACCEPT_TAC th))
      >- (qpat_assum `!z. z IN (FST X).ENA ==> (FST g).fENA (xENA z) = (FST k).fENA z`
            (fn th => ACCEPT_TAC th))
      >- (qpat_assum `!z. z IN (FST X).EEA ==> (FST g).fEEA (xEEA z) = (FST k).fEEA z`
            (fn th => ACCEPT_TAC th))
      >- (rpt strip_tac >>
          qpat_assum `!s x. x IN (SND X).carrier s ==>
            (SND f) s ((SND h) s x) = (SND h) s x /\
            (SND g) s ((SND h) s x) = (SND k) s x`
            (fn th => qspecl_then [`s`, `x`] mp_tac th) >>
          impl_tac >- (qpat_assum `x IN (SND X).carrier s` (fn th => ACCEPT_TAC th)) >>
          disch_then (fn th => ACCEPT_TAC (CONJUNCT2 th))))
QED

