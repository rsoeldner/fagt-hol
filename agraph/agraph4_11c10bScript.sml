Theory agraph4_11c10b

Ancestors agraph4_11c10a agraph8_16 agraph4_11c9 agraph4_11c8 agraph8_14 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph11_9 algB_9 algB_8 algB_7 algB_1 hlr4_1b hlr4_1 graph2_2b graph2_2 catA_1b catA_1 pred_set pair

(* aux for 4.11-c10: the components of a morphism of AGraphs are morphisms of
   Sets *)
Theorem fagt_4_11_c10_aux_23:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q q.
    q IN (AGraphs SIG Sd).hom P Q ==>
    (FST q).fVG IN Sets.hom (FST P).VG (FST Q).VG /\
    (FST q).fEG IN Sets.hom (FST P).EG (FST Q).EG /\
    (FST q).fENA IN Sets.hom (FST P).ENA (FST Q).ENA /\
    (FST q).fEEA IN Sets.hom (FST P).EEA (FST Q).EEA /\
    (FST q).fVD IN Sets.hom (FST P).VD (FST Q).VD /\
    (!s. SND q s IN Sets.hom ((SND P).carrier s) ((SND Q).carrier s))
Proof
  rpt gen_tac >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_4_2_aux_hom] >>
  strip_tac >> metis_tac[fagt_4_11_c10_aux_hom]
QED

(* aux for 4.11-c10: a commuting square of AGraphs commutes on every
   component *)
Theorem fagt_4_11_c10_aux_24:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q Q' R a b c d.
    (AGraphs SIG Sd).comp P Q R a b = (AGraphs SIG Sd).comp P Q' R c d ==>
    (!v. v IN (FST P).VG ==> (FST a).fVG ((FST b).fVG v) = (FST c).fVG ((FST d).fVG v)) /\
    (!v. v IN (FST P).EG ==> (FST a).fEG ((FST b).fEG v) = (FST c).fEG ((FST d).fEG v)) /\
    (!v. v IN (FST P).ENA ==> (FST a).fENA ((FST b).fENA v) = (FST c).fENA ((FST d).fENA v)) /\
    (!v. v IN (FST P).EEA ==> (FST a).fEEA ((FST b).fEEA v) = (FST c).fEEA ((FST d).fEEA v)) /\
    (!v. v IN (FST P).VD ==> (FST a).fVD ((FST b).fVD v) = (FST c).fVD ((FST d).fVD v)) /\
    (!s v. v IN (SND P).carrier s ==> SND a s (SND b s v) = SND c s (SND d s v))
Proof
  rpt gen_tac >>
  simp[fagt_8_6_def, egmor_comp_def, FUN_EQ_THM] >> strip_tac >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 4.11-c10: a square of sets with the unique-element property is a
   pullback *)
Theorem fagt_4_11_c10_aux_26:
  !(A : 'a set) B C D f g f' g'.
    f IN Sets.hom C D /\ g IN Sets.hom B D /\
    f' IN Sets.hom A B /\ g' IN Sets.hom A C /\
    (!a. a IN A ==> g (f' a) = f (g' a)) /\
    (!b c. b IN B /\ c IN C /\ g b = f c ==> ?!a. a IN A /\ f' a = b /\ g' a = c) ==>
    is_pullback Sets (A,B,C,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  qspecl_then [`A`,`B`,`C`,`D`,`f`,`g`,`f'`,`g'`] mp_tac fagt_11_9_aux_sets >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then SUBST1_TAC >> first_assum ACCEPT_TAC
QED

(* aux for 4.11-c10: a pullback of AGraphs is a pullback of sets on every
   component, when pairs of data elements can be coded *)
Theorem fagt_4_11_c10_aux_25:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g'.
    INFINITE univ(:'vd) /\
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') ==>
    is_pullback Sets ((FST A).VG,(FST B).VG,(FST Cc).VG,(FST D).VG)
      ((FST f).fVG,(FST g).fVG) ((FST f').fVG,(FST g').fVG) /\
    is_pullback Sets ((FST A).EG,(FST B).EG,(FST Cc).EG,(FST D).EG)
      ((FST f).fEG,(FST g).fEG) ((FST f').fEG,(FST g').fEG) /\
    is_pullback Sets ((FST A).ENA,(FST B).ENA,(FST Cc).ENA,(FST D).ENA)
      ((FST f).fENA,(FST g).fENA) ((FST f').fENA,(FST g').fENA) /\
    is_pullback Sets ((FST A).EEA,(FST B).EEA,(FST Cc).EEA,(FST D).EEA)
      ((FST f).fEEA,(FST g).fEEA) ((FST f').fEEA,(FST g').fEEA) /\
    is_pullback Sets ((FST A).VD,(FST B).VD,(FST Cc).VD,(FST D).VD)
      ((FST f).fVD,(FST g).fVD) ((FST f').fVD,(FST g').fVD) /\
    (!s. is_pullback Sets
           ((SND A).carrier s,(SND B).carrier s,(SND Cc).carrier s,(SND D).carrier s)
           (SND f s,SND g s) (SND f' s,SND g' s))
Proof
  rpt gen_tac >> strip_tac >>
  `?p : 'vd # 'vd -> 'vd. pb_inj p` by metis_tac[pb_exists_p] >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
    fagt_4_11_c10_aux_10 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
    fagt_4_11_c10_aux_13 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`p`,`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
    fagt_4_11_c10_aux_18 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`p`,`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
    fagt_4_11_c10_aux_22 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`p`,`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
    fagt_4_11_c10_aux_15 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`p`,`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
    fagt_4_11_c10_aux_8 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  imp_res_tac fagt_4_11_c10_aux_23 >>
  drule fagt_4_11_c10_aux_24 >> strip_tac >>
  rpt conj_tac >> TRY gen_tac >>
  irule fagt_4_11_c10_aux_26 >> ASM_SIMP_TAC bool_ss []
QED

(* aux for 4.11-c10: an isomorphism of AGraphs_ATG is one of AGraphs *)
Theorem fagt_4_11_c10_aux_27:
  !(SIG : ('o,'s) alg_sig) Sd (TG : ('eea,'eg,'ena,'s,'vg) egraph) AG1 t1 AG2 t2 x.
    iso (AGraphs_ATG SIG Sd TG) (AG1,t1) (AG2,t2) ((AG1,t1),(x,(AG2,t2))) ==>
    iso (AGraphs SIG Sd) AG1 AG2 x
Proof
  rpt gen_tac >> simp[fagt_A_9_def] >> strip_tac >>
  `?jm. j = ((AG2,t2),(jm,(AG1,t1))) /\
        is_typed_attr_gmor SIG Sd TG AG2 t2 AG1 t1 jm` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  `is_typed_attr_gmor SIG Sd TG AG1 t1 AG2 t2 x` by
    (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd TG).hom (AG1,t1) (AG2,t2)` mp_tac >>
     simp[fagt_4_11_c8_aux_hom]) >>
  gvs[fagt_4_11_c8_aux_comp] >>
  fs[fagt_8_7_mor_def, fagt_8_7_def] >>
  qexists_tac `jm` >> fs[fagt_8_8_def, fagt_A_5_def]
QED

(* aux for 4.11-c10: a pushout of AGraphs_ATG along M is a pushout of AGraphs *)
Theorem fagt_4_11_c10_aux_28:
  !(SIG : ('o,'s) alg_sig) Sd (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     AG0 t0 AG1 t1 AG2 t2 AG3 t3 mm ff nn gg.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs_ATG SIG Sd TG)
      ((AG0,t0),(AG1,t1),(AG2,t2),(AG3,t3))
      (((AG0,t0),(mm,(AG1,t1))), ((AG0,t0),(ff,(AG2,t2))))
      (((AG2,t2),(nn,(AG3,t3))), ((AG1,t1),(gg,(AG3,t3)))) /\
    is_M_typed_mor SIG Sd TG AG0 t0 AG1 t1 mm ==>
    is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (mm,ff) (nn,gg)
Proof
  rpt strip_tac >>
  `(AG0,t0) IN (AGraphs_ATG SIG Sd TG).obj /\
   ((AG0,t0),(ff,(AG2,t2))) IN (AGraphs_ATG SIG Sd TG).hom (AG0,t0) (AG2,t2)` by
    (qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> ASM_REWRITE_TAC []) >>
  `is_category (AGraphs_ATG SIG Sd TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `is_typed_attr_gmor SIG Sd TG AG0 t0 AG2 t2 ff` by
    (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd TG).hom _ _` mp_tac >>
     simp[fagt_4_11_c8_aux_hom]) >>
  `is_M_attr_mor SIG Sd AG0 AG1 mm /\ ff IN (AGraphs SIG Sd).hom AG0 AG2` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def] >>
  qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`mm`,`ff`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`E`,`n0`,`g0`] strip_assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`mm`,`ff`,`E`,`n0`,`g0`]
    mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`TG`,`AG0`,`t0`,`AG1`,`t1`,`AG2`,`t2`,`mm`,`ff`,`E`,`n0`,`g0`]
    mp_tac (cj 5 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `te` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qspecl_then [`SIG`,`Sd`,`TG`,`AG0`,`t0`,`AG1`,`t1`,`AG2`,`t2`,`mm`,`ff`,`E`,`n0`,`g0`,`te`]
    mp_tac (cj 6 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`AGraphs_ATG SIG Sd TG`,`(AG0,t0)`,`(AG1,t1)`,`(AG2,t2)`,`(E,te)`,
               `(AG3,t3)`,`((AG0,t0),(mm,(AG1,t1)))`,`((AG0,t0),(ff,(AG2,t2)))`,
               `((AG2,t2),(n0,(E,te)))`,`((AG1,t1),(g0,(E,te)))`,
               `((AG2,t2),(nn,(AG3,t3)))`,`((AG1,t1),(gg,(AG3,t3)))`]
    mp_tac (cj 1 fagt_A_18_c1) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `x` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `?xm. x = ((E,te),(xm,(AG3,t3)))` by metis_tac[fagt_4_11_c8_aux_hom] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  drule fagt_4_11_c10_aux_27 >> strip_tac >>
  rpt (qpat_x_assum `(AGraphs_ATG SIG Sd TG).comp _ _ _ _ _ = _` mp_tac) >>
  REWRITE_TAC [fagt_4_11_c8_aux_comp, PAIR_EQ] >> rpt strip_tac >>
  qspecl_then [`AGraphs SIG Sd`,`AG0`,`AG1`,`AG2`,`E`,`AG3`,`mm`,`ff`,`n0`,`g0`,`xm`]
    mp_tac (cj 2 fagt_A_18_c1) >>
  impl_tac >- ASM_REWRITE_TAC [fagt_8_12_aux_cat] >>
  ASM_REWRITE_TAC []
QED
