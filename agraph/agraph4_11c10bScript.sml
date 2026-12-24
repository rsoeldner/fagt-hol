Theory agraph4_11c10b

Ancestors agraph4_11c10a agraph8_16 agraph4_11c9 agraph4_11c8 agraph8_14 agraph8_14Aux agraph8_12 agraph8_11c2 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph11_9 algB_9 algB_8 algB_7 algB_1 hlr4_1b hlr4_1 graph2_3 graph2_2b graph2_2 catA_23 catA_19 catA_1b catA_1 pred_set pair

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
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) AG1 t1 AG2 t2 x.
    INJ zc SIG.sorts UNIV /\ iso (AGraphs_ATG SIG Sd zc TG) (AG1,t1) (AG2,t2) ((AG1,t1),(x,(AG2,t2))) ==>
    iso (AGraphs SIG Sd) AG1 AG2 x
Proof
  rpt gen_tac >> simp[fagt_A_9_def] >> strip_tac >>
  `?jm. j = ((AG2,t2),(jm,(AG1,t1))) /\
        is_typed_attr_gmor SIG Sd zc TG AG2 t2 AG1 t1 jm` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  `is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG2 t2 x` by
    (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd zc TG).hom (AG1,t1) (AG2,t2)` mp_tac >>
     simp[fagt_4_11_c8_aux_hom]) >>
  gvs[fagt_4_11_c8_aux_comp] >>
  fs[fagt_8_7_mor_def, fagt_8_7_def] >>
  qexists_tac `jm` >> fs[fagt_8_8_def, fagt_A_5_def]
QED

(* aux for 4.11-c10: a pushout of AGraphs_ATG along M is a pushout of AGraphs *)
Theorem fagt_4_11_c10_aux_28:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     AG0 t0 AG1 t1 AG2 t2 AG3 t3 mm ff nn gg.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs_ATG SIG Sd zc TG)
      ((AG0,t0),(AG1,t1),(AG2,t2),(AG3,t3))
      (((AG0,t0),(mm,(AG1,t1))), ((AG0,t0),(ff,(AG2,t2))))
      (((AG2,t2),(nn,(AG3,t3))), ((AG1,t1),(gg,(AG3,t3)))) /\
    is_M_typed_mor SIG Sd zc TG AG0 t0 AG1 t1 mm ==>
    is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (mm,ff) (nn,gg)
Proof
  rpt strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `(AG0,t0) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   ((AG0,t0),(ff,(AG2,t2))) IN (AGraphs_ATG SIG Sd zc TG).hom (AG0,t0) (AG2,t2)` by
    (qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> ASM_REWRITE_TAC []) >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 ff` by
    (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd zc TG).hom _ _` mp_tac >>
     simp[fagt_4_11_c8_aux_hom]) >>
  `is_M_attr_mor SIG Sd AG0 AG1 mm /\ ff IN (AGraphs SIG Sd).hom AG0 AG2` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def] >>
  qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`mm`,`ff`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`E`,`n0`,`g0`] strip_assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`mm`,`ff`,`E`,`n0`,`g0`]
    mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`AG0`,`t0`,`AG1`,`t1`,`AG2`,`t2`,`mm`,`ff`,`E`,`n0`,`g0`]
    mp_tac (cj 5 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `te` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`AG0`,`t0`,`AG1`,`t1`,`AG2`,`t2`,`mm`,`ff`,`E`,`n0`,`g0`,`te`]
    mp_tac (cj 6 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AG0,t0)`,`(AG1,t1)`,`(AG2,t2)`,`(E,te)`,
               `(AG3,t3)`,`((AG0,t0),(mm,(AG1,t1)))`,`((AG0,t0),(ff,(AG2,t2)))`,
               `((AG2,t2),(n0,(E,te)))`,`((AG1,t1),(g0,(E,te)))`,
               `((AG2,t2),(nn,(AG3,t3)))`,`((AG1,t1),(gg,(AG3,t3)))`]
    mp_tac (cj 1 fagt_A_18_c1) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `x` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `?xm. x = ((E,te),(xm,(AG3,t3)))` by metis_tac[fagt_4_11_c8_aux_hom] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  drule_all fagt_4_11_c10_aux_27 >> strip_tac >>
  rpt (qpat_x_assum `(AGraphs_ATG SIG Sd zc TG).comp _ _ _ _ _ = _` mp_tac) >>
  REWRITE_TAC [fagt_4_11_c8_aux_comp, PAIR_EQ] >> rpt strip_tac >>
  qspecl_then [`AGraphs SIG Sd`,`AG0`,`AG1`,`AG2`,`E`,`AG3`,`mm`,`ff`,`n0`,`g0`,`xm`]
    mp_tac (cj 2 fagt_A_18_c1) >>
  impl_tac >- ASM_REWRITE_TAC [fagt_8_12_aux_cat] >>
  ASM_REWRITE_TAC []
QED

(* aux for 4.11-c10: composition and identities of AGraphs are those of Sets
   on the graph components *)
Theorem fagt_4_11_c10_aux_29:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q R a b.
    (FST ((AGraphs SIG Sd).comp P Q R a b)).fVG =
      Sets.comp (FST P).VG (FST Q).VG (FST R).VG (FST a).fVG (FST b).fVG /\
    (FST ((AGraphs SIG Sd).comp P Q R a b)).fEG =
      Sets.comp (FST P).EG (FST Q).EG (FST R).EG (FST a).fEG (FST b).fEG /\
    (FST ((AGraphs SIG Sd).comp P Q R a b)).fENA =
      Sets.comp (FST P).ENA (FST Q).ENA (FST R).ENA (FST a).fENA (FST b).fENA /\
    (FST ((AGraphs SIG Sd).comp P Q R a b)).fEEA =
      Sets.comp (FST P).EEA (FST Q).EEA (FST R).EEA (FST a).fEEA (FST b).fEEA /\
    (FST ((AGraphs SIG Sd).id P)).fVG = Sets.id (FST P).VG /\
    (FST ((AGraphs SIG Sd).id P)).fEG = Sets.id (FST P).EG /\
    (FST ((AGraphs SIG Sd).id P)).fENA = Sets.id (FST P).ENA /\
    (FST ((AGraphs SIG Sd).id P)).fEEA = Sets.id (FST P).EEA
Proof
  simp[fagt_8_6_def, egmor_comp_def, egmor_id_def, Sets_def]
QED

(* aux for 4.11-c10: an isomorphism of AGraphs is one of Sets on the graph
   components *)
Theorem fagt_4_11_c10_aux_30:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q i.
    iso (AGraphs SIG Sd) P Q i ==>
    iso Sets (FST P).VG (FST Q).VG (FST i).fVG /\
    iso Sets (FST P).EG (FST Q).EG (FST i).fEG /\
    iso Sets (FST P).ENA (FST Q).ENA (FST i).fENA /\
    iso Sets (FST P).EEA (FST Q).EEA (FST i).fEEA
Proof
  rpt gen_tac >> REWRITE_TAC [fagt_A_9_def] >> strip_tac >>
  imp_res_tac fagt_4_11_c10_aux_23 >>
  `!X:'vg set. X IN Sets.obj` by simp[Sets_def] >>
  `!X:'eg set. X IN Sets.obj` by simp[Sets_def] >>
  `!X:'ena set. X IN Sets.obj` by simp[Sets_def] >>
  `!X:'eea set. X IN Sets.obj` by simp[Sets_def] >>
  ASM_REWRITE_TAC [] >>
  rpt conj_tac
  >- (qexists_tac `(FST j).fVG` >>
      ASM_REWRITE_TAC [GSYM fagt_4_11_c10_aux_29])
  >- (qexists_tac `(FST j).fEG` >>
      ASM_REWRITE_TAC [GSYM fagt_4_11_c10_aux_29])
  >- (qexists_tac `(FST j).fENA` >>
      ASM_REWRITE_TAC [GSYM fagt_4_11_c10_aux_29])
  >> qexists_tac `(FST j).fEEA` >>
  ASM_REWRITE_TAC [GSYM fagt_4_11_c10_aux_29]
QED

(* aux for 4.11-c10: a pushout of AGraphs along M is a pushout of sets on the
   graph components *)
Theorem fagt_4_11_c10_aux_31:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) /\
    is_M_attr_mor SIG Sd A B m ==>
    is_pushout Sets ((FST A).VG,(FST B).VG,(FST Cc).VG,(FST D).VG)
      ((FST m).fVG,(FST f).fVG) ((FST n).fVG,(FST g).fVG) /\
    is_pushout Sets ((FST A).EG,(FST B).EG,(FST Cc).EG,(FST D).EG)
      ((FST m).fEG,(FST f).fEG) ((FST n).fEG,(FST g).fEG) /\
    is_pushout Sets ((FST A).ENA,(FST B).ENA,(FST Cc).ENA,(FST D).ENA)
      ((FST m).fENA,(FST f).fENA) ((FST n).fENA,(FST g).fENA) /\
    is_pushout Sets ((FST A).EEA,(FST B).EEA,(FST Cc).EEA,(FST D).EEA)
      ((FST m).fEEA,(FST f).fEEA) ((FST n).fEEA,(FST g).fEEA)
Proof
  rpt gen_tac >> strip_tac >>
  `m IN (AGraphs SIG Sd).hom A B /\ f IN (AGraphs SIG Sd).hom A Cc` by
    (qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> ASM_REWRITE_TAC []) >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`E`,`n0`,`g0`] strip_assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`,`E`,`n0`,`g0`,`D`,`n`,`g`]
    mp_tac (cj 4 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  drule fagt_4_11_c10_aux_30 >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`m`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`Cc`,`f`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_x_assum `apo _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [apo_def]) >>
  `is_category (Sets : ('vg -> 'vg, 'vg set) cat) /\
   is_category (Sets : ('eg -> 'eg, 'eg set) cat) /\
   is_category (Sets : ('ena -> 'ena, 'ena set) cat) /\
   is_category (Sets : ('eea -> 'eea, 'eea set) cat)` by
    REWRITE_TAC [fagt_2_12_c1] >>
  qpat_x_assum `(AGraphs SIG Sd).comp Cc E D i n0 = n` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `(AGraphs SIG Sd).comp B E D i g0 = g` (SUBST_ALL_TAC o SYM) >>
  REWRITE_TAC [fagt_4_11_c10_aux_29] >>
  rpt conj_tac >> irule (cj 2 fagt_A_18_c1) >> ASM_REWRITE_TAC [] >>
  irule spo_sets_pushout >> ASM_REWRITE_TAC []
QED

(* aux for 4.11-c10: the VK property of Sets (Fact 4.2) with only the
   hypotheses that the squares do not already give *)
Theorem fagt_4_11_c10_aux_32:
  !(A : 'a set) B Cc D m f n g A' B' Cc' D' a b c d m' f' n' g'.
    INFINITE univ(:'a) /\
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\ INJ m A B /\
    is_pullback Sets (A',Cc',A,Cc) (f,c) (f',a) /\
    is_pullback Sets (A',B',A,B) (m,b) (m',a) /\
    d IN Sets.hom D' D /\ g' IN Sets.hom B' D' /\ n' IN Sets.hom Cc' D' /\
    Sets.comp A' B' D' g' m' = Sets.comp A' Cc' D' n' f' /\
    Sets.comp Cc' D' D d n' = Sets.comp Cc' Cc D n c /\
    Sets.comp B' D' D d g' = Sets.comp B' B D g b ==>
    (is_pushout Sets (A',B',Cc',D') (m',f') (n',g') <=>
     is_pullback Sets (Cc',D',Cc,D) (n,d) (n',c) /\
     is_pullback Sets (B',D',B,D) (g,d) (g',b))
Proof
  rpt gen_tac >> strip_tac >>
  `mono Sets A B m` by
    (REWRITE_TAC [fagt_2_15_aux_1] >> ASM_REWRITE_TAC [] >>
     qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def])) >>
  qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac fagt_4_2 >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  REWRITE_TAC [fagt_4_1_def] >> strip_tac >>
  first_x_assum (qspecl_then [`A'`,`B'`,`Cc'`,`D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`]
                   match_mp_tac) >>
  qpat_x_assum `is_pushout Sets (A,B,Cc,D) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_assum `is_pullback Sets (A',Cc',A,Cc) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  qpat_assum `is_pullback Sets (A',B',A,B) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  ASM_REWRITE_TAC [] >> simp[Sets_def]
QED

(* aux for 4.11-c10: mediating morphisms into a componentwise pullback of
   AGraphs are unique *)
Theorem fagt_4_11_c10_aux_33:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc X f' g' u w.
    u IN (AGraphs SIG Sd).hom X A /\ w IN (AGraphs SIG Sd).hom X A /\
    (AGraphs SIG Sd).comp X A B f' u = (AGraphs SIG Sd).comp X A B f' w /\
    (AGraphs SIG Sd).comp X A Cc g' u = (AGraphs SIG Sd).comp X A Cc g' w /\
    (!a a'. a IN (FST A).VG /\ a' IN (FST A).VG /\ (FST f').fVG a = (FST f').fVG a' /\
            (FST g').fVG a = (FST g').fVG a' ==> a = a') /\
    (!a a'. a IN (FST A).EG /\ a' IN (FST A).EG /\ (FST f').fEG a = (FST f').fEG a' /\
            (FST g').fEG a = (FST g').fEG a' ==> a = a') /\
    (!a a'. a IN (FST A).ENA /\ a' IN (FST A).ENA /\ (FST f').fENA a = (FST f').fENA a' /\
            (FST g').fENA a = (FST g').fENA a' ==> a = a') /\
    (!a a'. a IN (FST A).EEA /\ a' IN (FST A).EEA /\ (FST f').fEEA a = (FST f').fEEA a' /\
            (FST g').fEEA a = (FST g').fEEA a' ==> a = a') /\
    (!a a'. a IN (FST A).VD /\ a' IN (FST A).VD /\ (FST f').fVD a = (FST f').fVD a' /\
            (FST g').fVD a = (FST g').fVD a' ==> a = a') /\
    (!s a a'. a IN (SND A).carrier s /\ a' IN (SND A).carrier s /\
              SND f' s a = SND f' s a' /\ SND g' s a = SND g' s a' ==> a = a') ==>
    u = w
Proof
  rpt strip_tac >>
  qpat_x_assum `(AGraphs SIG Sd).comp X A B f' u = _`
    (strip_assume_tac o MATCH_MP fagt_4_11_c10_aux_24) >>
  qpat_x_assum `(AGraphs SIG Sd).comp X A Cc g' u = _`
    (strip_assume_tac o MATCH_MP fagt_4_11_c10_aux_24) >>
  qspecl_then [`SIG`,`Sd`,`X`,`A`,`u`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >>
  REWRITE_TAC [fagt_4_2_aux_hom] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`X`,`A`,`w`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >>
  REWRITE_TAC [fagt_4_2_aux_hom] >> strip_tac >>
  `(FST u).fVG = (FST w).fVG` by
    (REWRITE_TAC [FUN_EQ_THM] >> gen_tac >>
     Cases_on `x IN (FST X).VG` >> metis_tac[]) >>
  `(FST u).fVD = (FST w).fVD` by
    (REWRITE_TAC [FUN_EQ_THM] >> gen_tac >>
     Cases_on `x IN (FST X).VD` >> metis_tac[]) >>
  `(FST u).fEG = (FST w).fEG` by
    (REWRITE_TAC [FUN_EQ_THM] >> gen_tac >>
     Cases_on `x IN (FST X).EG` >> metis_tac[]) >>
  `(FST u).fENA = (FST w).fENA` by
    (REWRITE_TAC [FUN_EQ_THM] >> gen_tac >>
     Cases_on `x IN (FST X).ENA` >> metis_tac[]) >>
  `(FST u).fEEA = (FST w).fEEA` by
    (REWRITE_TAC [FUN_EQ_THM] >> gen_tac >>
     Cases_on `x IN (FST X).EEA` >> metis_tac[]) >>
  `SND u = SND w` by
    (REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
     Cases_on `x' IN (SND X).carrier x` >> metis_tac[]) >>
  `FST u = FST w` by
    ASM_REWRITE_TAC [agraph8_1Theory.egmor_component_equality] >>
  ONCE_REWRITE_TAC [PAIR_FST_SND_EQ] >> ASM_REWRITE_TAC []
QED

(* aux for 4.11-c10: the VK equivalence of a cube of AGraphs over a pushout
   along M, on the four graph components *)
Theorem fagt_4_11_c10_aux_34:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D m f n g
     A' B' Cc' D' a b c d m' f' n' g'.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'vd) /\
    is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) /\
    is_M_attr_mor SIG Sd A B m /\
    is_pullback (AGraphs SIG Sd) (A',Cc',A,Cc) (f,c) (f',a) /\
    is_pullback (AGraphs SIG Sd) (A',B',A,B) (m,b) (m',a) /\
    d IN (AGraphs SIG Sd).hom D' D /\ g' IN (AGraphs SIG Sd).hom B' D' /\
    n' IN (AGraphs SIG Sd).hom Cc' D' /\
    (AGraphs SIG Sd).comp A' B' D' g' m' = (AGraphs SIG Sd).comp A' Cc' D' n' f' /\
    (AGraphs SIG Sd).comp Cc' D' D d n' = (AGraphs SIG Sd).comp Cc' Cc D n c /\
    (AGraphs SIG Sd).comp B' D' D d g' = (AGraphs SIG Sd).comp B' B D g b ==>
    (is_pushout Sets ((FST A').VG,(FST B').VG,(FST Cc').VG,(FST D').VG)
       ((FST m').fVG,(FST f').fVG) ((FST n').fVG,(FST g').fVG) <=>
     is_pullback Sets ((FST Cc').VG,(FST D').VG,(FST Cc).VG,(FST D).VG)
       ((FST n).fVG,(FST d).fVG) ((FST n').fVG,(FST c).fVG) /\
     is_pullback Sets ((FST B').VG,(FST D').VG,(FST B).VG,(FST D).VG)
       ((FST g).fVG,(FST d).fVG) ((FST g').fVG,(FST b).fVG)) /\
    (is_pushout Sets ((FST A').EG,(FST B').EG,(FST Cc').EG,(FST D').EG)
       ((FST m').fEG,(FST f').fEG) ((FST n').fEG,(FST g').fEG) <=>
     is_pullback Sets ((FST Cc').EG,(FST D').EG,(FST Cc).EG,(FST D).EG)
       ((FST n).fEG,(FST d).fEG) ((FST n').fEG,(FST c).fEG) /\
     is_pullback Sets ((FST B').EG,(FST D').EG,(FST B).EG,(FST D).EG)
       ((FST g).fEG,(FST d).fEG) ((FST g').fEG,(FST b).fEG)) /\
    (is_pushout Sets ((FST A').ENA,(FST B').ENA,(FST Cc').ENA,(FST D').ENA)
       ((FST m').fENA,(FST f').fENA) ((FST n').fENA,(FST g').fENA) <=>
     is_pullback Sets ((FST Cc').ENA,(FST D').ENA,(FST Cc).ENA,(FST D).ENA)
       ((FST n).fENA,(FST d).fENA) ((FST n').fENA,(FST c).fENA) /\
     is_pullback Sets ((FST B').ENA,(FST D').ENA,(FST B).ENA,(FST D).ENA)
       ((FST g).fENA,(FST d).fENA) ((FST g').fENA,(FST b).fENA)) /\
    (is_pushout Sets ((FST A').EEA,(FST B').EEA,(FST Cc').EEA,(FST D').EEA)
       ((FST m').fEEA,(FST f').fEEA) ((FST n').fEEA,(FST g').fEEA) <=>
     is_pullback Sets ((FST Cc').EEA,(FST D').EEA,(FST Cc).EEA,(FST D).EEA)
       ((FST n).fEEA,(FST d).fEEA) ((FST n').fEEA,(FST c).fEEA) /\
     is_pullback Sets ((FST B').EEA,(FST D').EEA,(FST B).EEA,(FST D).EEA)
       ((FST g).fEEA,(FST d).fEEA) ((FST g').fEEA,(FST b).fEEA))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac
    fagt_4_11_c10_aux_31 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A'`,`Cc'`,`A`,`Cc`,`f`,`c`,`f'`,`a`] mp_tac
    fagt_4_11_c10_aux_25 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A'`,`B'`,`A`,`B`,`m`,`b`,`m'`,`a`] mp_tac
    fagt_4_11_c10_aux_25 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_x_assum `is_M_attr_mor SIG Sd A B m`
    (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  imp_res_tac fagt_4_11_c10_aux_23 >>
  rpt (qpat_x_assum `(AGraphs SIG Sd).comp _ _ _ _ _ = (AGraphs SIG Sd).comp _ _ _ _ _`
         (fn th => MAP_EVERY (fn t => assume_tac
            (REWRITE_RULE [fagt_4_11_c10_aux_29] (BETA_RULE (AP_TERM t th))))
            [``\(q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST q).fVG``,
             ``\(q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST q).fEG``,
             ``\(q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST q).fENA``,
             ``\(q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST q).fEEA``])) >>
  rpt conj_tac >> irule fagt_4_11_c10_aux_32 >> ASM_REWRITE_TAC [] >>
  rpt (first_assum (irule_at Any)) >> ASM_REWRITE_TAC []
QED

(* aux for 4.11-c10: a pullback of AGraphs_ATG is a pullback of AGraphs *)
Theorem fagt_4_11_c10_aux_35:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     A ta B tb Cc tc D td f g f' g'.
    is_pullback (AGraphs_ATG SIG Sd zc TG) ((A,ta),(B,tb),(Cc,tc),(D,td))
      (((Cc,tc),(f,(D,td))),((B,tb),(g,(D,td))))
      (((A,ta),(f',(B,tb))),((A,ta),(g',(Cc,tc)))) ==>
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  irule fagt_4_11_c10_aux_1 >> REWRITE_TAC [fagt_8_12_aux_cat] >>
  qexistsl_tac [`(TG, final_alg_on zc SIG)`,`ta`,`tb`,`tc`,`td`] >>
  ASM_REWRITE_TAC [GSYM fagt_8_8_def] >>
  qpat_x_assum `is_pullback _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  qpat_x_assum `(A,ta) IN _` mp_tac >>
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 4.11-c10: a pullback of AGraphs between typed morphisms is a
   pullback of AGraphs_ATG *)
Theorem fagt_4_11_c10_aux_36:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     A ta B tb Cc tc D td f g f' g'.
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') /\
    is_typed_attr_gmor SIG Sd zc TG Cc tc D td f /\
    is_typed_attr_gmor SIG Sd zc TG B tb D td g /\
    is_typed_attr_gmor SIG Sd zc TG A ta B tb f' ==>
    is_pullback (AGraphs_ATG SIG Sd zc TG) ((A,ta),(B,tb),(Cc,tc),(D,td))
      (((Cc,tc),(f,(D,td))),((B,tb),(g,(D,td))))
      (((A,ta),(f',(B,tb))),((A,ta),(g',(Cc,tc))))
Proof
  rpt strip_tac >>
  `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj /\
   tb IN (AGraphs SIG Sd).hom B (TG, final_alg_on zc SIG) /\
   tc IN (AGraphs SIG Sd).hom Cc (TG, final_alg_on zc SIG) /\
   td IN (AGraphs SIG Sd).hom D (TG, final_alg_on zc SIG) /\
   (AGraphs SIG Sd).comp Cc D (TG, final_alg_on zc SIG) td f = tc /\
   (AGraphs SIG Sd).comp B D (TG, final_alg_on zc SIG) td g = tb /\
   (AGraphs SIG Sd).comp A B (TG, final_alg_on zc SIG) tb f' = ta` by
    (fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >> fs[fagt_8_6_def]) >>
  qspecl_then [`AGraphs SIG Sd`,`(TG, final_alg_on zc SIG)`,`A`,`B`,`Cc`,`D`,
               `f`,`g`,`f'`,`g'`,`tb`,`tc`,`td`] mp_tac fagt_A_23_aux_slice >>
  impl_tac >- ASM_REWRITE_TAC [fagt_8_12_aux_cat] >>
  ASM_REWRITE_TAC [GSYM fagt_8_8_def]
QED

(* aux for 4.11-c10: a pushout of AGraphs between typed morphisms is a
   pushout of AGraphs_ATG *)
Theorem fagt_4_11_c10_aux_37:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     A ta B tb Cc tc D td m f n g.
    is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) /\
    is_typed_attr_gmor SIG Sd zc TG A ta B tb m /\
    is_typed_attr_gmor SIG Sd zc TG A ta Cc tc f /\
    is_typed_attr_gmor SIG Sd zc TG Cc tc D td n /\
    is_typed_attr_gmor SIG Sd zc TG B tb D td g ==>
    is_pushout (AGraphs_ATG SIG Sd zc TG) ((A,ta),(B,tb),(Cc,tc),(D,td))
      (((A,ta),(m,(B,tb))),((A,ta),(f,(Cc,tc))))
      (((Cc,tc),(n,(D,td))),((B,tb),(g,(D,td))))
Proof
  rpt strip_tac >>
  `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj /\
   ta IN (AGraphs SIG Sd).hom A (TG, final_alg_on zc SIG) /\
   tb IN (AGraphs SIG Sd).hom B (TG, final_alg_on zc SIG) /\
   tc IN (AGraphs SIG Sd).hom Cc (TG, final_alg_on zc SIG) /\
   td IN (AGraphs SIG Sd).hom D (TG, final_alg_on zc SIG) /\
   (AGraphs SIG Sd).comp A B (TG, final_alg_on zc SIG) tb m = ta /\
   (AGraphs SIG Sd).comp A Cc (TG, final_alg_on zc SIG) tc f = ta /\
   (AGraphs SIG Sd).comp B D (TG, final_alg_on zc SIG) td g = tb /\
   (AGraphs SIG Sd).comp Cc D (TG, final_alg_on zc SIG) td n = tc` by
    (fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >> fs[fagt_8_6_def]) >>
  qspecl_then [`AGraphs SIG Sd`,`(TG, final_alg_on zc SIG)`,`A`,`B`,`Cc`,`D`,
               `m`,`f`,`g`,`n`,`ta`,`tb`,`tc`,`td`] mp_tac fagt_A_19_aux_slice_po >>
  impl_tac >- ASM_REWRITE_TAC [fagt_8_12_aux_cat] >>
  ASM_REWRITE_TAC [GSYM fagt_8_8_def]
QED

(* aux for 4.11-c10: an isomorphism of Sets is a bijection *)
Theorem fagt_4_11_c10_aux_38:
  !(A : 'a set) B i. iso Sets A B i ==> BIJ i A B
Proof
  rpt gen_tac >> REWRITE_TAC [fagt_A_9_def] >>
  simp[Sets_def, FUN_EQ_THM] >> strip_tac >>
  irule fagt_4_11_c8_aux_bij >> conj_tac >- metis_tac[] >>
  qexists_tac `j` >> metis_tac[]
QED

(* aux for 4.11-c10: a map between two pushouts of sets of one span that
   commutes with the injections is a bijection *)
Theorem fagt_4_11_c10_aux_39:
  !(A : 'a set) B Cc D E m f n g n0 g0 x.
    is_pushout Sets (A,B,Cc,E) (m,f) (n0,g0) /\
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\
    x IN Sets.hom E D /\
    Sets.comp B E D x g0 = g /\ Sets.comp Cc E D x n0 = n ==>
    BIJ x E D
Proof
  rpt strip_tac >> irule fagt_4_11_c10_aux_38 >>
  qspecl_then [`Sets`,`A`,`B`,`Cc`,`E`,`D`,`m`,`f`,`n0`,`g0`,`n`,`g`]
    mp_tac (cj 1 fagt_A_18_c1) >>
  impl_tac >- ASM_REWRITE_TAC [fagt_2_12_c1] >>
  disch_then (qx_choose_then `y` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `x = y` suffices_by (strip_tac >> ASM_REWRITE_TAC []) >>
  qspecl_then [`Sets`,`A`,`B`,`Cc`,`E`,`m`,`f`,`n0`,`g0`,`D`,`x`,`y`]
    mp_tac fagt_2_20_aux_1 >>
  impl_tac >- (ASM_REWRITE_TAC [fagt_2_12_c1] >> simp[Sets_def]) >>
  REWRITE_TAC []
QED

(* aux for 4.11-c10: an M-morphism of AGraphs that is bijective on the graph
   components is an isomorphism *)
Theorem fagt_4_11_c10_aux_40:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q x.
    is_M_attr_mor SIG Sd P Q x /\
    BIJ (FST x).fVG (FST P).VG (FST Q).VG /\ BIJ (FST x).fEG (FST P).EG (FST Q).EG /\
    BIJ (FST x).fENA (FST P).ENA (FST Q).ENA /\
    BIJ (FST x).fEEA (FST P).EEA (FST Q).EEA ==>
    iso (AGraphs SIG Sd) P Q x
Proof
  rpt strip_tac >> irule (cj 1 fagt_8_11_c2) >> ASM_REWRITE_TAC [] >>
  metis_tac[fagt_8_12_aux_vd]
QED

(* aux for 4.11-c10: M of AGraphs is closed under pushouts *)
Theorem fagt_4_11_c10_aux_41:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) /\
    is_M_attr_mor SIG Sd A B m ==>
    is_M_attr_mor SIG Sd Cc D n
Proof
  rpt strip_tac >>
  `m IN (AGraphs SIG Sd).hom A B /\ f IN (AGraphs SIG Sd).hom A Cc` by
    (qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> ASM_REWRITE_TAC []) >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`E`,`n0`,`g0`] strip_assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`,`E`,`n0`,`g0`]
    mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`,`E`,`n0`,`g0`,`D`,`n`,`g`]
    mp_tac (cj 4 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  `is_M_attr_mor SIG Sd E D i` by
    (qpat_x_assum `iso _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
     irule fagt_4_11_c8_aux_inv_M >> ASM_REWRITE_TAC [] >>
     qexists_tac `j` >> ASM_REWRITE_TAC []) >>
  metis_tac[fagt_8_11_c1_aux_1]
QED

(* aux for 4.11-c10: a pullback of sets along a bijection *)
Theorem fagt_4_11_c10_aux_42:
  !(A : 'a set) B C D f g f' g'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') /\ BIJ f C D ==> BIJ f' A B
Proof
  rpt strip_tac >> drule fagt_4_2_aux_pb >>
  REWRITE_TAC [fagt_4_2_aux_hom] >> strip_tac >>
  fs[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 4.11-c10: M of AGraphs is closed under pullbacks *)
Theorem fagt_4_11_c10_aux_43:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g'.
    INFINITE univ(:'vd) /\
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') /\
    is_M_attr_mor SIG Sd Cc D f ==>
    is_M_attr_mor SIG Sd A B f'
Proof
  rpt strip_tac >>
  drule_all fagt_4_11_c10_aux_25 >> strip_tac >>
  qpat_x_assum `is_M_attr_mor _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  REWRITE_TAC [fagt_8_10_def] >>
  qpat_x_assum `is_pullback (AGraphs SIG Sd) _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  ASM_REWRITE_TAC [] >> rpt conj_tac
  >- (irule fagt_4_2_aux_pb_inj >> metis_tac[])
  >- (irule fagt_4_2_aux_pb_inj >> metis_tac[])
  >- (irule fagt_4_2_aux_pb_inj >> metis_tac[])
  >- (irule fagt_4_2_aux_pb_inj >> metis_tac[])
  >> rpt strip_tac >> irule fagt_4_11_c10_aux_42 >> metis_tac[]
QED

(* aux for 4.11-c10: the second factor of a bijection after a bijection *)
Theorem fagt_4_11_c10_aux_44:
  !(A : 'a set) (B : 'b set) (C : 'c set) h g x.
    BIJ h A C /\ BIJ g A B /\ (!a. a IN A ==> h a = x (g a)) ==> BIJ x B C
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 4.11-c10: one direction of the VK property in AGraphs: if the two
   front faces are pullbacks, the top is a pushout *)
Theorem fagt_4_11_c10_aux_45:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D m f n g
     A' B' Cc' D' a b c d m' f' n' g'.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'vd) /\
    is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) /\
    is_M_attr_mor SIG Sd A B m /\
    is_pullback (AGraphs SIG Sd) (A',Cc',A,Cc) (f,c) (f',a) /\
    is_pullback (AGraphs SIG Sd) (A',B',A,B) (m,b) (m',a) /\
    d IN (AGraphs SIG Sd).hom D' D /\ g' IN (AGraphs SIG Sd).hom B' D' /\
    n' IN (AGraphs SIG Sd).hom Cc' D' /\
    (AGraphs SIG Sd).comp A' B' D' g' m' = (AGraphs SIG Sd).comp A' Cc' D' n' f' /\
    (AGraphs SIG Sd).comp Cc' D' D d n' = (AGraphs SIG Sd).comp Cc' Cc D n c /\
    (AGraphs SIG Sd).comp B' D' D d g' = (AGraphs SIG Sd).comp B' B D g b /\
    is_pullback (AGraphs SIG Sd) (Cc',D',Cc,D) (n,d) (n',c) /\
    is_pullback (AGraphs SIG Sd) (B',D',B,D) (g,d) (g',b) ==>
    is_pushout (AGraphs SIG Sd) (A',B',Cc',D') (m',f') (n',g')
Proof
  rpt gen_tac >> strip_tac >>
  `is_M_attr_mor SIG Sd A' B' m'` by
    (irule fagt_4_11_c10_aux_43 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `is_M_attr_mor SIG Sd Cc D n` by
    (irule fagt_4_11_c10_aux_41 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `is_M_attr_mor SIG Sd Cc' D' n'` by
    (irule fagt_4_11_c10_aux_43 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `f' IN (AGraphs SIG Sd).hom A' Cc' /\ D' IN (AGraphs SIG Sd).obj` by
    (qpat_assum `is_pullback _ (A',Cc',A,Cc) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
     qpat_assum `is_pullback _ (Cc',D',Cc,D) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
     ASM_REWRITE_TAC []) >>
  (* the Sets pushouts of the top *)
  qspecl_then [`SIG`,`Sd`,`Cc'`,`D'`,`Cc`,`D`,`n`,`d`,`n'`,`c`] mp_tac
    fagt_4_11_c10_aux_25 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`B'`,`D'`,`B`,`D`,`g`,`d`,`g'`,`b`] mp_tac
    fagt_4_11_c10_aux_25 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,
               `A'`,`B'`,`Cc'`,`D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`n'`,`g'`] mp_tac
    fagt_4_11_c10_aux_34 >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  ASM_REWRITE_TAC [] >> strip_tac >>
  (* the constructed pushout of the top span *)
  qspecl_then [`SIG`,`Sd`,`A'`,`B'`,`Cc'`,`m'`,`f'`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`E`,`n0`,`g0`] strip_assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`A'`,`B'`,`Cc'`,`m'`,`f'`,`E`,`n0`,`g0`]
    mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A'`,`B'`,`Cc'`,`E`,`m'`,`f'`,`n0`,`g0`] mp_tac
    fagt_4_11_c10_aux_31 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_assum `is_pushout (AGraphs SIG Sd) (A',B',Cc',E) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_x_assum (qspecl_then [`D'`,`g'`,`n'`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `x` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qspecl_then [`SIG`,`Sd`,`E`,`D'`,`x`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `BIJ (FST x).fVG (FST E).VG (FST D').VG /\ BIJ (FST x).fEG (FST E).EG (FST D').EG /\
   BIJ (FST x).fENA (FST E).ENA (FST D').ENA /\
   BIJ (FST x).fEEA (FST E).EEA (FST D').EEA` by
    (rpt conj_tac >> irule fagt_4_11_c10_aux_39 >>
     rpt (first_assum (irule_at Any)) >>
     ASM_REWRITE_TAC [GSYM fagt_4_11_c10_aux_29]) >>
  `is_M_attr_mor SIG Sd E D' x` by
    (REWRITE_TAC [fagt_8_10_def] >> ASM_REWRITE_TAC [] >>
     rpt conj_tac >> TRY (irule fagt_4_2_aux_bij_inj >> first_assum ACCEPT_TAC) >>
     rpt strip_tac >>
     qspecl_then [`(SND Cc').carrier s`,`(SND E).carrier s`,`(SND D').carrier s`,
                  `SND n' s`,`SND n0 s`,`SND x s`] mp_tac fagt_4_11_c10_aux_44 >>
     impl_tac >- (
       rpt conj_tac
       >- (qpat_x_assum `is_M_attr_mor SIG Sd Cc' D' n'` mp_tac >>
           simp[fagt_8_10_def])
       >- (qpat_x_assum `is_M_attr_mor SIG Sd Cc' E n0` mp_tac >>
           simp[fagt_8_10_def])
       >> qpat_x_assum `(AGraphs SIG Sd).comp Cc' E D' x n0 = n'`
            (mp_tac o AP_TERM ``SND : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd) -> 's -> 'vd -> 'vd``) >>
       REWRITE_TAC [fagt_4_11_c10_aux_6] >>
       disch_then (SUBST1_TAC o SYM) >> simp[]) >>
     REWRITE_TAC []) >>
  `iso (AGraphs SIG Sd) E D' x` by
    (irule fagt_4_11_c10_aux_40 >> ASM_REWRITE_TAC []) >>
  qspecl_then [`AGraphs SIG Sd`,`A'`,`B'`,`Cc'`,`E`,`D'`,`m'`,`f'`,`n0`,`g0`,`x`]
    mp_tac (cj 2 fagt_A_18_c1) >>
  impl_tac >- ASM_REWRITE_TAC [fagt_8_12_aux_cat] >>
  ASM_REWRITE_TAC []
QED

(* aux for 4.11-c10: a map between two pullbacks of sets of one cospan that
   commutes with the projections is a bijection *)
Theorem fagt_4_11_c10_aux_46:
  !(A : 'a set) P B C D f g f' g' p1 p2 u.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') /\
    is_pullback Sets (P,B,C,D) (f,g) (p1,p2) /\
    (!z. z IN A ==> u z IN P /\ p1 (u z) = f' z /\ p2 (u z) = g' z) ==>
    BIJ u A P
Proof
  rpt strip_tac >>
  qspecl_then [`A`,`B`,`C`,`D`,`f`,`g`,`f'`,`g'`] mp_tac fagt_4_2_aux_pb >>
  impl_tac >- first_assum ACCEPT_TAC >>
  REWRITE_TAC [fagt_4_2_aux_hom] >> strip_tac >>
  `!b c. b IN B /\ c IN C /\ g b = f c ==>
         (?a. a IN A /\ f' a = b /\ g' a = c) /\
         (!a a'. (a IN A /\ f' a = b /\ g' a = c) /\
                 (a' IN A /\ f' a' = b /\ g' a' = c) ==> a = a')` by
    (rpt gen_tac >> strip_tac >>
     `?!a. a IN A /\ f' a = b /\ g' a = c` by
       (first_x_assum irule >> ASM_REWRITE_TAC []) >>
     pop_assum (ACCEPT_TAC o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM))) >>
  qpat_x_assum `!b c. _ ==> ?!a. _` kall_tac >>
  qspecl_then [`P`,`B`,`C`,`D`,`f`,`g`,`p1`,`p2`] mp_tac fagt_4_2_aux_pb >>
  impl_tac >- first_assum ACCEPT_TAC >>
  REWRITE_TAC [fagt_4_2_aux_hom] >> strip_tac >>
  `!b c. b IN B /\ c IN C /\ g b = f c ==>
         !z z'. (z IN P /\ p1 z = b /\ p2 z = c) /\
                (z' IN P /\ p1 z' = b /\ p2 z' = c) ==> z = z'` by
    (rpt gen_tac >> strip_tac >>
     `?!z. z IN P /\ p1 z = b /\ p2 z = c` by
       (first_x_assum irule >> ASM_REWRITE_TAC []) >>
     pop_assum (ACCEPT_TAC o CONJUNCT2 o
                CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM))) >>
  qpat_x_assum `!b c. _ ==> ?!a. _` kall_tac >>
  REWRITE_TAC [BIJ_DEF, INJ_DEF, SURJ_DEF] >>
  `!z. z IN A ==> u z IN P` by metis_tac[] >> ASM_REWRITE_TAC [] >> conj_tac
  >- (rpt strip_tac >>
      `f' x IN B /\ g' x IN C /\ g (f' x) = f (g' x)` by metis_tac[] >>
      `f' y = f' x /\ g' y = g' x` by metis_tac[] >>
      metis_tac[]) >>
  rpt strip_tac >>
  `p1 x IN B /\ p2 x IN C /\ g (p1 x) = f (p2 x)` by metis_tac[] >>
  `?a0. a0 IN A /\ f' a0 = p1 x /\ g' a0 = p2 x` by metis_tac[] >>
  qexists_tac `a0` >> ASM_REWRITE_TAC [] >>
  `u a0 IN P /\ p1 (u a0) = p1 x /\ p2 (u a0) = p2 x` by metis_tac[] >>
  qpat_x_assum `!b c. _ ==> !z z'. _` (qspecl_then [`p1 x`,`p2 x`] mp_tac) >>
  ASM_REWRITE_TAC [] >> disch_then irule >> ASM_REWRITE_TAC []
QED

(* aux for 4.11-c10: the other direction of the VK property in AGraphs, for
   the face over the M-morphism n: if the top is a pushout, that face is a
   pullback *)
Theorem fagt_4_11_c10_aux_47:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D m f n g
     A' B' Cc' D' a b c d m' f' n' g'.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'vd) /\
    is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) /\
    is_M_attr_mor SIG Sd A B m /\
    is_pullback (AGraphs SIG Sd) (A',Cc',A,Cc) (f,c) (f',a) /\
    is_pullback (AGraphs SIG Sd) (A',B',A,B) (m,b) (m',a) /\
    d IN (AGraphs SIG Sd).hom D' D /\ g' IN (AGraphs SIG Sd).hom B' D' /\
    n' IN (AGraphs SIG Sd).hom Cc' D' /\
    (AGraphs SIG Sd).comp A' B' D' g' m' = (AGraphs SIG Sd).comp A' Cc' D' n' f' /\
    (AGraphs SIG Sd).comp Cc' D' D d n' = (AGraphs SIG Sd).comp Cc' Cc D n c /\
    (AGraphs SIG Sd).comp B' D' D d g' = (AGraphs SIG Sd).comp B' B D g b /\
    is_pushout (AGraphs SIG Sd) (A',B',Cc',D') (m',f') (n',g') ==>
    is_pullback (AGraphs SIG Sd) (Cc',D',Cc,D) (n,d) (n',c)
Proof
  rpt gen_tac >> strip_tac >>
  `is_M_attr_mor SIG Sd A' B' m'` by
    (irule fagt_4_11_c10_aux_43 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `is_M_attr_mor SIG Sd Cc D n` by
    (irule fagt_4_11_c10_aux_41 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `is_M_attr_mor SIG Sd Cc' D' n'` by
    (irule fagt_4_11_c10_aux_41 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `Cc' IN (AGraphs SIG Sd).obj /\ c IN (AGraphs SIG Sd).hom Cc' Cc` by
    (qpat_assum `is_pullback _ (A',Cc',A,Cc) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
     ASM_REWRITE_TAC []) >>
  (* the Sets pullbacks of the face *)
  qspecl_then [`SIG`,`Sd`,`A'`,`B'`,`Cc'`,`D'`,`m'`,`f'`,`n'`,`g'`] mp_tac
    fagt_4_11_c10_aux_31 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,
               `A'`,`B'`,`Cc'`,`D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`n'`,`g'`] mp_tac
    fagt_4_11_c10_aux_34 >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  ASM_REWRITE_TAC [] >> strip_tac >>
  (* the constructed pullback of n and d *)
  qspecl_then [`SIG`,`Sd`,`D'`,`Cc`,`D`,`n`,`d`] mp_tac (cj 1 fagt_8_14) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`P`,`p1`,`p2`] strip_assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`P`,`D'`,`Cc`,`D`,`n`,`d`,`p1`,`p2`] mp_tac
    fagt_4_11_c10_aux_25 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_assum `is_pullback (AGraphs SIG Sd) (P,D',Cc,D) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  first_x_assum (qspecl_then [`Cc'`,`n'`,`c`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `u` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `is_M_attr_mor SIG Sd Cc' P u` by
    (irule fagt_4_11_c8_aux_decomp >> ASM_REWRITE_TAC [] >>
     qexistsl_tac [`D'`,`p1`] >> ASM_REWRITE_TAC []) >>
  qspecl_then [`SIG`,`Sd`,`Cc'`,`P`,`D'`,`p1`,`u`,`n'`] mp_tac fagt_8_16_aux_6 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`Cc'`,`P`,`Cc`,`p2`,`u`,`c`] mp_tac fagt_8_16_aux_6 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`Cc'`,`P`,`u`] mp_tac fagt_8_16_aux_7 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `iso (AGraphs SIG Sd) Cc' P u` by
    (irule fagt_4_11_c10_aux_40 >> ASM_REWRITE_TAC [] >>
     rpt conj_tac >> irule fagt_4_11_c10_aux_46 >>
     rpt (first_assum (irule_at Any)) >> ASM_SIMP_TAC bool_ss []) >>
  qspecl_then [`AGraphs SIG Sd`,`Cc'`,`P`,`D'`,`Cc`,`D`,`n`,`d`,`p1`,`p2`,`u`]
    mp_tac fagt_8_16_aux_1 >>
  impl_tac >- ASM_REWRITE_TAC [fagt_8_12_aux_cat] >>
  ASM_REWRITE_TAC []
QED

(* aux for 4.11-c10: the face of a cube of sets over g is a pullback when m,
   m', n, n' are bijections and the face over f is a pullback *)
Theorem fagt_4_11_c10_aux_48:
  !(A : 'a set) B Cc D m f n g A' B' Cc' D' a b c d m' f' n' g'.
    BIJ m A B /\ BIJ n Cc D /\ BIJ m' A' B' /\ BIJ n' Cc' D' /\
    (!x. x IN A ==> f x IN Cc) /\ (!x. x IN A' ==> f' x IN Cc') /\
    (!x. x IN A' ==> a x IN A) /\ (!x. x IN Cc' ==> c x IN Cc) /\
    (!x. x IN A ==> g (m x) = n (f x)) /\
    (!x. x IN A' ==> g' (m' x) = n' (f' x)) /\
    (!x. x IN A' ==> b (m' x) = m (a x)) /\
    (!x. x IN A' ==> c (f' x) = f (a x)) /\
    (!x. x IN Cc' ==> d (n' x) = n (c x)) /\
    (!x y. x IN A /\ y IN Cc' /\ f x = c y ==>
           ?!z. z IN A' /\ a z = x /\ f' z = y) ==>
    !x y. x IN B /\ y IN D' /\ g x = d y ==>
          ?!z. z IN B' /\ b z = x /\ g' z = y
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `?a0. a0 IN A /\ m a0 = x` by (fs[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
  `?c0. c0 IN Cc' /\ n' c0 = y` by (fs[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
  `n (f a0) = n (c c0)` by metis_tac[] >>
  `f a0 = c c0` by (fs[BIJ_DEF, INJ_DEF] >> metis_tac[]) >>
  `?!z. z IN A' /\ a z = a0 /\ f' z = c0` by metis_tac[] >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `m' z` >> fs[BIJ_DEF, INJ_DEF] >> metis_tac[]) >>
  rpt strip_tac >>
  `?z1. z1 IN A' /\ m' z1 = z'` by (fs[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
  `?z2. z2 IN A' /\ m' z2 = z''` by (fs[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
  `a z1 = a0 /\ a z2 = a0` by
    (`m (a z1) = m a0 /\ m (a z2) = m a0` by metis_tac[] >>
     fs[BIJ_DEF, INJ_DEF] >> metis_tac[]) >>
  `f' z1 = c0 /\ f' z2 = c0` by
    (`n' (f' z1) = n' c0 /\ n' (f' z2) = n' c0` by metis_tac[] >>
     fs[BIJ_DEF, INJ_DEF] >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 4.11-c10: the projections of a pullback of sets are jointly
   injective *)
Theorem fagt_4_11_c10_aux_49:
  !(A : 'a set) B C D f g f' g'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') ==>
    !a a'. a IN A /\ a' IN A /\ f' a = f' a' /\ g' a = g' a' ==> a = a'
Proof
  metis_tac[fagt_8_14_aux_pb_inj]
QED

(* aux for 4.11-c10: mediating morphisms into a commuting square of AGraphs
   that is a pullback of sets on every component are unique *)
Theorem fagt_4_11_c10_aux_50:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g'.
    f IN (AGraphs SIG Sd).hom Cc D /\ g IN (AGraphs SIG Sd).hom B D /\
    f' IN (AGraphs SIG Sd).hom P B /\ g' IN (AGraphs SIG Sd).hom P Cc /\
    (AGraphs SIG Sd).comp P B D g f' = (AGraphs SIG Sd).comp P Cc D f g' /\
    is_pullback Sets ((FST P).VG,(FST B).VG,(FST Cc).VG,(FST D).VG)
      ((FST f).fVG,(FST g).fVG) ((FST f').fVG,(FST g').fVG) /\
    is_pullback Sets ((FST P).EG,(FST B).EG,(FST Cc).EG,(FST D).EG)
      ((FST f).fEG,(FST g).fEG) ((FST f').fEG,(FST g').fEG) /\
    is_pullback Sets ((FST P).ENA,(FST B).ENA,(FST Cc).ENA,(FST D).ENA)
      ((FST f).fENA,(FST g).fENA) ((FST f').fENA,(FST g').fENA) /\
    is_pullback Sets ((FST P).EEA,(FST B).EEA,(FST Cc).EEA,(FST D).EEA)
      ((FST f).fEEA,(FST g).fEEA) ((FST f').fEEA,(FST g').fEEA) /\
    is_pullback Sets ((FST P).VD,(FST B).VD,(FST Cc).VD,(FST D).VD)
      ((FST f).fVD,(FST g).fVD) ((FST f').fVD,(FST g').fVD) /\
    (!s. is_pullback Sets
           ((SND P).carrier s,(SND B).carrier s,(SND Cc).carrier s,(SND D).carrier s)
           (SND f s,SND g s) (SND f' s,SND g' s)) ==>
    !X u w.
      u IN (AGraphs SIG Sd).hom X P /\ w IN (AGraphs SIG Sd).hom X P /\
      (AGraphs SIG Sd).comp X P B f' u = (AGraphs SIG Sd).comp X P B f' w /\
      (AGraphs SIG Sd).comp X P Cc g' u = (AGraphs SIG Sd).comp X P Cc g' w ==>
      u = w
Proof
  rpt strip_tac >>
  irule fagt_4_11_c10_aux_33 >>
  qexistsl_tac [`P`,`B`,`Cc`,`SIG`,`Sd`,`X`,`f'`,`g'`] >>
  ASM_REWRITE_TAC [] >>
  qpat_x_assum `!s. is_pullback Sets _ _ _`
    (assume_tac o GEN_ALL o MATCH_MP fagt_4_11_c10_aux_49 o SPEC_ALL) >>
  rpt (qpat_x_assum `is_pullback Sets _ _ _`
         (assume_tac o MATCH_MP fagt_4_11_c10_aux_49)) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rpt (first_x_assum (fn th => mp_tac (Q.SPECL [`a`,`a'`] th) >>
                        ASM_REWRITE_TAC [] >> NO_TAC) ORELSE
       first_x_assum (fn th => mp_tac (Q.SPECL [`s`,`a`,`a'`] th) >>
                        ASM_REWRITE_TAC [] >> NO_TAC))
QED
