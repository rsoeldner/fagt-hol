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
