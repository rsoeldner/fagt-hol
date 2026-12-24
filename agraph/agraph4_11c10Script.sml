Theory agraph4_11c10

Ancestors agraph4_11c10b agraph4_11c10a agraph8_16 agraph4_11c9 agraph4_11c8 agraph8_14 agraph8_14Aux agraph8_12 agraph8_11c2 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph11_9 algB_9 algB_8 algB_7 algB_1 hlr4_26c1 hlr4_4 hlr4_1b hlr4_1 graph2_3 graph2_2b graph2_2 catA_23 catA_19 catA_1b catA_1 pred_set pair list

(* aux for 4.11-c10: the mediating map into a pullback of sets *)
Definition c10_med_def:
  c10_med (A : 'a set) (f' : 'a -> 'a) (g' : 'a -> 'a) (X : 'x set) h k =
    (\v. if v IN X then @a. a IN A /\ f' a = h v /\ g' a = k v else ARB)
End

(* aux for 4.11-c10: its defining properties *)
Theorem fagt_4_11_c10_aux_51:
  !(A : 'a set) B C D f g f' g' (X : 'x set) h k.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') /\
    (!v. v IN X ==> h v IN B /\ k v IN C /\ g (h v) = f (k v)) ==>
    (!v. v IN X ==> c10_med A f' g' X h k v IN A /\
                    f' (c10_med A f' g' X h k v) = h v /\
                    g' (c10_med A f' g' X h k v) = k v) /\
    (!v. v NOTIN X ==> c10_med A f' g' X h k v = ARB)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_4_2_aux_pb >> strip_tac >>
  simp[c10_med_def] >> gen_tac >> strip_tac >>
  SELECT_ELIM_TAC >> simp[] >>
  `?!a. a IN A /\ f' a = h v /\ g' a = k v` by
    (first_x_assum irule >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 4.11-c10: what a morphism of AGraphs gives, as rewrites *)
Theorem fagt_4_11_c10_aux_52:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q q.
    q IN (AGraphs SIG Sd).hom P Q ==>
    is_attr_graph SIG Sd (FST P) (SND P) /\ is_attr_graph SIG Sd (FST Q) (SND Q) /\
    is_hom SIG (SND P) (SND Q) (SND q) /\
    (!e. e IN (FST P).EG ==> (FST P).sourceG e IN (FST P).VG) /\
    (!e. e IN (FST P).EG ==> (FST P).targetG e IN (FST P).VG) /\
    (!e. e IN (FST P).ENA ==> (FST P).sourceNA e IN (FST P).VG) /\
    (!e. e IN (FST P).ENA ==> (FST P).targetNA e IN (FST P).VD) /\
    (!e. e IN (FST P).EEA ==> (FST P).sourceEA e IN (FST P).EG) /\
    (!e. e IN (FST P).EEA ==> (FST P).targetEA e IN (FST P).VD) /\
    (!e. e IN (FST P).EG ==> (FST q).fVG ((FST P).sourceG e) = (FST Q).sourceG ((FST q).fEG e)) /\
    (!e. e IN (FST P).EG ==> (FST q).fVG ((FST P).targetG e) = (FST Q).targetG ((FST q).fEG e)) /\
    (!e. e IN (FST P).ENA ==> (FST q).fVG ((FST P).sourceNA e) = (FST Q).sourceNA ((FST q).fENA e)) /\
    (!e. e IN (FST P).ENA ==> (FST q).fVD ((FST P).targetNA e) = (FST Q).targetNA ((FST q).fENA e)) /\
    (!e. e IN (FST P).EEA ==> (FST q).fEG ((FST P).sourceEA e) = (FST Q).sourceEA ((FST q).fEEA e)) /\
    (!e. e IN (FST P).EEA ==> (FST q).fVD ((FST P).targetEA e) = (FST Q).targetEA ((FST q).fEEA e))
Proof
  rpt gen_tac >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def, fagt_8_1_def,
       fagt_8_1_egmor_def] >> strip_tac >> ASM_REWRITE_TAC []
QED

(* aux for 4.11-c10: a morphism of AGraphs on the data nodes *)
Theorem fagt_4_11_c10_aux_55:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q q s x.
    q IN (AGraphs SIG Sd).hom P Q /\ s IN Sd /\ x IN (SND P).carrier s ==>
    x IN (FST P).VD /\ (FST q).fVD x = SND q s x
Proof
  rpt gen_tac >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >> strip_tac >>
  simp[] >> metis_tac[]
QED

(* aux for 4.11-c10: a composition of AGraphs from its components *)
Theorem fagt_4_11_c10_aux_53:
  !(SIG : ('o,'s) alg_sig) Sd
     (X : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) P B q u h.
    h IN (AGraphs SIG Sd).hom X B /\
    (!v. v IN (FST X).VG ==> (FST q).fVG ((FST u).fVG v) = (FST h).fVG v) /\
    (!v. v IN (FST X).EG ==> (FST q).fEG ((FST u).fEG v) = (FST h).fEG v) /\
    (!v. v IN (FST X).ENA ==> (FST q).fENA ((FST u).fENA v) = (FST h).fENA v) /\
    (!v. v IN (FST X).EEA ==> (FST q).fEEA ((FST u).fEEA v) = (FST h).fEEA v) /\
    (!v. v IN (FST X).VD ==> (FST q).fVD ((FST u).fVD v) = (FST h).fVD v) /\
    (!s v. v IN (SND X).carrier s ==> SND q s (SND u s v) = SND h s v) ==>
    (AGraphs SIG Sd).comp X P B q u = h
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_4_11_c10_aux_23 >> REWRITE_TAC [fagt_4_2_aux_hom] >> strip_tac >>
  simp[fagt_8_6_def, egmor_comp_def] >>
  CONV_TAC (REWR_CONV PAIR_FST_SND_EQ) >>
  simp[agraph8_1Theory.egmor_component_equality, FUN_EQ_THM] >>
  rpt strip_tac >> rw[]
QED

(* aux for 4.11-c10: existence of the mediating morphism into a commuting
   square of AGraphs that is a pullback of sets on every component *)
Theorem fagt_4_11_c10_aux_54:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g' X h k.
    f' IN (AGraphs SIG Sd).hom P B /\ g' IN (AGraphs SIG Sd).hom P Cc /\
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
           (SND f s,SND g s) (SND f' s,SND g' s)) /\
    h IN (AGraphs SIG Sd).hom X B /\ k IN (AGraphs SIG Sd).hom X Cc /\
    (AGraphs SIG Sd).comp X Cc D f k = (AGraphs SIG Sd).comp X B D g h ==>
    ?x. x IN (AGraphs SIG Sd).hom X P /\
        (AGraphs SIG Sd).comp X P B f' x = h /\
        (AGraphs SIG Sd).comp X P Cc g' x = k
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `(AGraphs SIG Sd).comp X Cc D f k = _`
    (strip_assume_tac o MATCH_MP fagt_4_11_c10_aux_24) >>
  qspecl_then [`SIG`,`Sd`,`X`,`B`,`h`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >>
  REWRITE_TAC [fagt_4_2_aux_hom] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`X`,`Cc`,`k`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >>
  REWRITE_TAC [fagt_4_2_aux_hom] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`X`,`B`,`h`] mp_tac fagt_4_11_c10_aux_52 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`X`,`Cc`,`k`] mp_tac fagt_4_11_c10_aux_52 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`P`,`B`,`f'`] mp_tac fagt_4_11_c10_aux_52 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`P`,`Cc`,`g'`] mp_tac fagt_4_11_c10_aux_52 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`(FST P).VG`,`(FST B).VG`,`(FST Cc).VG`,`(FST D).VG`,
    `(FST f).fVG`,`(FST g).fVG`,`(FST f').fVG`,`(FST g').fVG`,
    `(FST X).VG`,`(FST h).fVG`,`(FST k).fVG`] mp_tac fagt_4_11_c10_aux_51 >>
  impl_tac >- ASM_SIMP_TAC bool_ss [] >> strip_tac >>
  qabbrev_tac `uVG = c10_med (FST P).VG (FST f').fVG (FST g').fVG (FST X).VG (FST h).fVG (FST k).fVG` >>
  qspecl_then [`(FST P).EG`,`(FST B).EG`,`(FST Cc).EG`,`(FST D).EG`,
    `(FST f).fEG`,`(FST g).fEG`,`(FST f').fEG`,`(FST g').fEG`,
    `(FST X).EG`,`(FST h).fEG`,`(FST k).fEG`] mp_tac fagt_4_11_c10_aux_51 >>
  impl_tac >- ASM_SIMP_TAC bool_ss [] >> strip_tac >>
  qabbrev_tac `uEG = c10_med (FST P).EG (FST f').fEG (FST g').fEG (FST X).EG (FST h).fEG (FST k).fEG` >>
  qspecl_then [`(FST P).ENA`,`(FST B).ENA`,`(FST Cc).ENA`,`(FST D).ENA`,
    `(FST f).fENA`,`(FST g).fENA`,`(FST f').fENA`,`(FST g').fENA`,
    `(FST X).ENA`,`(FST h).fENA`,`(FST k).fENA`] mp_tac fagt_4_11_c10_aux_51 >>
  impl_tac >- ASM_SIMP_TAC bool_ss [] >> strip_tac >>
  qabbrev_tac `uENA = c10_med (FST P).ENA (FST f').fENA (FST g').fENA (FST X).ENA (FST h).fENA (FST k).fENA` >>
  qspecl_then [`(FST P).EEA`,`(FST B).EEA`,`(FST Cc).EEA`,`(FST D).EEA`,
    `(FST f).fEEA`,`(FST g).fEEA`,`(FST f').fEEA`,`(FST g').fEEA`,
    `(FST X).EEA`,`(FST h).fEEA`,`(FST k).fEEA`] mp_tac fagt_4_11_c10_aux_51 >>
  impl_tac >- ASM_SIMP_TAC bool_ss [] >> strip_tac >>
  qabbrev_tac `uEEA = c10_med (FST P).EEA (FST f').fEEA (FST g').fEEA (FST X).EEA (FST h).fEEA (FST k).fEEA` >>
  qspecl_then [`(FST P).VD`,`(FST B).VD`,`(FST Cc).VD`,`(FST D).VD`,
    `(FST f).fVD`,`(FST g).fVD`,`(FST f').fVD`,`(FST g').fVD`,
    `(FST X).VD`,`(FST h).fVD`,`(FST k).fVD`] mp_tac fagt_4_11_c10_aux_51 >>
  impl_tac >- ASM_SIMP_TAC bool_ss [] >> strip_tac >>
  qabbrev_tac `uVD = c10_med (FST P).VD (FST f').fVD (FST g').fVD (FST X).VD (FST h).fVD (FST k).fVD` >>
  `!e. e IN (FST X).EG ==> uVG ((FST X).sourceG e) = (FST P).sourceG (uEG e)` by
    (rpt strip_tac >>
     qspecl_then [`(FST P).VG`,`(FST B).VG`,`(FST Cc).VG`,`(FST D).VG`,
       `(FST f).fVG`,`(FST g).fVG`,`(FST f').fVG`,`(FST g').fVG`,
       `uVG ((FST X).sourceG e)`,`(FST P).sourceG (uEG e)`] mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac >- ASM_SIMP_TAC bool_ss [] >> REWRITE_TAC []) >>
  `!e. e IN (FST X).EG ==> uVG ((FST X).targetG e) = (FST P).targetG (uEG e)` by
    (rpt strip_tac >>
     qspecl_then [`(FST P).VG`,`(FST B).VG`,`(FST Cc).VG`,`(FST D).VG`,
       `(FST f).fVG`,`(FST g).fVG`,`(FST f').fVG`,`(FST g').fVG`,
       `uVG ((FST X).targetG e)`,`(FST P).targetG (uEG e)`] mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac >- ASM_SIMP_TAC bool_ss [] >> REWRITE_TAC []) >>
  `!e. e IN (FST X).ENA ==> uVG ((FST X).sourceNA e) = (FST P).sourceNA (uENA e)` by
    (rpt strip_tac >>
     qspecl_then [`(FST P).VG`,`(FST B).VG`,`(FST Cc).VG`,`(FST D).VG`,
       `(FST f).fVG`,`(FST g).fVG`,`(FST f').fVG`,`(FST g').fVG`,
       `uVG ((FST X).sourceNA e)`,`(FST P).sourceNA (uENA e)`] mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac >- ASM_SIMP_TAC bool_ss [] >> REWRITE_TAC []) >>
  `!e. e IN (FST X).ENA ==> uVD ((FST X).targetNA e) = (FST P).targetNA (uENA e)` by
    (rpt strip_tac >>
     qspecl_then [`(FST P).VD`,`(FST B).VD`,`(FST Cc).VD`,`(FST D).VD`,
       `(FST f).fVD`,`(FST g).fVD`,`(FST f').fVD`,`(FST g').fVD`,
       `uVD ((FST X).targetNA e)`,`(FST P).targetNA (uENA e)`] mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac >- ASM_SIMP_TAC bool_ss [] >> REWRITE_TAC []) >>
  `!e. e IN (FST X).EEA ==> uEG ((FST X).sourceEA e) = (FST P).sourceEA (uEEA e)` by
    (rpt strip_tac >>
     qspecl_then [`(FST P).EG`,`(FST B).EG`,`(FST Cc).EG`,`(FST D).EG`,
       `(FST f).fEG`,`(FST g).fEG`,`(FST f').fEG`,`(FST g').fEG`,
       `uEG ((FST X).sourceEA e)`,`(FST P).sourceEA (uEEA e)`] mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac >- ASM_SIMP_TAC bool_ss [] >> REWRITE_TAC []) >>
  `!e. e IN (FST X).EEA ==> uVD ((FST X).targetEA e) = (FST P).targetEA (uEEA e)` by
    (rpt strip_tac >>
     qspecl_then [`(FST P).VD`,`(FST B).VD`,`(FST Cc).VD`,`(FST D).VD`,
       `(FST f).fVD`,`(FST g).fVD`,`(FST f').fVD`,`(FST g').fVD`,
       `uVD ((FST X).targetEA e)`,`(FST P).targetEA (uEEA e)`] mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac >- ASM_SIMP_TAC bool_ss [] >> REWRITE_TAC []) >>
  qabbrev_tac `uD = apb_med (SND X) (SND P) (SND f') (SND g') (SND h) (SND k)` >>
  `is_hom SIG (SND X) (SND P) uD /\
   (!s y. y IN (SND X).carrier s ==>
          SND f' s (uD s y) = SND h s y /\ SND g' s (uD s y) = SND k s y)` by
    (qunabbrev_tac `uD` >> irule fagt_11_9_aux_med >> rpt conj_tac
     >- (rpt strip_tac >>
         qspecl_then [`(SND P).carrier s`,`(SND B).carrier s`,`(SND Cc).carrier s`,
           `(SND D).carrier s`,`SND f s`,`SND g s`,`SND f' s`,`SND g' s`,
           `(SND X).carrier s`,`SND h s`,`SND k s`] mp_tac fagt_4_11_c10_aux_51 >>
         impl_tac >- ASM_SIMP_TAC bool_ss [] >> strip_tac >>
         qexists_tac `c10_med ((SND P).carrier s) (SND f' s) (SND g' s) ((SND X).carrier s)
                        (SND h s) (SND k s) y` >>
         pop_assum kall_tac >> pop_assum (qspec_then `y` mp_tac) >>
         ASM_REWRITE_TAC [])
     >- (rpt strip_tac >>
         qspecl_then [`(SND P).carrier s`,`(SND B).carrier s`,`(SND Cc).carrier s`,
           `(SND D).carrier s`,`SND f s`,`SND g s`,`SND f' s`,`SND g' s`,
           `a`,`a'`] mp_tac fagt_8_14_aux_pb_inj >>
         impl_tac >- ASM_SIMP_TAC bool_ss [] >> REWRITE_TAC [])
     >- (qexists_tac `SND B` >> ASM_REWRITE_TAC [])
     >> qexists_tac `SND Cc` >> ASM_REWRITE_TAC []) >>
  `!s x. x IN (SND X).carrier s ==> uD s x IN (SND P).carrier s` by
    metis_tac[fagt_4_11_c10_aux_hom] >>
  `!s x. s IN Sd /\ x IN (SND X).carrier s ==> uVD x = uD s x` by
    (rpt strip_tac >>
     qspecl_then [`(FST P).VD`,`(FST B).VD`,`(FST Cc).VD`,`(FST D).VD`,
       `(FST f).fVD`,`(FST g).fVD`,`(FST f').fVD`,`(FST g').fVD`,
       `uVD x`,`uD s x`] mp_tac fagt_8_14_aux_pb_inj >>
     impl_tac
     >- (`uD s x IN (SND P).carrier s` by ASM_SIMP_TAC bool_ss [] >>
         qspecl_then [`SIG`,`Sd`,`X`,`B`,`h`,`s`,`x`] mp_tac fagt_4_11_c10_aux_55 >>
         impl_tac >- ASM_SIMP_TAC bool_ss [] >> strip_tac >>
         qspecl_then [`SIG`,`Sd`,`X`,`Cc`,`k`,`s`,`x`] mp_tac fagt_4_11_c10_aux_55 >>
         impl_tac >- ASM_SIMP_TAC bool_ss [] >> strip_tac >>
         qspecl_then [`SIG`,`Sd`,`P`,`B`,`f'`,`s`,`uD s x`] mp_tac fagt_4_11_c10_aux_55 >>
         impl_tac >- ASM_SIMP_TAC bool_ss [] >> strip_tac >>
         qspecl_then [`SIG`,`Sd`,`P`,`Cc`,`g'`,`s`,`uD s x`] mp_tac fagt_4_11_c10_aux_55 >>
         impl_tac >- ASM_SIMP_TAC bool_ss [] >> strip_tac >>
         ASM_SIMP_TAC bool_ss []) >>
     REWRITE_TAC []) >>
  qexists_tac `(<| fVG := uVG; fEG := uEG; fENA := uENA; fEEA := uEEA; fVD := uVD |>, uD)` >>
  rpt conj_tac
  >- (irule fagt_8_12_aux_homI >> simp[fagt_8_1_egmor_def])
  >- (irule fagt_4_11_c10_aux_53 >> simp[])
  >> irule fagt_4_11_c10_aux_53 >> simp[]
QED

(* aux for 4.11-c10: a commuting square of AGraphs that is a pullback of sets
   on every component is a pullback *)
Theorem fagt_4_11_c10_aux_57:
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
    is_pullback (AGraphs SIG Sd) (P,B,Cc,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  REWRITE_TAC [fagt_2_22_def] >> ASM_REWRITE_TAC [] >>
  `P IN (AGraphs SIG Sd).obj /\ B IN (AGraphs SIG Sd).obj /\
   Cc IN (AGraphs SIG Sd).obj /\ D IN (AGraphs SIG Sd).obj` by
    (rpt (qpat_x_assum `_ IN (AGraphs SIG Sd).hom _ _` mp_tac) >>
     simp[fagt_8_6_def, fagt_8_4_mor_def]) >>
  ASM_REWRITE_TAC [] >> rpt gen_tac >> strip_tac >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (irule fagt_4_11_c10_aux_54 >> ASM_REWRITE_TAC [] >>
      qexistsl_tac [`D`,`f`,`g`] >> ASM_REWRITE_TAC [])
  >> rpt strip_tac >>
  qspecl_then [`SIG`,`Sd`,`P`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
    fagt_4_11_c10_aux_50 >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then irule >> qexists_tac `X` >> ASM_REWRITE_TAC []
QED

(* aux for 4.11-c10: aux_48 as a pullback of sets *)
Theorem fagt_4_11_c10_aux_56:
  !(A : 'a set) (B : 'a set) Cc (D : 'a set) m f n g A' (B' : 'a set) Cc' (D' : 'a set) a b c d m' f' n' g'.
    BIJ m A B /\ BIJ n Cc D /\ BIJ m' A' B' /\ BIJ n' Cc' D' /\
    is_pullback Sets (A',Cc',A,Cc) (f,c) (f',a) /\
    g IN Sets.hom B D /\ d IN Sets.hom D' D /\
    g' IN Sets.hom B' D' /\ b IN Sets.hom B' B /\
    (!v. v IN A ==> n (f v) = g (m v)) /\
    (!v. v IN A' ==> g' (m' v) = n' (f' v)) /\
    (!v. v IN Cc' ==> d (n' v) = n (c v)) /\
    (!v. v IN B' ==> d (g' v) = g (b v)) /\
    (!v. v IN A' ==> b (m' v) = m (a v)) ==>
    is_pullback Sets (B',D',B,D) (g,d) (g',b)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_4_2_aux_pb >> REWRITE_TAC [fagt_4_2_aux_hom] >> strip_tac >>
  irule fagt_4_11_c10_aux_26 >> ASM_REWRITE_TAC [] >>
  qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,`A'`,`B'`,`Cc'`,`D'`,
               `a`,`b`,`c`,`d`,`m'`,`f'`,`n'`,`g'`] mp_tac fagt_4_11_c10_aux_48 >>
  impl_tac
  >- (ASM_REWRITE_TAC [] >> rpt conj_tac >>
      TRY (metis_tac[] >> NO_TAC) >> rpt strip_tac >>
      first_x_assum (qspecl_then [`y`,`x`] mp_tac) >>
      simp[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  strip_tac >> qx_genl_tac [`y0`,`x0`] >> strip_tac >>
  first_x_assum (qspecl_then [`x0`,`y0`] mp_tac) >>
  ASM_REWRITE_TAC [] >> rpt (pop_assum kall_tac) >>
  REWRITE_TAC [EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 4.11-c10: the other direction of the VK property in AGraphs, for
   the face over g: if the top is a pushout, that face is a pullback *)
Theorem fagt_4_11_c10_aux_58:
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
    is_pullback (AGraphs SIG Sd) (B',D',B,D) (g,d) (g',b)
Proof
  rpt gen_tac >> strip_tac >>
  `is_M_attr_mor SIG Sd A' B' m'` by
    (irule fagt_4_11_c10_aux_43 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `is_M_attr_mor SIG Sd Cc D n` by
    (irule fagt_4_11_c10_aux_41 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `is_M_attr_mor SIG Sd Cc' D' n'` by
    (irule fagt_4_11_c10_aux_41 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `g IN (AGraphs SIG Sd).hom B D /\
   (AGraphs SIG Sd).comp A Cc D n f = (AGraphs SIG Sd).comp A B D g m` by
    (qpat_assum `is_pushout _ (A,B,Cc,D) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> ASM_REWRITE_TAC []) >>
  `b IN (AGraphs SIG Sd).hom B' B /\
   (AGraphs SIG Sd).comp A' B' B b m' = (AGraphs SIG Sd).comp A' A B m a` by
    (qpat_assum `is_pullback _ (A',B',A,B) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >> ASM_REWRITE_TAC []) >>
  qspecl_then [`SIG`,`Sd`,`A'`,`B'`,`Cc'`,`D'`,`m'`,`f'`,`n'`,`g'`] mp_tac
    fagt_4_11_c10_aux_31 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,
               `A'`,`B'`,`Cc'`,`D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`n'`,`g'`] mp_tac
    fagt_4_11_c10_aux_34 >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A'`,`Cc'`,`A`,`Cc`,`f`,`c`,`f'`,`a`] mp_tac
    fagt_4_11_c10_aux_25 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  irule fagt_4_11_c10_aux_57 >> ASM_REWRITE_TAC [] >>
  rpt (qpat_x_assum `is_M_attr_mor _ _ _ _ _`
         (strip_assume_tac o MATCH_MP fagt_8_12_aux_vd)) >>
  rpt (qpat_x_assum `(AGraphs SIG Sd).comp _ _ _ _ _ = _`
         (strip_assume_tac o MATCH_MP fagt_4_11_c10_aux_24)) >>
  qspecl_then [`SIG`,`Sd`,`B`,`D`,`g`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`D'`,`D`,`d`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`B'`,`D'`,`g'`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`B'`,`B`,`b`] mp_tac fagt_4_11_c10_aux_23 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  conj_tac
  >- (gen_tac >>
      qspecl_then [`(SND A).carrier s`,`(SND B).carrier s`,`(SND Cc).carrier s`,`(SND D).carrier s`,`SND m s`,`SND f s`,`SND n s`,`SND g s`,
       `(SND A').carrier s`,`(SND B').carrier s`,`(SND Cc').carrier s`,`(SND D').carrier s`,`SND a s`,`SND b s`,`SND c s`,`SND d s`,`SND m' s`,`SND f' s`,`SND n' s`,`SND g' s`] mp_tac fagt_4_11_c10_aux_56 >>
      impl_tac >- ASM_REWRITE_TAC [] >> REWRITE_TAC [])
  >> qspecl_then [`(FST A).VD`,`(FST B).VD`,`(FST Cc).VD`,`(FST D).VD`,`(FST m).fVD`,`(FST f).fVD`,`(FST n).fVD`,`(FST g).fVD`,
       `(FST A').VD`,`(FST B').VD`,`(FST Cc').VD`,`(FST D').VD`,`(FST a).fVD`,`(FST b).fVD`,`(FST c).fVD`,`(FST d).fVD`,`(FST m').fVD`,`(FST f').fVD`,`(FST n').fVD`,`(FST g').fVD`] mp_tac fagt_4_11_c10_aux_56 >>
  impl_tac >- ASM_REWRITE_TAC [] >> REWRITE_TAC []
QED

(* aux for 4.11-c10: the claim for the first leg in M *)
Theorem fagt_4_11_c10_aux_59:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) A B Cc D m f g n.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (m,f) (n,g) /\
    m IN agraphs_atg_M SIG Sd zc TG ==>
    is_van_kampen_square (AGraphs_ATG SIG Sd zc TG) A B Cc D m f g n
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_16_aux_10, atg_M_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `?AG0 t0. A = (AG0,t0)` by metis_tac[pairTheory.pair_CASES] >>
  `?AG1 t1. B = (AG1,t1)` by metis_tac[pairTheory.pair_CASES] >>
  `?AG2 t2. Cc = (AG2,t2)` by metis_tac[pairTheory.pair_CASES] >>
  `?AG3 t3. D = (AG3,t3)` by metis_tac[pairTheory.pair_CASES] >>
  gvs[] >>
  `m IN (AGraphs_ATG SIG Sd zc TG).hom (AG0,t0) (AG1,t1) /\
   f IN (AGraphs_ATG SIG Sd zc TG).hom (AG0,t0) (AG2,t2) /\
   n IN (AGraphs_ATG SIG Sd zc TG).hom (AG2,t2) (AG3,t3) /\
   g IN (AGraphs_ATG SIG Sd zc TG).hom (AG1,t1) (AG3,t3)` by
    (qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> ASM_REWRITE_TAC []) >>
  gvs[fagt_4_11_c8_aux_hom, fagt_8_16_aux_10, fagt_4_11_c8_aux_memM] >>
  rename1 `is_M_typed_mor SIG Sd zc TG AG0 t0 AG1 t1 mm` >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 ff` >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG AG2 t2 AG3 t3 nn` >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG3 t3 gg` >>
  `is_pushout (AGraphs SIG Sd) (AG0,AG1,AG2,AG3) (mm,ff) (nn,gg)` by
    (irule fagt_4_11_c10_aux_28 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `is_M_attr_mor SIG Sd AG0 AG1 mm` by fs[fagt_8_10_typed_def] >>
  REWRITE_TAC [fagt_4_1_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  `?P0 p0. A' = (P0,p0)` by metis_tac[pairTheory.pair_CASES] >>
  `?P1 p1. B' = (P1,p1)` by metis_tac[pairTheory.pair_CASES] >>
  `?P2 p2. Cc' = (P2,p2)` by metis_tac[pairTheory.pair_CASES] >>
  `?P3 p3. D' = (P3,p3)` by metis_tac[pairTheory.pair_CASES] >>
  gvs[fagt_4_11_c8_aux_hom, fagt_4_11_c8_aux_comp] >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG P0 p0 AG0 t0 a` >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG P1 p1 AG1 t1 b` >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG P2 p2 AG2 t2 c` >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG P3 p3 AG3 t3 d` >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG P0 p0 P1 p1 m'` >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG P0 p0 P2 p2 f'` >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG P1 p1 P3 p3 g'` >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG P2 p2 P3 p3 n'` >>
  rpt (qpat_x_assum `is_pullback (AGraphs_ATG SIG Sd zc TG) _ _ _`
         (assume_tac o MATCH_MP fagt_4_11_c10_aux_35)) >>
  `d IN (AGraphs SIG Sd).hom P3 AG3 /\ g' IN (AGraphs SIG Sd).hom P1 P3 /\
   n' IN (AGraphs SIG Sd).hom P2 P3` by fs[fagt_8_7_mor_def] >>
  `is_M_attr_mor SIG Sd P0 P1 m'` by
    (irule fagt_4_11_c10_aux_43 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  eq_tac
  >- (strip_tac >>
      `is_pushout (AGraphs SIG Sd) (P0,P1,P2,P3) (m',f') (n',g')` by
        (irule fagt_4_11_c10_aux_28 >> ASM_REWRITE_TAC [fagt_8_10_typed_def] >>
         metis_tac[]) >>
      conj_tac >> irule fagt_4_11_c10_aux_36 >> ASM_REWRITE_TAC []
      >- (qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`AG3`,`mm`,`ff`,`nn`,`gg`,
       `P0`,`P1`,`P2`,`P3`,`a`,`b`,`c`,`d`,`m'`,`f'`,`n'`,`g'`] mp_tac fagt_4_11_c10_aux_47 >>
          impl_tac >- ASM_REWRITE_TAC [] >> REWRITE_TAC [])
      >> qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`AG3`,`mm`,`ff`,`nn`,`gg`,
       `P0`,`P1`,`P2`,`P3`,`a`,`b`,`c`,`d`,`m'`,`f'`,`n'`,`g'`] mp_tac fagt_4_11_c10_aux_58 >>
      impl_tac >- ASM_REWRITE_TAC [] >> REWRITE_TAC []) >>
  strip_tac >>
  rpt (qpat_x_assum `is_pullback (AGraphs_ATG SIG Sd zc TG) _ _ _`
         (assume_tac o MATCH_MP fagt_4_11_c10_aux_35)) >>
  irule fagt_4_11_c10_aux_37 >> ASM_REWRITE_TAC [] >>
  qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`AG3`,`mm`,`ff`,`nn`,`gg`,
       `P0`,`P1`,`P2`,`P3`,`a`,`b`,`c`,`d`,`m'`,`f'`,`n'`,`g'`] mp_tac fagt_4_11_c10_aux_45 >>
  impl_tac >- ASM_REWRITE_TAC [] >> REWRITE_TAC []
QED

(* aux for 4.11-c10: a VK square with the legs swapped *)
Theorem fagt_4_11_c10_aux_60:
  !(C : ('o,'m) cat) A B Cc D m f g n.
    is_category C /\ is_van_kampen_square C A B Cc D m f g n ==>
    is_van_kampen_square C A Cc B D f m n g
Proof
  rpt gen_tac >> strip_tac >> pop_assum mp_tac >>
  rw[fagt_4_1_def] >> metis_tac[fagt_4_26_c1]
QED

(* Claim 4.11-c10 p87 l31 | deps: Def 4.9, Def 4.1, Def 8.10, Fact 8.12, Fact 8.14, Fact 8.16, Claim 4.11-c9, Fact 4.2 | proof: own *)
Theorem fagt_4_11_c10:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph).
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) ==>
    !A B Cc D m f g n.
      is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (m,f) (n,g) /\
      (m IN agraphs_atg_M SIG Sd zc TG \/ f IN agraphs_atg_M SIG Sd zc TG) ==>
      is_van_kampen_square (AGraphs_ATG SIG Sd zc TG) A B Cc D m f g n
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (irule fagt_4_11_c10_aux_59 >> ASM_REWRITE_TAC []) >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by
    (irule fagt_4_11_c9_aux_cat >>
     qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> metis_tac[]) >>
  irule fagt_4_11_c10_aux_60 >> ASM_REWRITE_TAC [] >>
  irule fagt_4_11_c10_aux_59 >> ASM_REWRITE_TAC [] >>
  metis_tac[fagt_4_26_c1]
QED
