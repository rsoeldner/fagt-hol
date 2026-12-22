Theory agraph8_14

Ancestors agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_11c1
  agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1
  catA_23 catA_1b catA_1 catA_3 graph2_2b graph2_2
  algB_11 algB_9 algB_8 algB_7 algB_1 pred_set pair list

(* aux for 8.14: the componentwise construction a), b), d) of G0, f_G, g_G *)
Definition epb_def:
  epb (G1 : ('eea,'eg,'ena,'vd,'vg) egraph)
      (G2 : ('eea,'eg,'ena,'vd,'vg) egraph)
      (G3 : ('eea,'eg,'ena,'vd,'vg) egraph)
      (f' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor)
      (g' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor)
      (G0 : ('eea,'eg,'ena,'vd,'vg) egraph)
      (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor)
      (g : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor) <=>
    is_pullback Sets (G0.VG, G1.VG, G2.VG, G3.VG) (f'.fVG, g'.fVG) (f.fVG, g.fVG) /\
    is_pullback Sets (G0.EG, G1.EG, G2.EG, G3.EG) (f'.fEG, g'.fEG) (f.fEG, g.fEG) /\
    is_pullback Sets (G0.ENA, G1.ENA, G2.ENA, G3.ENA) (f'.fENA, g'.fENA) (f.fENA, g.fENA) /\
    is_pullback Sets (G0.EEA, G1.EEA, G2.EEA, G3.EEA) (f'.fEEA, g'.fEEA) (f.fEEA, g.fEEA) /\
    G0.VD = G1.VD /\
    f.fVD = (\v. if v IN G1.VD then v else ARB) /\
    g.fVD = (\v. if v IN G1.VD then set_inv G2.VD G3.VD f'.fVD (g'.fVD v) else ARB) /\
    (!e. e IN G0.EG ==>
         G0.sourceG e IN G0.VG /\
         f.fVG (G0.sourceG e) = G1.sourceG (f.fEG e) /\
         g.fVG (G0.sourceG e) = G2.sourceG (g.fEG e)) /\
    (!e. e IN G0.EG ==>
         G0.targetG e IN G0.VG /\
         f.fVG (G0.targetG e) = G1.targetG (f.fEG e) /\
         g.fVG (G0.targetG e) = G2.targetG (g.fEG e)) /\
    (!e. e IN G0.ENA ==>
         G0.sourceNA e IN G0.VG /\
         f.fVG (G0.sourceNA e) = G1.sourceNA (f.fENA e) /\
         g.fVG (G0.sourceNA e) = G2.sourceNA (g.fENA e)) /\
    (!e. e IN G0.ENA ==>
         G0.targetNA e IN G0.VD /\
         f.fVD (G0.targetNA e) = G1.targetNA (f.fENA e) /\
         g.fVD (G0.targetNA e) = G2.targetNA (g.fENA e)) /\
    (!e. e IN G0.EEA ==>
         G0.sourceEA e IN G0.EG /\
         f.fEG (G0.sourceEA e) = G1.sourceEA (f.fEEA e) /\
         g.fEG (G0.sourceEA e) = G2.sourceEA (g.fEEA e)) /\
    (!e. e IN G0.EEA ==>
         G0.targetEA e IN G0.VD /\
         f.fVD (G0.targetEA e) = G1.targetEA (f.fEEA e) /\
         g.fVD (G0.targetEA e) = G2.targetEA (g.fEEA e))
End

(* aux for 8.14: the construction a)-d) of AG0, f, g *)
Definition apb_def:
  apb (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (AG2 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (AG3 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (f' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (g' : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
      (g : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) <=>
    epb (FST AG1) (FST AG2) (FST AG3) (FST f') (FST g') (FST AG0) (FST f) (FST g) /\
    SND AG0 = SND AG1 /\
    SND f = (\s x. if x IN (SND AG1).carrier s then x else ARB) /\
    SND g = (\s x. if x IN (SND AG1).carrier s
                   then alg_inv (SND AG2) (SND AG3) (SND f') s (SND g' s x) else ARB)
End

(* aux for 8.14: pullbacks of sets, elementwise *)
Theorem fagt_8_14_aux_spb:
  !(A : 'a set) (B : 'a set) (C : 'a set) (D : 'a set) f g f' g'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') <=>
    f IN Sets.hom C D /\ g IN Sets.hom B D /\
    (!a. a IN A ==> f' a IN B) /\ (!a. a NOTIN A ==> f' a = ARB) /\
    (!a. a IN A ==> g' a IN C) /\ (!a. a NOTIN A ==> g' a = ARB) /\
    (!a. a IN A ==> g (f' a) = f (g' a)) /\
    (!b c. b IN B /\ c IN C /\ g b = f c ==> ?a. a IN A /\ f' a = b /\ g' a = c) /\
    (!a a'. a IN A /\ a' IN A /\ f' a = f' a' /\ g' a = g' a' ==> a = a')
Proof
  rpt gen_tac >> eq_tac
  >- (strip_tac >>
      qpat_x_assum `is_pullback Sets (A,B,C,D) (f,g) (f',g')`
        (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [fagt_A_22_def] th)) >>
      `!a. a IN A ==> g (f' a) = f (g' a)` by
        (rpt strip_tac >> fs[Sets_def, FUN_EQ_THM] >> metis_tac[]) >>
      `(is_pullback Sets (A,B,C,D) (f,g) (f',g') <=>
        !b c. b IN B /\ c IN C /\ g b = f c ==> ?!a. a IN A /\ f' a = b /\ g' a = c)` by
        (mp_tac pb_sets_sq >>
         impl_tac >- (rpt conj_tac >> metis_tac[]) >>
         simp[]) >>
      `!b c. b IN B /\ c IN C /\ g b = f c ==> ?!a. a IN A /\ f' a = b /\ g' a = c` by
        metis_tac[] >>
      `pb_props A B C D f g f' g'` by metis_tac[pb_sets_props] >>
      fs[pb_props_def] >>
      `(!a. a IN A ==> f' a IN B) /\ (!a. a NOTIN A ==> f' a = ARB) /\
       (!a. a IN A ==> g' a IN C) /\ (!a. a NOTIN A ==> g' a = ARB)` by
        (qpat_x_assum `f' IN Sets.hom A B`
           (strip_assume_tac o SIMP_RULE (srw_ss()) [Sets_def]) >>
         qpat_x_assum `g' IN Sets.hom A C`
           (strip_assume_tac o SIMP_RULE (srw_ss()) [Sets_def]) >>
         metis_tac[]) >>
      rpt conj_tac
      >- metis_tac[]
      >- metis_tac[]
      >- metis_tac[]
      >- metis_tac[]
      >- (rpt strip_tac >>
          qpat_x_assum `∀b c. b ∈ B ∧ c ∈ C ∧ g b = f c ⇒ ∃!a. a ∈ A ∧ f' a = b ∧ g' a = c`
            (fn th => qspecl_then [`b:'a`, `c:'a`] assume_tac th) >>
          `∃!a. a ∈ A ∧ f' a = b ∧ g' a = c` by metis_tac[] >>
          qpat_x_assum `∃!a. a ∈ A ∧ f' a = b ∧ g' a = c`
            (strip_assume_tac o REWRITE_RULE [EXISTS_UNIQUE_THM]) >>
          metis_tac[]))
  >> strip_tac >>
  `f' IN Sets.hom A B /\ g' IN Sets.hom A C` by simp[Sets_def] >>
  `!b c. b IN B /\ c IN C /\ g b = f c ==> ?!a. a IN A /\ f' a = b /\ g' a = c` by
    (rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `(is_pullback Sets (A,B,C,D) (f,g) (f',g') <=>
    !b c. b IN B /\ c IN C /\ g b = f c ==> ?!a. a IN A /\ f' a = b /\ g' a = c)` by
    (mp_tac pb_sets_sq >>
     impl_tac >- (rpt conj_tac >> metis_tac[]) >> simp[]) >>
  metis_tac[]
QED

(* aux for 8.14: the pullback of sets along an injection exists *)
Theorem fagt_8_14_aux_spbex:
  !(B : 'a set) (C : 'a set) (D : 'a set) f g.
    INJ f C D /\ f IN Sets.hom C D /\ g IN Sets.hom B D ==>
    ?A f' g'. is_pullback Sets (A,B,C,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  qexistsl_tac [`{b | b IN B /\ ?c. c IN C /\ f c = g b}`,
    `\b. if b IN B /\ (?c. c IN C /\ f c = g b) then b else ARB`,
    `\b. if b IN B /\ (?c. c IN C /\ f c = g b) then @c. c IN C /\ f c = g b else ARB`] >>
  `!b. b IN B /\ (?c. c IN C /\ f c = g b) ==>
       (@c. c IN C /\ f c = g b) IN C /\ f (@c. c IN C /\ f c = g b) = g b` by
    (rpt gen_tac >> strip_tac >> SELECT_ELIM_TAC >> metis_tac[]) >>
  simp[fagt_8_14_aux_spb] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- (qexists_tac `b` >>
      rpt conj_tac
      >- metis_tac[]
      >- (qexists_tac `c` >> metis_tac[])
      >- (Cases_on `b IN B /\ (?c. c IN C /\ f c = g b)`
          >- simp[]
          >- metis_tac[])
      >- (Cases_on `b IN B /\ (?c. c IN C /\ f c = g b)`
          >- (simp[] >>
              `(@c. c IN C /\ f c = g b) IN C /\
               f (@c. c IN C /\ f c = g b) = g b` by metis_tac[] >>
              fs[INJ_DEF] >> metis_tac[])
          >- metis_tac[]))
  >> metis_tac[]
QED

(* aux for 8.14: mediating map into a pullback of sets *)
Theorem fagt_8_14_aux_smed:
  !(A : 'a set) (B : 'a set) (C : 'a set) (D : 'a set) f g f' g' (X : 'a set) h k.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') /\
    (!z. z IN X ==> h z IN B) /\ (!z. z IN X ==> k z IN C) /\
    (!z. z IN X ==> f (k z) = g (h z)) ==>
    ?x. (!z. z IN X ==> x z IN A) /\ (!z. z NOTIN X ==> x z = ARB) /\
        (!z. z IN X ==> f' (x z) = h z) /\ (!z. z IN X ==> g' (x z) = k z)
Proof
  rw[fagt_8_14_aux_spb] >>
  qexists_tac `\z. if z IN X then @a. a IN A /\ f' a = h z /\ g' a = k z else ARB` >>
  `!z. z IN X ==> ?a. a IN A /\ f' a = h z /\ g' a = k z` by metis_tac[] >>
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> BETA_TAC >> Cases_on `z IN X`
      >- (SELECT_ELIM_TAC >> metis_tac[])
      >- metis_tac[])
  >- (rpt gen_tac >> strip_tac >> BETA_TAC >> Cases_on `z IN X`
      >- metis_tac[]
      >- simp[])
  >- (rpt gen_tac >> strip_tac >> BETA_TAC >> Cases_on `z IN X`
      >- (SELECT_ELIM_TAC >> metis_tac[])
      >- metis_tac[])
  >- (rpt gen_tac >> strip_tac >> BETA_TAC >> Cases_on `z IN X`
      >- (SELECT_ELIM_TAC >> metis_tac[])
      >- metis_tac[])
QED

(* aux for 8.14: a structure map into a pullback of sets *)
Theorem fagt_8_14_aux_sst:
  !(A : 'a set) (B : 'a set) (C : 'a set) (D : 'a set) f g f' g' (X : 'e set) h k.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') /\
    (!z. z IN X ==> h z IN B /\ k z IN C /\ f (k z) = g (h z)) ==>
    ?x. !z. z IN X ==> x z IN A /\ f' (x z) = h z /\ g' (x z) = k z
Proof
  rw[fagt_8_14_aux_spb] >>
  qexists_tac `\z. @a. a IN A /\ f' a = h z /\ g' a = k z` >>
  `!z. z IN X ==> ?a. a IN A /\ f' a = h z /\ g' a = k z` by metis_tac[] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> rpt conj_tac
  >- (SELECT_ELIM_TAC >> metis_tac[])
  >- (SELECT_ELIM_TAC >> metis_tac[])
  >- (SELECT_ELIM_TAC >> metis_tac[])
QED

(* aux for 8.14: the construction a)-d) exists *)
Theorem fagt_8_14_aux_ex:
  !(SIG : ('o,'s) alg_sig) Sd (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     AG2 AG3 f' g'.
     is_M_attr_mor SIG Sd AG2 AG3 f' /\
     g' IN (AGraphs SIG Sd).hom AG1 AG3 ==> 
     ?AG0 f g. apb AG1 AG2 AG3 f' g' AG0 f g
Proof
  rpt gen_tac >> strip_tac >>
  `f' IN (AGraphs SIG Sd).hom AG2 AG3 /\
   INJ (FST f').fVG (FST AG2).VG (FST AG3).VG /\
   INJ (FST f').fEG (FST AG2).EG (FST AG3).EG /\
   INJ (FST f').fENA (FST AG2).ENA (FST AG3).ENA /\
   INJ (FST f').fEEA (FST AG2).EEA (FST AG3).EEA /\
   (!s. s IN SIG.sorts ==> BIJ ((SND f') s) ((SND AG2).carrier s) ((SND AG3).carrier s))` by
    fs[fagt_8_10_def] >>
  `is_attr_gmor SIG Sd (FST AG1) (SND AG1) (FST AG3) (SND AG3) (FST g') (SND g') /\
   is_attr_gmor SIG Sd (FST AG2) (SND AG2) (FST AG3) (SND AG3) (FST f') (SND f')` by
    fs[fagt_8_6_def] >>
  qpat_assum `is_attr_gmor SIG Sd (FST AG1) (SND AG1) (FST AG3) (SND AG3) (FST g') (SND g')`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_assum `is_attr_gmor SIG Sd (FST AG2) (SND AG2) (FST AG3) (SND AG3) (FST f') (SND f')`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_assum `is_egmor (FST AG1) (FST AG3) (FST g')`
    (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_assum `is_egmor (FST AG2) (FST AG3) (FST f')`
    (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `wf_egraph (FST AG1) /\ wf_egraph (FST AG2) /\ wf_egraph (FST AG3)` by
    fs[fagt_8_4_def] >>
  qpat_assum `wf_egraph (FST AG1)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_assum `wf_egraph (FST AG2)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_assum `wf_egraph (FST AG3)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  `BIJ (FST f').fVD (FST AG2).VD (FST AG3).VD` by
    metis_tac[fagt_8_12_aux_vd] >>
  `(!y. y IN (FST AG3).VD ==>
       set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD y IN (FST AG2).VD /\
       (FST f').fVD (set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD y) = y) /\
   (!x. x IN (FST AG2).VD ==>
       set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST f').fVD x) = x)` by
    metis_tac[fagt_8_12_aux_setinv] >>
  `(FST f').fVG IN Sets.hom (FST AG2).VG (FST AG3).VG /\
   (FST f').fEG IN Sets.hom (FST AG2).EG (FST AG3).EG /\
   (FST f').fENA IN Sets.hom (FST AG2).ENA (FST AG3).ENA /\
   (FST f').fEEA IN Sets.hom (FST AG2).EEA (FST AG3).EEA /\
   (FST g').fVG IN Sets.hom (FST AG1).VG (FST AG3).VG /\
   (FST g').fEG IN Sets.hom (FST AG1).EG (FST AG3).EG /\
   (FST g').fENA IN Sets.hom (FST AG1).ENA (FST AG3).ENA /\
   (FST g').fEEA IN Sets.hom (FST AG1).EEA (FST AG3).EEA` by
    fs[Sets_def] >>
  `?AV pVG1 pVG2.
      is_pullback Sets (AV, (FST AG1).VG, (FST AG2).VG, (FST AG3).VG)
        ((FST f').fVG, (FST g').fVG) (pVG1, pVG2)` by
    metis_tac[fagt_8_14_aux_spbex] >>
  `?AE pEG1 pEG2.
      is_pullback Sets (AE, (FST AG1).EG, (FST AG2).EG, (FST AG3).EG)
        ((FST f').fEG, (FST g').fEG) (pEG1, pEG2)` by
    metis_tac[fagt_8_14_aux_spbex] >>
  `?AN pEN1 pEN2.
      is_pullback Sets (AN, (FST AG1).ENA, (FST AG2).ENA, (FST AG3).ENA)
        ((FST f').fENA, (FST g').fENA) (pEN1, pEN2)` by
    metis_tac[fagt_8_14_aux_spbex] >>
  `?AA pEA1 pEA2.
      is_pullback Sets (AA, (FST AG1).EEA, (FST AG2).EEA, (FST AG3).EEA)
        ((FST f').fEEA, (FST g').fEEA) (pEA1, pEA2)` by
    metis_tac[fagt_8_14_aux_spbex] >>
  qpat_assum `is_pullback Sets (AV,_,_,_) _ _`
    (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [fagt_8_14_aux_spb] th)) >>
  qpat_assum `is_pullback Sets (AE,_,_,_) _ _`
    (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [fagt_8_14_aux_spb] th)) >>
  qpat_assum `is_pullback Sets (AN,_,_,_) _ _`
    (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [fagt_8_14_aux_spb] th)) >>
  qpat_assum `is_pullback Sets (AA,_,_,_) _ _`
    (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [fagt_8_14_aux_spb] th)) >>
  `!e. e IN AE ==> pEG1 e IN (FST AG1).EG /\ pEG2 e IN (FST AG2).EG` by metis_tac[] >>
  `!e. e IN AN ==> pEN1 e IN (FST AG1).ENA /\ pEN2 e IN (FST AG2).ENA` by metis_tac[] >>
  `!e. e IN AA ==> pEA1 e IN (FST AG1).EEA /\ pEA2 e IN (FST AG2).EEA` by metis_tac[] >>
  `!e. e IN AE ==> (FST g').fEG (pEG1 e) = (FST f').fEG (pEG2 e)` by metis_tac[] >>
  `!e. e IN AN ==> (FST g').fENA (pEN1 e) = (FST f').fENA (pEN2 e)` by metis_tac[] >>
  `!e. e IN AA ==> (FST g').fEEA (pEA1 e) = (FST f').fEEA (pEA2 e)` by metis_tac[] >>
  `!e. e IN AE ==> (FST f').fVG ((FST AG2).sourceG (pEG2 e)) =
                    (FST g').fVG ((FST AG1).sourceG (pEG1 e))` by
    (rpt strip_tac >>
     `pEG1 e IN (FST AG1).EG /\ pEG2 e IN (FST AG2).EG` by metis_tac[] >>
     `(FST g').fEG (pEG1 e) = (FST f').fEG (pEG2 e)` by metis_tac[] >>
     `(FST g').fVG ((FST AG1).sourceG (pEG1 e)) =
      (FST AG3).sourceG ((FST g').fEG (pEG1 e))` by metis_tac[] >>
     `(FST f').fVG ((FST AG2).sourceG (pEG2 e)) =
      (FST AG3).sourceG ((FST f').fEG (pEG2 e))` by metis_tac[] >>
     metis_tac[]) >>
  `!e. e IN AE ==> (FST f').fVG ((FST AG2).targetG (pEG2 e)) =
                    (FST g').fVG ((FST AG1).targetG (pEG1 e))` by
    (rpt strip_tac >>
     `pEG1 e IN (FST AG1).EG /\ pEG2 e IN (FST AG2).EG` by metis_tac[] >>
     `(FST g').fEG (pEG1 e) = (FST f').fEG (pEG2 e)` by metis_tac[] >>
     `(FST g').fVG ((FST AG1).targetG (pEG1 e)) =
      (FST AG3).targetG ((FST g').fEG (pEG1 e))` by metis_tac[] >>
     `(FST f').fVG ((FST AG2).targetG (pEG2 e)) =
      (FST AG3).targetG ((FST f').fEG (pEG2 e))` by metis_tac[] >>
     metis_tac[]) >>
  `!e. e IN AN ==> (FST f').fVG ((FST AG2).sourceNA (pEN2 e)) =
                    (FST g').fVG ((FST AG1).sourceNA (pEN1 e))` by
    (rpt strip_tac >>
     `pEN1 e IN (FST AG1).ENA /\ pEN2 e IN (FST AG2).ENA` by metis_tac[] >>
     `(FST g').fENA (pEN1 e) = (FST f').fENA (pEN2 e)` by metis_tac[] >>
     `(FST g').fVG ((FST AG1).sourceNA (pEN1 e)) =
      (FST AG3).sourceNA ((FST g').fENA (pEN1 e))` by metis_tac[] >>
     `(FST f').fVG ((FST AG2).sourceNA (pEN2 e)) =
      (FST AG3).sourceNA ((FST f').fENA (pEN2 e))` by metis_tac[] >>
     metis_tac[]) >>
  `!e. e IN AA ==> (FST f').fEG ((FST AG2).sourceEA (pEA2 e)) =
                    (FST g').fEG ((FST AG1).sourceEA (pEA1 e))` by
    (rpt strip_tac >>
     `pEA1 e IN (FST AG1).EEA /\ pEA2 e IN (FST AG2).EEA` by metis_tac[] >>
     `(FST g').fEEA (pEA1 e) = (FST f').fEEA (pEA2 e)` by metis_tac[] >>
     `(FST g').fEG ((FST AG1).sourceEA (pEA1 e)) =
      (FST AG3).sourceEA ((FST g').fEEA (pEA1 e))` by metis_tac[] >>
     `(FST f').fEG ((FST AG2).sourceEA (pEA2 e)) =
      (FST AG3).sourceEA ((FST f').fEEA (pEA2 e))` by metis_tac[] >>
     metis_tac[]) >>
  `?xSG. !e. e IN AE ==> xSG e IN AV /\
      pVG1 (xSG e) = (FST AG1).sourceG (pEG1 e) /\
      pVG2 (xSG e) = (FST AG2).sourceG (pEG2 e)` by
    (qspecl_then [`AV`,`(FST AG1).VG`,`(FST AG2).VG`,`(FST AG3).VG`,
        `(FST f').fVG`,`(FST g').fVG`,`pVG1`,`pVG2`,`AE`,
        `\e. (FST AG1).sourceG (pEG1 e)`,
        `\e. (FST AG2).sourceG (pEG2 e)`] mp_tac fagt_8_14_aux_sst >>
     impl_tac >- (
       conj_tac
       >- (qpat_assum `is_pullback Sets (AV,(FST AG1).VG,(FST AG2).VG,(FST AG3).VG) ((FST f').fVG,(FST g').fVG) (pVG1,pVG2)`
             (fn th => ACCEPT_TAC th))
       >- (rpt strip_tac >> rpt conj_tac >> metis_tac[])) >>
     disch_then (qx_choose_then `xSG` (fn th => assume_tac (SIMP_RULE bool_ss [] th))) >>
     qexists_tac `xSG` >> pop_assum ACCEPT_TAC) >>
  `?xTG. !e. e IN AE ==> xTG e IN AV /\
      pVG1 (xTG e) = (FST AG1).targetG (pEG1 e) /\
      pVG2 (xTG e) = (FST AG2).targetG (pEG2 e)` by
    (qspecl_then [`AV`,`(FST AG1).VG`,`(FST AG2).VG`,`(FST AG3).VG`,
        `(FST f').fVG`,`(FST g').fVG`,`pVG1`,`pVG2`,`AE`,
        `\e. (FST AG1).targetG (pEG1 e)`,
        `\e. (FST AG2).targetG (pEG2 e)`] mp_tac fagt_8_14_aux_sst >>
     impl_tac >- (
       conj_tac
       >- (qpat_assum `is_pullback Sets (AV,(FST AG1).VG,(FST AG2).VG,(FST AG3).VG) ((FST f').fVG,(FST g').fVG) (pVG1,pVG2)`
             (fn th => ACCEPT_TAC th))
       >- (rpt strip_tac >> rpt conj_tac >> metis_tac[])) >>
     disch_then (qx_choose_then `xTG` (fn th => assume_tac (SIMP_RULE bool_ss [] th))) >>
     qexists_tac `xTG` >> pop_assum ACCEPT_TAC) >>
  `?xSN. !e. e IN AN ==> xSN e IN AV /\
      pVG1 (xSN e) = (FST AG1).sourceNA (pEN1 e) /\
      pVG2 (xSN e) = (FST AG2).sourceNA (pEN2 e)` by
    (qspecl_then [`AV`,`(FST AG1).VG`,`(FST AG2).VG`,`(FST AG3).VG`,
        `(FST f').fVG`,`(FST g').fVG`,`pVG1`,`pVG2`,`AN`,
        `\e. (FST AG1).sourceNA (pEN1 e)`,
        `\e. (FST AG2).sourceNA (pEN2 e)`] mp_tac fagt_8_14_aux_sst >>
     impl_tac >- (
       conj_tac
       >- (qpat_assum `is_pullback Sets (AV,(FST AG1).VG,(FST AG2).VG,(FST AG3).VG) ((FST f').fVG,(FST g').fVG) (pVG1,pVG2)`
             (fn th => ACCEPT_TAC th))
       >- (rpt strip_tac >> rpt conj_tac >> metis_tac[])) >>
     disch_then (qx_choose_then `xSN` (fn th => assume_tac (SIMP_RULE bool_ss [] th))) >>
     qexists_tac `xSN` >> pop_assum ACCEPT_TAC) >>
  `?xSA. !e. e IN AA ==> xSA e IN AE /\
      pEG1 (xSA e) = (FST AG1).sourceEA (pEA1 e) /\
      pEG2 (xSA e) = (FST AG2).sourceEA (pEA2 e)` by
    (qspecl_then [`AE`,`(FST AG1).EG`,`(FST AG2).EG`,`(FST AG3).EG`,
        `(FST f').fEG`,`(FST g').fEG`,`pEG1`,`pEG2`,`AA`,
        `\e. (FST AG1).sourceEA (pEA1 e)`,
        `\e. (FST AG2).sourceEA (pEA2 e)`] mp_tac fagt_8_14_aux_sst >>
     impl_tac >- (
       conj_tac
       >- (qpat_assum `is_pullback Sets (AE,(FST AG1).EG,(FST AG2).EG,(FST AG3).EG) ((FST f').fEG,(FST g').fEG) (pEG1,pEG2)`
             (fn th => ACCEPT_TAC th))
       >- (rpt strip_tac >> rpt conj_tac >> metis_tac[])) >>
     disch_then (qx_choose_then `xSA` (fn th => assume_tac (SIMP_RULE bool_ss [] th))) >>
     qexists_tac `xSA` >> pop_assum ACCEPT_TAC) >>
  `!e. e IN AN ==> (FST g').fVD ((FST AG1).targetNA (pEN1 e)) =
                    (FST f').fVD ((FST AG2).targetNA (pEN2 e))` by
    (rpt strip_tac >>
     `pEN1 e IN (FST AG1).ENA /\ pEN2 e IN (FST AG2).ENA` by metis_tac[] >>
     `(FST g').fENA (pEN1 e) = (FST f').fENA (pEN2 e)` by metis_tac[] >>
     `(FST g').fVD ((FST AG1).targetNA (pEN1 e)) =
      (FST AG3).targetNA ((FST g').fENA (pEN1 e))` by metis_tac[] >>
     `(FST f').fVD ((FST AG2).targetNA (pEN2 e)) =
      (FST AG3).targetNA ((FST f').fENA (pEN2 e))` by metis_tac[] >>
     metis_tac[]) >>
  `!e. e IN AN ==> set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD
        ((FST g').fVD ((FST AG1).targetNA (pEN1 e))) =
      (FST AG2).targetNA (pEN2 e)` by
    (rpt strip_tac >>
     `pEN1 e IN (FST AG1).ENA /\ pEN2 e IN (FST AG2).ENA` by metis_tac[] >>
     `(FST AG2).targetNA (pEN2 e) IN (FST AG2).VD` by metis_tac[] >>
     `(FST g').fVD ((FST AG1).targetNA (pEN1 e)) =
      (FST f').fVD ((FST AG2).targetNA (pEN2 e))` by metis_tac[] >>
     metis_tac[]) >>
  `!e. e IN AA ==> (FST g').fVD ((FST AG1).targetEA (pEA1 e)) =
                    (FST f').fVD ((FST AG2).targetEA (pEA2 e))` by
    (rpt strip_tac >>
     `pEA1 e IN (FST AG1).EEA /\ pEA2 e IN (FST AG2).EEA` by metis_tac[] >>
     `(FST g').fEEA (pEA1 e) = (FST f').fEEA (pEA2 e)` by metis_tac[] >>
     `(FST g').fVD ((FST AG1).targetEA (pEA1 e)) =
      (FST AG3).targetEA ((FST g').fEEA (pEA1 e))` by metis_tac[] >>
     `(FST f').fVD ((FST AG2).targetEA (pEA2 e)) =
      (FST AG3).targetEA ((FST f').fEEA (pEA2 e))` by metis_tac[] >>
     metis_tac[]) >>
  `!e. e IN AA ==> set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD
        ((FST g').fVD ((FST AG1).targetEA (pEA1 e))) =
      (FST AG2).targetEA (pEA2 e)` by
    (rpt strip_tac >>
     `pEA1 e IN (FST AG1).EEA /\ pEA2 e IN (FST AG2).EEA` by metis_tac[] >>
     `(FST AG2).targetEA (pEA2 e) IN (FST AG2).VD` by metis_tac[] >>
     `(FST g').fVD ((FST AG1).targetEA (pEA1 e)) =
      (FST f').fVD ((FST AG2).targetEA (pEA2 e))` by metis_tac[] >>
     metis_tac[]) >>
  qexistsl_tac [`(<| VG := AV; EG := AE; VD := (FST AG1).VD; ENA := AN; EEA := AA;
        sourceG := xSG;
        targetG := xTG;
        sourceNA := xSN;
        targetNA := (\e. if e IN AN then (FST AG1).targetNA (pEN1 e) else ARB);
        sourceEA := xSA;
        targetEA := (\e. if e IN AA then (FST AG1).targetEA (pEA1 e) else ARB) |>, SND AG1)`,
    `(<| fVG := pVG1;
          fVD := (\v. if v IN (FST AG1).VD then v else ARB);
          fEG := pEG1;
          fENA := pEN1;
          fEEA := pEA1 |>, \s x. if x IN (SND AG1).carrier s then x else ARB)`,
    `(<| fVG := pVG2;
          fVD := (\v. if v IN (FST AG1).VD then
                   set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST g').fVD v)
                   else ARB);
          fEG := pEG2;
          fENA := pEN2;
          fEEA := pEA2 |>, \s x. if x IN (SND AG1).carrier s then
                   alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s x) else ARB)`] >>
  PURE_REWRITE_TAC [apb_def, epb_def] >> BETA_TAC >>
  rpt conj_tac
  >- (SIMP_TAC (srw_ss()) [] >>
      qpat_assum `is_pullback Sets (AV,(FST AG1).VG,(FST AG2).VG,(FST AG3).VG) ((FST f').fVG,(FST g').fVG) (pVG1,pVG2)`
        (fn th => ACCEPT_TAC th))
  >- (SIMP_TAC (srw_ss()) [] >>
      qpat_assum `is_pullback Sets (AE,(FST AG1).EG,(FST AG2).EG,(FST AG3).EG) ((FST f').fEG,(FST g').fEG) (pEG1,pEG2)`
        (fn th => ACCEPT_TAC th))
  >- (SIMP_TAC (srw_ss()) [] >>
      qpat_assum `is_pullback Sets (AN,(FST AG1).ENA,(FST AG2).ENA,(FST AG3).ENA) ((FST f').fENA,(FST g').fENA) (pEN1,pEN2)`
        (fn th => ACCEPT_TAC th))
  >- (SIMP_TAC (srw_ss()) [] >>
      qpat_assum `is_pullback Sets (AA,(FST AG1).EEA,(FST AG2).EEA,(FST AG3).EEA) ((FST f').fEEA,(FST g').fEEA) (pEA1,pEA2)`
        (fn th => ACCEPT_TAC th))
  >- (SIMP_TAC (srw_ss()) [])
  >- (SIMP_TAC (srw_ss()) [])
  >- (SIMP_TAC (srw_ss()) [])
  >- (SIMP_TAC (srw_ss()) [] >>
      qpat_assum `∀e. e ∈ AE ⇒ xSG e ∈ AV ∧ pVG1 (xSG e) = (FST AG1).sourceG (pEG1 e) ∧ pVG2 (xSG e) = (FST AG2).sourceG (pEG2 e)`
        (fn th => ACCEPT_TAC th))
  >- (SIMP_TAC (srw_ss()) [] >>
      qpat_assum `∀e. e ∈ AE ⇒ xTG e ∈ AV ∧ pVG1 (xTG e) = (FST AG1).targetG (pEG1 e) ∧ pVG2 (xTG e) = (FST AG2).targetG (pEG2 e)`
        (fn th => ACCEPT_TAC th))
  >- (SIMP_TAC (srw_ss()) [] >>
      qpat_assum `∀e. e ∈ AN ⇒ xSN e ∈ AV ∧ pVG1 (xSN e) = (FST AG1).sourceNA (pEN1 e) ∧ pVG2 (xSN e) = (FST AG2).sourceNA (pEN2 e)`
        (fn th => ACCEPT_TAC th))
  >- (SIMP_TAC (srw_ss()) [] >> rpt strip_tac >>
      qpat_assum `e IN AN` (fn th => SIMP_TAC (srw_ss()) [EQT_INTRO th]) >>
      rpt conj_tac
      >- metis_tac[]
      >- simp[]
      >- metis_tac[])
  >- (SIMP_TAC (srw_ss()) [] >>
      qpat_assum `∀e. e ∈ AA ⇒ xSA e ∈ AE ∧ pEG1 (xSA e) = (FST AG1).sourceEA (pEA1 e) ∧ pEG2 (xSA e) = (FST AG2).sourceEA (pEA2 e)`
        (fn th => ACCEPT_TAC th))
  >- (SIMP_TAC (srw_ss()) [] >> rpt strip_tac >>
      qpat_assum `e IN AA` (fn th => SIMP_TAC (srw_ss()) [EQT_INTRO th]) >>
      rpt conj_tac
      >- metis_tac[]
      >- simp[]
      >- metis_tac[])
  >- (SIMP_TAC (srw_ss()) [])
  >- (SIMP_TAC (srw_ss()) [])
  >- (SIMP_TAC (srw_ss()) [])
QED

(* aux for 8.14: set_inv maps into its source carrier *)
Theorem fagt_8_14_aux_setinv_mem:
  !A B f y. BIJ f A B /\ y IN B ==> set_inv A B f y IN A
Proof
  metis_tac[fagt_8_12_aux_setinv]
QED

(* aux for 8.14: g.fVD lands in the data carrier *)
Theorem fagt_8_14_aux_gvd_mem:
  !(SIG : ('o,'s) alg_sig) Sd (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     AG2 AG3 f' g' v.
     is_M_attr_mor SIG Sd AG2 AG3 f' /\
     g' IN (AGraphs SIG Sd).hom AG1 AG3 /\
     v IN (FST AG1).VD ==>
     set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST g').fVD v) IN (FST AG2).VD
Proof
  rpt strip_tac >>
  `is_attr_gmor SIG Sd (FST AG1) (SND AG1) (FST AG3) (SND AG3) (FST g') (SND g')` by
    fs[fagt_8_6_def] >>
  qpat_x_assum `is_attr_gmor SIG Sd (FST AG1) (SND AG1) (FST AG3) (SND AG3) (FST g') (SND g')`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_x_assum `is_egmor (FST AG1) (FST AG3) (FST g')`
    (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `BIJ (FST f').fVD (FST AG2).VD (FST AG3).VD` by
    metis_tac[fagt_8_12_aux_vd] >>
  `(FST g').fVD v IN (FST AG3).VD` by metis_tac[] >>
  metis_tac[fagt_8_14_aux_setinv_mem]
QED

(* aux for 8.14: a map is injective if its companion and composite are *)
Theorem fagt_8_14_aux_inj_diff:
  !(A : 'a set) (B : 'b set) (C : 'c set) (D : 'd set)
   (f : 'a -> 'b) (g : 'a -> 'c) (f' : 'c -> 'd) (g' : 'b -> 'd).
    (!x. x IN C ==> f' x IN D) /\
    (!x y. x IN C /\ y IN C /\ f' x = f' y ==> x = y) /\
    (!a. a IN A ==> f a IN B) /\
    (!a. a IN A ==> g a IN C) /\
    (!a. a IN A ==> g' (f a) = f' (g a)) /\
    (!a a'. a IN A /\ a' IN A /\ f a = f a' /\ g a = g a' ==> a = a')
    ==> INJ f A B
Proof
  rw[INJ_DEF] >> metis_tac[]
QED

(* aux for 8.14: the constructed object and projections are in AGraphs *)
Theorem fagt_8_14_aux_iss:
  !(SIG : ('o,'s) alg_sig) Sd (AG1 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     AG2 AG3 f' g' AG0 f g.
     is_M_attr_mor SIG Sd AG2 AG3 f' /\
     g' IN (AGraphs SIG Sd).hom AG1 AG3 /\
     apb AG1 AG2 AG3 f' g' AG0 f g ==>
     AG0 IN (AGraphs SIG Sd).obj /\
     f IN (AGraphs SIG Sd).hom AG0 AG1 /\
     g IN (AGraphs SIG Sd).hom AG0 AG2 /\
     (AGraphs SIG Sd).comp AG0 AG1 AG3 g' f =
       (AGraphs SIG Sd).comp AG0 AG2 AG3 f' g /\
     is_M_attr_mor SIG Sd AG0 AG1 f
Proof
  rpt gen_tac >> strip_tac >>
  `f' IN (AGraphs SIG Sd).hom AG2 AG3 /\
   INJ (FST f').fVG (FST AG2).VG (FST AG3).VG /\
   INJ (FST f').fEG (FST AG2).EG (FST AG3).EG /\
   INJ (FST f').fENA (FST AG2).ENA (FST AG3).ENA /\
   INJ (FST f').fEEA (FST AG2).EEA (FST AG3).EEA /\
   (!s. s IN SIG.sorts ==> BIJ ((SND f') s) ((SND AG2).carrier s) ((SND AG3).carrier s))` by
    fs[fagt_8_10_def] >>
  `is_attr_gmor SIG Sd (FST AG1) (SND AG1) (FST AG3) (SND AG3) (FST g') (SND g') /\
   is_attr_gmor SIG Sd (FST AG2) (SND AG2) (FST AG3) (SND AG3) (FST f') (SND f')` by
    fs[fagt_8_6_def] >>
  qpat_x_assum `is_attr_gmor SIG Sd (FST AG1) (SND AG1) (FST AG3) (SND AG3) (FST g') (SND g')`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_x_assum `is_attr_gmor SIG Sd (FST AG2) (SND AG2) (FST AG3) (SND AG3) (FST f') (SND f')`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_x_assum `apb _ _ _ _ _ _ _ _`
    (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [apb_def, epb_def] th)) >>
  qpat_x_assum `is_pullback Sets ((FST AG0).VG,(FST AG1).VG,(FST AG2).VG,(FST AG3).VG) ((FST f').fVG,(FST g').fVG) ((FST f).fVG,(FST g).fVG)`
    (strip_assume_tac o REWRITE_RULE [fagt_8_14_aux_spb]) >>
  qpat_x_assum `is_pullback Sets ((FST AG0).EG,(FST AG1).EG,(FST AG2).EG,(FST AG3).EG) ((FST f').fEG,(FST g').fEG) ((FST f).fEG,(FST g).fEG)`
    (strip_assume_tac o REWRITE_RULE [fagt_8_14_aux_spb]) >>
  qpat_x_assum `is_pullback Sets ((FST AG0).ENA,(FST AG1).ENA,(FST AG2).ENA,(FST AG3).ENA) ((FST f').fENA,(FST g').fENA) ((FST f).fENA,(FST g).fENA)`
    (strip_assume_tac o REWRITE_RULE [fagt_8_14_aux_spb]) >>
  qpat_x_assum `is_pullback Sets ((FST AG0).EEA,(FST AG1).EEA,(FST AG2).EEA,(FST AG3).EEA) ((FST f').fEEA,(FST g').fEEA) ((FST f).fEEA,(FST g).fEEA)`
    (strip_assume_tac o REWRITE_RULE [fagt_8_14_aux_spb]) >>
  qpat_x_assum `is_egmor (FST AG1) (FST AG3) (FST g')`
    (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_egmor (FST AG2) (FST AG3) (FST f')`
    (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `BIJ (FST f').fVD (FST AG2).VD (FST AG3).VD` by
    metis_tac[fagt_8_12_aux_vd] >>
  `(!y. y IN (FST AG3).VD ==>
       set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD y IN (FST AG2).VD /\
       (FST f').fVD (set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD y) = y) /\
   (!x. x IN (FST AG2).VD ==>
       set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST f').fVD x) = x)` by
    metis_tac[fagt_8_12_aux_setinv] >>
  `!e. e IN (FST AG0).EG ==>
      (FST f).fVG ((FST AG0).sourceG e) = (FST AG1).sourceG ((FST f).fEG e)` by
    (rpt strip_tac >>
     qpat_x_assum `!e. e IN (FST AG0).EG ==> (FST AG0).sourceG e IN (FST AG0).VG /\
        (FST f).fVG ((FST AG0).sourceG e) = (FST AG1).sourceG ((FST f).fEG e) /\
        (FST g).fVG ((FST AG0).sourceG e) = (FST AG2).sourceG ((FST g).fEG e)`
       (fn th => qspecl_then [`e`] mp_tac th) >>
     impl_tac >- (qpat_assum `e IN (FST AG0).EG` (fn th => ACCEPT_TAC th)) >>
     strip_tac >> ASM_REWRITE_TAC []) >>
  `!e. e IN (FST AG0).EG ==>
      (FST f).fVG ((FST AG0).targetG e) = (FST AG1).targetG ((FST f).fEG e)` by
    (rpt strip_tac >>
     qpat_x_assum `!e. e IN (FST AG0).EG ==> (FST AG0).targetG e IN (FST AG0).VG /\
        (FST f).fVG ((FST AG0).targetG e) = (FST AG1).targetG ((FST f).fEG e) /\
        (FST g).fVG ((FST AG0).targetG e) = (FST AG2).targetG ((FST g).fEG e)`
       (fn th => qspecl_then [`e`] mp_tac th) >>
     impl_tac >- (qpat_assum `e IN (FST AG0).EG` (fn th => ACCEPT_TAC th)) >>
     strip_tac >> ASM_REWRITE_TAC []) >>
  `!e. e IN (FST AG0).ENA ==>
      (FST f).fVG ((FST AG0).sourceNA e) = (FST AG1).sourceNA ((FST f).fENA e)` by
    (rpt strip_tac >>
     qpat_x_assum `!e. e IN (FST AG0).ENA ==> (FST AG0).sourceNA e IN (FST AG0).VG /\
        (FST f).fVG ((FST AG0).sourceNA e) = (FST AG1).sourceNA ((FST f).fENA e) /\
        (FST g).fVG ((FST AG0).sourceNA e) = (FST AG2).sourceNA ((FST g).fENA e)`
       (fn th => qspecl_then [`e`] mp_tac th) >>
     impl_tac >- (qpat_assum `e IN (FST AG0).ENA` (fn th => ACCEPT_TAC th)) >>
     strip_tac >> ASM_REWRITE_TAC []) >>
  `!e. e IN (FST AG0).ENA ==>
      (FST f).fVD ((FST AG0).targetNA e) = (FST AG1).targetNA ((FST f).fENA e)` by
    (rpt strip_tac >>
     qpat_x_assum `!e. e IN (FST AG0).ENA ==> (FST AG0).targetNA e IN (FST AG0).VD /\
        (FST f).fVD ((FST AG0).targetNA e) = (FST AG1).targetNA ((FST f).fENA e) /\
        (FST g).fVD ((FST AG0).targetNA e) = (FST AG2).targetNA ((FST g).fENA e)`
       (fn th => qspecl_then [`e`] mp_tac th) >>
     impl_tac >- (qpat_assum `e IN (FST AG0).ENA` (fn th => ACCEPT_TAC th)) >>
     strip_tac >> ASM_REWRITE_TAC []) >>
  `!e. e IN (FST AG0).EEA ==>
      (FST f).fEG ((FST AG0).sourceEA e) = (FST AG1).sourceEA ((FST f).fEEA e)` by
    (rpt strip_tac >>
     qpat_x_assum `!e. e IN (FST AG0).EEA ==> (FST AG0).sourceEA e IN (FST AG0).EG /\
        (FST f).fEG ((FST AG0).sourceEA e) = (FST AG1).sourceEA ((FST f).fEEA e) /\
        (FST g).fEG ((FST AG0).sourceEA e) = (FST AG2).sourceEA ((FST g).fEEA e)`
       (fn th => qspecl_then [`e`] mp_tac th) >>
     impl_tac >- (qpat_assum `e IN (FST AG0).EEA` (fn th => ACCEPT_TAC th)) >>
     strip_tac >> ASM_REWRITE_TAC []) >>
  `!e. e IN (FST AG0).EEA ==>
      (FST f).fVD ((FST AG0).targetEA e) = (FST AG1).targetEA ((FST f).fEEA e)` by
    (rpt strip_tac >>
     qpat_x_assum `!e. e IN (FST AG0).EEA ==> (FST AG0).targetEA e IN (FST AG0).VD /\
        (FST f).fVD ((FST AG0).targetEA e) = (FST AG1).targetEA ((FST f).fEEA e) /\
        (FST g).fVD ((FST AG0).targetEA e) = (FST AG2).targetEA ((FST g).fEEA e)`
       (fn th => qspecl_then [`e`] mp_tac th) >>
     impl_tac >- (qpat_assum `e IN (FST AG0).EEA` (fn th => ACCEPT_TAC th)) >>
     strip_tac >> ASM_REWRITE_TAC []) >>
  `!v. v IN (FST AG0).VD ==> (FST f).fVD v IN (FST AG1).VD` by
    (rpt strip_tac >>
     qpat_x_assum `(FST f).fVD = _` (fn th => REWRITE_TAC [th]) >>
     BETA_TAC >>
     `v IN (FST AG1).VD` by
       (qpat_x_assum `(FST AG0).VD = (FST AG1).VD` (fn th => REWRITE_TAC [GSYM th]) >>
        qpat_assum `v IN (FST AG0).VD` (fn th => ACCEPT_TAC th)) >>
     qpat_assum `v IN (FST AG1).VD` (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
     SIMP_TAC bool_ss []) >>
  `!v. v NOTIN (FST AG0).VD ==> (FST f).fVD v = ARB` by
    (rpt strip_tac >>
     qpat_x_assum `(FST f).fVD = _` (fn th => REWRITE_TAC [th]) >>
     BETA_TAC >>
     `v NOTIN (FST AG1).VD` by
       (qpat_x_assum `(FST AG0).VD = (FST AG1).VD` (fn th => REWRITE_TAC [GSYM th]) >>
        qpat_assum `v NOTIN (FST AG0).VD` (fn th => ACCEPT_TAC th)) >>
     qpat_assum `v NOTIN (FST AG1).VD` (fn th => SIMP_TAC bool_ss [EQF_INTRO th]) >>
     SIMP_TAC bool_ss []) >>
  `!v. v IN (FST AG0).VD ==> (FST g).fVD v IN (FST AG2).VD` by
    (rpt strip_tac >>
     qpat_x_assum `(FST g).fVD = _` (fn th => REWRITE_TAC [th]) >>
     BETA_TAC >>
     `v IN (FST AG1).VD` by
       (qpat_x_assum `(FST AG0).VD = (FST AG1).VD` (fn th => REWRITE_TAC [GSYM th]) >>
        qpat_assum `v IN (FST AG0).VD` (fn th => ACCEPT_TAC th)) >>
     qpat_assum `v IN (FST AG1).VD` (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
     qspecl_then [`SIG`, `Sd`, `AG1`, `AG2`, `AG3`, `f'`, `g'`, `v`]
       mp_tac fagt_8_14_aux_gvd_mem >>
     impl_tac
     >- (rpt conj_tac
         >- (qpat_assum `is_M_attr_mor SIG Sd AG2 AG3 f'` (fn th => ACCEPT_TAC th))
         >- (qpat_assum `g' IN (AGraphs SIG Sd).hom AG1 AG3` (fn th => ACCEPT_TAC th))
         >- (qpat_assum `v IN (FST AG1).VD` (fn th => ACCEPT_TAC th))) >>
     SIMP_TAC bool_ss []) >>
  `!v. v NOTIN (FST AG0).VD ==> (FST g).fVD v = ARB` by
    (rpt strip_tac >>
     qpat_x_assum `(FST g).fVD = _` (fn th => REWRITE_TAC [th]) >>
     BETA_TAC >>
     `v NOTIN (FST AG1).VD` by
       (qpat_x_assum `(FST AG0).VD = (FST AG1).VD` (fn th => REWRITE_TAC [GSYM th]) >>
        qpat_assum `v NOTIN (FST AG0).VD` (fn th => ACCEPT_TAC th)) >>
     qpat_assum `v NOTIN (FST AG1).VD` (fn th => SIMP_TAC bool_ss [EQF_INTRO th]) >>
     SIMP_TAC bool_ss []) >>
  `is_egmor (FST AG0) (FST AG1) (FST f)` by
    (rewrite_tac[fagt_8_1_egmor_def] >> rpt conj_tac >> rpt strip_tac >>
     res_tac >> ASM_REWRITE_TAC []) >>
  `is_egmor (FST AG0) (FST AG2) (FST g)` by
    (rewrite_tac[fagt_8_1_egmor_def] >> rpt conj_tac >> rpt strip_tac >>
     res_tac >> ASM_REWRITE_TAC []) >>
  `wf_egraph (FST AG0)` by
    (rewrite_tac[fagt_8_1_def] >> rpt conj_tac >> rpt strip_tac >>
     res_tac >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >> ASM_REWRITE_TAC []) >>
  `is_alg SIG (SND AG0) /\ SND AG0 = SND AG1 /\
   (FST AG0).VD = BIGUNION (IMAGE (SND AG0).carrier Sd)` by
    (qpat_assum `is_attr_graph SIG Sd (FST AG1) (SND AG1)`
       (fn th => (assume_tac th >> strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th))) >>
     rpt conj_tac
     >- (qpat_x_assum `SND AG0 = SND AG1` (fn th => REWRITE_TAC [th]) >>
         qpat_assum `is_alg SIG (SND AG1)` (fn th => ACCEPT_TAC th))
     >- (qpat_assum `SND AG0 = SND AG1` (fn th => ACCEPT_TAC th))
     >- (qpat_x_assum `(FST AG0).VD = (FST AG1).VD` (fn th => REWRITE_TAC [th]) >>
         qpat_x_assum `SND AG0 = SND AG1` (fn th => REWRITE_TAC [th]) >>
         qpat_assum `(FST AG1).VD = BIGUNION (IMAGE (SND AG1).carrier Sd)`
           (fn th => ACCEPT_TAC th))) >>
  `is_attr_graph SIG Sd (FST AG0) (SND AG0)` by
    (rewrite_tac[fagt_8_4_def] >> ASM_REWRITE_TAC [] >>
     qpat_assum `is_attr_graph SIG Sd (FST AG1) (SND AG1)`
       (fn th => (assume_tac th >> strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th))) >>
     rpt conj_tac
     >- (qpat_assum `Sd SUBSET SIG.sorts` (fn th => ACCEPT_TAC th))
     >- (qpat_assum `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
            DISJOINT ((SND AG1).carrier s1) ((SND AG1).carrier s2)`
           (fn th => ACCEPT_TAC th))) >>
  `is_hom SIG (SND AG1) (SND AG1)
      (\s x. if x IN (SND AG1).carrier s then x else ARB)` by
    (irule fagt_8_12_aux_idhom >>
     qpat_assum `is_attr_graph SIG Sd (FST AG1) (SND AG1)`
       (fn th => strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
     qpat_assum `is_alg SIG (SND AG1)` (fn th => ACCEPT_TAC th)) >>
  `is_hom SIG (SND AG0) (SND AG1) (SND f)` by
    (qpat_x_assum `SND AG0 = SND AG1` (fn th => REWRITE_TAC [th]) >>
     qpat_x_assum `SND f = _` (fn th => REWRITE_TAC [th]) >>
     qpat_assum `is_hom SIG (SND AG1) (SND AG1)
        (\s x. if x IN (SND AG1).carrier s then x else ARB)`
       (fn th => ACCEPT_TAC th)) >>
  `f IN (AGraphs SIG Sd).hom AG0 AG1` by
    (irule fagt_8_12_aux_homI >> ASM_REWRITE_TAC [] >>
     rpt strip_tac >>
     `x IN (FST AG1).VD` by
       (`(FST AG1).VD = BIGUNION (IMAGE (SND AG1).carrier Sd)` by
          (qpat_assum `is_attr_graph SIG Sd (FST AG1) (SND AG1)`
             (fn th => strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
           qpat_assum `(FST AG1).VD = BIGUNION (IMAGE (SND AG1).carrier Sd)`
             (fn th => ACCEPT_TAC th)) >>
        qpat_x_assum `(FST AG1).VD = BIGUNION (IMAGE (SND AG1).carrier Sd)`
          (fn th => REWRITE_TAC [th]) >>
        metis_tac[IN_BIGUNION_IMAGE]) >>
     BETA_TAC >>
     qpat_assum `x IN (FST AG1).VD` (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
     qpat_assum `x IN (SND AG1).carrier s` (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
     SIMP_TAC bool_ss []) >>
  `is_alg SIG (SND AG1) /\ is_alg SIG (SND AG2) /\ is_alg SIG (SND AG3)` by
    (rpt conj_tac
     >- (qpat_assum `is_attr_graph SIG Sd (FST AG1) (SND AG1)`
           (fn th => strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
         qpat_assum `is_alg SIG (SND AG1)` (fn th => ACCEPT_TAC th))
     >- (qpat_assum `is_attr_graph SIG Sd (FST AG2) (SND AG2)`
           (fn th => strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
         qpat_assum `is_alg SIG (SND AG2)` (fn th => ACCEPT_TAC th))
     >- (qpat_assum `is_attr_graph SIG Sd (FST AG3) (SND AG3)`
           (fn th => strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
         qpat_assum `is_alg SIG (SND AG3)` (fn th => ACCEPT_TAC th))) >>
  `(FST AG1).VD = BIGUNION (IMAGE (SND AG1).carrier Sd)` by
    (qpat_assum `is_attr_graph SIG Sd (FST AG1) (SND AG1)`
       (fn th => strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
     qpat_assum `(FST AG1).VD = BIGUNION (IMAGE (SND AG1).carrier Sd)`
       (fn th => ACCEPT_TAC th)) >>
  `(FST AG2).VD = BIGUNION (IMAGE (SND AG2).carrier Sd)` by
    (qpat_assum `is_attr_graph SIG Sd (FST AG2) (SND AG2)`
       (fn th => strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
     qpat_assum `(FST AG2).VD = BIGUNION (IMAGE (SND AG2).carrier Sd)`
       (fn th => ACCEPT_TAC th)) >>
  `(FST AG3).VD = BIGUNION (IMAGE (SND AG3).carrier Sd)` by
    (qpat_assum `is_attr_graph SIG Sd (FST AG3) (SND AG3)`
       (fn th => strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
     qpat_assum `(FST AG3).VD = BIGUNION (IMAGE (SND AG3).carrier Sd)`
       (fn th => ACCEPT_TAC th)) >>
  `!s. BIJ ((SND f') s) ((SND AG2).carrier s) ((SND AG3).carrier s)` by
    (rpt gen_tac >> Cases_on `s IN SIG.sorts`
     >- metis_tac[]
     >- (`(SND AG2).carrier s = EMPTY /\ (SND AG3).carrier s = EMPTY` by
           (rpt conj_tac
            >- (qpat_assum `is_alg SIG (SND AG2)`
                  (fn th => qspecl_then [`s`] mp_tac
                     (CONJUNCT1 (REWRITE_RULE [fagt_B_7_def] th))) >>
                impl_tac >- (qpat_assum `s NOTIN SIG.sorts` (fn th => ACCEPT_TAC th)) >>
                SIMP_TAC bool_ss [])
            >- (qpat_assum `is_alg SIG (SND AG3)`
                  (fn th => qspecl_then [`s`] mp_tac
                     (CONJUNCT1 (REWRITE_RULE [fagt_B_7_def] th))) >>
                impl_tac >- (qpat_assum `s NOTIN SIG.sorts` (fn th => ACCEPT_TAC th)) >>
                SIMP_TAC bool_ss [])) >>
         rpt (qpat_x_assum `BIJ _ _ _` kall_tac) >>
         qpat_x_assum `(SND AG2).carrier s = EMPTY` (fn th => REWRITE_TAC [th]) >>
         qpat_x_assum `(SND AG3).carrier s = EMPTY` (fn th => REWRITE_TAC [th]) >>
         SIMP_TAC (srw_ss()) [BIJ_DEF, INJ_DEF, SURJ_DEF, NOT_IN_EMPTY])) >>
  `is_hom SIG (SND AG3) (SND AG2)
      (alg_inv (SND AG2) (SND AG3) (SND f')) /\
   (!s x. x IN (SND AG2).carrier s ==> alg_inv (SND AG2) (SND AG3) (SND f') s ((SND f') s x) = x)` by
    metis_tac[fagt_8_11_c4, fagt_8_10_def, fagt_8_4_mor_def, fagt_8_6_def] >>
  `!s y. y IN (SND AG3).carrier s ==>
         alg_inv (SND AG2) (SND AG3) (SND f') s y IN (SND AG2).carrier s /\
         (SND f') s (alg_inv (SND AG2) (SND AG3) (SND f') s y) = y` by
    metis_tac[fagt_8_11_c4_aux_inv, fagt_8_10_def, fagt_8_4_mor_def, fagt_8_6_def] >>
  `Sd SUBSET SIG.sorts` by
    (qpat_assum `is_attr_graph SIG Sd (FST AG1) (SND AG1)`
       (fn th => strip_assume_tac (REWRITE_RULE [fagt_8_4_def] th)) >>
     qpat_assum `Sd SUBSET SIG.sorts` (fn th => ACCEPT_TAC th)) >>
  `is_hom SIG (SND AG1) (SND AG2) (SND g)` by
    (simp[] >> irule fagt_8_11_c1_aux_hom >> qexists_tac `SND AG3` >>
     rpt conj_tac
     >- (qpat_assum `is_hom SIG (SND AG1) (SND AG3) (SND g')`
           (fn th => ACCEPT_TAC th))
     >- (qpat_assum `is_hom SIG (SND AG3) (SND AG2) (alg_inv (SND AG2) (SND AG3) (SND f'))`
           (fn th => ACCEPT_TAC th))) >>
  `!s a. s IN Sd /\ a IN (SND AG1).carrier s ==>
      set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST g').fVD a) =
      alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a)` by
    (rpt strip_tac >>
     `s IN SIG.sorts` by
       (qpat_assum `Sd SUBSET SIG.sorts`
          (fn th => qspecl_then [`s`] mp_tac (REWRITE_RULE [SUBSET_DEF] th)) >>
        impl_tac >- (qpat_assum `s IN Sd` (fn th => ACCEPT_TAC th)) >>
        SIMP_TAC bool_ss []) >>
     `(FST g').fVD a = (SND g') s a` by
       (qpat_x_assum `!s x. s IN Sd /\ x IN (SND AG1).carrier s ==>
            (FST g').fVD x = (SND g') s x`
          (fn th => qspecl_then [`s`, `a`] mp_tac th) >>
        impl_tac
        >- (rpt conj_tac
            >- (qpat_assum `s IN Sd` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `a IN (SND AG1).carrier s` (fn th => ACCEPT_TAC th))) >>
        SIMP_TAC bool_ss []) >>
     `(SND g') s a IN (SND AG3).carrier s` by
       (qpat_assum `is_hom SIG (SND AG1) (SND AG3) (SND g')`
          (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [fagt_B_8_def] th)) >>
        metis_tac[]) >>
     `(SND g') s a IN (FST AG3).VD` by
       (qpat_x_assum `(FST AG3).VD = BIGUNION (IMAGE (SND AG3).carrier Sd)`
          (fn th => REWRITE_TAC [th]) >>
        metis_tac[IN_BIGUNION_IMAGE]) >>
     `alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a) IN (SND AG2).carrier s /\
      (SND f') s (alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a)) =
      (SND g') s a` by metis_tac[] >>
     `alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a) IN (FST AG2).VD` by
       (qpat_x_assum `(FST AG2).VD = BIGUNION (IMAGE (SND AG2).carrier Sd)`
          (fn th => REWRITE_TAC [th]) >>
        metis_tac[IN_BIGUNION_IMAGE]) >>
     `(FST f').fVD (alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a)) =
      (SND g') s a` by
       (qpat_x_assum `!s x. s IN Sd /\ x IN (SND AG2).carrier s ==>
            (FST f').fVD x = (SND f') s x`
          (fn th => qspecl_then
             [`s`, `alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a)`] mp_tac th) >>
        impl_tac
        >- (rpt conj_tac
            >- (qpat_assum `s IN Sd` (fn th => ACCEPT_TAC th))
            >- (qpat_assum `alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a) IN (SND AG2).carrier s` (fn th => ACCEPT_TAC th))) >>
        strip_tac >>
        qpat_x_assum `(FST f').fVD (alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a)) =
                      (SND f') s (alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a))`
          (fn th => REWRITE_TAC [th]) >>
        qpat_assum `(SND f') s (alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a)) =
                    (SND g') s a`
          (fn th => ACCEPT_TAC th)) >>
     `(FST f').fVD (set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((SND g') s a)) =
      (SND g') s a` by metis_tac[] >>
     `set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((SND g') s a) IN (FST AG2).VD` by
       metis_tac[] >>
     `INJ (FST f').fVD (FST AG2).VD (FST AG3).VD` by
       (qpat_assum `BIJ (FST f').fVD (FST AG2).VD (FST AG3).VD`
          (fn th => ACCEPT_TAC (CONJUNCT1 (REWRITE_RULE [BIJ_DEF] th)))) >>
     metis_tac[INJ_DEF]) >>
  `g IN (AGraphs SIG Sd).hom AG0 AG2` by
    (irule fagt_8_12_aux_homI >>
     rpt conj_tac
     >- (rpt strip_tac >>
         qpat_x_assum `SND AG0 = SND AG1` (fn th => SUBST_ALL_TAC th) >>
         `x IN (FST AG1).VD` by
           (qpat_x_assum `(FST AG1).VD = BIGUNION (IMAGE (SND AG1).carrier Sd)`
              (fn th => REWRITE_TAC [th]) >>
            REWRITE_TAC [IN_BIGUNION_IMAGE] >>
            qexists_tac `s` >>
            ASM_REWRITE_TAC []) >>
         `(FST g).fVD x = set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST g').fVD x)` by
           (qpat_x_assum `(FST g).fVD = _` (fn th => REWRITE_TAC [th]) >>
            BETA_TAC >>
            qpat_assum `x IN (FST AG1).VD`
              (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
            SIMP_TAC bool_ss []) >>
         `(SND g) s x = alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s x)` by
           (qpat_x_assum `SND g = _` (fn th => REWRITE_TAC [th]) >>
            BETA_TAC >>
            qpat_assum `x IN (SND AG1).carrier s`
              (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
            SIMP_TAC bool_ss []) >>
         metis_tac[])
     >- ASM_REWRITE_TAC []
     >- ((ASM_REWRITE_TAC [] >> FAIL_TAC "not solved") ORELSE
         (qpat_x_assum `SND AG0 = SND AG1` (fn th => REWRITE_TAC [th]) >>
          qpat_assum `is_hom SIG (SND AG1) (SND AG2) (SND g)`
            (fn th => ACCEPT_TAC th)))
     >- ((ASM_REWRITE_TAC [] >> FAIL_TAC "not solved") ORELSE
         (qpat_x_assum `SND AG0 = SND AG1` (fn th => REWRITE_TAC [th]) >>
          qpat_assum `is_hom SIG (SND AG1) (SND AG2) (SND g)`
            (fn th => ACCEPT_TAC th)))
     >- ((ASM_REWRITE_TAC [] >> FAIL_TAC "not solved") ORELSE
         (qpat_x_assum `SND AG0 = SND AG1` (fn th => REWRITE_TAC [th]) >>
          qpat_assum `is_hom SIG (SND AG1) (SND AG2) (SND g)`
            (fn th => ACCEPT_TAC th)))) >>
  `!s a. a IN (SND AG1).carrier s ==>
       (SND g') s ((SND f) s a) = (SND f') s ((SND g) s a)` by
    (rpt strip_tac >>
     `s IN SIG.sorts` by
       (CCONTR_TAC >>
        qpat_assum `is_alg SIG (SND AG1)`
          (fn th => qspecl_then [`s`] mp_tac
             (CONJUNCT1 (REWRITE_RULE [fagt_B_7_def] th))) >>
        impl_tac >- (qpat_assum `~(s IN SIG.sorts)` (fn th => ACCEPT_TAC th)) >>
        strip_tac >>
        qpat_x_assum `(SND AG1).carrier s = EMPTY`
          (fn th => SUBST_ALL_TAC th) >>
        metis_tac[NOT_IN_EMPTY]) >>
     `(SND f) s a = a` by
       (qpat_x_assum `SND f = _` (fn th => REWRITE_TAC [th]) >>
        BETA_TAC >>
        qpat_assum `a IN (SND AG1).carrier s`
          (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
        SIMP_TAC bool_ss []) >>
     `(SND g) s a = alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a)` by
       (qpat_x_assum `SND g = _` (fn th => REWRITE_TAC [th]) >>
        BETA_TAC >>
        qpat_assum `a IN (SND AG1).carrier s`
          (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
        SIMP_TAC bool_ss []) >>
     `(SND g') s a IN (SND AG3).carrier s` by
       (qpat_x_assum `is_hom SIG (SND AG1) (SND AG3) (SND g')`
          (fn th => strip_assume_tac (REWRITE_RULE [fagt_B_8_def] th)) >>
        qpat_x_assum `!s x. x IN (SND AG1).carrier s ==> SND g' s x IN (SND AG3).carrier s`
          (fn th => qspecl_then [`s`, `a`] mp_tac th) >>
        impl_tac >- (qpat_assum `a IN (SND AG1).carrier s` (fn th => ACCEPT_TAC th)) >>
        SIMP_TAC bool_ss []) >>
     qpat_x_assum `(SND f) s a = a` (fn th => REWRITE_TAC [th]) >>
     qpat_x_assum `(SND g) s a = alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a)`
       (fn th => REWRITE_TAC [th]) >>
     qpat_x_assum `∀s y. y IN (SND AG3).carrier s ==>
          alg_inv (SND AG2) (SND AG3) (SND f') s y IN (SND AG2).carrier s ∧
          SND f' s (alg_inv (SND AG2) (SND AG3) (SND f') s y) = y`
       (fn th => qspecl_then [`s`, `(SND g') s a`] mp_tac th) >>
     impl_tac >- (qpat_assum `(SND g') s a IN (SND AG3).carrier s` (fn th => ACCEPT_TAC th)) >>
     strip_tac >>
     qpat_assum `SND f' s (alg_inv (SND AG2) (SND AG3) (SND f') s ((SND g') s a)) = (SND g') s a`
       (fn th => ACCEPT_TAC (SYM th))) >>
  `!v. v IN (FST AG0).VD ==>
       (FST g').fVD ((FST f).fVD v) = (FST f').fVD ((FST g).fVD v)` by
    (rpt strip_tac >>
     `v IN (FST AG1).VD` by
       (qpat_x_assum `(FST AG0).VD = (FST AG1).VD`
          (fn th => REWRITE_TAC [GSYM th]) >>
        qpat_assum `v IN (FST AG0).VD` (fn th => ACCEPT_TAC th)) >>
     `(FST f).fVD v = v` by
       (qpat_x_assum `(FST f).fVD = _` (fn th => REWRITE_TAC [th]) >>
        BETA_TAC >>
        qpat_assum `v IN (FST AG1).VD`
          (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
        SIMP_TAC bool_ss []) >>
     `(FST g).fVD v = set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST g').fVD v)` by
       (qpat_x_assum `(FST g).fVD = _` (fn th => REWRITE_TAC [th]) >>
        BETA_TAC >>
        qpat_assum `v IN (FST AG1).VD`
          (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
        SIMP_TAC bool_ss []) >>
     `(FST g').fVD v IN (FST AG3).VD` by
       (qpat_x_assum `!v. v IN (FST AG1).VD ==> (FST g').fVD v IN (FST AG3).VD`
          (fn th => qspecl_then [`v`] mp_tac th) >>
        impl_tac >- (qpat_assum `v IN (FST AG1).VD` (fn th => ACCEPT_TAC th)) >>
        SIMP_TAC bool_ss []) >>
     `(FST f').fVD (set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST g').fVD v)) =
      (FST g').fVD v` by
       (qpat_x_assum `!y. y IN (FST AG3).VD ==>
            set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD y IN (FST AG2).VD /\
            (FST f').fVD (set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD y) = y`
          (fn th => qspecl_then [`(FST g').fVD v`] mp_tac th) >>
        impl_tac >- (qpat_assum `(FST g').fVD v IN (FST AG3).VD` (fn th => ACCEPT_TAC th)) >>
        rpt strip_tac >>
        qpat_assum `(FST f').fVD (set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST g').fVD v)) = (FST g').fVD v`
          (fn th => ACCEPT_TAC th)) >>
     qpat_x_assum `(FST f).fVD v = v` (fn th => REWRITE_TAC [th]) >>
     qpat_x_assum `(FST g).fVD v = set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST g').fVD v)`
       (fn th => REWRITE_TAC [th]) >>
     qpat_assum `(FST f').fVD (set_inv (FST AG2).VD (FST AG3).VD (FST f').fVD ((FST g').fVD v)) = (FST g').fVD v`
       (fn th => ACCEPT_TAC (SYM th))) >>
  `(AGraphs SIG Sd).comp AG0 AG1 AG3 g' f =
   (AGraphs SIG Sd).comp AG0 AG2 AG3 f' g` by
    (SIMP_TAC (srw_ss()) [fagt_8_6_def, egmor_comp_def, pairTheory.PAIR_EQ,
                          egmor_component_equality, FUN_EQ_THM] >>
     rpt conj_tac
     >- (Q.X_GEN_TAC `v:'vg` >> Cases_on `v IN (FST AG0).VG`
         >- (qpat_assum `v IN (FST AG0).VG`
               (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
             qpat_x_assum `!a. a IN (FST AG0).VG ==>
                (FST g').fVG ((FST f).fVG a) = (FST f').fVG ((FST g).fVG a)`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `v IN (FST AG0).VG` (fn th => ACCEPT_TAC th)) >>
             SIMP_TAC bool_ss [])
         >- (qpat_assum `~(v IN (FST AG0).VG)`
               (fn th => SIMP_TAC bool_ss [EQF_INTRO th]) >>
             SIMP_TAC bool_ss []))
     >- (Q.X_GEN_TAC `v:'vd` >> Cases_on `v IN (FST AG0).VD`
         >- (qpat_assum `v IN (FST AG0).VD`
               (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
             qpat_x_assum `!v. v IN (FST AG0).VD ==>
                (FST g').fVD ((FST f).fVD v) = (FST f').fVD ((FST g).fVD v)`
               (fn th => qspecl_then [`v`] mp_tac th) >>
             impl_tac >- (qpat_assum `v IN (FST AG0).VD` (fn th => ACCEPT_TAC th)) >>
             SIMP_TAC bool_ss [])
         >- (qpat_assum `~(v IN (FST AG0).VD)`
               (fn th => SIMP_TAC bool_ss [EQF_INTRO th]) >>
             SIMP_TAC bool_ss []))
     >- (Q.X_GEN_TAC `e:'eg` >> Cases_on `e IN (FST AG0).EG`
         >- (qpat_assum `e IN (FST AG0).EG`
               (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
             qpat_x_assum `!a. a IN (FST AG0).EG ==>
                (FST g').fEG ((FST f).fEG a) = (FST f').fEG ((FST g).fEG a)`
               (fn th => qspecl_then [`e`] mp_tac th) >>
             impl_tac >- (qpat_assum `e IN (FST AG0).EG` (fn th => ACCEPT_TAC th)) >>
             SIMP_TAC bool_ss [])
         >- (qpat_assum `~(e IN (FST AG0).EG)`
               (fn th => SIMP_TAC bool_ss [EQF_INTRO th]) >>
             SIMP_TAC bool_ss []))
     >- (Q.X_GEN_TAC `e:'ena` >> Cases_on `e IN (FST AG0).ENA`
         >- (qpat_assum `e IN (FST AG0).ENA`
               (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
             qpat_x_assum `!a. a IN (FST AG0).ENA ==>
                (FST g').fENA ((FST f).fENA a) = (FST f').fENA ((FST g).fENA a)`
               (fn th => qspecl_then [`e`] mp_tac th) >>
             impl_tac >- (qpat_assum `e IN (FST AG0).ENA` (fn th => ACCEPT_TAC th)) >>
             SIMP_TAC bool_ss [])
         >- (qpat_assum `~(e IN (FST AG0).ENA)`
               (fn th => SIMP_TAC bool_ss [EQF_INTRO th]) >>
             SIMP_TAC bool_ss []))
     >- (Q.X_GEN_TAC `e:'eea` >> Cases_on `e IN (FST AG0).EEA`
         >- (qpat_assum `e IN (FST AG0).EEA`
               (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
             qpat_x_assum `!a. a IN (FST AG0).EEA ==>
                (FST g').fEEA ((FST f).fEEA a) = (FST f').fEEA ((FST g).fEEA a)`
               (fn th => qspecl_then [`e`] mp_tac th) >>
             impl_tac >- (qpat_assum `e IN (FST AG0).EEA` (fn th => ACCEPT_TAC th)) >>
             SIMP_TAC bool_ss [])
         >- (qpat_assum `~(e IN (FST AG0).EEA)`
               (fn th => SIMP_TAC bool_ss [EQF_INTRO th]) >>
             SIMP_TAC bool_ss []))
     >- (Q.X_GEN_TAC `s:'s` >> Q.X_GEN_TAC `x:'vd` >>
         qpat_x_assum `SND AG0 = SND AG1` (fn th => SUBST_ALL_TAC th) >>
         Cases_on `x IN (SND AG1).carrier s`
         >- (qpat_assum `x IN (SND AG1).carrier s`
               (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
             qpat_x_assum `!s a. a IN (SND AG1).carrier s ==>
                SND g' s (SND f s a) = SND f' s (SND g s a)`
               (fn th => qspecl_then [`s`, `x`] mp_tac th) >>
             impl_tac >- (qpat_assum `x IN (SND AG1).carrier s` (fn th => ACCEPT_TAC th)) >>
             SIMP_TAC bool_ss [])
         >- (qpat_assum `~(x IN (SND AG1).carrier s)`
               (fn th => SIMP_TAC bool_ss [EQF_INTRO th]) >>
             SIMP_TAC bool_ss []))) >>
  qpat_x_assum `INJ (FST f').fVG (FST AG2).VG (FST AG3).VG`
    (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >>
  qpat_x_assum `INJ (FST f').fEG (FST AG2).EG (FST AG3).EG`
    (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >>
  qpat_x_assum `INJ (FST f').fENA (FST AG2).ENA (FST AG3).ENA`
    (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >>
  qpat_x_assum `INJ (FST f').fEEA (FST AG2).EEA (FST AG3).EEA`
    (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >>
  `INJ (FST f).fVG (FST AG0).VG (FST AG1).VG` by
    (qspecl_then [`(FST AG0).VG`, `(FST AG1).VG`, `(FST AG2).VG`, `(FST AG3).VG`,
                   `(FST f).fVG`, `(FST g).fVG`, `(FST f').fVG`, `(FST g').fVG`]
       mp_tac fagt_8_14_aux_inj_diff >>
     impl_tac >- (rpt conj_tac >> metis_tac[]) >>
     SIMP_TAC bool_ss []) >>
  `INJ (FST f).fEG (FST AG0).EG (FST AG1).EG` by
    (qspecl_then [`(FST AG0).EG`, `(FST AG1).EG`, `(FST AG2).EG`, `(FST AG3).EG`,
                   `(FST f).fEG`, `(FST g).fEG`, `(FST f').fEG`, `(FST g').fEG`]
       mp_tac fagt_8_14_aux_inj_diff >>
     impl_tac >- (rpt conj_tac >> metis_tac[]) >>
     SIMP_TAC bool_ss []) >>
  `INJ (FST f).fENA (FST AG0).ENA (FST AG1).ENA` by
    (qspecl_then [`(FST AG0).ENA`, `(FST AG1).ENA`, `(FST AG2).ENA`, `(FST AG3).ENA`,
                   `(FST f).fENA`, `(FST g).fENA`, `(FST f').fENA`, `(FST g').fENA`]
       mp_tac fagt_8_14_aux_inj_diff >>
     impl_tac >- (rpt conj_tac >> metis_tac[]) >>
     SIMP_TAC bool_ss []) >>
  `INJ (FST f).fEEA (FST AG0).EEA (FST AG1).EEA` by
    (qspecl_then [`(FST AG0).EEA`, `(FST AG1).EEA`, `(FST AG2).EEA`, `(FST AG3).EEA`,
                   `(FST f).fEEA`, `(FST g).fEEA`, `(FST f').fEEA`, `(FST g').fEEA`]
       mp_tac fagt_8_14_aux_inj_diff >>
     impl_tac >- (rpt conj_tac >> metis_tac[]) >>
     SIMP_TAC bool_ss []) >>
  `!s. BIJ ((SND f) s) ((SND AG0).carrier s) ((SND AG1).carrier s)` by
    (rpt gen_tac >>
     qpat_x_assum `SND f = _` (fn th => REWRITE_TAC [th]) >>
     BETA_TAC >>
     qpat_x_assum `SND AG0 = SND AG1` (fn th => SUBST_ALL_TAC th) >>
     REWRITE_TAC [BIJ_DEF, INJ_DEF, SURJ_DEF] >> BETA_TAC >>
     rpt conj_tac
     >- (Q.X_GEN_TAC `x:'vd` >> rpt strip_tac >>
         qpat_assum `x IN (SND AG1).carrier s`
           (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
         qpat_assum `x IN (SND AG1).carrier s`
           (fn th => ACCEPT_TAC th))
     >- (Q.X_GEN_TAC `x:'vd` >> Q.X_GEN_TAC `y:'vd` >> rpt strip_tac >>
         TRY (qpat_x_assum `x IN (SND AG1).carrier s /\
              y IN (SND AG1).carrier s`
               (fn th => strip_assume_tac th)) >>
         qpat_assum `x IN (SND AG1).carrier s` (fn hx =>
           qpat_assum `y IN (SND AG1).carrier s` (fn hy =>
             qpat_x_assum `(if x IN (SND AG1).carrier s then x else ARB) =
                           (if y IN (SND AG1).carrier s then y else ARB)`
               (fn th => ACCEPT_TAC
                  (REWRITE_RULE [EQT_INTRO hx, EQT_INTRO hy] th)))))
     >- (Q.X_GEN_TAC `x:'vd` >> rpt strip_tac >>
         qpat_assum `x IN (SND AG1).carrier s`
           (fn th => SIMP_TAC bool_ss [EQT_INTRO th]) >>
         qpat_assum `x IN (SND AG1).carrier s`
           (fn th => ACCEPT_TAC th))
     >- (Q.X_GEN_TAC `y:'vd` >> rpt strip_tac >>
         qexists_tac `y` >>
         qpat_assum `y IN (SND AG1).carrier s`
           (fn th => SIMP_TAC bool_ss [EQT_INTRO th]))) >>
  `AG0 IN (AGraphs SIG Sd).obj` by
    (SIMP_TAC (srw_ss()) [fagt_8_6_def] >>
     qpat_assum `is_attr_graph SIG Sd (FST AG0) (SND AG0)`
       (fn th => ACCEPT_TAC th)) >>
  `is_M_attr_mor SIG Sd AG0 AG1 f` by
    (REWRITE_TAC [fagt_8_10_def] >> rpt conj_tac >>
     REPEAT ((ASM_REWRITE_TAC [] >> FAIL_TAC "not solved") ORELSE
             (rpt strip_tac >>
              qpat_x_assum `!s. BIJ ((SND f) s) ((SND AG0).carrier s) ((SND AG1).carrier s)`
                (fn th => qspecl_then [`s`] mp_tac th) >>
              SIMP_TAC bool_ss []))) >>
  ASM_REWRITE_TAC []
QED

(* aux for 8.14: projections of a pullback of sets are jointly injective *)
Theorem fagt_8_14_aux_pb_inj:
  !(A : 'a set) (B : 'a set) (C : 'a set) (D : 'a set) f g f' g' a a'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') /\
    a IN A /\ a' IN A /\ f' a = f' a' /\ g' a = g' a' ==> a = a'
Proof
  rw[fagt_8_14_aux_spb]
QED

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
    (rpt strip_tac >> metis_tac[fagt_8_14_aux_pb_inj]) >>
  `!e. e IN (FST X).EG ==> xVG ((FST X).targetG e) = (FST AG0).targetG (xEG e)` by
    (rpt strip_tac >> metis_tac[fagt_8_14_aux_pb_inj]) >>
  `!e. e IN (FST X).ENA ==> xVG ((FST X).sourceNA e) = (FST AG0).sourceNA (xENA e)` by
    (rpt strip_tac >> metis_tac[fagt_8_14_aux_pb_inj]) >>
  `!e. e IN (FST X).ENA ==> (FST h).fVD ((FST X).targetNA e) = (FST AG0).targetNA (xENA e)` by
    (rpt strip_tac >> metis_tac[]) >>
  `!e. e IN (FST X).EEA ==> xEG ((FST X).sourceEA e) = (FST AG0).sourceEA (xEEA e)` by
    (rpt strip_tac >> metis_tac[fagt_8_14_aux_pb_inj]) >>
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
