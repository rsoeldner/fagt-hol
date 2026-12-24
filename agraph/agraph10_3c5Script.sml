Theory agraph10_3c5

Ancestors agraph10_3c3 agraph10_3c4 agraph8_11c1 algB_11c1 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set list pair

(* aux for 10.3-c5: composition of attributed graph morphisms, as in AGraphs, across types *)
Definition ag_comp_def:
  ag_comp (P : ('vg,'eg,'vd,'ena,'eea) egraph # ('a,'o,'s) alg) g f =
    (egmor_comp (FST P) (FST g) (FST f),
     (\s x. if x IN (SND P).carrier s then SND g s (SND f s x) else ARB))
End

(* aux for 10.3-c5: the pullback object of 10.3-c3 and 10.3-c4 *)
Definition pb_obj_def:
  pb_obj SIG A B f g =
    (fagt_10_3_c3 (FST A) (FST B) (FST f) (FST g),
     fagt_10_3_c4 SIG (SND A) (SND B) (SND f) (SND g))
End

(* aux for 10.3-c5: the two projections *)
Definition pb_p1_def:
  pb_p1 SIG A B f g =
    (pb_proj1 (FST A) (FST B) (FST f) (FST g),
     pb_alg_proj1 SIG (SND A) (SND B) (SND f) (SND g))
End

Definition pb_p2_def:
  pb_p2 SIG A B f g =
    (pb_proj2 (FST A) (FST B) (FST f) (FST g),
     pb_alg_proj2 SIG (SND A) (SND B) (SND f) (SND g))
End

(* aux for 10.3-c5: the mediating morphism of a cone *)
Definition pb_med_def:
  pb_med (X : ('vg,'eg,'vd,'ena,'eea) egraph # ('a,'o,'s) alg) h1 h2 =
    (<| fVG := (\x. if x IN (FST X).VG then ((FST h1).fVG x, (FST h2).fVG x) else ARB) ;
        fVD := (\x. if x IN (FST X).VD then ((FST h1).fVD x, (FST h2).fVD x) else ARB) ;
        fEG := (\x. if x IN (FST X).EG then ((FST h1).fEG x, (FST h2).fEG x) else ARB) ;
        fENA := (\x. if x IN (FST X).ENA then ((FST h1).fENA x, (FST h2).fENA x) else ARB) ;
        fEEA := (\x. if x IN (FST X).EEA then ((FST h1).fEEA x, (FST h2).fEEA x) else ARB) |>,
     (\s x. if x IN (SND X).carrier s then (SND h1 s x, SND h2 s x) else ARB))
End

(* aux for 10.3-c5: composition in AGraphs is ag_comp *)
Theorem fagt_10_3_c5_aux_ag:
  !SIG Sd P Q R g f. (AGraphs SIG Sd).comp P Q R g f = ag_comp P g f
Proof
  simp[fagt_8_6_def, ag_comp_def]
QED

(* aux for 10.3-c5: attributed graph morphisms compose *)
Theorem fagt_10_3_c5_aux_comp:
  !SIG Sd P Q R a b.
    is_attr_gmor SIG Sd (FST P) (SND P) (FST Q) (SND Q) (FST a) (SND a) /\
    is_attr_gmor SIG Sd (FST Q) (SND Q) (FST R) (SND R) (FST b) (SND b) ==>
    is_attr_gmor SIG Sd (FST P) (SND P) (FST R) (SND R)
      (FST (ag_comp P b a)) (SND (ag_comp P b a))
Proof
  rpt gen_tac >> simp[fagt_8_4_mor_def, ag_comp_def] >> strip_tac >>
  fs[fagt_8_4_def] >> rpt conj_tac
  >- (irule fagt_8_11_c1_aux_egmor >> metis_tac[])
  >- (irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  rpt strip_tac >> simp[egmor_comp_def] >>
  `x IN (FST P).VD` by (simp[] >> metis_tac[]) >>
  `SND a s x IN (SND Q).carrier s` by fs[fagt_B_8_def] >>
  simp[] >> metis_tac[]
QED

(* aux for 10.3-c5: ag_comp is associative on morphisms *)
Theorem fagt_10_3_c5_aux_assoc:
  !SIG Sd P Q a b c.
    is_attr_gmor SIG Sd (FST P) (SND P) (FST Q) (SND Q) (FST a) (SND a) ==>
    ag_comp P c (ag_comp P b a) = ag_comp P (ag_comp Q c b) a
Proof
  rpt gen_tac >>
  simp[fagt_8_4_mor_def, ag_comp_def, egmor_comp_def, egmor_component_equality,
       FUN_EQ_THM] >>
  strip_tac >> fs[fagt_8_1_egmor_def, fagt_B_8_def] >> rw[] >> fs[]
QED

(* aux for 10.3-c5: V_D of the pullback is the disjoint union of the carriers *)
Theorem fagt_10_3_c5_aux_vd:
  !SIG Sd A B C f g.
    is_attr_gmor SIG Sd (FST A) (SND A) (FST C) (SND C) (FST f) (SND f) /\
    is_attr_gmor SIG Sd (FST B) (SND B) (FST C) (SND C) (FST g) (SND g) ==>
    (fagt_10_3_c3 (FST A) (FST B) (FST f) (FST g)).VD =
    BIGUNION (IMAGE (fagt_10_3_c4 SIG (SND A) (SND B) (SND f) (SND g)).carrier Sd)
Proof
  rpt gen_tac >> simp[fagt_8_4_mor_def, fagt_8_4_def] >> strip_tac >>
  simp[EXTENSION, IN_BIGUNION, IN_IMAGE, PULL_EXISTS, pairTheory.FORALL_PROD] >>
  simp[fagt_10_3_c4_def, pb_in_def, fagt_10_3_c3_def] >>
  rpt gen_tac >> eq_tac >> strip_tac >> gvs[]
  >- (rename1 `p_1 IN (SND A).carrier s1` >>
      rename1 `p_2 IN (SND B).carrier s2` >>
      `(FST f).fVD p_1 = SND f s1 p_1 /\ (FST g).fVD p_2 = SND g s2 p_2`
        by metis_tac[] >>
      `SND f s1 p_1 IN (SND C).carrier s1 /\ SND g s2 p_2 IN (SND C).carrier s2`
        by fs[fagt_B_8_def] >>
      `s1 = s2`
        by (CCONTR_TAC >>
            qpat_x_assum `!s1 s2. _ ==> DISJOINT ((SND C).carrier s1) _`
              (qspecl_then [`s1`,`s2`] mp_tac) >>
            simp[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
      gvs[] >>
      qexistsl_tac [`{(a,b) | a IN (SND A).carrier s1 /\ b IN (SND B).carrier s1 /\
                              SND f s1 a = SND g s1 b}`, `s1`] >>
      simp[] >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 10.3-c5: the pullback object, projections and commutation *)
Theorem fagt_10_3_c5_aux_obj:
  !SIG Sd A B C f g.
    is_attr_gmor SIG Sd (FST A) (SND A) (FST C) (SND C) (FST f) (SND f) /\
    is_attr_gmor SIG Sd (FST B) (SND B) (FST C) (SND C) (FST g) (SND g) ==>
    is_attr_graph SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g)) /\
    is_attr_gmor SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g))
      (FST A) (SND A) (FST (pb_p1 SIG A B f g)) (SND (pb_p1 SIG A B f g)) /\
    is_attr_gmor SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g))
      (FST B) (SND B) (FST (pb_p2 SIG A B f g)) (SND (pb_p2 SIG A B f g)) /\
    ag_comp (pb_obj SIG A B f g) f (pb_p1 SIG A B f g) =
      ag_comp (pb_obj SIG A B f g) g (pb_p2 SIG A B f g)
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_8_4_mor_def, fagt_8_4_def] >>
  `wf_egraph (fagt_10_3_c3 (FST A) (FST B) (FST f) (FST g)) /\
   is_egmor (fagt_10_3_c3 (FST A) (FST B) (FST f) (FST g)) (FST A)
     (pb_proj1 (FST A) (FST B) (FST f) (FST g)) /\
   is_egmor (fagt_10_3_c3 (FST A) (FST B) (FST f) (FST g)) (FST B)
     (pb_proj2 (FST A) (FST B) (FST f) (FST g))`
    by metis_tac[fagt_10_3_c3_thm] >>
  `is_alg SIG (fagt_10_3_c4 SIG (SND A) (SND B) (SND f) (SND g)) /\
   is_hom SIG (fagt_10_3_c4 SIG (SND A) (SND B) (SND f) (SND g)) (SND A)
     (pb_alg_proj1 SIG (SND A) (SND B) (SND f) (SND g)) /\
   is_hom SIG (fagt_10_3_c4 SIG (SND A) (SND B) (SND f) (SND g)) (SND B)
     (pb_alg_proj2 SIG (SND A) (SND B) (SND f) (SND g))`
    by metis_tac[fagt_10_3_c4] >>
  `(fagt_10_3_c3 (FST A) (FST B) (FST f) (FST g)).VD =
   BIGUNION (IMAGE (fagt_10_3_c4 SIG (SND A) (SND B) (SND f) (SND g)).carrier Sd)`
    by (irule fagt_10_3_c5_aux_vd >> qexists_tac `C` >>
        simp[fagt_8_4_mor_def, fagt_8_4_def]) >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
     DISJOINT ((fagt_10_3_c4 SIG (SND A) (SND B) (SND f) (SND g)).carrier s1)
              ((fagt_10_3_c4 SIG (SND A) (SND B) (SND f) (SND g)).carrier s2)`
    by (rpt strip_tac >>
        simp[fagt_10_3_c4_def, pb_in_def, DISJOINT_DEF, EXTENSION,
             pairTheory.FORALL_PROD] >>
        rpt strip_tac >> CCONTR_TAC >> fs[] >>
        qpat_x_assum `!s1 s2. _ ==> DISJOINT ((SND A).carrier s1) _`
          (qspecl_then [`s1`,`s2`] mp_tac) >>
        simp[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  simp[pb_obj_def, pb_p1_def, pb_p2_def, ag_comp_def] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `x IN (fagt_10_3_c3 (FST A) (FST B) (FST f) (FST g)).VD`
        by (qpat_x_assum `(fagt_10_3_c3 _ _ _ _).VD = _` SUBST1_TAC >>
            simp[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]) >>
      qpat_x_assum `x IN (fagt_10_3_c3 _ _ _ _).VD`
        (fn th => simp[th, pb_proj1_def, pb_alg_proj1_def]) >>
      fs[fagt_10_3_c4_def, pb_in_def] >>
      simp[PULL_EXISTS] >> metis_tac[])
  >- (rpt strip_tac >>
      `x IN (fagt_10_3_c3 (FST A) (FST B) (FST f) (FST g)).VD`
        by (qpat_x_assum `(fagt_10_3_c3 _ _ _ _).VD = _` SUBST1_TAC >>
            simp[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]) >>
      qpat_x_assum `x IN (fagt_10_3_c3 _ _ _ _).VD`
        (fn th => simp[th, pb_proj2_def, pb_alg_proj2_def]) >>
      fs[fagt_10_3_c4_def, pb_in_def] >>
      simp[PULL_EXISTS] >> metis_tac[])
  >- (simp[egmor_comp_def, pb_proj1_def, pb_proj2_def, FUN_EQ_THM,
           pairTheory.FORALL_PROD] >> rw[] >> fs[fagt_10_3_c3_def] >>
      `(p_1,p_2) IN (fagt_10_3_c4 SIG (SND A) (SND B) (SND f) (SND g)).carrier x`
        by metis_tac[IN_DEF] >>
      fs[fagt_10_3_c4_def, pb_in_def] >> metis_tac[])
  >> simp[FUN_EQ_THM, pb_alg_proj1_def, pb_alg_proj2_def] >> rw[] >>
  fs[fagt_10_3_c4_def, pb_in_def] >> metis_tac[]
QED

(* aux for 10.3-c5: pairing two homomorphisms gives one into the pullback algebra *)
Theorem fagt_10_3_c5_aux_pair:
  !SIG X A B C fD gD h1 h2.
    is_hom SIG X A h1 /\ is_hom SIG X B h2 /\
    is_hom SIG A C fD /\ is_hom SIG B C gD /\
    (!s x. x IN X.carrier s ==> fD s (h1 s x) = gD s (h2 s x)) ==>
    is_hom SIG X (fagt_10_3_c4 SIG A B fD gD)
      (\s x. if x IN X.carrier s then (h1 s x, h2 s x) else ARB)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG (fagt_10_3_c4 SIG A B fD gD)` by metis_tac[fagt_10_3_c4] >>
  simp[Once fagt_B_8_def] >> rpt conj_tac
  >- fs[fagt_B_8_def]
  >- (rpt strip_tac >> simp[fagt_10_3_c4_def, pb_in_def] >> fs[fagt_B_8_def])
  >> rpt strip_tac >>
  `X.opfn op args IN X.carrier s` by (fs[fagt_B_8_def, fagt_B_7_def] >> metis_tac[]) >>
  simp[] >>
  `GENLIST (\i. if EL i args IN X.carrier (EL i w)
                then (h1 (EL i w) (EL i args), h2 (EL i w) (EL i args)) else ARB)
           (LENGTH w) =
   GENLIST (\i. (h1 (EL i w) (EL i args), h2 (EL i w) (EL i args))) (LENGTH w)`
    by simp[listTheory.GENLIST_FUN_EQ] >>
  pop_assum SUBST1_TAC >>
  `(fagt_10_3_c4 SIG A B fD gD).opfn op
     (GENLIST (\i. (h1 (EL i w) (EL i args), h2 (EL i w) (EL i args))) (LENGTH w)) =
   (A.opfn op (MAP FST (GENLIST (\i. (h1 (EL i w) (EL i args), h2 (EL i w) (EL i args))) (LENGTH w))),
    B.opfn op (MAP SND (GENLIST (\i. (h1 (EL i w) (EL i args), h2 (EL i w) (EL i args))) (LENGTH w))))`
    by (irule fagt_10_3_c4_aux_opfn >> qexists_tac `s` >> qexists_tac `w` >>
        simp[pb_in_def, listTheory.EL_GENLIST] >> fs[fagt_B_8_def]) >>
  pop_assum SUBST1_TAC >>
  simp[listTheory.MAP_GENLIST, combinTheory.o_DEF] >>
  fs[fagt_B_8_def]
QED

(* aux for 10.3-c5: the mediating morphism exists *)
Theorem fagt_10_3_c5_aux_med:
  !SIG Sd A B C f g X h1 h2.
    is_attr_gmor SIG Sd (FST A) (SND A) (FST C) (SND C) (FST f) (SND f) /\
    is_attr_gmor SIG Sd (FST B) (SND B) (FST C) (SND C) (FST g) (SND g) /\
    is_attr_gmor SIG Sd (FST X) (SND X) (FST A) (SND A) (FST h1) (SND h1) /\
    is_attr_gmor SIG Sd (FST X) (SND X) (FST B) (SND B) (FST h2) (SND h2) /\
    ag_comp X f h1 = ag_comp X g h2 ==>
    is_attr_gmor SIG Sd (FST X) (SND X)
      (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g))
      (FST (pb_med X h1 h2)) (SND (pb_med X h1 h2)) /\
    ag_comp X (pb_p1 SIG A B f g) (pb_med X h1 h2) = h1 /\
    ag_comp X (pb_p2 SIG A B f g) (pb_med X h1 h2) = h2
Proof
  rpt gen_tac >> strip_tac >>
  `is_attr_graph SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g))`
    by metis_tac[fagt_10_3_c5_aux_obj] >>
  qpat_x_assum `ag_comp X f h1 = _` mp_tac >>
  simp[ag_comp_def, egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  strip_tac >>
  `(!v. v IN (FST X).VG ==> (FST f).fVG ((FST h1).fVG v) = (FST g).fVG ((FST h2).fVG v)) /\
   (!v. v IN (FST X).VD ==> (FST f).fVD ((FST h1).fVD v) = (FST g).fVD ((FST h2).fVD v)) /\
   (!v. v IN (FST X).EG ==> (FST f).fEG ((FST h1).fEG v) = (FST g).fEG ((FST h2).fEG v)) /\
   (!v. v IN (FST X).ENA ==> (FST f).fENA ((FST h1).fENA v) = (FST g).fENA ((FST h2).fENA v)) /\
   (!v. v IN (FST X).EEA ==> (FST f).fEEA ((FST h1).fEEA v) = (FST g).fEEA ((FST h2).fEEA v)) /\
   (!s x. x IN (SND X).carrier s ==> SND f s (SND h1 s x) = SND g s (SND h2 s x))`
    by (rpt conj_tac >> rpt gen_tac >> strip_tac >> metis_tac[]) >>
  `is_hom SIG (SND X) (fagt_10_3_c4 SIG (SND A) (SND B) (SND f) (SND g))
     (\s x. if x IN (SND X).carrier s then (SND h1 s x, SND h2 s x) else ARB)`
    by (irule fagt_10_3_c5_aux_pair >> fs[fagt_8_4_mor_def] >>
        qexists_tac `SND C` >> simp[]) >>
  `!s x. s IN Sd /\ x IN (SND X).carrier s ==> x IN (FST X).VD`
    by (fs[fagt_8_4_mor_def, fagt_8_4_def] >> simp[] >> metis_tac[]) >>
  fs[fagt_8_4_mor_def] >>
  simp[pb_obj_def, pb_p1_def, pb_p2_def, pb_med_def, ag_comp_def,
       pairTheory.PAIR_FST_SND_EQ] >>
  rpt conj_tac >>
  TRY (rpt strip_tac >> fs[fagt_8_4_def] >>
       `x IN (FST X).VD` by (simp[] >> metis_tac[]) >> simp[] >> NO_TAC) >>
  TRY (simp[egmor_component_equality, FUN_EQ_THM, pb_proj1_def, pb_proj2_def,
            pb_alg_proj1_def, pb_alg_proj2_def, fagt_10_3_c3_def, pb_in_def] >>
       rw[] >> fs[fagt_8_1_egmor_def, fagt_B_8_def] >> metis_tac[] >> NO_TAC) >>
  rpt (qpat_x_assum `is_egmor (FST X) _ _`
         (strip_assume_tac o SIMP_RULE std_ss [fagt_8_1_egmor_def])) >>
  `wf_egraph (FST X)` by fs[fagt_8_4_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  simp[fagt_8_1_egmor_def, fagt_10_3_c3_def] >> rw[] >> rfs[] >>
  metis_tac[]
QED

(* aux for 10.3-c5: the mediating morphism is unique *)
Theorem fagt_10_3_c5_aux_uniq:
  !SIG Sd A B C f g X u.
    is_attr_gmor SIG Sd (FST A) (SND A) (FST C) (SND C) (FST f) (SND f) /\
    is_attr_gmor SIG Sd (FST B) (SND B) (FST C) (SND C) (FST g) (SND g) /\
    is_attr_gmor SIG Sd (FST X) (SND X)
      (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g)) (FST u) (SND u) ==>
    u = pb_med X (ag_comp X (pb_p1 SIG A B f g) u) (ag_comp X (pb_p2 SIG A B f g) u)
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_8_4_mor_def] >>
  `!s x. s IN Sd /\ x IN (SND X).carrier s ==> x IN (FST X).VD`
    by (fs[fagt_8_4_def] >> simp[] >> metis_tac[]) >>
  qpat_x_assum `is_egmor (FST X) _ _`
    (strip_assume_tac o SIMP_RULE std_ss [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_hom SIG (SND X) _ _`
    (strip_assume_tac o SIMP_RULE std_ss [fagt_B_8_def]) >>
  simp[pairTheory.PAIR_FST_SND_EQ, pb_med_def, ag_comp_def, egmor_comp_def,
       egmor_component_equality, FUN_EQ_THM, pb_p1_def, pb_p2_def] >>
  rw[] >>
  gvs[pb_obj_def, pb_proj1_def, pb_proj2_def, pb_alg_proj1_def,
      pb_alg_proj2_def] >>
  rfs[pairTheory.PAIR_FST_SND_EQ] >> res_tac >> fs[fagt_10_3_c4_def]
QED

(* Claim 10.3-c5 p209 l17 | deps: Def 8.8, Def 8.10, Constr 10.3-c3, Constr 10.3-c4 | proof: own *)
Theorem fagt_10_3_c5:
  !SIG Sd zc TG A tA B tB C tC f g.
    is_typed_attr_gmor SIG Sd zc TG A tA C tC f /\
    is_typed_attr_gmor SIG Sd zc TG B tB C tC g ==>
    (FST (pb_obj SIG A B f g)).VD =
      BIGUNION (IMAGE (SND (pb_obj SIG A B f g)).carrier Sd) /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
       DISJOINT ((SND (pb_obj SIG A B f g)).carrier s1)
                ((SND (pb_obj SIG A B f g)).carrier s2)) /\
    is_attr_graph SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g)) /\
    is_attr_gmor SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g))
      TG (final_alg_on zc SIG)
      (FST (ag_comp (pb_obj SIG A B f g) tA (pb_p1 SIG A B f g)))
      (SND (ag_comp (pb_obj SIG A B f g) tA (pb_p1 SIG A B f g))) /\
    ag_comp (pb_obj SIG A B f g) tB (pb_p2 SIG A B f g) =
      ag_comp (pb_obj SIG A B f g) tA (pb_p1 SIG A B f g) /\
    is_attr_gmor SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g))
      (FST A) (SND A) (FST (pb_p1 SIG A B f g)) (SND (pb_p1 SIG A B f g)) /\
    is_attr_gmor SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g))
      (FST B) (SND B) (FST (pb_p2 SIG A B f g)) (SND (pb_p2 SIG A B f g)) /\
    ag_comp (pb_obj SIG A B f g) f (pb_p1 SIG A B f g) =
      ag_comp (pb_obj SIG A B f g) g (pb_p2 SIG A B f g) /\
    !X tX h1 h2.
      is_attr_gmor SIG Sd (FST X) (SND X) TG (final_alg_on zc SIG) (FST tX) (SND tX) /\
      is_attr_gmor SIG Sd (FST X) (SND X) (FST A) (SND A) (FST h1) (SND h1) /\
      is_attr_gmor SIG Sd (FST X) (SND X) (FST B) (SND B) (FST h2) (SND h2) /\
      ag_comp X tA h1 = tX /\ ag_comp X tB h2 = tX /\
      ag_comp X f h1 = ag_comp X g h2 ==>
      ?!u. is_attr_gmor SIG Sd (FST X) (SND X)
             (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g)) (FST u) (SND u) /\
           ag_comp X (ag_comp (pb_obj SIG A B f g) tA (pb_p1 SIG A B f g)) u = tX /\
           ag_comp X (pb_p1 SIG A B f g) u = h1 /\
           ag_comp X (pb_p2 SIG A B f g) u = h2
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_10_3_c5_aux_ag] >>
  fs[fagt_8_6_def] >>
  `is_attr_graph SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g)) /\
   is_attr_gmor SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g))
     (FST A) (SND A) (FST (pb_p1 SIG A B f g)) (SND (pb_p1 SIG A B f g)) /\
   is_attr_gmor SIG Sd (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g))
     (FST B) (SND B) (FST (pb_p2 SIG A B f g)) (SND (pb_p2 SIG A B f g)) /\
   ag_comp (pb_obj SIG A B f g) f (pb_p1 SIG A B f g) =
   ag_comp (pb_obj SIG A B f g) g (pb_p2 SIG A B f g)`
    by (irule fagt_10_3_c5_aux_obj >> metis_tac[]) >>
  rpt conj_tac
  >- fs[fagt_8_4_def]
  >- fs[fagt_8_4_def]
  >- simp[]
  >- (qspecl_then [`SIG`,`Sd`,`pb_obj SIG A B f g`,`A`,`(TG, final_alg_on zc SIG)`,
                   `pb_p1 SIG A B f g`,`tA`] mp_tac fagt_10_3_c5_aux_comp >>
      simp[])
  >- (rpt (qpat_x_assum `ag_comp _ _ _ = tA` (SUBST1_TAC o SYM)) >>
      rpt (qpat_x_assum `ag_comp _ _ _ = tB` (SUBST1_TAC o SYM)) >>
      metis_tac[fagt_10_3_c5_aux_assoc])
  >- simp[]
  >- simp[]
  >- simp[] >>
  rpt gen_tac >> strip_tac >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `pb_med X h1 h2` >>
      `is_attr_gmor SIG Sd (FST X) (SND X)
         (FST (pb_obj SIG A B f g)) (SND (pb_obj SIG A B f g))
         (FST (pb_med X h1 h2)) (SND (pb_med X h1 h2)) /\
       ag_comp X (pb_p1 SIG A B f g) (pb_med X h1 h2) = h1 /\
       ag_comp X (pb_p2 SIG A B f g) (pb_med X h1 h2) = h2`
        by (irule fagt_10_3_c5_aux_med >> metis_tac[]) >>
      simp[] >> metis_tac[fagt_10_3_c5_aux_assoc]) >>
  rpt strip_tac >>
  `u = pb_med X (ag_comp X (pb_p1 SIG A B f g) u) (ag_comp X (pb_p2 SIG A B f g) u) /\
   u' = pb_med X (ag_comp X (pb_p1 SIG A B f g) u') (ag_comp X (pb_p2 SIG A B f g) u')`
    by (conj_tac >> irule fagt_10_3_c5_aux_uniq >> metis_tac[]) >>
  metis_tac[]
QED
