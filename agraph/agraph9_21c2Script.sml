Theory agraph9_21c2

Ancestors agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set list

(* aux for 9.21-c2: the image subalgebra h(D^A) of D^C *)
Definition img_alg_def:
  img_alg SIG (DA : ('a,'o,'s) alg) (DC : ('a,'o,'s) alg) (h : 's -> 'a -> 'a) =
    <| carrier := (\s. IMAGE (h s) (DA.carrier s)) ;
       opfn := (\op args.
         if ?w s. op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
                  (!i. i < LENGTH w ==>
                       EL i args IN IMAGE (h (EL i w)) (DA.carrier (EL i w)))
         then DC.opfn op args else ARB) |>
End

(* aux for 9.21-c2: the componentwise image graph, structure maps restricted from C *)
Definition img_egraph_def:
  img_egraph Sd GA GC fG (DA : ('a,'o,'s) alg) (h : 's -> 'a -> 'a) =
    <| VG := IMAGE fG.fVG GA.VG ;
       EG := IMAGE fG.fEG GA.EG ;
       VD := BIGUNION (IMAGE (\s. IMAGE (h s) (DA.carrier s)) Sd) ;
       ENA := IMAGE fG.fENA GA.ENA ;
       EEA := IMAGE fG.fEEA GA.EEA ;
       sourceG := GC.sourceG ; targetG := GC.targetG ;
       sourceNA := GC.sourceNA ; targetNA := GC.targetNA ;
       sourceEA := GC.sourceEA ; targetEA := GC.targetEA |>
End

(* aux for 9.21-c2: the image K of f : A -> C as an attributed graph *)
Definition img_K_def:
  img_K SIG Sd A C f =
    (img_egraph Sd (FST A) (FST C) (FST f) (SND A) (SND f),
     img_alg SIG (SND A) (SND C) (SND f))
End


(* aux for 9.21-c2: arguments in the image lift to arguments in D^A *)
Theorem fagt_9_21_c2_aux_lift:
  !(h : 's -> 'a -> 'a) (DA : ('a,'o,'s) alg) w args.
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN IMAGE (h (EL i w)) (DA.carrier (EL i w))) ==>
    ?as. LENGTH as = LENGTH w /\
         (!i. i < LENGTH w ==> EL i as IN DA.carrier (EL i w)) /\
         args = GENLIST (\i. h (EL i w) (EL i as)) (LENGTH w)
Proof
  rw[IN_IMAGE] >>
  qexists_tac `GENLIST (\i. @a. EL i args = h (EL i w) a /\
                                a IN DA.carrier (EL i w)) (LENGTH w)` >>
  simp[EL_GENLIST, LIST_EQ_REWRITE] >> rpt strip_tac >>
  SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for 9.21-c2: the image subalgebra is an algebra *)
Theorem fagt_9_21_c2_aux_alg:
  !SIG (DA : ('a,'o,'s) alg) DC h.
    is_hom SIG DA DC h ==> is_alg SIG (img_alg SIG DA DC h)
Proof
  rpt strip_tac >> simp[fagt_B_7_def, img_alg_def] >> rpt conj_tac
  >- (fs[fagt_B_8_def, fagt_B_7_def])
  >- (rpt strip_tac >>
      `?as. LENGTH as = LENGTH w /\
            (!i. i < LENGTH w ==> EL i as IN DA.carrier (EL i w)) /\
            args = GENLIST (\i. h (EL i w) (EL i as)) (LENGTH w)` by
        (irule fagt_9_21_c2_aux_lift >> simp[IN_IMAGE]) >>
      `DA.opfn op as IN DA.carrier s` by
        (fs[fagt_B_8_def, fagt_B_7_def] >> metis_tac[]) >>
      `h s (DA.opfn op as) = DC.opfn op args` by
        (fs[fagt_B_8_def] >> metis_tac[]) >>
      IF_CASES_TAC >- metis_tac[IN_IMAGE] >> metis_tac[])
  >- (rpt strip_tac >> IF_CASES_TAC >> simp[] >> metis_tac[])
QED

(* aux for 9.21-c2: h corestricted to the image subalgebra is a homomorphism *)
Theorem fagt_9_21_c2_aux_ehom:
  !SIG (DA : ('a,'o,'s) alg) DC h.
    is_hom SIG DA DC h ==> is_hom SIG DA (img_alg SIG DA DC h) h
Proof
  rpt strip_tac >> drule fagt_9_21_c2_aux_alg >> strip_tac >>
  fs[fagt_B_8_def] >> simp[img_alg_def] >> rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `if P then _ else _` >>
  `P` by (simp[Abbr`P`] >> qexistsl_tac [`w`,`s`] >> simp[EL_GENLIST] >>
          metis_tac[]) >>
  simp[]
QED

(* aux for 9.21-c2: the inclusion of the image subalgebra is a homomorphism *)
Theorem fagt_9_21_c2_aux_mhom:
  !SIG (DA : ('a,'o,'s) alg) DC h.
    is_hom SIG DA DC h ==>
    is_hom SIG (img_alg SIG DA DC h) DC
      (\s x. if x IN (img_alg SIG DA DC h).carrier s then x else ARB)
Proof
  rpt strip_tac >> drule fagt_9_21_c2_aux_alg >> strip_tac >>
  simp[fagt_B_8_def] >> rpt conj_tac
  >- fs[fagt_B_8_def]
  >- (simp[img_alg_def] >> fs[fagt_B_8_def] >> metis_tac[])
  >- (rpt strip_tac >>
      `(img_alg SIG DA DC h).opfn op args IN (img_alg SIG DA DC h).carrier s` by
        (fs[fagt_B_7_def] >> metis_tac[]) >>
      simp[] >>
      `GENLIST (\i. if EL i args IN (img_alg SIG DA DC h).carrier (EL i w)
                    then EL i args else ARB) (LENGTH w) = args` by
        simp[LIST_EQ_REWRITE, EL_GENLIST] >>
      simp[] >> simp[img_alg_def] >> rw[] >> fs[img_alg_def] >> metis_tac[])
QED

(* aux for 9.21-c2: the image graph is an E-graph *)
Theorem fagt_9_21_c2_aux_wf:
  !SIG Sd A C f.
    f IN (AGraphs SIG Sd).hom A C ==>
    wf_egraph (FST (img_K SIG Sd A C f))
Proof
  rw[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  fs[fagt_8_1_def, fagt_8_1_egmor_def, img_K_def, img_egraph_def] >>
  rpt strip_tac >> fs[IN_IMAGE, PULL_EXISTS] >> rw[] >>
  fs[IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]
QED

(* aux for 9.21-c2: K is an attributed graph *)
Theorem fagt_9_21_c2_aux_obj:
  !SIG Sd A C f.
    f IN (AGraphs SIG Sd).hom A C ==>
    img_K SIG Sd A C f IN (AGraphs SIG Sd).obj
Proof
  rpt strip_tac >> drule fagt_9_21_c2_aux_wf >> strip_tac >>
  `is_hom SIG (SND A) (SND C) (SND f)` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  drule fagt_9_21_c2_aux_alg >> strip_tac >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  fs[img_K_def, img_egraph_def] >> rpt strip_tac
  >- (simp[img_alg_def] >> AP_TERM_TAC >> simp[EXTENSION])
  >- (simp[img_alg_def] >> fs[fagt_B_8_def] >>
      `DISJOINT ((SND C).carrier s1) ((SND C).carrier s2)` by metis_tac[] >>
      fs[DISJOINT_DEF, EXTENSION, IN_IMAGE] >> metis_tac[])
QED

(* aux for 9.21-c2: e, the corestriction of f, is a morphism A -> K *)
Theorem fagt_9_21_c2_aux_e:
  !SIG Sd A C f.
    f IN (AGraphs SIG Sd).hom A C ==>
    f IN (AGraphs SIG Sd).hom A (img_K SIG Sd A C f)
Proof
  rpt strip_tac >> drule fagt_9_21_c2_aux_obj >> strip_tac >>
  `is_hom SIG (SND A) (SND C) (SND f)` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  drule fagt_9_21_c2_aux_ehom >> strip_tac >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  fs[img_K_def] >> fs[fagt_8_1_egmor_def, img_egraph_def] >>
  rpt strip_tac >> fs[fagt_8_4_def, IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >>
  rw[] >> TRY (metis_tac[]) >>
  qpat_x_assum `(FST A).VD = _` (fn th => fs[th, IN_BIGUNION, IN_IMAGE]) >>
  metis_tac[]
QED

(* aux for 9.21-c2: m, the inclusion of K, is a morphism K -> C *)
Theorem fagt_9_21_c2_aux_m:
  !SIG Sd A C f.
    f IN (AGraphs SIG Sd).hom A C ==>
    (AGraphs SIG Sd).id (img_K SIG Sd A C f) IN
      (AGraphs SIG Sd).hom (img_K SIG Sd A C f) C
Proof
  rpt strip_tac >> drule fagt_9_21_c2_aux_obj >> strip_tac >>
  `is_hom SIG (SND A) (SND C) (SND f)` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  drule fagt_9_21_c2_aux_mhom >> strip_tac >>
  `!s x. s IN Sd /\ x IN (SND A).carrier s ==> SND f s x IN (FST C).VD` by
    (rpt strip_tac >> `SND f s x IN (SND C).carrier s` by fs[fagt_B_8_def] >>
     `is_attr_graph SIG Sd (FST C) (SND C)` by
       fs[fagt_8_6_def, fagt_8_4_mor_def] >>
     fs[fagt_8_4_def] >> simp[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]) >>
  `!v. v IN (FST A).VD ==>
       ?s y. s IN Sd /\ y IN (SND A).carrier s /\ (FST f).fVD v = SND f s y` by
    (rpt strip_tac >>
     `is_attr_graph SIG Sd (FST A) (SND A) /\
      !s x. s IN Sd /\ x IN (SND A).carrier s ==> (FST f).fVD x = SND f s x` by
       fs[fagt_8_6_def, fagt_8_4_mor_def] >>
     fs[fagt_8_4_def, IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]) >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  fs[img_K_def, egmor_id_def] >>
  fs[fagt_8_1_egmor_def, img_egraph_def] >>
  rpt conj_tac >> rpt strip_tac >> fs[IN_IMAGE, IN_BIGUNION, PULL_EXISTS] >>
  rw[] >> fs[img_alg_def, IN_IMAGE] >> rw[] >>
  FIRST [metis_tac[],
         first_x_assum (qspec_then `x` mp_tac) >> simp[] >> NO_TAC,
         qpat_x_assum `!s. _ NOTIN s \/ _`
           (qspec_then `IMAGE (SND f s') ((SND A).carrier s')` mp_tac) >>
         simp[] >> metis_tac[],
         fs[fagt_8_4_def, fagt_8_1_def] >> metis_tac[]]
QED

(* aux for 9.21-c2: f = m o e in AGraphs *)
Theorem fagt_9_21_c2_aux_fact:
  !SIG Sd A C f.
    f IN (AGraphs SIG Sd).hom A C ==>
    (AGraphs SIG Sd).comp A (img_K SIG Sd A C f) C
      ((AGraphs SIG Sd).id (img_K SIG Sd A C f)) f = f
Proof
  rpt strip_tac >>
  drule fagt_8_12_aux_homarb >> strip_tac >>
  drule fagt_9_21_c2_aux_e >> strip_tac >>
  fs[fagt_8_12_aux_comp] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def] >>
  simp[img_K_def, egmor_id_def] >> fs[img_K_def] >>
  rpt strip_tac >> rw[] >> metis_tac[]
QED

(* aux for 9.21-c2: composition stays in the hom-sets *)
Theorem fagt_9_21_c2_aux_cc:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    g IN C.hom B Cc /\ f IN C.hom A B ==> C.comp A B Cc g f IN C.hom A Cc
Proof
  rw[fagt_A_1_def]
QED

(* aux for 9.21-c2: associativity *)
Theorem fagt_9_21_c2_aux_assoc:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)
Proof
  rw[fagt_A_1_def]
QED

(* Constr 9.21-c2 p196 l1 | deps: Def 8.7, Def 8.8, Def A.15 | proof: own *)
Definition fagt_9_21_c2_def:
  img_fact SIG Sd zc TG A tA C tC f =
    let K0 = img_K SIG Sd A C f in
    let tK = (AGraphs SIG Sd).comp K0 C (TG, final_alg_on zc SIG) tC
               ((AGraphs SIG Sd).id K0) in
      ((K0, tK),
       ((A, tA), (f, (K0, tK))),
       ((K0, tK), ((AGraphs SIG Sd).id K0, (C, tC))))
End

(* Constr 9.21-c2 p196 l1 | deps: Def 8.7, Def 8.8, Def A.15 | proof: own *)
Theorem fagt_9_21_c2:
  !SIG Sd zc TG A tA C tC f KT e m.
    ((A, tA), (f, (C, tC))) IN (AGraphs_ATG SIG Sd zc TG).hom (A, tA) (C, tC) /\
    img_fact SIG Sd zc TG A tA C tC f = (KT, e, m) ==>
    KT IN (AGraphs_ATG SIG Sd zc TG).obj /\
    e IN (AGraphs_ATG SIG Sd zc TG).hom (A, tA) KT /\
    m IN (AGraphs_ATG SIG Sd zc TG).hom KT (C, tC) /\
    (AGraphs_ATG SIG Sd zc TG).comp (A, tA) KT (C, tC) m e =
      ((A, tA), (f, (C, tC)))
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_8_8_def, fagt_A_5_def] >>
  fs[fagt_9_21_c2_def, LET_THM] >> rpt (qpat_x_assum `_ = KT` (SUBST_ALL_TAC o SYM)) >>
  rpt (qpat_x_assum `_ = e` (SUBST_ALL_TAC o SYM)) >>
  rpt (qpat_x_assum `_ = m` (SUBST_ALL_TAC o SYM)) >>
  qabbrev_tac `K0 = img_K SIG Sd A C f` >>
  qabbrev_tac `T0 = (TG, final_alg_on zc SIG)` >>
  `T0 IN (AGraphs SIG Sd).obj` by
    (qpat_x_assum `tC IN _` mp_tac >> simp[fagt_8_6_def, fagt_8_4_mor_def]) >>
  `K0 IN (AGraphs SIG Sd).obj` by metis_tac[fagt_9_21_c2_aux_obj] >>
  `f IN (AGraphs SIG Sd).hom A K0` by metis_tac[fagt_9_21_c2_aux_e] >>
  `(AGraphs SIG Sd).id K0 IN (AGraphs SIG Sd).hom K0 C` by
    metis_tac[fagt_9_21_c2_aux_m] >>
  `(AGraphs SIG Sd).comp A K0 C ((AGraphs SIG Sd).id K0) f = f` by
    metis_tac[fagt_9_21_c2_aux_fact] >>
  `(AGraphs SIG Sd).comp K0 C T0 tC ((AGraphs SIG Sd).id K0) IN
     (AGraphs SIG Sd).hom K0 T0` by
    (qspecl_then [`AGraphs SIG Sd`,`K0`,`C`,`T0`,`tC`,`(AGraphs SIG Sd).id K0`]
       mp_tac fagt_9_21_c2_aux_cc >> simp[fagt_8_12_aux_cat]) >>
  `(AGraphs SIG Sd).comp A K0 T0
     ((AGraphs SIG Sd).comp K0 C T0 tC ((AGraphs SIG Sd).id K0)) f =
   (AGraphs SIG Sd).comp A C T0 tC
     ((AGraphs SIG Sd).comp A K0 C ((AGraphs SIG Sd).id K0) f)` by
    (qspecl_then [`AGraphs SIG Sd`,`A`,`K0`,`C`,`T0`,`f`,`(AGraphs SIG Sd).id K0`,`tC`]
       mp_tac fagt_9_21_c2_aux_assoc >> simp[fagt_8_12_aux_cat]) >>
  simp[]
QED
