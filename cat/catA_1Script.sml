Theory catA_1

Ancestors pred_set

Datatype:
  cat = <| obj : 'o set ;
           hom : 'o -> 'o -> 'm set ;
           id : 'o -> 'm ;
           comp : 'o -> 'o -> 'o -> 'm -> 'm -> 'm |>
End

(* Def 2.10 p25 l36 | deps: - | proof: book *)
Definition fagt_2_10_def:
  is_category (C : ('o, 'm) cat) <=>
    (!A. A IN C.obj ==> C.id A IN C.hom A A) /\
    (!A B Cc g f.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       g IN C.hom B Cc /\ f IN C.hom A B ==>
       C.comp A B Cc g f IN C.hom A Cc) /\
    (!A B Cc D f g h.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
       C.comp A B D (C.comp B Cc D h g) f =
       C.comp A Cc D h (C.comp A B Cc g f)) /\
    (!A B f.
       A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       C.comp A A B f (C.id A) = f /\
       C.comp A B B (C.id B) f = f)
End

(* Def A.5 p331 l10 | deps: Def A.1, Rem A.2 | proof: book *)
Definition fagt_A_5_def:
  slice_cat C X =
    <| obj := {P | FST P IN C.obj /\ SND P IN C.hom (FST P) X} ;
       hom := \P Q.
                {M | ?m. M = (P, (m, Q)) /\
                            FST P IN C.obj /\ SND P IN C.hom (FST P) X /\
                            FST Q IN C.obj /\ SND Q IN C.hom (FST Q) X /\
                            m IN C.hom (FST P) (FST Q) /\
                            C.comp (FST P) (FST Q) X (SND Q) m = SND P} ;
       id := \P. (P, (C.id (FST P), P)) ;
       comp := \P Q R N M.
                 (P, (C.comp (FST P) (FST Q) (FST R)
                             (FST (SND N)) (FST (SND M)), R)) |>
End

(* Def A.7 p331 l30 | deps: Def A.1, Rem A.2 | proof: book *)
Definition fagt_A_7_def:
  coslice_cat C X =
    <| obj := {P | FST P IN C.obj /\ SND P IN C.hom X (FST P)} ;
       hom := \P Q.
                {M | ?m. M = (P, (m, Q)) /\
                            FST P IN C.obj /\ SND P IN C.hom X (FST P) /\
                            FST Q IN C.obj /\ SND Q IN C.hom X (FST Q) /\
                            m IN C.hom (FST P) (FST Q) /\
                            C.comp X (FST P) (FST Q) m (SND P) = SND Q} ;
       id := \P. (P, (C.id (FST P), P)) ;
       comp := \P Q R N M.
                 (P, (C.comp (FST P) (FST Q) (FST R)
                             (FST (SND N)) (FST (SND M)), R)) |>
End

(* Def A.8 p332 l3 | deps: Def A.1 | proof: book *)
Definition fagt_A_8_def:
  dual_cat C =
    <| obj := C.obj ;
       hom := \A B. C.hom B A ;
       id := \A. C.id A ;
       comp := \A B Cc g f. C.comp Cc B A f g |>
End

(* aux for A.8-u1 *)
Theorem fagt_A_8_u1_aux_1:
  !(C : ('o,'m) cat). dual_cat (dual_cat C) = C
Proof
  rw[fagt_A_8_def, DB.fetch "catA_1" "cat_component_equality", FUN_EQ_THM]
QED

(* aux for A.8-u1 *)
Theorem fagt_A_8_u1_aux_2:
  !(C : ('o,'m) cat). is_category C ==> is_category (dual_cat C)
Proof
  rw[fagt_2_10_def, fagt_A_8_def] >> metis_tac[]
QED

(* Def A.8-u1 p332 l10 | deps: Def A.8 | proof: book *)
Definition fagt_A_8_u1_def:
  duality_principle (P : ('o,'m) cat -> bool) <=>
    (!C. is_category C ==> P C) ==>
    (!C. is_category C ==> P (dual_cat C))
End

(* Def A.8-u1 p332 l10 | deps: Def A.8 | proof: book *)
Theorem fagt_A_8_u1:
  !(P : ('o,'m) cat -> bool). duality_principle P
Proof
  rpt strip_tac >> simp[fagt_A_8_u1_def] >>
  rpt strip_tac >>
  `is_category (dual_cat C)` by metis_tac[fagt_A_8_u1_aux_2] >>
  metis_tac[]
QED

(* Def A.9 p332 l25 | deps: Def A.1 | proof: book *)
Definition fagt_A_9_def:
  iso C A B i <=>
    A IN C.obj /\ B IN C.obj /\ i IN C.hom A B /\
    (?j. j IN C.hom B A /\
         C.comp B A B i j = C.id B /\
         C.comp A B A j i = C.id A)
End

Definition fagt_A_9_obj_def:
  isomorphic C A B <=> (?i. iso C A B i)
End

(* Claim A.10-c2 p332 l35 | deps: Def A.9 | proof: book *)
Theorem fagt_A_10_c2:
  !(C : ('o,'m) cat) A B i j j'.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\
    i IN C.hom A B /\ j IN C.hom B A /\ j' IN C.hom B A /\
    C.comp B A B i j = C.id B /\
    C.comp A B A j i = C.id A /\
    C.comp B A B i j' = C.id B /\
    C.comp A B A j' i = C.id A ==>
    j = j'
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.comp B B A j (C.id B) = j` by metis_tac[] >>
  `C.comp B A A (C.id A) j' = j'` by metis_tac[] >>
  `C.comp B B A j (C.comp B A B i j') = C.comp B A A (C.comp A B A j i) j'`
    by metis_tac[] >>
  metis_tac[]
QED

(* Def A.12 p332 l45 | deps: Def A.1 | proof: book *)
Definition fagt_A_12_def:
  mono C B Cc m <=>
    B IN C.obj /\ Cc IN C.obj /\ m IN C.hom B Cc /\
    (!A f g. A IN C.obj /\
             f IN C.hom A B /\ g IN C.hom A B /\
             C.comp A B Cc m f = C.comp A B Cc m g ==> f = g)
End

Definition fagt_A_12_epi_def:
  epi C A B e <=>
    A IN C.obj /\ B IN C.obj /\ e IN C.hom A B /\
    (!Cc f g. Cc IN C.obj /\
              f IN C.hom B Cc /\ g IN C.hom B Cc /\
              C.comp A B Cc f e = C.comp A B Cc g e ==> f = g)
End

(* Def A.16 p334 l16 | deps: Def A.1 | proof: book *)
Definition fagt_A_16_def:
  jointly_epi C A1 A2 B e1 e2 <=>
    A1 IN C.obj /\ A2 IN C.obj /\ B IN C.obj /\
    e1 IN C.hom A1 B /\ e2 IN C.hom A2 B /\
    (!Cc g h. Cc IN C.obj /\
              g IN C.hom B Cc /\ h IN C.hom B Cc /\
              C.comp A1 B Cc g e1 = C.comp A1 B Cc h e1 /\
              C.comp A2 B Cc g e2 = C.comp A2 B Cc h e2 ==> g = h)
End

(* Def A.26 p340 l54 | deps: Def A.1 | proof: book *)
Definition fagt_A_26_def:
  is_coproduct C (A, B, D) (iA, iB) <=>
    A IN C.obj /\ B IN C.obj /\ D IN C.obj /\
    iA IN C.hom A D /\ iB IN C.hom B D /\
    (!X f g. X IN C.obj /\
             f IN C.hom A X /\ g IN C.hom B X ==>
             ?!h. h IN C.hom D X /\
                  C.comp A D X h iA = f /\
                  C.comp B D X h iB = g)
End

(* aux for A.3-c3 *)
Definition is_poset_def:
  is_poset (P : 'a set # ('a # 'a) set) <=>
    SND P SUBSET (FST P CROSS FST P) /\
    (!x. x IN FST P ==> (x, x) IN SND P) /\
    (!x y. x IN FST P /\ y IN FST P /\
           (x, y) IN SND P /\ (y, x) IN SND P ==> x = y) /\
    (!x y z. x IN FST P /\ y IN FST P /\ z IN FST P /\
             (x, y) IN SND P /\ (y, z) IN SND P ==> (x, z) IN SND P)
End

(* aux for A.3-c3 *)
Definition Posets_def:
  Posets =
    <| obj := {P | is_poset P} ;
       hom := \P Q. {f | (!x. x IN FST P ==> f x IN FST Q) /\
                          (!x. x NOTIN FST P ==> f x = ARB) /\
                          (!x y. (x, y) IN SND P ==> (f x, f y) IN SND Q)} ;
       id := \P. \x. if x IN FST P then x else ARB ;
       comp := \P Q R g f. \x. if x IN FST P then g (f x) else ARB |>
End

(* Claim A.3-c3 p330 l13 | deps: Def A.1 | proof: book *)
Theorem fagt_A_3_c3:
  is_category Posets
Proof
rw[fagt_2_10_def, Posets_def, is_poset_def] >> rw[SUBSET_DEF, CROSS_DEF] >> fs[SUBSET_DEF, CROSS_DEF, pairTheory.FST, pairTheory.SND] >> qpat_x_assum ‘∀x. x ∈ SND A ⇒ FST x ∈ FST A ∧ SND x ∈ FST A’ (fn th => imp_res_tac th) >> fs[pairTheory.FST, pairTheory.SND] >> rw[FUN_EQ_THM] >> Cases_on ‘x ∈ FST A’ >> fs[]
QED

(* Def A.4 p330 l40 | deps: Def A.1 | proof: book *)
Definition fagt_A_4_def:
  prod_cat (C : ('o1, 'm1) cat) (D : ('o2, 'm2) cat) =
    <| obj := C.obj CROSS D.obj ;
       hom := \P Q. C.hom (FST P) (FST Q) CROSS D.hom (SND P) (SND Q) ;
       id := \P. (C.id (FST P), D.id (SND P)) ;
       comp := \P Q R g f.
                 (C.comp (FST P) (FST Q) (FST R) (FST g) (FST f),
                  D.comp (SND P) (SND Q) (SND R) (SND g) (SND f)) |>
End

(* Def A.1 p329 l20 | deps: - | proof: book *)
Theorem fagt_A_1_def:
  is_category (C : ('o, 'm) cat) <=>
    (!A. A IN C.obj ==> C.id A IN C.hom A A) /\
    (!A B Cc g f.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       g IN C.hom B Cc /\ f IN C.hom A B ==>
       C.comp A B Cc g f IN C.hom A Cc) /\
    (!A B Cc D f g h.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
       C.comp A B D (C.comp B Cc D h g) f =
       C.comp A Cc D h (C.comp A B Cc g f)) /\
    (!A B f.
       A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       C.comp A A B f (C.id A) = f /\
       C.comp A B B (C.id B) f = f)
Proof
  rw[fagt_2_10_def]
QED

(* aux for A.3-c2 *)
Definition Rels_def:
  Rels =
    <| obj := UNIV ;
       hom := \A B. {R | R SUBSET (A CROSS B)} ;
       id := \A. {p | ?a. a IN A /\ p = (a, a)} ;
       comp := \A B Cc Q R. {p | ?a b c. p = (a, c) /\ (a, b) IN R /\ (b, c) IN Q} |>
End

(* Claim A.3-c2 p330 l9 | deps: Def A.1 | proof: book *)
Theorem fagt_A_3_c2:
  is_category Rels
Proof
rw[fagt_A_1_def, Rels_def] >> rw[SUBSET_DEF, CROSS_DEF] >> rw[] >> fs[SUBSET_DEF] >> fs[pairTheory.FST, pairTheory.SND] >> TRY (metis_tac[pairTheory.FST, pairTheory.SND]) >> rw[EXTENSION] >> Cases_on ‘x’ >> fs[] >> fs[pairTheory.FST, pairTheory.SND] >> TRY (metis_tac[]) >> metis_tac[pairTheory.FST, pairTheory.SND]
QED

(* Claim A.11-c2 p332 l40 | deps: Def A.9, Def A.4, Def A.5, Def A.7 | proof: book *)
Theorem fagt_A_11_c2:
  (!C D A B A' B' f f'.
     is_category C /\ is_category D /\
     A IN C.obj /\ B IN C.obj /\ A' IN D.obj /\ B' IN D.obj /\
     f IN C.hom A B /\ f' IN D.hom A' B' ==>
     (iso (prod_cat C D) (A,A') (B,B') (f,f') <=>
      iso C A B f /\ iso D A' B' f')) /\
  (!C X P Q m.
     is_category C /\ X IN C.obj /\
     P IN (slice_cat C X).obj /\ Q IN (slice_cat C X).obj /\
     (P,(m,Q)) IN (slice_cat C X).hom P Q ==>
     (iso (slice_cat C X) P Q (P,(m,Q)) <=>
      iso C (FST P) (FST Q) m)) /\
  (!C X P Q m.
     is_category C /\ X IN C.obj /\
     P IN (coslice_cat C X).obj /\ Q IN (coslice_cat C X).obj /\
     (P,(m,Q)) IN (coslice_cat C X).hom P Q ==>
     (iso (coslice_cat C X) P Q (P,(m,Q)) <=>
      iso C (FST P) (FST Q) m))
Proof
  rpt conj_tac
  >- (rpt strip_tac >> eq_tac
      >- (strip_tac >>
          fs[fagt_A_9_def, fagt_A_4_def] >>
          conj_tac
          >- (qexists_tac `FST j` >> fs[])
          >- (qexists_tac `SND j` >> fs[]))
      >- (strip_tac >>
          fs[fagt_A_9_def, fagt_A_4_def] >>
          qexists_tac `(j,j')` >> fs[]))
  >- (rpt strip_tac >> eq_tac
      >- (strip_tac >>
          fs[fagt_A_9_def, fagt_A_5_def, fagt_2_10_def] >>
          `m' = FST (SND j)` by fs[] >>
          pop_assum SUBST_ALL_TAC >>
          qexists_tac `FST (SND j)` >> fs[])
      >- (strip_tac >>
          fs[fagt_A_9_def, fagt_A_5_def, fagt_2_10_def] >>
          `C.comp (FST Q) (FST P) X (SND P) j = SND Q` by
            (qpat_x_assum `∀A B Cc D f g h. _ ==> C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)`
               (qspecl_then [`FST Q`,`FST P`,`FST Q`,`X`,`j`,`m`,`SND Q`] mp_tac) >>
             impl_tac >- fs[] >>
             strip_tac >>
             `C.comp (FST Q) (FST Q) X (SND Q) (C.id (FST Q)) = SND Q` by
               (qpat_x_assum `∀A B f. _ ==> C.comp A A B f (C.id A) = f /\ C.comp A B B (C.id B) f = f`
                  (qspecl_then [`FST Q`,`X`,`SND Q`] mp_tac) >>
                impl_tac >- fs[] >> strip_tac >> fs[]) >>
             qpat_x_assum `C.comp (FST P) (FST Q) X (SND Q) m = SND P`
               (fn tri =>
             qpat_x_assum `C.comp (FST Q) (FST P) (FST Q) m j = C.id (FST Q)`
               (fn inv =>
             qpat_x_assum `C.comp (FST Q) (FST Q) X (SND Q) (C.id (FST Q)) = SND Q`
               (fn idn =>
             qpat_x_assum `C.comp (FST Q) (FST P) X (C.comp (FST P) (FST Q) X (SND Q) m) j = C.comp (FST Q) (FST Q) X (SND Q) (C.comp (FST Q) (FST P) (FST Q) m j)`
               (fn assoc =>
             ACCEPT_TAC (REWRITE_RULE [tri, inv, idn] assoc)))))) >>
          qexists_tac `(Q,(j,P))` >>
          conj_tac
          >- (qexists_tac `j` >> fs[])
          >- fs[]))
  >- (rpt strip_tac >> eq_tac
      >- (strip_tac >>
          fs[fagt_A_9_def, fagt_A_7_def, fagt_2_10_def] >>
          `m' = FST (SND j)` by fs[] >>
          pop_assum SUBST_ALL_TAC >>
          qexists_tac `FST (SND j)` >> fs[])
      >- (strip_tac >>
          fs[fagt_A_9_def, fagt_A_7_def, fagt_2_10_def] >>
          `C.comp X (FST Q) (FST P) j (SND Q) = SND P` by
            (qpat_x_assum `∀A B Cc D f g h. _ ==> C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)`
               (qspecl_then [`X`,`FST P`,`FST Q`,`FST P`,`SND P`,`m`,`j`] mp_tac) >>
             impl_tac >- fs[] >>
             strip_tac >>
             `C.comp X (FST P) (FST P) (C.id (FST P)) (SND P) = SND P` by
               (qpat_x_assum `∀A B f. _ ==> C.comp A A B f (C.id A) = f /\ C.comp A B B (C.id B) f = f`
                  (qspecl_then [`X`,`FST P`,`SND P`] mp_tac) >>
                impl_tac >- fs[] >> strip_tac >> fs[]) >>
             qpat_x_assum `C.comp X (FST P) (FST Q) m (SND P) = SND Q`
               (fn tri =>
             qpat_x_assum `C.comp (FST P) (FST Q) (FST P) j m = C.id (FST P)`
               (fn inv =>
             qpat_x_assum `C.comp X (FST P) (FST P) (C.id (FST P)) (SND P) = SND P`
               (fn idn =>
             qpat_x_assum `C.comp X (FST P) (FST P) (C.comp (FST P) (FST Q) (FST P) j m) (SND P) = C.comp X (FST Q) (FST P) j (C.comp X (FST P) (FST Q) m (SND P))`
               (fn assoc =>
             ACCEPT_TAC (SYM (REWRITE_RULE [inv, idn, tri] assoc))))))) >>
          qexists_tac `(Q,(j,P))` >>
          conj_tac
          >- (qexists_tac `j` >> fs[])
          >- fs[]))
QED
