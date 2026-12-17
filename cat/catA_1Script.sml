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

(* aux for A.15 *)
Definition is_em_fact_def:
  is_em_fact C E M A B D e m f <=>
    A IN C.obj /\ B IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ e IN C.hom A D /\ m IN C.hom D B /\
    e IN E /\ m IN M /\
    C.comp A D B m e = f
End

(* aux for A.15 *)
Definition has_weak_em_factorization_def:
  has_weak_em_factorization C E M <=>
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       ?D e m. is_em_fact C E M A B D e m f)
End

(* aux for A.15 *)
Definition is_epi_mono_fact_def:
  is_epi_mono_fact C A B D e m f <=>
    A IN C.obj /\ B IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ e IN C.hom A D /\ m IN C.hom D B /\
    C.comp A D B m e = f /\ epi C A D e /\ mono C D B m
End

(* aux for A.15 *)
Definition has_epi_mono_factorization_def:
  has_epi_mono_factorization C <=>
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       ?D e m. is_epi_mono_fact C A B D e m f) /\
    (!A B f D D' e m e' m'.
       A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\
       is_epi_mono_fact C A B D e m f /\
       is_epi_mono_fact C A B D' e' m' f ==>
       ?i. iso C D D' i /\
           C.comp A D D' i e = e' /\
           C.comp D D' B m' i = m)
End

(* Def A.15 p333 l41 | deps: Def A.1, Def A.9, Def A.12 | proof: book *)
Definition fagt_A_15_def:
  has_em_factorization C E M <=>
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       ?D e m. is_em_fact C E M A B D e m f) /\
    (!A B f D D' e m e' m'.
       A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\
       is_em_fact C E M A B D e m f /\
       is_em_fact C E M A B D' e' m' f ==>
       ?i. iso C D D' i /\
           C.comp A D D' i e = e' /\
           C.comp D D' B m' i = m)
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

(* Claim A.10-c1 p332 l34 | deps: Def A.9, Def A.12 | proof: book *)
Theorem fagt_A_10_c1:
  !(C : ('o,'m) cat) A B i j.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\
    i IN C.hom A B /\ j IN C.hom B A /\
    C.comp B A B i j = C.id B /\
    C.comp A B A j i = C.id A ==>
    mono C A B i /\ epi C A B i
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rw[fagt_A_12_def, fagt_A_12_epi_def] >>
  metis_tac[]
QED

(* Claim A.13-c1 p333 l8 | deps: Def A.8, Def A.12 | proof: book *)
Theorem fagt_A_13_c1:
  !(C : ('o,'m) cat) B Cc m.
    is_category C /\
    B IN C.obj /\ Cc IN C.obj /\ m IN C.hom B Cc ==>
    (mono C B Cc m <=> epi (dual_cat C) Cc B m) /\
    (epi C B Cc m <=> mono (dual_cat C) Cc B m)
Proof
  rpt strip_tac >>
  rw[fagt_A_12_def, fagt_A_12_epi_def, fagt_A_8_def] >>
  metis_tac[]
QED

(* Claim A.27-c1 p341 l16 | deps: Def A.26 | proof: book *)
Theorem fagt_A_27_c1:
  !(C : ('o,'m) cat) A B A' B' D D' iA iB iA' iB' f g.
    is_category C /\
    is_coproduct C (A,B,D) (iA,iB) /\
    is_coproduct C (A',B',D') (iA',iB') /\
    f IN C.hom A A' /\ g IN C.hom B B' ==>
    ?!h. h IN C.hom D D' /\
         C.comp A D D' h iA = C.comp A A' D' iA' f /\
         C.comp B D D' h iB = C.comp B B' D' iB' g
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_assum `is_coproduct C (A,B,D) (iA,iB)`
    (strip_assume_tac o REWRITE_RULE [fagt_A_26_def]) >>
  qpat_assum `is_coproduct C (A',B',D') (iA',iB')`
    (strip_assume_tac o REWRITE_RULE [fagt_A_26_def]) >>
  `C.comp A A' D' iA' f IN C.hom A D'` by metis_tac[] >>
  `C.comp B B' D' iB' g IN C.hom B D'` by metis_tac[] >>
  qpat_x_assum `∀X f g. _ ==> ?!h. h IN C.hom D X ∧ _`
    (qspecl_then [`D'`, `C.comp A A' D' iA' f`, `C.comp B B' D' iB' g`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  strip_tac >> pop_assum ACCEPT_TAC
QED
