Theory catA_4

Ancestors catA_1 pred_set graph2_2 graph2_1

(* Def A.30 p344 l7 | deps: Def A.1 | proof: book *)
Definition fagt_A_30_def:
  is_initial C I <=>
    I IN C.obj /\
    (!A. A IN C.obj ==> ?!f. f IN C.hom I A)
End

(* Claim A.32-c3 p344 l26 | deps: Def A.30 | proof: book *)
Theorem fagt_A_32_c3:
  !(C : ('o,'m) cat) I0 I1 i.
    is_category C /\ is_initial C I0 /\ is_initial C I1 /\
    i IN C.hom I0 I1 ==>
    iso C I0 I1 i
Proof
  rpt strip_tac >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_assum `is_initial C I0`
    (strip_assume_tac o REWRITE_RULE [fagt_A_30_def]) >>
  qpat_assum `is_initial C I1`
    (strip_assume_tac o REWRITE_RULE [fagt_A_30_def]) >>
  `?j. j IN C.hom I1 I0` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  `C.comp I1 I0 I1 i j = C.id I1` by metis_tac[] >>
  `C.comp I0 I1 I0 j i = C.id I0` by metis_tac[] >>
  rw[fagt_A_9_def] >> metis_tac[]
QED

(* Claim A.31-c4 p344 l14 | deps: Def A.30, Def A.4 | proof: book *)
Theorem fagt_A_31_c4:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat) I1 I2.
    is_initial C I1 /\ is_initial D I2 ==>
    is_initial (prod_cat C D) (I1,I2)
Proof
  rpt strip_tac >>
  fs[fagt_A_30_def, fagt_A_4_def, EXISTS_UNIQUE_THM] >>
  rpt strip_tac >>
  `?f1. f1 IN C.hom I1 (FST A)` by metis_tac[] >>
  `?f2. f2 IN D.hom I2 (SND A)` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  pop_assum strip_assume_tac
  >- (qexists_tac `(f1,f2)` >> fs[])
  >- (rpt strip_tac >>
      `FST f = FST f' /\ SND f = SND f'` by metis_tac[] >>
      fs[pairTheory.PAIR_FST_SND_EQ])
QED

(* Claim A.31-c1 p344 l11 | deps: Def A.30 | proof: book *)
Theorem fagt_A_31_c1:
  is_initial Sets (EMPTY : 'a set)
Proof
  rw[fagt_A_30_def, Sets_def, EXISTS_UNIQUE_THM]
  >- (qexists_tac `\x : 'a. ARB` >> rw[])
  >- (rpt strip_tac >> rw[FUN_EQ_THM])
QED

(* Claim A.32-c1 p344 l23 | deps: Rem A.32 | proof: book *)
Theorem fagt_A_32_c1:
  !(Z : 'a set) (A : 'a set).
    SING Z ==>
    ?!(f : 'a -> 'a).
      (!x. x IN A ==> f x IN Z) /\
      (!x. x NOTIN A ==> f x = ARB)
Proof
rw[] >> rw[EXISTS_UNIQUE_THM] >> fs[SING_DEF] >> TRY (qexists_tac `\y. if y IN A then x else ARB`) >> rw[FUN_EQ_THM, IN_SING] >> fs[IN_SING] >> Cases_on ‘x' IN A’ >> fs[]
QED

Datatype:
  functor = <| fobj : 'o1 -> 'o2 ;
               fmor : 'o1 -> 'o1 -> 'm1 -> 'm2 |>
End

(* Def A.33 p344 l37 | deps: Def A.1 | proof: book *)
Definition fagt_A_33_def:
  is_functor C D Fun <=>
    (!A. A IN C.obj ==> Fun.fobj A IN D.obj) /\
    (!A. A NOTIN C.obj ==> Fun.fobj A = ARB) /\
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       Fun.fmor A B f IN D.hom (Fun.fobj A) (Fun.fobj B)) /\
    (!A B f. (A NOTIN C.obj \/ B NOTIN C.obj \/ f NOTIN C.hom A B) ==>
       Fun.fmor A B f = ARB) /\
    (!A B Cc f g. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc ==>
       Fun.fmor A Cc (C.comp A B Cc g f) =
       D.comp (Fun.fobj A) (Fun.fobj B) (Fun.fobj Cc)
              (Fun.fmor B Cc g) (Fun.fmor A B f)) /\
    (!A. A IN C.obj ==>
       Fun.fmor A A (C.id A) = D.id (Fun.fobj A))
End

(* Def A.35 p345 l7 | deps: Def A.33, Def A.1 | proof: book *)
Definition fagt_A_35_def:
  is_nat_trans C D Fun1 Fun2 eta <=>
    (!A. A IN C.obj ==> eta A IN D.hom (Fun1.fobj A) (Fun2.fobj A)) /\
    (!A. A NOTIN C.obj ==> eta A = ARB) /\
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       D.comp (Fun1.fobj A) (Fun1.fobj B) (Fun2.fobj B) (eta B) (Fun1.fmor A B f) =
       D.comp (Fun1.fobj A) (Fun2.fobj A) (Fun2.fobj B) (Fun2.fmor A B f) (eta A))
End

(* finite multisets over A: finitely supported functions A -> num *)
Definition fcm_multiset_def:
  fcm_multiset A w <=>
    (!x. x NOTIN A ==> w x = 0) /\
    FINITE {x | w x <> 0}
End

(* Def A.40-u1 p348 l29 | deps: Def A.33 | proof: book *)
Definition fagt_A_40_u1_def:
  fagt_A_40_u1 =
    <| fobj := \A. {w | fcm_multiset A w};
       fmor := \A B f. \w.
         if fcm_multiset A w then
           (\b. SUM_IMAGE (\a. w a)
                   {a | a IN A /\ w a <> 0 /\ f a = b})
         else ARB |>
End

(* Def A.41 p350 l3 | deps: Def A.33, Def A.1 | proof: book *)
Definition fagt_A_41_def:
  fagt_A_41 A B C Fun1 Fun2 Idx =
    <| obj := {X | ?a b op. X = (a,b,op) /\
                    a IN A.obj /\ b IN B.obj /\
                    (!i. i IN Idx ==> op i IN C.hom (Fun1.fobj a) (Fun2.fobj b)) /\
                    (!i. i NOTIN Idx ==> op i = ARB)};
       hom := \X Y.
         {M | ?a b op a' b' op' fa fb.
                X = (a,b,op) /\ Y = (a',b',op') /\ M = (fa,fb) /\
                a IN A.obj /\ b IN B.obj /\ a' IN A.obj /\ b' IN B.obj /\
                (!i. i IN Idx ==> op i IN C.hom (Fun1.fobj a) (Fun2.fobj b)) /\
                (!i. i NOTIN Idx ==> op i = ARB) /\
                (!i. i IN Idx ==> op' i IN C.hom (Fun1.fobj a') (Fun2.fobj b')) /\
                (!i. i NOTIN Idx ==> op' i = ARB) /\
                fa IN A.hom a a' /\ fb IN B.hom b b' /\
                (!i. i IN Idx ==>
                  C.comp (Fun1.fobj a) (Fun2.fobj b) (Fun2.fobj b')
                         (Fun2.fmor b b' fb) (op i) =
                  C.comp (Fun1.fobj a) (Fun1.fobj a') (Fun2.fobj b')
                         (op' i) (Fun1.fmor a a' fa))};
       id := \X. (A.id (FST X), B.id (FST (SND X)));
       comp := \X Y Z M2 M1.
         (A.comp (FST X) (FST Y) (FST Z) (FST M2) (FST M1),
          B.comp (FST (SND X)) (FST (SND Y)) (FST (SND Z))
                 (SND M2) (SND M1)) |>
End

(* composition and identity functors, used in Def A.44 *)
Definition fun_comp_def:
  fun_comp (C : ('m1,'o1) cat)
           (Fun1 : ('m1,'m2,'o1,'o2) functor)
           (Fun2 : ('m2,'m3,'o2,'o3) functor) =
    <| fobj := \A. if A IN C.obj then Fun2.fobj (Fun1.fobj A) else ARB;
       fmor := \A B f.
                 if A IN C.obj /\ B IN C.obj /\ f IN C.hom A B then
                   Fun2.fmor (Fun1.fobj A) (Fun1.fobj B) (Fun1.fmor A B f)
                 else ARB |>
End

Definition id_functor_def:
  id_functor (C : ('m,'o) cat) =
    <| fobj := \A. if A IN C.obj then A else ARB;
       fmor := \A B f.
                 if A IN C.obj /\ B IN C.obj /\ f IN C.hom A B then f
                 else ARB |>
End

(* Def A.44 p351 l3 | deps: Def A.33, Def A.1 | proof: book *)
Definition fagt_A_44_def:
  fagt_A_44 (C : ('m1,'o1) cat) (D : ('m2,'o2) cat) <=>
    ?(Fun1 : ('m1,'m2,'o1,'o2) functor)
     (Fun2 : ('m2,'m1,'o2,'o1) functor).
      is_functor C D Fun1 /\ is_functor D C Fun2 /\
      fun_comp C Fun1 Fun2 = id_functor C /\
      fun_comp D Fun2 Fun1 = id_functor D
End

(* aux for A.31-c2 *)
Definition empty_graph_def:
  empty_graph = <| V := ({} : 'v set); E := ({} : 'e set);
                  s := (\e. ARB); t := (\e. ARB) |>
End
Definition empty_gmor_def:
  empty_gmor = <| fV := (\v. ARB); fE := (\e. ARB) |>
End
(* aux for A.31-c2 *)
Theorem fagt_A_31_c2_aux_1:
  !(G : ('v,'e) graph). is_gmor empty_graph G empty_gmor
Proof
  rw[fagt_2_4_def, empty_graph_def, empty_gmor_def,
     pred_setTheory.NOT_IN_EMPTY]
QED
(* aux for A.31-c2 *)
Theorem fagt_A_31_c2_aux_2:
  !(G : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor).
    is_gmor empty_graph G f ==> f = empty_gmor
Proof
  rw[fagt_2_4_def, empty_graph_def, empty_gmor_def,
     gmor_component_equality, FUN_EQ_THM, pred_setTheory.NOT_IN_EMPTY]
QED
(* Claim A.31-c2 p344 l12 | deps: Def A.30, Def 2.1, Def 2.4, Def 2.6 | proof: book *)
Theorem fagt_A_31_c2:
  is_initial Graphs (empty_graph : ('v,'e) graph) /\
  (!(TG : ('vt,'et) graph).
    is_initial (GraphsTG TG)
      ((empty_graph : ('v,'e) graph),
       (empty_gmor : ('v,'vt,'e,'et) gmor)))
Proof
  conj_tac
  >- (rw[fagt_A_30_def, Graphs_def, empty_graph_def, fagt_2_1_def,
         EXISTS_UNIQUE_THM]
      >- (qexists_tac `empty_gmor` >>
          rw[fagt_2_4_def, empty_graph_def, empty_gmor_def,
             pred_setTheory.NOT_IN_EMPTY])
      >- (rpt strip_tac >>
          fs[fagt_2_4_def, empty_graph_def, empty_gmor_def,
             gmor_component_equality, FUN_EQ_THM,
             pred_setTheory.NOT_IN_EMPTY]))
  >- (rpt strip_tac >>
      rw[fagt_A_30_def, GraphsTG_def, empty_graph_def, fagt_2_6_def,
         fagt_2_1_def, EXISTS_UNIQUE_THM]
      >- (rw[fagt_2_4_def, empty_graph_def, empty_gmor_def,
             pred_setTheory.NOT_IN_EMPTY])
      >- (qexists_tac `empty_gmor` >>
          fs[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
             empty_graph_def, empty_gmor_def,
             pred_setTheory.NOT_IN_EMPTY])
      >- (rpt strip_tac >>
          fs[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
             empty_graph_def, empty_gmor_def, gmor_component_equality,
             FUN_EQ_THM, pred_setTheory.NOT_IN_EMPTY]))
QED

(* Claim A.31-c5 p344 l16 | deps: Def A.30, Def A.5 | proof: book *)
Theorem fagt_A_31_c5:
  !(C : ('o,'m) cat) I0 X iX.
    is_category C /\ is_initial C I0 /\
    X IN C.obj /\ iX IN C.hom I0 X ==>
    is_initial (slice_cat C X) (I0,iX)
Proof
  rpt strip_tac >>
  qpat_assum `is_initial C I0`
    (strip_assume_tac o REWRITE_RULE [fagt_A_30_def]) >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rw[fagt_A_30_def, fagt_A_5_def] >>
  `?m0. m0 IN C.hom I0 (FST A)` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  `C.comp I0 (FST A) X (SND A) m0 IN C.hom I0 X` by metis_tac[] >>
  `C.comp I0 (FST A) X (SND A) m0 = iX` by metis_tac[] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >>
  conj_tac
  >- (qexists_tac `m0` >> fs[])
  >- (rpt strip_tac >> fs[EXISTS_UNIQUE_THM] >> metis_tac[])
QED

(* Def A.32-u1 p344 l21 | deps: Def A.30, Def A.8, A.8-u1 | proof: book *)
Definition fagt_A_32_u1_def:
  is_final C Z <=>
    Z IN C.obj /\
    (!A. A IN C.obj ==> ?!f. f IN C.hom A Z)
End

(* Claim A.42-c1 p350 l22 | deps: Def A.41, Def A.4, Def A.44 | proof: book *)
Theorem fagt_A_42_c1:
  !(A : ('mA,'oA) cat) (B : ('mB,'oB) cat) (C : ('mC,'oC) cat)
   (F : ('mA,'mC,'oA,'oC) functor)
   (G : ('mB,'mC,'oB,'oC) functor).
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C F /\ is_functor B C G ==>
    fagt_A_44 (fagt_A_41 A B C F G ({} : 'i set)) (prod_cat A B)
Proof
rpt strip_tac >>
rw[fagt_A_44_def] >>
qexists_tac `<| fobj := \X. if X IN (fagt_A_41 A B C F' G ({} : 'i set)).obj then (FST X, FST (SND X)) else (ARB : 'oA # 'oB);
  fmor := \X Y M. if X IN (fagt_A_41 A B C F' G ({} : 'i set)).obj /\ Y IN (fagt_A_41 A B C F' G ({} : 'i set)).obj /\ M IN (fagt_A_41 A B C F' G ({} : 'i set)).hom X Y then M else (ARB : 'mA # 'mB) |>` >>
qexists_tac `<| fobj := \U. if U IN (prod_cat A B).obj then (FST U, (SND U, \(i:'i). (ARB : 'mC))) else (ARB : 'oA # 'oB # ('i -> 'mC));
  fmor := \U V M. if U IN (prod_cat A B).obj /\ V IN (prod_cat A B).obj /\ M IN (prod_cat A B).hom U V then M else (ARB : 'mA # 'mB) |>` >>
conj_tac >>
rw[fagt_A_33_def, fagt_A_41_def, fagt_A_4_def] >>
rw[] >>
rw[fagt_2_10_def] >>
fs[] >>
fs[fagt_2_10_def] >>
fs[FUN_EQ_THM] >>
rfs[] >>
rw[] >>
(TRY (Cases_on `f` >> fs[])) >>
fs[] >>
rw[fun_comp_def, id_functor_def, FUN_EQ_THM, fagt_A_41_def, fagt_A_4_def] >>
rw[] >>
rw[FUN_EQ_THM, pairTheory.FST, pairTheory.SND, pairTheory.PAIR] >>
fs[] >>
`?op : 'i -> 'mC. !i. op i = ARB` by (qexists_tac `\i. ARB` >> rw[]) >>
metis_tac[pairTheory.PAIR]
QED

(* Def A.36 p345 l17 | deps: Def A.33, Def A.35, Def A.1 | proof: book *)
Definition fagt_A_36_def:
  functor_cat (C : ('o1,'m1) cat) (D : ('o2,'m2) cat) =
    <| obj := is_functor C D ;
       hom := \F G. is_nat_trans C D F G ;
       id := \F. \A. if A IN C.obj then D.id (F.fobj A) else ARB ;
       comp := \F G H beta alpha.
                  \A. if A IN C.obj then
                        D.comp (F.fobj A) (G.fobj A) (H.fobj A)
                               (beta A) (alpha A)
                      else ARB |>
End

(* Def A.47 p351 l36 | deps: Def A.33, Def A.35, Def A.9 | proof: book *)
Definition fagt_A_47_def:
  fagt_A_47 C D <=>
    ?Fun1 Fun2 alpha beta.
      is_functor C D Fun1 /\ is_functor D C Fun2 /\
      is_nat_trans C C (fun_comp C Fun1 Fun2) (id_functor C) alpha /\
      is_nat_trans D D (fun_comp D Fun2 Fun1) (id_functor D) beta /\
      (!A. A IN C.obj ==> iso C (Fun2.fobj (Fun1.fobj A)) A (alpha A)) /\
      (!B. B IN D.obj ==> iso D (Fun1.fobj (Fun2.fobj B)) B (beta B))
End

(* aux for A.48-c2 *)
Theorem fagt_A_48_c2_aux:
  !(P : bool) (a : 'a) (b : 'a) (c : 'a).
    ((if P then a else b) = (if P then c else b)) <=> (P ==> a = c)
Proof
  rw[]
QED

(* aux for A.48-c2 *)
Theorem fagt_A_48_c2_aux_fun_obj:
  !C D F A. is_functor C D F /\ A IN C.obj ==> F.fobj A IN D.obj
Proof
  rw[fagt_A_33_def]
QED

(* aux for A.48-c2 *)
Theorem fagt_A_48_c2_aux_fun_mor:
  !C D F A B f.
    is_functor C D F /\ A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    F.fmor A B f IN D.hom (F.fobj A) (F.fobj B)
Proof
  rw[fagt_A_33_def]
QED

(* aux for A.48-c2 *)
Theorem fagt_A_48_c2_aux_comp_obj:
  !C D Fun1 Fun2 A.
    fun_comp C Fun1 Fun2 = id_functor C /\ A IN C.obj ==>
    Fun2.fobj (Fun1.fobj A) = A
Proof
  rpt strip_tac >>
  fs[fagt_A_48_c2_aux, DB.fetch "catA_4" "functor_component_equality",
     fun_comp_def, id_functor_def, FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for A.48-c2 *)
Theorem fagt_A_48_c2_aux_comp_mor:
  !C D Fun1 Fun2 A B f.
    fun_comp C Fun1 Fun2 = id_functor C /\
    A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    Fun2.fmor (Fun1.fobj A) (Fun1.fobj B) (Fun1.fmor A B f) = f
Proof
  rpt strip_tac >>
  fs[fagt_A_48_c2_aux, DB.fetch "catA_4" "functor_component_equality",
     fun_comp_def, id_functor_def, FUN_EQ_THM] >>
  metis_tac[]
QED

(* Claim A.48-c2 p351 l45 | deps: Def A.44, Def A.33 | proof: book *)
Theorem fagt_A_48_c2:
  !(C : ('mC,'oC) cat) (D : ('mD,'oD) cat)
   (Fun1 : ('mC,'mD,'oC,'oD) functor)
   (Fun2 : ('mD,'mC,'oD,'oC) functor).
    is_functor C D Fun1 /\ is_functor D C Fun2 /\
    fun_comp C Fun1 Fun2 = id_functor C /\
    fun_comp D Fun2 Fun1 = id_functor D ==>
    BIJ Fun1.fobj C.obj D.obj /\
    (!A B. A IN C.obj /\ B IN C.obj ==>
      BIJ (Fun1.fmor A B) (C.hom A B)
          (D.hom (Fun1.fobj A) (Fun1.fobj B)))
Proof
(rpt strip_tac >> rw[BIJ_DEF, INJ_DEF, SURJ_DEF])
>- (qspecl_then [`C`,`D`,`Fun1`,`x`] mp_tac fagt_A_48_c2_aux_fun_obj >> fs[])
>- (qspecl_then [`C`,`D`,`Fun1`,`Fun2`,`x`] mp_tac fagt_A_48_c2_aux_comp_obj >>
    qspecl_then [`C`,`D`,`Fun1`,`Fun2`,`y`] mp_tac fagt_A_48_c2_aux_comp_obj >> fs[])
>- (qspecl_then [`C`,`D`,`Fun1`,`x`] mp_tac fagt_A_48_c2_aux_fun_obj >> fs[])
>- (qexists_tac `Fun2.fobj x` >> conj_tac
    >- (qspecl_then [`D`,`C`,`Fun2`,`x`] mp_tac fagt_A_48_c2_aux_fun_obj >> fs[])
    >- (qspecl_then [`D`,`C`,`Fun2`,`Fun1`,`x`] mp_tac fagt_A_48_c2_aux_comp_obj >> fs[]))
>- (qspecl_then [`C`,`D`,`Fun1`,`A`,`B`,`x`] mp_tac fagt_A_48_c2_aux_fun_mor >> fs[])
>- (qspecl_then [`C`,`D`,`Fun1`,`Fun2`,`A`,`B`,`x`] mp_tac fagt_A_48_c2_aux_comp_mor >>
    qspecl_then [`C`,`D`,`Fun1`,`Fun2`,`A`,`B`,`y`] mp_tac fagt_A_48_c2_aux_comp_mor >> fs[])
>- (qspecl_then [`C`,`D`,`Fun1`,`A`,`B`,`x`] mp_tac fagt_A_48_c2_aux_fun_mor >> fs[])
>- (qexists_tac `Fun2.fmor (Fun1.fobj A) (Fun1.fobj B) x` >>
    `Fun1.fobj A IN D.obj` by (qspecl_then [`C`,`D`,`Fun1`,`A`] mp_tac fagt_A_48_c2_aux_fun_obj >> fs[]) >>
    `Fun1.fobj B IN D.obj` by (qspecl_then [`C`,`D`,`Fun1`,`B`] mp_tac fagt_A_48_c2_aux_fun_obj >> fs[]) >>
    `Fun2.fobj (Fun1.fobj A) = A` by (qspecl_then [`C`,`D`,`Fun1`,`Fun2`,`A`] mp_tac fagt_A_48_c2_aux_comp_obj >> fs[]) >>
    `Fun2.fobj (Fun1.fobj B) = B` by (qspecl_then [`C`,`D`,`Fun1`,`Fun2`,`B`] mp_tac fagt_A_48_c2_aux_comp_obj >> fs[]) >>
    conj_tac
    >- (qspecl_then [`D`,`C`,`Fun2`,`Fun1.fobj A`,`Fun1.fobj B`,`x`] mp_tac fagt_A_48_c2_aux_fun_mor >> fs[])
    >- (qspecl_then [`D`,`C`,`Fun2`,`Fun1`,`Fun1.fobj A`,`Fun1.fobj B`,`x`] mp_tac fagt_A_48_c2_aux_comp_mor >> fs[]))
QED
