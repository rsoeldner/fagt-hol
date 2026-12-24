Theory agraph11_12e

Ancestors catA_4 catA_1 pred_set pair

(* aux for 11.12: cancelling a section *)
Theorem fagt_11_12_aux_37:
  !(D : ('o,'m) cat) A Y R i j u.
    is_category D /\ A IN D.obj /\ Y IN D.obj /\ R IN D.obj /\
    u IN D.hom A Y /\ i IN D.hom R Y /\ j IN D.hom Y R /\
    D.comp Y R Y i j = D.id Y ==>
    D.comp A R Y i (D.comp A Y R j u) = u
Proof
  rpt strip_tac >>
  `D.comp A R Y i (D.comp A Y R j u) = D.comp A Y Y (D.comp Y R Y i j) u` by
    metis_tac[fagt_2_10_def] >>
  metis_tac[fagt_2_10_def]
QED

(* aux for 11.12: an isomorphism onto a full subcategory that meets every isomorphism
   class gives an equivalence with the whole category *)
Theorem fagt_11_12_aux_36:
  !(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) Rs Fn Gn.
    is_category C /\ is_category D /\ Rs SUBSET D.obj /\
    is_functor C (D with obj := Rs) Fn /\ is_functor (D with obj := Rs) C Gn /\
    fun_comp C Fn Gn = id_functor C /\
    fun_comp (D with obj := Rs) Gn Fn = id_functor (D with obj := Rs) /\
    (!X. X IN D.obj ==> ?Y i. Y IN Rs /\ iso D Y X i) ==>
    fagt_A_47 C D
Proof
  rpt gen_tac >> strip_tac >>
  `(!A. A IN C.obj ==> Fn.fobj A IN Rs /\ Gn.fobj (Fn.fobj A) = A) /\
   (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
      Fn.fmor A B f IN D.hom (Fn.fobj A) (Fn.fobj B) /\
      Gn.fmor (Fn.fobj A) (Fn.fobj B) (Fn.fmor A B f) = f) /\
   (!X. X IN Rs ==> Gn.fobj X IN C.obj /\ Fn.fobj (Gn.fobj X) = X) /\
   (!X Y h. X IN Rs /\ Y IN Rs /\ h IN D.hom X Y ==>
      Gn.fmor X Y h IN C.hom (Gn.fobj X) (Gn.fobj Y) /\
      Fn.fmor (Gn.fobj X) (Gn.fobj Y) (Gn.fmor X Y h) = h) /\
   (!X Y Z f g. X IN Rs /\ Y IN Rs /\ Z IN Rs /\ f IN D.hom X Y /\ g IN D.hom Y Z ==>
      Gn.fmor X Z (D.comp X Y Z g f) =
      C.comp (Gn.fobj X) (Gn.fobj Y) (Gn.fobj Z) (Gn.fmor Y Z g) (Gn.fmor X Y f)) /\
   (!X. X IN Rs ==> Gn.fmor X X (D.id X) = C.id (Gn.fobj X))` by
    (qpat_x_assum `fun_comp C _ _ = _` mp_tac >>
     qpat_x_assum `fun_comp _ _ _ = _` mp_tac >>
     simp[fun_comp_def, id_functor_def, functor_component_equality, FUN_EQ_THM] >>
     ntac 2 strip_tac >>
     fs[fagt_A_33_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
     metis_tac[]) >>
  `is_functor C D Fn` by
    (qpat_x_assum `is_functor C _ Fn` mp_tac >>
     simp[fagt_A_33_def] >> strip_tac >> rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC) >> fs[SUBSET_DEF]) >>
  qpat_x_assum `is_functor C (_ with obj := _) Fn` kall_tac >>
  qpat_x_assum `is_functor _ C Gn` kall_tac >>
  qpat_x_assum `fun_comp C _ _ = _` kall_tac >>
  qpat_x_assum `fun_comp _ _ _ = _` kall_tac >>
  `(!A. A IN D.obj ==> D.id A IN D.hom A A) /\
   (!A B Cc g f. A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\
       g IN D.hom B Cc /\ f IN D.hom A B ==> D.comp A B Cc g f IN D.hom A Cc) /\
   (!A B Cc E f g h. A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\ E IN D.obj /\
       f IN D.hom A B /\ g IN D.hom B Cc /\ h IN D.hom Cc E ==>
       D.comp A B E (D.comp B Cc E h g) f = D.comp A Cc E h (D.comp A B Cc g f)) /\
   (!A B f. A IN D.obj /\ B IN D.obj /\ f IN D.hom A B ==>
       D.comp A A B f (D.id A) = f /\ D.comp A B B (D.id B) f = f)` by
    (qpat_x_assum `is_category D` mp_tac >> rewrite_tac[fagt_2_10_def] >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `?r i j. !X. X IN D.obj ==>
      r X IN Rs /\ r X IN D.obj /\ i X IN D.hom (r X) X /\ j X IN D.hom X (r X) /\
      D.comp X (r X) X (i X) (j X) = D.id X /\
      D.comp (r X) X (r X) (j X) (i X) = D.id (r X) /\
      (X IN Rs ==> r X = X /\ i X = D.id X /\ j X = D.id X)` by
    (simp[GSYM SKOLEM_THM] >> gen_tac >>
     Cases_on `X IN D.obj` >> simp[] >>
     Cases_on `X IN Rs`
     >- (qexistsl_tac [`X`,`D.id X`,`D.id X`] >> simp[])
     >> qpat_x_assum `!X. X IN D.obj ==> ?Y i. _` drule >>
     simp[fagt_A_9_def] >> strip_tac >>
     qexistsl_tac [`Y`,`i`,`j`] >> simp[]) >>
  qabbrev_tac `m = \X Y f. D.comp (r X) Y (r Y) (j Y) (D.comp (r X) X Y f (i X))` >>
  `!A Y R i j u. A IN D.obj /\ Y IN D.obj /\ R IN D.obj /\
       u IN D.hom A Y /\ i IN D.hom R Y /\ j IN D.hom Y R /\
       D.comp Y R Y i j = D.id Y ==>
       D.comp A R Y i (D.comp A Y R j u) = u` by
    (rpt strip_tac >> irule fagt_11_12_aux_37 >> simp[]) >>
  `!X Y f. X IN D.obj /\ Y IN D.obj /\ f IN D.hom X Y ==>
           m X Y f IN D.hom (r X) (r Y)` by
    (rpt strip_tac >> simp[Abbr `m`] >>
     `D.comp (r X) X Y f (i X) IN D.hom (r X) Y` by simp[] >>
     first_assum irule >> simp[]) >>
  `!X Y f. X IN D.obj /\ Y IN D.obj /\ f IN D.hom X Y ==>
           D.comp (r X) (r Y) Y (i Y) (m X Y f) = D.comp (r X) X Y f (i X)` by
    (rpt strip_tac >> simp[Abbr `m`] >>
     `D.comp (r X) X Y f (i X) IN D.hom (r X) Y` by simp[] >>
     first_x_assum irule >> simp[]) >>
  `!X Y Z f g. X IN D.obj /\ Y IN D.obj /\ Z IN D.obj /\
               f IN D.hom X Y /\ g IN D.hom Y Z ==>
           m X Z (D.comp X Y Z g f) =
           D.comp (r X) (r Y) (r Z) (m Y Z g) (m X Y f)` by
    (rpt strip_tac >>
     `m X Y f IN D.hom (r X) (r Y)` by simp[] >>
     `D.comp (r X) (r Y) Y (i Y) (m X Y f) = D.comp (r X) X Y f (i X)` by simp[] >>
     `D.comp (r X) X Y f (i X) IN D.hom (r X) Y` by simp[] >>
     `D.comp (r Y) Y Z g (i Y) IN D.hom (r Y) Z` by simp[] >>
     `D.comp X Y Z g f IN D.hom X Z` by simp[] >>
     `m X Z (D.comp X Y Z g f) =
      D.comp (r X) Z (r Z) (j Z) (D.comp (r X) Y Z g (D.comp (r X) X Y f (i X)))` by
       simp[Abbr `m`] >>
     `D.comp (r X) (r Y) (r Z) (m Y Z g) (m X Y f) =
      D.comp (r X) Z (r Z) (j Z)
        (D.comp (r X) (r Y) Z (D.comp (r Y) Y Z g (i Y)) (m X Y f))` by
       (qpat_x_assum `m X Z _ = _` kall_tac >>
        qpat_x_assum `D.comp _ _ _ (i Y) (m X Y f) = _` kall_tac >>
        simp[Abbr `m`]) >>
     `D.comp (r X) (r Y) Z (D.comp (r Y) Y Z g (i Y)) (m X Y f) =
      D.comp (r X) Y Z g (D.comp (r X) (r Y) Y (i Y) (m X Y f))` by
       (qpat_x_assum `D.comp _ _ _ (i Y) (m X Y f) = _` kall_tac >>
        qpat_x_assum `!A B Cc E f g h. _` irule >> simp[]) >>
     metis_tac[]) >>
  `!X. X IN D.obj ==> m X X (D.id X) = D.id (r X)` by
    (rpt strip_tac >> simp[Abbr `m`]) >>
  `!X Y f. X IN Rs /\ Y IN Rs /\ f IN D.hom X Y ==> m X Y f = f` by
    (rpt strip_tac >> `X IN D.obj /\ Y IN D.obj` by fs[SUBSET_DEF] >>
     simp[Abbr `m`]) >>
  qpat_x_assum `Abbrev (m = _)` kall_tac >>
  `(!A. A IN C.obj ==> C.id A IN C.hom A A) /\
   (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       C.comp A A B f (C.id A) = f /\ C.comp A B B (C.id B) f = f)` by
    (qpat_x_assum `is_category C` mp_tac >> rewrite_tac[fagt_2_10_def] >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!A. A IN C.obj ==> Fn.fobj A IN D.obj` by fs[SUBSET_DEF] >>
  simp[fagt_A_47_def] >>
  qexistsl_tac [`Fn`,
    `<| fobj := (\X. if X IN D.obj then Gn.fobj (r X) else ARB);
        fmor := (\X Y f. if X IN D.obj /\ Y IN D.obj /\ f IN D.hom X Y
                         then Gn.fmor (r X) (r Y) (m X Y f) else ARB) |>`,
    `\A. if A IN C.obj then C.id A else ARB`,
    `\X. if X IN D.obj then i X else ARB`] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (simp[fagt_A_33_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac >> simp[])
  >- (simp[fagt_A_35_def, fun_comp_def, id_functor_def] >> rpt strip_tac >> simp[])
  >- (simp[fagt_A_35_def, fun_comp_def, id_functor_def] >> rpt strip_tac >> simp[])
  >- (rpt strip_tac >> simp[fagt_A_9_def] >> qexists_tac `C.id A` >> simp[])
  >> rpt strip_tac >> simp[fagt_A_9_def] >> qexists_tac `j B` >> simp[]
QED
