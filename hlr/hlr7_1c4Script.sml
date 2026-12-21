Theory hlr7_1c4

Ancestors hlr4_4 hlr4_1 hlr4_1b hlr4_26 hlr4_26c1 hlr5_27 hlr6_4 graph2_2 graph2_2b graph2_3 catA_1 pred_set

(* aux for 7.1-c4: tagged Sets, so a morphism determines its endpoints *)
Definition sm_dom_def:
  sm_dom (m : num set # num set # (num -> num)) = FST m
End

Definition sm_cod_def:
  sm_cod (m : num set # num set # (num -> num)) = FST (SND m)
End

Definition sm_fn_def:
  sm_fn (m : num set # num set # (num -> num)) = SND (SND m)
End

Definition stag_def:
  stag A B f = (A,B,f)
End

Definition sC_def:
  sC = <|
    obj := UNIV;
    hom := (\A B. {m | sm_dom m = A /\ sm_cod m = B /\ sm_fn m IN Sets.hom A B});
    id := (\A. stag A A (Sets.id A));
    comp := (\A B Cc g f.
      stag A Cc (Sets.comp A B Cc (sm_fn g) (sm_fn f)))
  |>
End

Definition sM_def:
  sM = {m | ?A B. m IN sC.hom A B /\ INJ (sm_fn m) A B}
End

(* aux for 7.1-c4 *)
Theorem e71_aux_sC_comp:
  !A B Cc g f.
    sC.comp A B Cc g f =
      stag A Cc (Sets.comp A B Cc (sm_fn g) (sm_fn f))
Proof
  rw[sC_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_sC_id:
  !A. sC.id A = stag A A (Sets.id A)
Proof
  rw[sC_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_sC_obj:
  !A. A IN sC.obj
Proof
  rw[sC_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_smor_hom:
  !m A B. m IN sC.hom A B <=> sm_dom m = A /\ sm_cod m = B /\ sm_fn m IN Sets.hom A B
Proof
  rw[sC_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_stag_hom:
  !A B f. stag A B f IN sC.hom A B <=> f IN Sets.hom A B
Proof
  rw[sC_def, stag_def, sm_dom_def, sm_cod_def, sm_fn_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_smor_eq:
  !m A B. m IN sC.hom A B ==> m = stag A B (sm_fn m)
Proof
  rpt strip_tac >>
  qpat_x_assum `m IN sC.hom A B`
    (strip_assume_tac o REWRITE_RULE [e71_aux_smor_hom]) >>
  Cases_on `m` >> Cases_on `r` >> fs[stag_def, sm_dom_def, sm_cod_def, sm_fn_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_mono_tag:
  !A B f. mono Sets A B f ==> mono sC A B (stag A B f)
Proof
  rw[fagt_A_12_def, e71_aux_sC_comp, e71_aux_stag_hom,
     e71_aux_sC_obj, stag_def, sm_dom_def, sm_cod_def, sm_fn_def,
     fagt_2_15_aux_1] >>
  rpt strip_tac >>
  `f' = stag A' A (sm_fn f')` by metis_tac[e71_aux_smor_eq] >>
  `g = stag A' A (sm_fn g)` by metis_tac[e71_aux_smor_eq] >>
  qpat_x_assum `f' IN sC.hom A' A`
    (strip_assume_tac o REWRITE_RULE [e71_aux_smor_hom]) >>
  qpat_x_assum `g IN sC.hom A' A`
    (strip_assume_tac o REWRITE_RULE [e71_aux_smor_hom]) >>
  `Sets.comp A' A B f (sm_fn f') = Sets.comp A' A B f (sm_fn g)` by
    (qpat_x_assum `Sets.comp A' A B f (SND (SND f')) = _`
       (assume_tac o REWRITE_RULE [GSYM sm_fn_def]) >> metis_tac[]) >>
  `sm_fn f' = sm_fn g` by
    (SIMP_TAC bool_ss [FUN_EQ_THM] >> rpt strip_tac >>
     Cases_on `x IN A'`
     >- (
       `(Sets.comp A' A B f (sm_fn f')) x = (Sets.comp A' A B f (sm_fn g)) x` by
         metis_tac[] >>
       `(Sets.comp A' A B f (sm_fn f')) x = f (sm_fn f' x)` by
         (irule fagt_4_2_aux_comp >> simp[]) >>
       `(Sets.comp A' A B f (sm_fn g)) x = f (sm_fn g x)` by
         (irule fagt_4_2_aux_comp >> simp[]) >>
       `f (sm_fn f' x) = f (sm_fn g x)` by metis_tac[] >>
       `sm_fn f' IN Sets.hom A' A /\ sm_fn g IN Sets.hom A' A` by fs[] >>
       `sm_fn f' x IN A /\ sm_fn g x IN A` by fs[fagt_4_2_aux_hom] >>
       fs[pred_setTheory.INJ_DEF])
     >- (`sm_fn f' IN Sets.hom A' A /\ sm_fn g IN Sets.hom A' A` by fs[] >>
         fs[fagt_4_2_aux_hom])) >>
  metis_tac[]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_sC_cat:
  is_category sC
Proof
  `is_category Sets` by simp[fagt_2_12_c1] >>
  qpat_x_assum `is_category Sets`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rw[fagt_2_10_def, sC_def, stag_def, sm_dom_def, sm_cod_def, sm_fn_def,
     Sets_def, fagt_4_2_aux_hom] >>
  Cases_on `f` >> Cases_on `r` >> fs[FUN_EQ_THM] >>
  rpt strip_tac >> Cases_on `x IN q` >> fs[]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_stag_tuple:
  !m : num set # num set # (num -> num).
    m = stag (sm_dom m) (sm_cod m) (sm_fn m)
Proof
  rpt gen_tac >> Cases_on `m` >> Cases_on `r` >>
  rw[stag_def, sm_dom_def, sm_cod_def, sm_fn_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_sets_obj:
  !A. A IN Sets.obj
Proof
  rw[Sets_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_exu_tag:
  !D X B Cc f f' g g' h k.
    (?x : num set # num set # (num -> num).
       x IN sC.hom D X /\
       sC.comp B D X x (stag B D g') = stag B X h /\
       sC.comp Cc D X x (stag Cc D f') = stag Cc X k) <=>
    (?y : num -> num.
       y IN Sets.hom D X /\
       Sets.comp B D X y g' = h /\
       Sets.comp Cc D X y f' = k)
Proof
  rw[sC_def, stag_def, sm_dom_def, sm_cod_def, sm_fn_def] >>
  eq_tac >> rpt strip_tac
  >- (qexists_tac `SND (SND x)` >> fs[])
  >- (qexists_tac `(D,X,y)` >> fs[])
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_tuple_eq:
  !m D X y.
    FST m = D /\ FST (SND m) = X /\ SND (SND m) = y ==> m = (D,X,y)
Proof
  rpt strip_tac >> Cases_on `m` >> Cases_on `r` >> fs[]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_tuple_eq_k:
  !m X c.
    FST (SND m) = X ==> ((FST m, X, c) = m <=> c = SND (SND m))
Proof
  rpt strip_tac >> Cases_on `m` >> Cases_on `r` >> fs[]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_exu_tag2:
  !D X B Cc f f' g g' h k.
    (?!x : num set # num set # (num -> num).
       x IN sC.hom D X /\
       sC.comp B D X x (stag B D g') = stag B X h /\
       sC.comp Cc D X x (stag Cc D f') = stag Cc X k) <=>
    (?!y : num -> num.
       y IN Sets.hom D X /\
       Sets.comp B D X y g' = h /\
       Sets.comp Cc D X y f' = k)
Proof
  rw[sC_def, stag_def, sm_dom_def, sm_cod_def, sm_fn_def, EXISTS_UNIQUE_THM] >>
  eq_tac >> rpt strip_tac
  >- (qexists_tac `SND (SND x)` >> fs[])
  >- (qpat_x_assum `∀x x'. _`
        (qspecl_then [`(D,X,y)`,`(D,X,y')`] mp_tac) >>
      impl_tac >- fs[] >> fs[])
  >- (qexists_tac `(D,X,y)` >>
      SIMP_TAC bool_ss [pairTheory.FST, pairTheory.SND] >>
      metis_tac[])
  >- (`SND (SND x) = SND (SND x')` by
        (qpat_x_assum `∀y y'. _`
          (qspecl_then [`SND (SND x)`,`SND (SND x')`] mp_tac) >>
         impl_tac >- fs[] >> fs[]) >>
      `x = (D,X,SND (SND x))` by metis_tac[e71_aux_tuple_eq] >>
      `x' = (D,X,SND (SND x'))` by metis_tac[e71_aux_tuple_eq] >>
      metis_tac[])
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_tag_po:
  !A B Cc D f g f' g'.
    is_pushout sC (A,B,Cc,D) (stag A B f, stag A Cc g)
      (stag Cc D f', stag B D g') <=>
    is_pushout Sets (A,B,Cc,D) (f,g) (f',g')
Proof
  rw[fagt_2_16_def, sC_def, e71_aux_stag_tuple, e71_aux_stag_hom, e71_aux_sets_obj,
     stag_def, sm_dom_def, sm_cod_def, sm_fn_def] >>
  eq_tac >> rw[]
  >- (`?!x. x IN sC.hom D X /\
          sC.comp B D X x (stag B D g') = stag B X h /\
          sC.comp Cc D X x (stag Cc D f') = stag Cc X k` by
        (qpat_x_assum `∀h k. _`
           (fn th => qspecl_then [`stag B X h`,`stag Cc X k`] mp_tac th) >>
         (impl_tac >- simp[stag_def, sm_dom_def, sm_cod_def, sm_fn_def]) >>
         strip_tac >>
         fs[sC_def, stag_def, sm_dom_def, sm_cod_def, sm_fn_def,
            e71_aux_smor_hom]) >>
      qspecl_then [`D`,`X`,`B`,`Cc`,`f`,`f'`,`g`,`g'`,`h`,`k`]
        strip_assume_tac e71_aux_exu_tag2 >>
      metis_tac[])
  >- (`h = (FST h, FST (SND h), SND (SND h))` by metis_tac[e71_aux_tuple_eq] >>
      `k = (FST k, FST (SND k), SND (SND k))` by metis_tac[e71_aux_tuple_eq] >>
      `?!y. y IN Sets.hom D (FST (SND h)) /\
             Sets.comp (FST h) D (FST (SND h)) y g' = SND (SND h) /\
             Sets.comp (FST k) D (FST (SND h)) y f' = SND (SND k)` by
        (qpat_x_assum `∀X h' k'. _`
           (fn th => qspecl_then [`FST (SND h)`,`SND (SND h)`,`SND (SND k)`] mp_tac th) >>
         (impl_tac >- simp[stag_def, sm_dom_def, sm_cod_def, sm_fn_def]) >>
         strip_tac >> metis_tac[]) >>
      `?!x. x IN sC.hom D (FST (SND h)) /\
             sC.comp (FST h) D (FST (SND h)) x (stag (FST h) D g') =
               stag (FST h) (FST (SND h)) (SND (SND h)) /\
             sC.comp (FST k) D (FST (SND h)) x (stag (FST k) D f') =
               stag (FST k) (FST (SND h)) (SND (SND k))` by
        (qspecl_then [`D`,`FST (SND h)`,`FST h`,`FST k`,`f`,`f'`,`g`,`g'`,
                      `SND (SND h)`,`SND (SND k)`]
           strip_assume_tac e71_aux_exu_tag2 >>
         metis_tac[]) >>
      fs[sC_def, stag_def, sm_dom_def, sm_cod_def, sm_fn_def,
         e71_aux_smor_hom, e71_aux_tuple_eq_k])
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_exu_tag_pb:
  !X A B Cc f' g' h k.
    (?!x : num set # num set # (num -> num).
       x IN sC.hom X A /\
       sC.comp X A B (stag A B f') x = stag X B h /\
       sC.comp X A Cc (stag A Cc g') x = stag X Cc k) <=>
    (?!y : num -> num.
       y IN Sets.hom X A /\
       Sets.comp X A B f' y = h /\
       Sets.comp X A Cc g' y = k)
Proof
  rw[sC_def, stag_def, sm_dom_def, sm_cod_def, sm_fn_def, EXISTS_UNIQUE_THM] >>
  eq_tac >> rpt strip_tac
  >- (qexists_tac `SND (SND x)` >> fs[])
  >- (qpat_x_assum `∀x x'. _`
        (qspecl_then [`(X,A,y)`,`(X,A,y')`] mp_tac) >>
      impl_tac >- fs[] >> fs[])
  >- (qexists_tac `(X,A,y)` >>
      SIMP_TAC bool_ss [pairTheory.FST, pairTheory.SND] >>
      metis_tac[])
  >- (`SND (SND x) = SND (SND x')` by
        (qpat_x_assum `∀y y'. _`
          (qspecl_then [`SND (SND x)`,`SND (SND x')`] mp_tac) >>
         impl_tac >- fs[] >> fs[]) >>
      `x = (X,A,SND (SND x))` by metis_tac[e71_aux_tuple_eq] >>
      `x' = (X,A,SND (SND x'))` by metis_tac[e71_aux_tuple_eq] >>
      metis_tac[])
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_tag_pb:
  !A B Cc D f g f' g'.
    is_pullback sC (A,B,Cc,D) (stag Cc D f, stag B D g)
      (stag A B f', stag A Cc g') <=>
    is_pullback Sets (A,B,Cc,D) (f,g) (f',g')
Proof
  rw[fagt_2_22_def, sC_def, e71_aux_stag_tuple, e71_aux_stag_hom, e71_aux_sets_obj,
     stag_def, sm_dom_def, sm_cod_def, sm_fn_def] >>
  eq_tac >> rw[]
  >- (`?!x. x IN sC.hom X A /\
          sC.comp X A B (stag A B f') x = stag X B h /\
          sC.comp X A Cc (stag A Cc g') x = stag X Cc k` by
        (qpat_x_assum `∀h k. _`
           (fn th => qspecl_then [`stag X B h`,`stag X Cc k`] mp_tac th) >>
         (impl_tac >- simp[stag_def, sm_dom_def, sm_cod_def, sm_fn_def]) >>
         strip_tac >>
         fs[sC_def, stag_def, sm_dom_def, sm_cod_def, sm_fn_def,
            e71_aux_smor_hom]) >>
      qspecl_then [`X`,`A`,`B`,`Cc`,`f'`,`g'`,`h`,`k`]
        strip_assume_tac e71_aux_exu_tag_pb >>
      metis_tac[])
  >- (`h = (FST h, FST (SND h), SND (SND h))` by metis_tac[e71_aux_tuple_eq] >>
      `k = (FST k, FST (SND k), SND (SND k))` by metis_tac[e71_aux_tuple_eq] >>
      `?!y. y IN Sets.hom (FST h) A /\
             Sets.comp (FST h) A (FST (SND h)) f' y = SND (SND h) /\
             Sets.comp (FST h) A (FST (SND k)) g' y = SND (SND k)` by
        (qpat_x_assum `∀X h' k'. _`
           (fn th =>
              qspecl_then [`FST h`,`SND (SND h)`,`SND (SND k)`] mp_tac th) >>
         (impl_tac >- simp[stag_def, sm_dom_def, sm_cod_def, sm_fn_def]) >>
         strip_tac >> metis_tac[]) >>
      `?!x. x IN sC.hom (FST h) A /\
             sC.comp (FST h) A (FST (SND h)) (stag A (FST (SND h)) f') x =
               stag (FST h) (FST (SND h)) (SND (SND h)) /\
             sC.comp (FST h) A (FST (SND k)) (stag A (FST (SND k)) g') x =
               stag (FST h) (FST (SND k)) (SND (SND k))` by
        (qspecl_then [`FST h`,`A`,`FST (SND h)`,`FST (SND k)`,`f'`,`g'`,
                      `SND (SND h)`,`SND (SND k)`]
           strip_assume_tac e71_aux_exu_tag_pb >>
         metis_tac[]) >>
      fs[sC_def, stag_def, sm_dom_def, sm_cod_def, sm_fn_def,
         e71_aux_smor_hom, e71_aux_tuple_eq_k] >>
      Cases_on `k` >> Cases_on `r` >>
      fs[sC_def, stag_def, sm_dom_def, sm_cod_def, sm_fn_def,
         e71_aux_smor_hom, e71_aux_tuple_eq_k])
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_stag_eq:
  !A B f g. stag A B f = stag A B g ==> f = g
Proof
  rw[stag_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_stag_eq_iff:
  !A B f g. stag A B f = stag A B g <=> f = g
Proof
  rw[stag_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_sM_mem:
  !m A B. m IN sM /\ m IN sC.hom A B ==> INJ (sm_fn m) A B
Proof
  rw[sM_def, e71_aux_smor_hom] >> metis_tac[]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_iso_M:
  !A B m. iso sC A B m ==> m IN sM
Proof
  rpt strip_tac >>
  qpat_x_assum `iso sC A B m`
    (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  `m IN sC.hom A B` by fs[] >>
  `j IN sC.hom B A` by fs[] >>
  `Sets.comp A B A (sm_fn j) (sm_fn m) = Sets.id A` by
    (qpat_x_assum `sC.comp A B A j m = sC.id A`
       (assume_tac o REWRITE_RULE [e71_aux_sC_comp, e71_aux_sC_id]) >>
     metis_tac[e71_aux_stag_eq]) >>
  `m = stag A B (sm_fn m)` by metis_tac[e71_aux_smor_eq] >>
  `j = stag B A (sm_fn j)` by metis_tac[e71_aux_smor_eq] >>
  `sm_fn m IN Sets.hom A B /\ sm_fn j IN Sets.hom B A` by
    fs[e71_aux_smor_hom] >>
  `INJ (sm_fn m) A B` by
    (rw[pred_setTheory.INJ_DEF]
     >- fs[fagt_4_2_aux_hom]
     >- (`(Sets.comp A B A (sm_fn j) (sm_fn m)) x = (Sets.id A) x` by
           metis_tac[] >>
         `(Sets.comp A B A (sm_fn j) (sm_fn m)) y = (Sets.id A) y` by
           metis_tac[] >>
         fs[Sets_def, fagt_4_2_aux_comp] >>
         `sm_fn j (sm_fn m x) = x` by (Cases_on `x IN A` >> fs[]) >>
         `sm_fn j (sm_fn m y) = y` by (Cases_on `y IN A` >> fs[]) >>
         metis_tac[])) >>
  rw[sM_def] >> qexistsl_tac [`A`,`B`] >> fs[]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_sM_hom:
  !A B m. m IN sM /\ m IN sC.hom A B ==> INJ (sm_fn m) A B /\ sm_fn m IN Sets.hom A B
Proof
  rpt strip_tac >> metis_tac[e71_aux_sM_mem, e71_aux_smor_hom]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl1:
  !A B m.
    A IN sC.obj /\ B IN sC.obj /\ m IN sC.hom A B /\ m IN sM ==>
    mono sC A B m
Proof
  rpt strip_tac >>
  `INJ (sm_fn m) A B /\ sm_fn m IN Sets.hom A B` by metis_tac[e71_aux_sM_hom] >>
  `mono Sets A B (sm_fn m)` by fs[fagt_2_15_aux_1] >>
  `m = stag A B (sm_fn m)` by metis_tac[e71_aux_smor_eq] >>
  metis_tac[e71_aux_mono_tag]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl3:
  !A B Cc f g.
    A IN sC.obj /\ B IN sC.obj /\ Cc IN sC.obj /\
    f IN sC.hom A B /\ g IN sC.hom B Cc /\ f IN sM /\ g IN sM ==>
    sC.comp A B Cc g f IN sM
Proof
  rpt strip_tac >>
  `INJ (sm_fn f) A B /\ sm_fn f IN Sets.hom A B` by metis_tac[e71_aux_sM_hom] >>
  `INJ (sm_fn g) B Cc /\ sm_fn g IN Sets.hom B Cc` by metis_tac[e71_aux_sM_hom] >>
  `sm_fn (sC.comp A B Cc g f) = Sets.comp A B Cc (sm_fn g) (sm_fn f)` by
    (rw[e71_aux_sC_comp, stag_def, sm_fn_def]) >>
  `INJ (Sets.comp A B Cc (sm_fn g) (sm_fn f)) A Cc` by
    (rw[pred_setTheory.INJ_DEF]
     >- (
       `(Sets.comp A B Cc (sm_fn g) (sm_fn f)) x = (sm_fn g) ((sm_fn f) x)` by
          (irule fagt_4_2_aux_comp >> simp[]) >>
       `(sm_fn f) x IN B` by fs[fagt_4_2_aux_hom] >>
       fs[fagt_4_2_aux_hom])
     >- (
       `(Sets.comp A B Cc (sm_fn g) (sm_fn f)) x = (sm_fn g) ((sm_fn f) x)` by
          (irule fagt_4_2_aux_comp >> simp[]) >>
       `(Sets.comp A B Cc (sm_fn g) (sm_fn f)) y = (sm_fn g) ((sm_fn f) y)` by
          (irule fagt_4_2_aux_comp >> simp[]) >>
       `(sm_fn f) x IN B /\ (sm_fn f) y IN B` by fs[fagt_4_2_aux_hom] >>
       fs[pred_setTheory.INJ_DEF])) >>
  `sC.comp A B Cc g f IN sC.hom A Cc` by
    metis_tac[e71_aux_sC_cat, fagt_2_10_def] >>
  rw[sM_def] >> qexistsl_tac [`A`,`Cc`] >> fs[] >> metis_tac[]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl4:
  !A B Cc f g.
    A IN sC.obj /\ B IN sC.obj /\ Cc IN sC.obj /\
    f IN sC.hom A B /\ g IN sC.hom B Cc /\
    sC.comp A B Cc g f IN sM /\ g IN sM ==> f IN sM
Proof
  rpt strip_tac >>
  `sC.comp A B Cc g f IN sC.hom A Cc` by
    metis_tac[e71_aux_sC_cat, fagt_2_10_def] >>
  `INJ (sm_fn (sC.comp A B Cc g f)) A Cc /\
   sm_fn (sC.comp A B Cc g f) IN Sets.hom A Cc` by metis_tac[e71_aux_sM_hom] >>
  `sm_fn (sC.comp A B Cc g f) = Sets.comp A B Cc (sm_fn g) (sm_fn f)` by
    (rw[e71_aux_sC_comp, stag_def, sm_fn_def]) >>
  `INJ (Sets.comp A B Cc (sm_fn g) (sm_fn f)) A Cc` by metis_tac[] >>
  `INJ (sm_fn g) B Cc /\ sm_fn g IN Sets.hom B Cc` by metis_tac[e71_aux_sM_hom] >>
  `sm_fn f IN Sets.hom A B` by fs[e71_aux_smor_hom] >>
  `INJ (sm_fn f) A B` by
    (rw[pred_setTheory.INJ_DEF]
     >- fs[fagt_4_2_aux_hom]
     >- (
       `(Sets.comp A B Cc (sm_fn g) (sm_fn f)) x = (sm_fn g) ((sm_fn f) x)` by
          (irule fagt_4_2_aux_comp >> simp[]) >>
       `(Sets.comp A B Cc (sm_fn g) (sm_fn f)) y = (sm_fn g) ((sm_fn f) y)` by
          (irule fagt_4_2_aux_comp >> simp[]) >>
       `(Sets.comp A B Cc (sm_fn g) (sm_fn f)) x =
        (Sets.comp A B Cc (sm_fn g) (sm_fn f)) y` by fs[] >>
       metis_tac[pred_setTheory.INJ_DEF])) >>
  rw[sM_def] >> qexistsl_tac [`A`,`B`] >> fs[]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl2:
  !A B A' B' f i j.
    A IN sC.obj /\ B IN sC.obj /\ A' IN sC.obj /\ B' IN sC.obj /\
    f IN sC.hom A B /\ f IN sM /\ iso sC A' A i /\ iso sC B B' j ==>
    sC.comp A' B B' j (sC.comp A' A B f i) IN sM
Proof
  rpt strip_tac >>
  `i IN sM` by metis_tac[e71_aux_iso_M] >>
  `j IN sM` by metis_tac[e71_aux_iso_M] >>
  `i IN sC.hom A' A` by metis_tac[fagt_A_9_def] >>
  `j IN sC.hom B B'` by metis_tac[fagt_A_9_def] >>
  `sC.comp A' A B f i IN sC.hom A' B` by
    metis_tac[e71_aux_sC_cat, fagt_2_10_def] >>
  `sC.comp A' A B f i IN sM` by
    metis_tac[e71_aux_cl3, e71_aux_sC_obj] >>
  metis_tac[e71_aux_cl3, e71_aux_sC_obj]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl5:
  !A B Cc m f.
    A IN sC.obj /\ B IN sC.obj /\ Cc IN sC.obj /\
    m IN sC.hom A B /\ f IN sC.hom A Cc /\ (m IN sM \/ f IN sM) ==>
    ?D f' g'. is_pushout sC (A,B,Cc,D) (m,f) (f',g')
Proof
  rpt gen_tac >> disch_tac >>
  qspecl_then [`A`,`B`,`Cc`,`sm_fn m`,`sm_fn f`] mp_tac fagt_4_2_aux_can_po >>
  impl_tac >- (rpt conj_tac >> fs[e71_aux_smor_hom, INFINITE_NUM_UNIV]) >>
  strip_tac >>
  `m = stag A B (sm_fn m)` by metis_tac[e71_aux_smor_eq] >>
  `f = stag A Cc (sm_fn f)` by metis_tac[e71_aux_smor_eq] >>
  qexistsl_tac [`D0`,`stag Cc D0 f0'`,`stag B D0 g0'`] >>
  metis_tac[e71_aux_tag_po]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl6:
  !B Cc D f g.
    B IN sC.obj /\ Cc IN sC.obj /\ D IN sC.obj /\
    f IN sC.hom Cc D /\ g IN sC.hom B D /\ (f IN sM \/ g IN sM) ==>
    ?A f' g'. is_pullback sC (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt gen_tac >> disch_tac >>
  `INFINITE univ(:num)` by simp[INFINITE_NUM_UNIV] >>
  `?p : num # num -> num. pb_inj p` by metis_tac[pb_exists_p] >>
  `sm_fn f IN Sets.hom Cc D /\ sm_fn g IN Sets.hom B D` by
    fs[e71_aux_smor_hom] >>
  `is_pullback Sets (pb_set p Cc B (sm_fn f) (sm_fn g),B,Cc,D)
      (sm_fn f,sm_fn g)
      (pb_pr2 p (pb_set p Cc B (sm_fn f) (sm_fn g)),
       pb_pr1 p (pb_set p Cc B (sm_fn f) (sm_fn g)))` by
    metis_tac[pb_sets_pb] >>
  qexistsl_tac [`pb_set p Cc B (sm_fn f) (sm_fn g)`,
    `stag (pb_set p Cc B (sm_fn f) (sm_fn g)) B
      (pb_pr2 p (pb_set p Cc B (sm_fn f) (sm_fn g)))`,
    `stag (pb_set p Cc B (sm_fn f) (sm_fn g)) Cc
      (pb_pr1 p (pb_set p Cc B (sm_fn f) (sm_fn g)))`] >>
  `f = stag Cc D (sm_fn f) /\ g = stag B D (sm_fn g)` by
    metis_tac[e71_aux_smor_eq] >>
  metis_tac[e71_aux_tag_pb]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl7:
  !A B Cc D m f n g.
    is_pushout sC (A,B,Cc,D) (m,f) (n,g) /\ (m IN sM \/ f IN sM) ==>
    (m IN sM ==> n IN sM) /\ (f IN sM ==> g IN sM)
Proof
  rpt gen_tac >> disch_tac >>
  `m IN sC.hom A B` by metis_tac[fagt_2_16_def] >>
  `f IN sC.hom A Cc` by metis_tac[fagt_2_16_def] >>
  `n IN sC.hom Cc D` by metis_tac[fagt_2_16_def] >>
  `g IN sC.hom B D` by metis_tac[fagt_2_16_def] >>
  `m = stag A B (sm_fn m) /\ f = stag A Cc (sm_fn f) /\
   n = stag Cc D (sm_fn n) /\ g = stag B D (sm_fn g)` by
    (rpt conj_tac >> metis_tac[e71_aux_smor_eq]) >>
  `is_pushout Sets (A,B,Cc,D) (sm_fn m,sm_fn f) (sm_fn n,sm_fn g)` by
    metis_tac[e71_aux_tag_po] >>
  conj_tac
  >- (strip_tac >>
      `INJ (sm_fn m) A B` by metis_tac[e71_aux_sM_mem] >>
      `INJ (sm_fn n) Cc D` by
        (qspecl_then [`A`,`B`,`Cc`,`D`,`sm_fn m`,`sm_fn f`,`sm_fn n`,`sm_fn g`]
           mp_tac fagt_4_2_aux_mpo >>
         impl_tac >- (rpt conj_tac >> fs[INFINITE_NUM_UNIV]) >>
         strip_tac >> fs[]) >>
      rw[sM_def] >> qexistsl_tac [`Cc`,`D`] >> fs[] >> metis_tac[])
  >- (strip_tac >>
      `INJ (sm_fn f) A Cc` by metis_tac[e71_aux_sM_mem] >>
      `is_pushout Sets (A,Cc,B,D) (sm_fn f,sm_fn m) (sm_fn g,sm_fn n)` by
        metis_tac[fagt_4_26_c1, fagt_2_12_c1] >>
      `INJ (sm_fn g) B D` by
        (qspecl_then [`A`,`Cc`,`B`,`D`,`sm_fn f`,`sm_fn m`,`sm_fn g`,`sm_fn n`]
           mp_tac fagt_4_2_aux_mpo >>
         impl_tac >- (rpt conj_tac >> fs[INFINITE_NUM_UNIV]) >>
         strip_tac >> fs[]) >>
      rw[sM_def] >> qexistsl_tac [`B`,`D`] >> fs[] >> metis_tac[])
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl8:
  !A B Cc D f g f' g'.
    is_pullback sC (A,B,Cc,D) (f,g) (f',g') /\ (f IN sM \/ g IN sM) ==>
    (f IN sM ==> f' IN sM) /\ (g IN sM ==> g' IN sM)
Proof
  rpt gen_tac >> disch_tac >>
  `f IN sC.hom Cc D` by metis_tac[fagt_2_22_def] >>
  `g IN sC.hom B D` by metis_tac[fagt_2_22_def] >>
  `f' IN sC.hom A B` by metis_tac[fagt_2_22_def] >>
  `g' IN sC.hom A Cc` by metis_tac[fagt_2_22_def] >>
  `f = stag Cc D (sm_fn f) /\ g = stag B D (sm_fn g) /\
   f' = stag A B (sm_fn f') /\ g' = stag A Cc (sm_fn g')` by
    (rpt conj_tac >> metis_tac[e71_aux_smor_eq]) >>
  `is_pullback Sets (A,B,Cc,D) (sm_fn f,sm_fn g) (sm_fn f',sm_fn g')` by
    metis_tac[e71_aux_tag_pb] >>
  conj_tac
  >- (strip_tac >>
      `INJ (sm_fn f) Cc D` by metis_tac[e71_aux_sM_mem] >>
      `INJ (sm_fn f') A B` by
        metis_tac[fagt_4_2_aux_pb_inj] >>
      rw[sM_def] >> qexistsl_tac [`A`,`B`] >> fs[] >> metis_tac[])
  >- (strip_tac >>
      `INJ (sm_fn g) B D` by metis_tac[e71_aux_sM_mem] >>
      `is_pullback Sets (A,Cc,B,D) (sm_fn g,sm_fn f) (sm_fn g',sm_fn f')` by
        metis_tac[fagt_4_26_c1, fagt_2_12_c1] >>
      `INJ (sm_fn g') A Cc` by
        metis_tac[fagt_4_2_aux_pb_inj] >>
      rw[sM_def] >> qexistsl_tac [`A`,`Cc`] >> fs[] >> metis_tac[])
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_vk_transpose:
  !(C : ('o,'m) cat) A B Cc D m f g n.
    is_category C ==>
    (is_van_kampen_square C A B Cc D m f g n <=>
     is_van_kampen_square C A Cc B D f m n g)
Proof
  rpt gen_tac >> strip_tac >>
  rw[fagt_4_1_def] >> metis_tac[fagt_4_26_c1]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_sC_comp_Sets:
  !A B Cc g f.
    sm_fn (sC.comp A B Cc g f) =
      Sets.comp A B Cc (sm_fn g) (sm_fn f)
Proof
  rw[e71_aux_sC_comp, stag_def, sm_fn_def]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_sC_comp_eq_Sets:
  !A B Cc g f A' B' Cc' g' f'.
    A = A' /\ Cc = Cc' /\
    sC.comp A B Cc g f = sC.comp A' B' Cc' g' f' ==>
    Sets.comp A B Cc (sm_fn g) (sm_fn f) =
    Sets.comp A' B' Cc' (sm_fn g') (sm_fn f')
Proof
  rpt strip_tac >>
  `sm_fn (sC.comp A B Cc g f) = sm_fn (sC.comp A' B' Cc' g' f')` by metis_tac[] >>
  fs[e71_aux_sC_comp_Sets]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_pb_iff:
  !A B Cc D f g f' g'.
    f IN sC.hom Cc D /\ g IN sC.hom B D /\
    f' IN sC.hom A B /\ g' IN sC.hom A Cc ==>
    (is_pullback sC (A,B,Cc,D) (f,g) (f',g') <=>
     is_pullback Sets (A,B,Cc,D)
       (sm_fn f,sm_fn g) (sm_fn f',sm_fn g'))
Proof
  rpt strip_tac >>
  `f = stag Cc D (sm_fn f)` by metis_tac[e71_aux_smor_eq] >>
  `g = stag B D (sm_fn g)` by metis_tac[e71_aux_smor_eq] >>
  `f' = stag A B (sm_fn f')` by metis_tac[e71_aux_smor_eq] >>
  `g' = stag A Cc (sm_fn g')` by metis_tac[e71_aux_smor_eq] >>
  metis_tac[e71_aux_tag_pb]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_tag_po_raw:
  !A B Cc D f g f' g'.
    is_pushout sC (A,B,Cc,D) ((A,B,f),(A,Cc,g)) ((Cc,D,f'),(B,D,g')) <=>
    is_pushout Sets (A,B,Cc,D) (f,g) (f',g')
Proof
  rw[REWRITE_RULE [stag_def] e71_aux_tag_po]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_tag_pb_raw:
  !A B Cc D f g f' g'.
    is_pullback sC (A,B,Cc,D) ((Cc,D,f),(B,D,g)) ((A,B,f'),(A,Cc,g')) <=>
    is_pullback Sets (A,B,Cc,D) (f,g) (f',g')
Proof
  rw[REWRITE_RULE [stag_def] e71_aux_tag_pb]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_vk_tag_fwd:
  !A B Cc D m f g n.
    is_van_kampen_square Sets A B Cc D m f g n ==>
    is_van_kampen_square sC A B Cc D
      (stag A B m) (stag A Cc f) (stag B D g) (stag Cc D n)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_van_kampen_square Sets A B Cc D m f g n`
    (strip_assume_tac o REWRITE_RULE [fagt_4_1_def]) >>
  rw[fagt_4_1_def, e71_aux_tag_po, e71_aux_tag_pb, e71_aux_smor_eq,
     e71_aux_smor_hom, e71_aux_stag_tuple, e71_aux_stag_hom,
     stag_def, sm_dom_def, sm_cod_def, sm_fn_def] >>
  `a = stag (FST a) (FST (SND a)) (SND (SND a))` by
    metis_tac[e71_aux_stag_tuple, sm_dom_def, sm_cod_def, sm_fn_def] >>
  `b = stag (FST b) (FST (SND b)) (SND (SND b))` by
    metis_tac[e71_aux_stag_tuple, sm_dom_def, sm_cod_def, sm_fn_def] >>
  `c = stag (FST c) (FST (SND c)) (SND (SND c))` by
    metis_tac[e71_aux_stag_tuple, sm_dom_def, sm_cod_def, sm_fn_def] >>
  `d = stag (FST d) (FST (SND d)) (SND (SND d))` by
    metis_tac[e71_aux_stag_tuple, sm_dom_def, sm_cod_def, sm_fn_def] >>
  `m' = stag (FST m') (FST (SND m')) (SND (SND m'))` by
    metis_tac[e71_aux_stag_tuple, sm_dom_def, sm_cod_def, sm_fn_def] >>
  `f' = stag (FST f') (FST (SND f')) (SND (SND f'))` by
    metis_tac[e71_aux_stag_tuple, sm_dom_def, sm_cod_def, sm_fn_def] >>
  `g' = stag (FST g') (FST (SND g')) (SND (SND g'))` by
    metis_tac[e71_aux_stag_tuple, sm_dom_def, sm_cod_def, sm_fn_def] >>
  `n' = stag (FST n') (FST (SND n')) (SND (SND n'))` by
    metis_tac[e71_aux_stag_tuple, sm_dom_def, sm_cod_def, sm_fn_def] >>
  qpat_x_assum `∀A' B' Cc' D' a' b' c' d' m' f' g' n'. _`
    (fn th =>
       qspecl_then
         [`FST a`,`FST b`,`FST c`,`FST d`,
          `SND (SND a)`,`SND (SND b)`,`SND (SND c)`,`SND (SND d)`,
          `SND (SND m')`,`SND (SND f')`,`SND (SND g')`,`SND (SND n')`]
         mp_tac th) >>
  (impl_tac >- (
     fs[e71_aux_sets_obj, e71_aux_smor_hom, e71_aux_stag_tuple,
        e71_aux_tag_pb, e71_aux_stag_eq_iff, e71_aux_sC_comp,
        stag_def, sm_dom_def, sm_cod_def, sm_fn_def,
        pairTheory.FST, pairTheory.SND] >>
     `f IN Sets.hom (FST (SND a)) (FST (SND c)) /\
      m IN Sets.hom (FST (SND a)) (FST (SND b))` by
       metis_tac[fagt_2_16_def] >>
     `(FST (SND a),FST (SND c),f) IN sC.hom (FST (SND a)) (FST (SND c)) /\
      c IN sC.hom (FST c) (FST (SND c)) /\
      f' IN sC.hom (FST a) (FST c) /\
      a IN sC.hom (FST a) (FST (SND a)) /\
      (FST (SND a),FST (SND b),m) IN sC.hom (FST (SND a)) (FST (SND b)) /\
      b IN sC.hom (FST b) (FST (SND b)) /\
      m' IN sC.hom (FST a) (FST b)` by
       fs[e71_aux_smor_hom, sm_dom_def, sm_cod_def, sm_fn_def, stag_def] >>
     rpt conj_tac >>
     metis_tac[e71_aux_pb_iff, sm_fn_def, pairTheory.FST, pairTheory.SND])) >>
  strip_tac >>
  `m' = (FST a, FST b, SND (SND m'))` by
    (irule e71_aux_tuple_eq >> fs[]) >>
  `f' = (FST a, FST c, SND (SND f'))` by
    (irule e71_aux_tuple_eq >> fs[]) >>
  `n' = (FST c, FST d, SND (SND n'))` by
    (irule e71_aux_tuple_eq >> fs[]) >>
  `g' = (FST b, FST d, SND (SND g'))` by
    (irule e71_aux_tuple_eq >> fs[]) >>
  `a = (FST a, FST (SND a), SND (SND a))` by
    (irule e71_aux_tuple_eq >> fs[]) >>
  `b = (FST b, FST (SND b), SND (SND b))` by
    (irule e71_aux_tuple_eq >> fs[]) >>
  `c = (FST c, FST (SND c), SND (SND c))` by
    (irule e71_aux_tuple_eq >> fs[]) >>
  `d = (FST d, FST (SND d), SND (SND d))` by
    (irule e71_aux_tuple_eq >> fs[]) >>
  Cases_on `a` >> Cases_on `r` >>
  Cases_on `b` >> Cases_on `r` >>
  Cases_on `c` >> Cases_on `r` >>
  Cases_on `d` >> Cases_on `r` >>
  Cases_on `m'` >> Cases_on `r` >>
  Cases_on `f'` >> Cases_on `r` >>
  Cases_on `g'` >> Cases_on `r` >>
  Cases_on `n'` >> Cases_on `r` >>
  fs[e71_aux_tag_po_raw, e71_aux_tag_pb_raw, stag_def, sm_fn_def,
     pairTheory.FST, pairTheory.SND]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl9_m:
  !A B Cc D m f g n.
    is_pushout sC (A,B,Cc,D) (m,f) (n,g) /\
    INJ (sm_fn m) A B ==>
    is_van_kampen_square sC A B Cc D m f g n
Proof
  rpt gen_tac >> disch_tac >>
  `m IN sC.hom A B` by metis_tac[fagt_2_16_def] >>
  `f IN sC.hom A Cc` by metis_tac[fagt_2_16_def] >>
  `n IN sC.hom Cc D` by metis_tac[fagt_2_16_def] >>
  `g IN sC.hom B D` by metis_tac[fagt_2_16_def] >>
  `m = stag A B (sm_fn m) /\ f = stag A Cc (sm_fn f) /\
   n = stag Cc D (sm_fn n) /\ g = stag B D (sm_fn g)` by
    (rpt conj_tac >> metis_tac[e71_aux_smor_eq]) >>
  `is_pushout Sets (A,B,Cc,D) (sm_fn m,sm_fn f) (sm_fn n,sm_fn g)` by
    metis_tac[e71_aux_tag_po] >>
  `INFINITE univ(:num)` by simp[INFINITE_NUM_UNIV] >>
  `sm_fn m IN Sets.hom A B` by fs[e71_aux_smor_hom] >>
  `mono Sets A B (sm_fn m)` by fs[fagt_2_15_aux_1] >>
  `is_van_kampen_square Sets A B Cc D
     (sm_fn m) (sm_fn f) (sm_fn g) (sm_fn n)` by
    metis_tac[fagt_4_2] >>
  `is_van_kampen_square sC A B Cc D
     (stag A B (sm_fn m)) (stag A Cc (sm_fn f))
     (stag B D (sm_fn g)) (stag Cc D (sm_fn n))` by
    metis_tac[e71_aux_vk_tag_fwd] >>
  metis_tac[]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl9_f:
  !A B Cc D m f g n.
    is_pushout sC (A,B,Cc,D) (m,f) (n,g) /\
    INJ (sm_fn f) A Cc ==>
    is_van_kampen_square sC A B Cc D m f g n
Proof
  rpt gen_tac >> disch_tac >>
  `m IN sC.hom A B` by metis_tac[fagt_2_16_def] >>
  `f IN sC.hom A Cc` by metis_tac[fagt_2_16_def] >>
  `n IN sC.hom Cc D` by metis_tac[fagt_2_16_def] >>
  `g IN sC.hom B D` by metis_tac[fagt_2_16_def] >>
  `m = stag A B (sm_fn m) /\ f = stag A Cc (sm_fn f) /\
   n = stag Cc D (sm_fn n) /\ g = stag B D (sm_fn g)` by
    (rpt conj_tac >> metis_tac[e71_aux_smor_eq]) >>
  `is_pushout Sets (A,B,Cc,D) (sm_fn m,sm_fn f) (sm_fn n,sm_fn g)` by
    metis_tac[e71_aux_tag_po] >>
  `INFINITE univ(:num)` by simp[INFINITE_NUM_UNIV] >>
  `sm_fn f IN Sets.hom A Cc` by fs[e71_aux_smor_hom] >>
  `mono Sets A Cc (sm_fn f)` by fs[fagt_2_15_aux_1] >>
  `is_pushout Sets (A,Cc,B,D)
     (sm_fn f, sm_fn m) (sm_fn g, sm_fn n)` by
    metis_tac[fagt_4_26_c1, fagt_2_12_c1] >>
  `is_van_kampen_square Sets A Cc B D
     (sm_fn f) (sm_fn m) (sm_fn n) (sm_fn g)` by
    metis_tac[fagt_4_2] >>
  `is_van_kampen_square Sets A B Cc D
     (sm_fn m) (sm_fn f) (sm_fn g) (sm_fn n)` by
    metis_tac[e71_aux_vk_transpose, fagt_2_12_c1] >>
  `is_van_kampen_square sC A B Cc D
     (stag A B (sm_fn m)) (stag A Cc (sm_fn f))
     (stag B D (sm_fn g)) (stag Cc D (sm_fn n))` by
    metis_tac[e71_aux_vk_tag_fwd] >>
  metis_tac[]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_cl9:
  !A B Cc D m f g n.
    is_pushout sC (A,B,Cc,D) (m,f) (n,g) /\ (m IN sM \/ f IN sM) ==>
    is_van_kampen_square sC A B Cc D m f g n
Proof
  rpt gen_tac >> disch_tac >>
  `is_pushout sC (A,B,Cc,D) (m,f) (n,g)` by metis_tac[] >>
  `m IN sC.hom A B` by metis_tac[fagt_2_16_def] >>
  `f IN sC.hom A Cc` by metis_tac[fagt_2_16_def] >>
  `(m IN sM ==> INJ (sm_fn m) A B) /\
   (f IN sM ==> INJ (sm_fn f) A Cc)` by
    (rpt strip_tac >> metis_tac[e71_aux_sM_hom]) >>
  `INJ (sm_fn m) A B \/ INJ (sm_fn f) A Cc` by metis_tac[] >>
  metis_tac[e71_aux_cl9_m, e71_aux_cl9_f]
QED

(* aux for 7.1-c4 *)
Theorem e71_aux_sC_adh:
  is_adhesive_hlr_category sC sM
Proof
  rw[fagt_4_9_def] >>
  metis_tac[e71_aux_cl1, e71_aux_cl2, e71_aux_cl3, e71_aux_cl4,
            e71_aux_cl5, e71_aux_cl6, e71_aux_cl7, e71_aux_cl8,
            e71_aux_cl9]
QED

(* aux for 7.1-c4: concrete failure of M-M' decomposition in sC *)
Definition e71_A_def:
  e71_A = (EMPTY : num set)
End
Definition e71_B_def:
  e71_B = (EMPTY : num set)
End
Definition e71_C_def:
  e71_C = {0n}
End
Definition e71_E_def:
  e71_E = {1n}
End
Definition e71_F_def:
  e71_F = {0n;1n}
End
Definition e71_D_def:
  e71_D = {2n;3n}
End

Definition e71_kf_def:
  e71_kf = (\x. ARB)
End
Definition e71_lf_def:
  e71_lf = (\x. ARB)
End
Definition e71_rf_def:
  e71_rf = (\x. ARB)
End
Definition e71_sf_def:
  e71_sf = (\x. ARB)
End
Definition e71_uf_def:
  e71_uf = (\x. if x = 0n then 2n else ARB)
End
Definition e71_vf_def:
  e71_vf = (\x. if x = 1n then 1n else ARB)
End
Definition e71_wf_def:
  e71_wf = (\x. if x = 2n then 0n else if x = 3n then 0n else ARB)
End
Definition e71_k_def:
  e71_k = stag e71_A e71_B e71_kf
End
Definition e71_l_def:
  e71_l = stag e71_A e71_C e71_lf
End
Definition e71_r_def:
  e71_r = stag e71_B e71_E e71_rf
End
Definition e71_s_def:
  e71_s = stag e71_B e71_D e71_sf
End
Definition e71_u_def:
  e71_u = stag e71_C e71_D e71_uf
End
Definition e71_v_def:
  e71_v = stag e71_E e71_F e71_vf
End
Definition e71_w_def:
  e71_w = stag e71_D e71_F e71_wf
End

Definition e71_f2_def:
  e71_f2 = (\x. if x = 0n then 0n else ARB)
End

Theorem e71_aux_top_po:
  is_pushout Sets (e71_A,e71_E,e71_C,e71_F)
    (e71_kf,e71_lf) (e71_f2,e71_vf)
Proof
  rw[fagt_2_16_def, Sets_def, e71_A_def, e71_E_def, e71_C_def, e71_F_def,
     e71_kf_def, e71_lf_def, e71_f2_def, e71_vf_def, EXISTS_UNIQUE_THM] >|
  [ (qexists_tac `\z. if z = 0n then k 0 else if z = 1n then h 1 else ARB` >>
     rpt conj_tac
     >- (rpt strip_tac >> Cases_on `x' = 0n` >> Cases_on `x' = 1n` >> fs[])
     >- (rpt strip_tac >> Cases_on `x' = 0n` >> Cases_on `x' = 1n` >> fs[])
     >- (rw[FUN_EQ_THM] >> rpt strip_tac >> Cases_on `x' = 0n` >>
         Cases_on `x' = 1n` >> fs[])
     >- (rw[FUN_EQ_THM] >> rpt strip_tac >> Cases_on `x' = 0n` >>
         Cases_on `x' = 1n` >> fs[])),
    (rpt strip_tac >>
     `(λz. if z = 1n then x 1 else ARB) 1 =
      (λz. if z = 1n then x' 1 else ARB) 1` by metis_tac[] >>
     `(λz. if z = 0n then x 0 else ARB) 0 =
      (λz. if z = 0n then x' 0 else ARB) 0` by metis_tac[] >>
     rw[FUN_EQ_THM] >> rpt strip_tac >>
     Cases_on `x'' = 0n` >> Cases_on `x'' = 1n` >> fs[]) ]
QED

Theorem e71_aux_bottom_pb:
  is_pullback Sets (e71_B,e71_E,e71_D,e71_F)
    (e71_wf,e71_vf) (e71_rf,e71_sf)
Proof
  rw[fagt_2_22_def, Sets_def, e71_A_def, e71_B_def, e71_C_def, e71_D_def,
     e71_E_def, e71_F_def, e71_wf_def, e71_vf_def, e71_rf_def, e71_sf_def] >>
  `∀z. z NOTIN X` by
    (rpt gen_tac >> strip_tac >>
     `h z = 1` by fs[] >>
     `k z = 2 \/ k z = 3` by fs[] >>
     `(λx. if x IN X then if k x = 2n then 0n else if k x = 3n then 0n else ARB else ARB) z =
      (λx. if x IN X then if h x = 1n then 1n else ARB else ARB) z` by metis_tac[] >>
     Cases_on `z IN X` >> Cases_on `h z = 1n` >>
     Cases_on `k z = 2n` >> Cases_on `k z = 3n` >> fs[]) >>
  `X = EMPTY` by (rw[pred_setTheory.EXTENSION] >> metis_tac[]) >>
  rw[EXISTS_UNIQUE_THM, FUN_EQ_THM] >>
  qexists_tac `\z. ARB` >> simp[]
QED

Theorem e71_aux_ue:
  !(P : (num -> num) -> bool) a b.
    (?!x. P x) /\ P a /\ P b ==> a = b
Proof
  rw[EXISTS_UNIQUE_THM] >> metis_tac[]
QED

Theorem e71_aux_not_left:
  ~ is_pushout Sets (e71_A,e71_B,e71_C,e71_D)
      (e71_kf,e71_lf) (e71_uf,e71_sf)
Proof
  strip_tac >>
  qpat_x_assum `is_pushout Sets (e71_A,e71_B,e71_C,e71_D)
      (e71_kf,e71_lf) (e71_uf,e71_sf)`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `∀X h k. _`
    (qspecl_then [`{0n;1n}`, `\z. ARB`,
                  `\z. if z = 0n then 0n else ARB`] mp_tac) >>
  impl_tac >- rw[Sets_def, e71_A_def, e71_B_def, e71_C_def, e71_D_def,
                  e71_kf_def, e71_lf_def] >>
  strip_tac >>
  qpat_x_assum
    `?!(x : num -> num).
       x IN Sets.hom e71_D {0n;1n} /\
       Sets.comp e71_B e71_D {0n;1n} x e71_sf = (\z. ARB) /\
       Sets.comp e71_C e71_D {0n;1n} x e71_uf =
         (\z. if z = 0n then 0n else ARB)`
    (strip_assume_tac o REWRITE_RULE [EXISTS_UNIQUE_THM]) >>
  `(\z. if z = 2n then 0n else if z = 3n then 0n else ARB) IN
     Sets.hom e71_D {0n;1n} ∧
   (\z. if z = 2n then 0n else if z = 3n then 1n else ARB) IN
     Sets.hom e71_D {0n;1n}` by
    rw[Sets_def, e71_D_def] >>
  `Sets.comp e71_B e71_D {0n;1n}
       (\z. if z = 2n then 0n else if z = 3n then 0n else ARB) e71_sf =
       (\z. ARB)` by
    rw[Sets_def, e71_B_def, e71_D_def, e71_sf_def, FUN_EQ_THM] >>
  `Sets.comp e71_C e71_D {0n;1n}
       (\z. if z = 2n then 0n else if z = 3n then 0n else ARB) e71_uf =
       (\z. if z = 0n then 0n else ARB)` by
    rw[Sets_def, e71_C_def, e71_D_def, e71_uf_def, FUN_EQ_THM] >>
  `Sets.comp e71_B e71_D {0n;1n}
       (\z. if z = 2n then 0n else if z = 3n then 1n else ARB) e71_sf =
       (\z. ARB)` by
    rw[Sets_def, e71_B_def, e71_D_def, e71_sf_def, FUN_EQ_THM] >>
  `Sets.comp e71_C e71_D {0n;1n}
       (\z. if z = 2n then 0n else if z = 3n then 1n else ARB) e71_uf =
       (\z. if z = 0n then 0n else ARB)` by
    rw[Sets_def, e71_C_def, e71_D_def, e71_uf_def, FUN_EQ_THM] >>
  `(λz. if z = 2n then 0n else if z = 3n then 0n else ARB) IN
     Sets.hom e71_D {0n;1n} ∧
   Sets.comp e71_B e71_D {0n;1n}
       (λz. if z = 2n then 0n else if z = 3n then 0n else ARB) e71_sf =
       (λz. ARB) ∧
   Sets.comp e71_C e71_D {0n;1n}
       (λz. if z = 2n then 0n else if z = 3n then 0n else ARB) e71_uf =
       (λz. if z = 0n then 0n else ARB)` by fs[] >>
  `(λz. if z = 2n then 0n else if z = 3n then 1n else ARB) IN
     Sets.hom e71_D {0n;1n} ∧
   Sets.comp e71_B e71_D {0n;1n}
       (λz. if z = 2n then 0n else if z = 3n then 1n else ARB) e71_sf =
       (λz. ARB) ∧
   Sets.comp e71_C e71_D {0n;1n}
       (λz. if z = 2n then 0n else if z = 3n then 1n else ARB) e71_uf =
       (λz. if z = 0n then 0n else ARB)` by fs[] >>
  `(\z. if z = 2n then 0n else if z = 3n then 0n else ARB) =
   (\z. if z = 2n then 0n else if z = 3n then 1n else ARB)` by
    (qspecl_then
       [`\x : num -> num. x IN Sets.hom e71_D {0n;1n} /\
           Sets.comp e71_B e71_D {0n;1n} x e71_sf = (\z. ARB) /\
           Sets.comp e71_C e71_D {0n;1n} x e71_uf =
             (\z. if z = 0n then 0n else ARB)`,
        `\z. if z = 2n then 0n else if z = 3n then 0n else ARB`,
        `\z. if z = 2n then 0n else if z = 3n then 1n else ARB`]
       mp_tac e71_aux_ue >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `(λz. if z = 2n then 0n else if z = 3n then 0n else ARB) 3 =
   (λz. if z = 2n then 0n else if z = 3n then 1n else ARB) 3` by
    metis_tac[] >>
  fs[]
QED

(* aux for 7.1-c4: concrete data for the witness *)
Theorem e71_aux_objs:
  e71_A IN sC.obj /\ e71_B IN sC.obj /\ e71_C IN sC.obj /\
  e71_D IN sC.obj /\ e71_E IN sC.obj /\ e71_F IN sC.obj
Proof
  rpt conj_tac >> metis_tac[e71_aux_sC_obj]
QED

Theorem e71_aux_tag_homs:
  e71_k IN sC.hom e71_A e71_B /\
  e71_l IN sC.hom e71_A e71_C /\
  e71_r IN sC.hom e71_B e71_E /\
  e71_s IN sC.hom e71_B e71_D /\
  e71_u IN sC.hom e71_C e71_D /\
  e71_v IN sC.hom e71_E e71_F /\
  e71_w IN sC.hom e71_D e71_F
Proof
  rpt conj_tac >>
  rw[e71_aux_stag_hom, e71_k_def, e71_l_def, e71_r_def, e71_s_def,
     e71_u_def, e71_v_def, e71_w_def, e71_kf_def, e71_lf_def,
     e71_rf_def, e71_sf_def, e71_uf_def, e71_vf_def, e71_wf_def,
     Sets_def, e71_A_def, e71_B_def, e71_C_def, e71_D_def,
     e71_E_def, e71_F_def]
QED

Theorem e71_aux_comm1:
  sC.comp e71_A e71_B e71_D e71_s e71_k =
  sC.comp e71_A e71_C e71_D e71_u e71_l
Proof
  rw[e71_aux_sC_comp, stag_def, sm_fn_def, e71_s_def, e71_k_def,
     e71_u_def, e71_l_def, e71_sf_def, e71_kf_def, e71_uf_def,
     e71_lf_def, e71_A_def, Sets_def, FUN_EQ_THM]
QED

Theorem e71_aux_comm2:
  sC.comp e71_B e71_E e71_F e71_v e71_r =
  sC.comp e71_B e71_D e71_F e71_w e71_s
Proof
  rw[e71_aux_sC_comp, stag_def, sm_fn_def, e71_v_def, e71_r_def,
     e71_w_def, e71_s_def, e71_vf_def, e71_rf_def, e71_wf_def,
     e71_sf_def, e71_B_def, Sets_def, FUN_EQ_THM]
QED

Theorem e71_aux_l_stag:
  e71_l = (e71_A,e71_C,e71_lf)
Proof
  rw[e71_l_def, stag_def]
QED

Theorem e71_aux_v_stag:
  e71_v = (e71_E,e71_F,e71_vf)
Proof
  rw[e71_v_def, stag_def]
QED

Theorem e71_aux_w_stag:
  e71_w = (e71_D,e71_F,e71_wf)
Proof
  rw[e71_w_def, stag_def]
QED

Theorem e71_aux_r_stag:
  e71_r = (e71_B,e71_E,e71_rf)
Proof
  rw[e71_r_def, stag_def]
QED

Theorem e71_aux_s_stag:
  e71_s = (e71_B,e71_D,e71_sf)
Proof
  rw[e71_s_def, stag_def]
QED

Theorem e71_aux_k_stag:
  e71_k = (e71_A,e71_B,e71_kf)
Proof
  rw[e71_k_def, stag_def]
QED

Theorem e71_aux_u_stag:
  e71_u = (e71_C,e71_D,e71_uf)
Proof
  rw[e71_u_def, stag_def]
QED

Theorem e71_aux_comp_rk:
  sC.comp e71_A e71_B e71_E e71_r e71_k = (e71_A,e71_E,e71_kf)
Proof
  rw[e71_aux_sC_comp, stag_def, sm_fn_def, e71_r_def, e71_k_def,
     e71_rf_def, e71_kf_def, e71_A_def, Sets_def, FUN_EQ_THM]
QED

Theorem e71_aux_comp_wu:
  sC.comp e71_C e71_D e71_F e71_w e71_u = (e71_C,e71_F,e71_f2)
Proof
  rw[e71_aux_sC_comp, stag_def, sm_fn_def, e71_w_def, e71_u_def,
     e71_wf_def, e71_uf_def, e71_f2_def, e71_C_def, Sets_def,
     FUN_EQ_THM] >>
  Cases_on `x = 0n` >> fs[]
QED

Theorem e71_aux_sm_fn_stag:
  !A B f. sm_fn (stag A B f) = f
Proof
  rw[stag_def, sm_fn_def]
QED

Theorem e71_aux_l_sM:
  e71_l IN sM
Proof
  rw[sM_def] >> qexistsl_tac [`e71_A`,`e71_C`] >>
  rw[e71_l_def, e71_aux_stag_hom, e71_aux_sm_fn_stag, e71_lf_def,
     Sets_def, e71_A_def, e71_C_def, pred_setTheory.INJ_DEF]
QED

Theorem e71_aux_w_mor:
  e71_w IN (\f. ?A B. A IN sC.obj /\ B IN sC.obj /\ f IN sC.hom A B)
Proof
  rw[] >> qexistsl_tac [`e71_D`,`e71_F`] >> rpt conj_tac
  >- metis_tac[e71_aux_sC_obj]
  >- metis_tac[e71_aux_sC_obj]
  >- rw[e71_aux_stag_hom, e71_w_def, e71_wf_def, Sets_def,
        e71_D_def, e71_F_def]
QED

Theorem e71_aux_top_po_sC:
  is_pushout sC (e71_A,e71_E,e71_C,e71_F)
    (sC.comp e71_A e71_B e71_E e71_r e71_k, e71_l)
    (sC.comp e71_C e71_D e71_F e71_w e71_u, e71_v)
Proof
  rw[e71_aux_comp_rk, e71_aux_comp_wu, e71_aux_l_stag,
     e71_aux_v_stag, e71_aux_tag_po_raw] >>
  metis_tac[e71_aux_top_po]
QED

Theorem e71_aux_bottom_pb_sC:
  is_pullback sC (e71_B,e71_E,e71_D,e71_F)
    (e71_w,e71_v) (e71_r,e71_s)
Proof
  rw[e71_aux_w_stag, e71_aux_v_stag, e71_aux_r_stag,
     e71_aux_s_stag, e71_aux_tag_pb_raw] >>
  metis_tac[e71_aux_bottom_pb]
QED

Theorem e71_aux_not_left_sC:
  ~ is_pushout sC (e71_A,e71_B,e71_C,e71_D)
      (e71_k,e71_l) (e71_u,e71_s)
Proof
  strip_tac >>
  fs[e71_aux_k_stag, e71_aux_l_stag, e71_aux_u_stag,
     e71_aux_s_stag, e71_aux_tag_po_raw] >>
  metis_tac[e71_aux_not_left]
QED

(* Claim 7.1-c4 p152 l27 | deps: Def 4.9, Def 5.27 | proof: own *)
Theorem fagt_7_1_c4:
  ?(C : ((num set # num set # (num -> num)), num set) cat) M.
    is_category C /\
    is_adhesive_hlr_category C M /\
    ~has_M_Mprime_po_pb_decomp C M
       (\f. ?A B. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B)
Proof
  qexistsl_tac [`sC`,`sM`] >>
  rpt conj_tac
  >- metis_tac[e71_aux_sC_cat]
  >- metis_tac[e71_aux_sC_adh]
  >- (
    PURE_REWRITE_TAC [fagt_5_27_def] >>
    strip_tac >>
    qpat_x_assum `∀A B Cc D E F k l r s u v w. _`
      (qspecl_then [`e71_A`,`e71_B`,`e71_C`,`e71_D`,`e71_E`,`e71_F`,
         `e71_k`,`e71_l`,`e71_r`,`e71_s`,`e71_u`,`e71_v`,`e71_w`]
         mp_tac) >>
    impl_tac >- metis_tac[
      e71_aux_objs, e71_aux_tag_homs, e71_aux_comm1, e71_aux_comm2,
      e71_aux_l_sM, e71_aux_w_mor, e71_aux_top_po_sC,
      e71_aux_bottom_pb_sC] >>
    strip_tac >>
    metis_tac[e71_aux_not_left_sC])
QED
