Theory hlr4_25a

Ancestors hlr4_25u1 hlr4_24u1 hlr4_21d hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 algB_14 algB_7 algB_1 catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pair pred_set

(* aux for 4.25: the objects of AHLNets sp al *)
Definition ahl_ob_def:
  ahl_ob sp al N <=>
    wf_ahlnet N /\ (N.sig, N.eqns, N.vars) = sp /\ N.alg = al
End

(* aux for 4.25: nets over the same (SP, A) share their specification and algebra *)
Theorem fagt_4_25_aux_1:
  ahl_ob sp al G /\ ahl_ob sp al H ==>
  H.sig = G.sig /\ H.eqns = G.eqns /\ H.vars = G.vars /\ H.alg = G.alg
Proof
  rw[ahl_ob_def] >> fs[]
QED

(* aux for 4.25: id (x) f_P as a product map *)
Theorem fagt_4_25_aux_2:
  tp_map f = (I ## f.fP)
Proof
  rw[tp_map_def, FUN_EQ_THM, FORALL_PROD]
QED

(* aux for 4.25: AHL net morphisms, by components *)
Theorem fagt_4_25_aux_3:
  is_ahlmor G H (f : ('p,'q,'t,'u) ptmor) <=>
    H.sig = G.sig /\ H.eqns = G.eqns /\ H.vars = G.vars /\ H.alg = G.alg /\
    (!p. p IN G.places ==> f.fP p IN H.places) /\
    (!p. p IN G.places ==> H.typ (f.fP p) = G.typ p) /\
    (!tr. tr IN G.trans ==> f.fT tr IN H.trans) /\
    (!tr. tr IN G.trans ==> H.cond (f.fT tr) = G.cond tr) /\
    (!tr. tr IN G.trans ==>
          H.pre (f.fT tr) = ms_push (tp_set G) (I ## f.fP) (G.pre tr)) /\
    (!tr. tr IN G.trans ==>
          H.post (f.fT tr) = ms_push (tp_set G) (I ## f.fP) (G.post tr)) /\
    (!p. p NOTIN G.places ==> f.fP p = ARB) /\
    (!tr. tr NOTIN G.trans ==> f.fT tr = ARB)
Proof
  rw[fagt_4_25_u1_mor_def, fagt_4_25_aux_2] >> metis_tac[]
QED

(* aux for 4.25: AHL net morphisms on places and transitions *)
Theorem fagt_4_25_aux_16:
  is_ahlmor G H (f : ('p,'q,'t,'u) ptmor) ==>
    (!p. p IN G.places ==> f.fP p IN H.places) /\
    (!p. p IN G.places ==> H.typ (f.fP p) = G.typ p) /\
    (!tr. tr IN G.trans ==> f.fT tr IN H.trans)
Proof
  simp[fagt_4_25_aux_3]
QED

(* aux for 4.25: a type preserving place map acts on T_SIG(X) (x) P *)
Theorem fagt_4_25_aux_4:
  Y.sig = X.sig /\ Y.vars = X.vars /\
  (!p. p IN X.places ==> h p IN Y.places) /\
  (!p. p IN X.places ==> Y.typ (h p) = X.typ p) ==>
  !v. v IN tp_set X ==> (I ## h) v IN tp_set Y
Proof
  strip_tac >> simp[FORALL_PROD, tp_set_def]
QED

(* aux for 4.25: composites on T_SIG(X) (x) P *)
Theorem fagt_4_25_aux_5:
  (!p. p IN X.places ==> g (h p) = k p) ==>
  !v. v IN tp_set X ==> (I ## g) ((I ## h) v) = (I ## k) v
Proof
  strip_tac >> simp[FORALL_PROD, tp_set_def]
QED

(* aux for 4.25: pushforward of markings along a type preserving place map *)
Theorem fagt_4_25_aux_6:
  Y.sig = X.sig /\ Y.vars = X.vars /\
  (!p. p IN X.places ==> h p IN Y.places) /\
  (!p. p IN X.places ==> Y.typ (h p) = X.typ p) /\
  fcm_multiset (tp_set X) S1 ==>
  fcm_multiset (tp_set Y) (ms_push (tp_set X) (I ## h) S1)
Proof
  strip_tac >> irule fagt_4_21_aux_mem >> asm_rewrite_tac[] >>
  match_mp_tac fagt_4_25_aux_4 >> asm_rewrite_tac[]
QED

(* aux for 4.25: pushforward of markings along a composite *)
Theorem fagt_4_25_aux_7:
  Y.sig = X.sig /\ Y.vars = X.vars /\
  (!p. p IN X.places ==> h p IN Y.places) /\
  (!p. p IN X.places ==> Y.typ (h p) = X.typ p) /\
  (!p. p IN X.places ==> g (h p) = k p) /\
  fcm_multiset (tp_set X) S1 ==>
  ms_push (tp_set Y) (I ## g) (ms_push (tp_set X) (I ## h) S1) =
  ms_push (tp_set X) (I ## k) S1
Proof
  strip_tac >> irule fagt_4_21_aux_25 >> asm_rewrite_tac[] >> conj_tac
  >- (match_mp_tac fagt_4_25_aux_5 >> asm_rewrite_tac[])
  >> match_mp_tac fagt_4_25_aux_4 >> asm_rewrite_tac[]
QED

(* aux for 4.25: pushforward depends only on the place map on the places *)
Theorem fagt_4_25_aux_8:
  (!p. p IN X.places ==> h p = k p) ==>
  ms_push (tp_set X) (I ## h) = ms_push (tp_set X) (I ## k)
Proof
  strip_tac >> irule fagt_4_21_aux_3 >> simp[FORALL_PROD, tp_set_def]
QED

(* aux for 4.25: pushforward along the identity on places *)
Theorem fagt_4_25_aux_9:
  fcm_multiset (tp_set X) S1 /\ (!p. p IN X.places ==> h p = p) ==>
  ms_push (tp_set X) (I ## h) S1 = S1
Proof
  strip_tac >> irule fagt_4_21_aux_2 >> simp[FORALL_PROD, tp_set_def]
QED

(* aux for 4.25: objects, morphisms and composition of AHLNets *)
Theorem fagt_4_25_aux_51:
  (!N. N IN (AHLNets sp al).obj <=> ahl_ob sp al N) /\
  (!A B f. f IN (AHLNets sp al).hom A B <=> is_ahlmor A B f) /\
  (!A. (AHLNets sp al).id A = ahlmor_id A) /\
  (!X Y Z q p. (AHLNets sp al).comp X Y Z q p = ahlmor_comp X q p)
Proof
  simp[fagt_4_25_u1_cat_def, ahl_ob_def]
QED

(* aux for 4.25: pre and post domains along an AHL net morphism *)
Theorem fagt_4_25_aux_26:
  !(G : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (H : ('aa,'oo,'p,'ss,'t,'vv) ahlnet)
   (f : ('p,'p,'t,'t) ptmor) e.
    is_ahlmor G H f /\ ahl_ob sp al G /\ e IN G.trans ==>
    H.pre (f.fT e) = ms_push (tp_set G) (I ## f.fP) (G.pre e) /\
    H.post (f.fT e) = ms_push (tp_set G) (I ## f.fP) (G.post e) /\
    H.cond (f.fT e) = G.cond e /\
    fcm_multiset (tp_set G) (G.pre e) /\ fcm_multiset (tp_set G) (G.post e) /\
    f.fT e IN H.trans
Proof
  simp[fagt_4_25_aux_3, ahl_ob_def, fagt_4_25_u1_def]
QED

(* aux for 4.25: composites of AHL net morphisms *)
Theorem fagt_4_25_aux_10:
  !X Y Z (f : ('p,'p,'t,'t) ptmor) g.
    ahl_ob sp al X /\ is_ahlmor X Y f /\ is_ahlmor Y Z g ==>
    is_ahlmor X Z (ahlmor_comp X g f)
Proof
  rpt strip_tac >>
  `!tr. tr IN X.trans ==>
        fcm_multiset (tp_set X) (X.pre tr) /\ fcm_multiset (tp_set X) (X.post tr)` by
    metis_tac[fagt_4_25_aux_26] >>
  fs[fagt_4_25_aux_3] >>
  `ms_push (tp_set X) (I ## (ahlmor_comp X g f).fP) =
   ms_push (tp_set X) (I ## (\p. g.fP (f.fP p)))` by
    (irule fagt_4_25_aux_8 >> simp[ahlmor_comp_def, restrict_def]) >>
  pop_assum SUBST1_TAC >>
  simp[ahlmor_comp_def, restrict_def] >>
  rpt strip_tac >> irule fagt_4_25_aux_7 >> simp[]
QED

(* aux for 4.25: AHLNets sp al is a category *)
Theorem fagt_4_25_aux_cat:
  is_category (AHLNets sp al : (('p,'p,'t,'t) ptmor, ('aa,'oo,'p,'ss,'t,'vv) ahlnet) cat)
Proof
  simp_tac bool_ss [fagt_2_10_def, fagt_4_25_aux_51] >> rpt conj_tac
  >- (rpt strip_tac >> fs[ahl_ob_def] >>
      imp_res_tac fagt_4_25_u1_aux_1 >> fs[fagt_4_25_u1_inj_def])
  >- metis_tac[fagt_4_25_aux_10]
  >- (rw[fagt_4_25_aux_3] >>
      rw[ahlmor_comp_def, restrict_def, FUN_EQ_THM] >> rw[])
  >> rw[fagt_4_25_aux_3] >>
  rw[ahlmor_comp_def, ahlmor_id_def, restrict_def, FUN_EQ_THM,
     fetch "hlr4_21u1" "ptmor_component_equality"] >> rw[] >> metis_tac[]
QED

(* aux for 4.25: pullbacks of Sets from maps on the carriers *)
Theorem fagt_4_25_aux_13:
  !(A : 'a set) B C D f g f' g'.
    (!c. c IN C ==> f c IN D) /\ (!b. b IN B ==> g b IN D) /\
    (!a. a IN A ==> f' a IN B) /\ (!a. a IN A ==> g' a IN C) /\
    (!a. a IN A ==> g (f' a) = f (g' a)) /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2) /\
    (!b c. b IN B /\ c IN C /\ g b = f c ==> ?a. a IN A /\ f' a = b /\ g' a = c) ==>
    is_pullback Sets (A,B,C,D) (restrict C f, restrict B g)
                               (restrict A f', restrict A g')
Proof
  rpt strip_tac >>
  simp_tac bool_ss [fagt_2_22_def, fagt_4_17_aux_10, fagt_4_17_aux_2] >>
  asm_simp_tac bool_ss [restrict_def] >>
  rpt gen_tac >> strip_tac >>
  qspecl_then [`X`,`\v a. a IN A /\ f' a = h v /\ g' a = k v`]
    mp_tac fagt_4_17_aux_12 >>
  (impl_tac >- (simp_tac bool_ss [] >> rpt strip_tac >>
                qpat_x_assum `!b c. b IN B /\ _ ==> _` irule >>
                metis_tac[])) >>
  simp_tac bool_ss [] >> strip_tac >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `x` >> asm_simp_tac bool_ss [])
  >> rpt gen_tac >> strip_tac >> simp_tac bool_ss [FUN_EQ_THM] >>
  qx_gen_tac `u` >> Cases_on `u IN X` >> metis_tac[]
QED

(* aux for 4.25: a pullback on places gives one on T_SIG(X) (x) P *)
Theorem fagt_4_25_aux_11:
  !A B C D (f : 'p -> 'p) g f' g'.
    is_pullback Sets (A.places,B.places,C.places,D.places) (f,g) (f',g') /\
    B.sig = A.sig /\ B.vars = A.vars /\ C.sig = A.sig /\ C.vars = A.vars /\
    D.sig = A.sig /\ D.vars = A.vars /\
    (!p. p IN A.places ==> B.typ (f' p) = A.typ p) /\
    (!p. p IN A.places ==> C.typ (g' p) = A.typ p) /\
    (!p. p IN C.places ==> D.typ (f p) = C.typ p) /\
    (!p. p IN B.places ==> D.typ (g p) = B.typ p) ==>
    is_pullback Sets (tp_set A,tp_set B,tp_set C,tp_set D)
      (restrict (tp_set C) (I ## f), restrict (tp_set B) (I ## g))
      (restrict (tp_set A) (I ## f'), restrict (tp_set A) (I ## g'))
Proof
  rpt strip_tac >>
  drule fagt_4_17_aux_11 >> strip_tac >>
  `(!p. p IN C.places ==> f p IN D.places) /\ (!p. p IN B.places ==> g p IN D.places)` by
    fs[fagt_2_22_def, fagt_4_17_aux_2] >>
  qpat_x_assum `is_pullback _ _ _ _` kall_tac >>
  `(!v. v IN tp_set A ==> (I ## f') v IN tp_set B) /\
   (!v. v IN tp_set A ==> (I ## g') v IN tp_set C) /\
   (!v. v IN tp_set C ==> (I ## f) v IN tp_set D) /\
   (!v. v IN tp_set B ==> (I ## g) v IN tp_set D)` by
    (rpt conj_tac >> match_mp_tac fagt_4_25_aux_4 >> asm_simp_tac bool_ss []) >>
  `!v. v IN tp_set A ==> (I ## g) ((I ## f') v) = (I ## f) ((I ## g') v)` by
    simp[FORALL_PROD, tp_set_def] >>
  `!u v. u IN tp_set A /\ v IN tp_set A /\ (I ## f') u = (I ## f') v /\
         (I ## g') u = (I ## g') v ==> u = v` by
    (simp[FORALL_PROD, tp_set_def] >> metis_tac[]) >>
  `!b c. b IN tp_set B /\ c IN tp_set C /\ (I ## g) b = (I ## f) c ==>
         ?a. a IN tp_set A /\ (I ## f') a = b /\ (I ## g') a = c` by
    (simp[FORALL_PROD, EXISTS_PROD, tp_set_def] >> rpt strip_tac >>
     `?a. a IN A.places /\ f' a = p_2 /\ g' a = p_2'` by metis_tac[] >>
     qexists_tac `a` >> gvs[] >> metis_tac[]) >>
  irule fagt_4_25_aux_13 >> asm_rewrite_tac[]
QED

(* aux for 4.25: pushforward along a restriction *)
Theorem fagt_4_25_aux_14:
  !(Z : 'a set) (h : 'a -> 'b). ms_push Z (restrict Z h) = ms_push Z h
Proof
  rpt gen_tac >> irule fagt_4_21_aux_3 >> simp[restrict_def]
QED

(* aux for 4.25: a map injective on places is injective on T_SIG(X) (x) P *)
Theorem fagt_4_25_aux_15:
  !A (f : 'p -> 'q).
    (!x y. x IN A.places /\ y IN A.places /\ f x = f y ==> x = y) ==>
    (!u v. u IN tp_set A /\ v IN tp_set A /\ (I ## f) u = (I ## f) v ==> u = v) /\
    (!u v. u IN tp_set A /\ v IN tp_set A /\
           restrict (tp_set A) (I ## f) u = restrict (tp_set A) (I ## f) v ==> u = v)
Proof
  rpt gen_tac >> strip_tac >>
  `!u v. u IN tp_set A /\ v IN tp_set A /\ (I ## f) u = (I ## f) v ==> u = v` by
    simp[FORALL_PROD, tp_set_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp_tac bool_ss [restrict_def] >> rpt strip_tac >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >> asm_rewrite_tac[] >>
  metis_tac[]
QED

(* aux for 4.25: matching markings lift to a pullback along an injective
   morphism (Lem A.40 for T_SIG(X) (x) _) *)
Theorem fagt_4_25_aux_12:
  !A B C D (f : 'p -> 'p) g f' g' wB wC.
    is_pullback Sets (A.places,B.places,C.places,D.places) (f,g) (f',g') /\
    B.sig = A.sig /\ B.vars = A.vars /\ C.sig = A.sig /\ C.vars = A.vars /\
    D.sig = A.sig /\ D.vars = A.vars /\
    (!p. p IN A.places ==> B.typ (f' p) = A.typ p) /\
    (!p. p IN A.places ==> C.typ (g' p) = A.typ p) /\
    (!p. p IN C.places ==> D.typ (f p) = C.typ p) /\
    (!p. p IN B.places ==> D.typ (g p) = B.typ p) /\
    ((!x y. x IN C.places /\ y IN C.places /\ f x = f y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g x = g y ==> x = y)) /\
    fcm_multiset (tp_set B) wB /\ fcm_multiset (tp_set C) wC /\
    ms_push (tp_set B) (I ## g) wB = ms_push (tp_set C) (I ## f) wC ==>
    ?w. fcm_multiset (tp_set A) w /\ ms_push (tp_set A) (I ## f') w = wB /\
        ms_push (tp_set A) (I ## g') w = wC
Proof
  rpt gen_tac >> strip_tac >>
  (drule fagt_4_25_aux_11 >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
   drule fagt_4_21_aux_28 >>
   rewrite_tac[fagt_4_25_aux_14] >> disch_then irule >> asm_rewrite_tac[] >>
   metis_tac[fagt_4_25_aux_15])
QED
