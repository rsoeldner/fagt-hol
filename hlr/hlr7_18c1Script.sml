Theory hlr7_18c1

Ancestors hlr7_17c3 hlr7_16 hlr7_6 hlr6_5c1 graph3_22 graph2_3 graph2_2 graph2_1 catA_1b catA_1 pred_set

(* aux for 7.18-c1: category laws in a usable form *)
Theorem fagt_7_18_c1_aux_laws:
  !(C : ('o,'m) cat).
    is_category C ==>
    (!A B Cc g f. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       g IN C.hom B Cc /\ f IN C.hom A B ==> C.comp A B Cc g f IN C.hom A Cc) /\
    (!A B Cc D f g h. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
       C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)) /\
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       C.comp A A B f (C.id A) = f /\ C.comp A B B (C.id B) f = f) /\
    (!A. A IN C.obj ==> C.id A IN C.hom A A)
Proof
  rw[fagt_2_10_def] >> metis_tac[]
QED

(* aux for 7.18-c1: a pushout of an isomorphism has an isomorphic opposite side *)
Theorem fagt_7_18_c1_aux_po_iso:
  !(C : ('o,'m) cat) K0 R Z X r m g x.
    is_category C /\ is_pushout C (K0,R,Z,X) (r,m) (g,x) /\ iso C K0 R r ==>
    iso C Z X g
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  drule_all fagt_6_5_c1_aux_inv >> strip_tac >>
  `K0 IN C.obj /\ R IN C.obj /\ Z IN C.obj /\ X IN C.obj /\
   r IN C.hom K0 R /\ m IN C.hom K0 Z /\ g IN C.hom Z X /\ x IN C.hom R X /\
   C.comp K0 Z X g m = C.comp K0 R X x r` by fs[fagt_2_16_def] >>
  `C.comp R K0 Z m j IN C.hom R Z` by metis_tac[] >>
  `!W h k. W IN C.obj /\ h IN C.hom R W /\ k IN C.hom Z W /\
      C.comp K0 Z W k m = C.comp K0 R W h r ==>
      ?!u. u IN C.hom X W /\ C.comp R X W u x = h /\ C.comp Z X W u g = k`
    by (fs[fagt_2_16_def] >> metis_tac[]) >>
  first_assum (qspecl_then [`Z`,`C.comp R K0 Z m j`,`C.id Z`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  strip_tac >> qpat_x_assum `?!u. _` (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  rename1 `u IN C.hom X Z` >>
  REWRITE_TAC[fagt_A_9_def] >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `u` >>
  first_assum (qspecl_then [`X`,`x`,`g`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> qpat_x_assum `?!u. _` (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  `C.comp X Z X g u IN C.hom X X` by metis_tac[] >>
  `C.id X IN C.hom X X` by metis_tac[] >>
  `C.comp R X X (C.comp X Z X g u) x = x` by
    (`C.comp R X X (C.comp X Z X g u) x = C.comp R Z X g (C.comp R X Z u x)`
       by (qpat_assum `!A B Cc D f g h. _` (qspecl_then [`R`,`X`,`Z`,`X`,`x`,`u`,`g`] mp_tac) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
     pop_assum SUBST1_TAC >>
     qpat_x_assum `C.comp R X Z u x = _` SUBST1_TAC >>
     `C.comp R Z X g (C.comp R K0 Z m j) = C.comp R K0 X (C.comp K0 Z X g m) j`
       by (qpat_assum `!A B Cc D f g h. _` (qspecl_then [`R`,`K0`,`Z`,`X`,`j`,`m`,`g`] mp_tac) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then (ACCEPT_TAC o SYM)) >>
     pop_assum SUBST1_TAC >>
     qpat_x_assum `C.comp K0 Z X g m = _` SUBST1_TAC >>
     `C.comp R K0 X (C.comp K0 R X x r) j = C.comp R R X x (C.comp R K0 R r j)`
       by (qpat_assum `!A B Cc D f g h. _` (qspecl_then [`R`,`K0`,`R`,`X`,`j`,`r`,`x`] mp_tac) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
     asm_rewrite_tac[] >>
     `C.comp R R X x (C.id R) = x` by metis_tac[] >> asm_rewrite_tac[]) >>
  `C.comp Z X X (C.comp X Z X g u) g = g` by
    (`C.comp Z X X (C.comp X Z X g u) g = C.comp Z Z X g (C.comp Z X Z u g)`
       by (qpat_assum `!A B Cc D f g h. _` (qspecl_then [`Z`,`X`,`Z`,`X`,`g`,`u`,`g`] mp_tac) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
     pop_assum SUBST1_TAC >> asm_rewrite_tac[] >> metis_tac[]) >>
  `C.comp R X X (C.id X) x = x /\ C.comp Z X X (C.id X) g = g` by metis_tac[] >>
  qpat_x_assum `!W h k. _` (qspecl_then [`X`,`x`,`g`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> qpat_x_assum `?!u. _` (strip_assume_tac o REWRITE_RULE [EXISTS_UNIQUE_THM]) >>
  qpat_x_assum `!y1 y2. _` (qspecl_then [`C.comp X Z X g u`,`C.id X`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then assume_tac >> asm_rewrite_tac[]
QED

(* aux for 7.18-c1: closure of the class M' under precomposition with isos *)
Definition mprime_iso_closed_def:
  mprime_iso_closed (C : ('o,'m) cat) Mp <=>
    !A B G i p. iso C A B i /\ p IN C.hom B G /\ p IN Mp ==>
                C.comp A B G p i IN Mp
End

(* aux for 7.18-c1: precomposing a satisfying morphism with an iso *)
Theorem fagt_7_18_c1_aux_shift:
  !(C : ('o,'m) cat) Mp L Y Y' j y' G m p.
    is_category C /\ mprime_iso_closed C Mp /\ iso C Y' Y j /\ L IN C.obj /\
    G IN C.obj /\ y' IN C.hom L Y' /\ p IN C.hom Y G /\ p IN Mp /\
    C.comp L Y G p (C.comp L Y' Y j y') = m ==>
    C.comp Y' Y G p j IN C.hom Y' G /\ C.comp Y' Y G p j IN Mp /\
    C.comp L Y' G (C.comp Y' Y G p j) y' = m
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  `Y IN C.obj /\ Y' IN C.obj /\ j IN C.hom Y' Y` by fs[fagt_A_9_def]
  >- (first_assum irule >> simp[])
  >- (fs[mprime_iso_closed_def] >> first_x_assum irule >> metis_tac[])
  >- (`C.comp L Y G p (C.comp L Y' Y j y') = C.comp L Y' G (C.comp Y' Y G p j) y'`
        by (qpat_assum `!A B Cc D f g h. _`
              (qspecl_then [`L`,`Y'`,`Y`,`G`,`y'`,`j`,`p`] mp_tac) >>
            impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
            disch_then (ACCEPT_TAC o SYM)) >>
      metis_tac[])
QED

(* aux for 7.18-c1: transport of an empty-disjunction atom along an iso of its target *)
Theorem fagt_7_18_c1_aux_transport:
  !(C : ('o,'m) cat) Mp L Y Y' y y' i cf xf cf' xf'.
    is_category C /\ mprime_iso_closed C Mp /\ iso C Y Y' i /\ L IN C.obj /\
    y IN C.hom L Y /\ C.comp L Y Y' i y = y' ==>
    acon_equiv C Mp L (acon_atom {} Y' y' cf xf) (acon_atom {} Y y cf' xf')
Proof
  rpt strip_tac >>
  drule_all fagt_6_5_c1_aux_inv >> strip_tac >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  `Y IN C.obj /\ Y' IN C.obj /\ i IN C.hom Y Y'` by fs[fagt_A_9_def] >>
  `y' IN C.hom L Y'` by (rpt BasicProvers.VAR_EQ_TAC >> first_assum irule >> simp[]) >>
  `!A B Cc D f g h. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
      f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
      C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)` by
    (fs[fagt_2_10_def] >> metis_tac[]) >>
  `iso C Y' Y j` by (REWRITE_TAC[fagt_A_9_def] >> metis_tac[]) >>
  simp[acon_equiv_def, fagt_7_6_def] >>
  rpt strip_tac >> eq_tac >> strip_tac >> simp[] >> (
  `C.comp L Y' Y j y' = y` by
    (`C.comp L Y' Y j (C.comp L Y Y' i y) = C.comp L Y Y (C.comp Y Y' Y j i) y`
       by (qpat_assum `!A B Cc D f g h. _`
             (qspecl_then [`L`,`Y`,`Y'`,`Y`,`y`,`i`,`j`] mp_tac) >>
           impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
           disch_then (ACCEPT_TAC o SYM)) >>
     metis_tac[]) >>
  `!G1 p. G1 IN C.obj /\ p IN C.hom Y G1 /\ p IN Mp ==>
      C.comp Y' Y G1 p j IN C.hom Y' G1 /\ C.comp Y' Y G1 p j IN Mp /\
      (C.comp L Y G1 p y = m ==> C.comp L Y' G1 (C.comp Y' Y G1 p j) y' = m)` by
    (rpt strip_tac >>
     qspecl_then [`C`,`Mp`,`L`,`Y`,`Y'`,`j`,`y'`,`G1`,`C.comp L Y G1 p y`,`p`] mp_tac fagt_7_18_c1_aux_shift >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
     metis_tac[]) >>
  `!G1 p. G1 IN C.obj /\ p IN C.hom Y' G1 /\ p IN Mp ==>
      C.comp Y Y' G1 p i IN C.hom Y G1 /\ C.comp Y Y' G1 p i IN Mp /\
      (C.comp L Y' G1 p y' = m ==> C.comp L Y G1 (C.comp Y Y' G1 p i) y = m)` by
    (rpt strip_tac >>
     qspecl_then [`C`,`Mp`,`L`,`Y'`,`Y`,`i`,`y`,`G1`,`C.comp L Y' G1 p y'`,`p`] mp_tac fagt_7_18_c1_aux_shift >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
     metis_tac[]) >>
  metis_tac[])
QED

(* aux for 7.18-c1: gr322_M is injectivity away from ARB *)
Theorem fagt_7_18_c1_aux_M_char:
  !(f : ('v,'v,'e,'e) gmor).
    f IN gr322_M <=>
      (!v1 v2. f.fV v1 = f.fV v2 /\ f.fV v1 <> ARB ==> v1 = v2) /\
      (!e1 e2. f.fE e1 = f.fE e2 /\ f.fE e1 <> ARB ==> e1 = e2)
Proof
  rw[gr322_M_def, EQ_IMP_THM]
  >- (fs[fagt_2_4_inj_def, fagt_2_4_def] >>
      `v1 IN A.V /\ v2 IN A.V` by (CCONTR_TAC >> fs[] >> metis_tac[]) >>
      metis_tac[])
  >- (fs[fagt_2_4_inj_def, fagt_2_4_def] >>
      `e1 IN A.E /\ e2 IN A.E` by (CCONTR_TAC >> fs[] >> metis_tac[]) >>
      metis_tac[])
  >- (qexists_tac `<| V := {v | f.fV v <> ARB} ; E := {e | f.fE e <> ARB} ;
                      s := (\e. ARB) ; t := (\e. ARB) |>` >>
      qexists_tac `<| V := UNIV ; E := UNIV ;
                      s := (\e'. f.fV ARB) ; t := (\e'. f.fV ARB) |>` >>
      REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >> simp_tac (srw_ss()) [] >>
      rpt conj_tac >> rpt gen_tac >> TRY strip_tac >> metis_tac[])
QED

(* aux for 7.18-c1: componentwise values of graph composition *)
Theorem fagt_7_18_c1_aux_comp:
  !(A : ('v,'e) graph) p i v e.
    (gmor_comp A p i).fV v = (if v IN A.V then p.fV (i.fV v) else ARB) /\
    (gmor_comp A p i).fE e = (if e IN A.E then p.fE (i.fE e) else ARB)
Proof
  rw[gmor_comp_def, restrict_def]
QED

(* aux for 7.18-c1: unfolding of Graphs.comp *)
Theorem fagt_7_18_c1_aux_comp_gen:
  !(A : ('v,'e) graph) B C g f. Graphs.comp A B C g f = gmor_comp A g f
Proof
  rw[Graphs_def]
QED

(* aux for 7.18-c1: an iso of Graphs is injective on its domain *)
Theorem fagt_7_18_c1_aux_iso_inj:
  !(A : ('v,'e) graph) B i j.
    Graphs.comp A B A j i = Graphs.id A ==>
    (!v. v IN A.V ==> j.fV (i.fV v) = v) /\
    (!e. e IN A.E ==> j.fE (i.fE e) = e)
Proof
  rpt gen_tac >> simp_tac std_ss [Graphs_def] >> strip_tac >>
  conj_tac >> rpt strip_tac
  >- (pop_assum mp_tac >> qpat_x_assum `_ = _` (mp_tac o Q.AP_TERM `gmor_fV`) >>
      simp_tac (srw_ss()) [gmor_id_def, fagt_7_18_c1_aux_comp, restrict_def, FUN_EQ_THM] >>
      disch_then (qspec_then `v` mp_tac) >> rw[])
  >- (pop_assum mp_tac >> qpat_x_assum `_ = _` (mp_tac o Q.AP_TERM `gmor_fE`) >>
      simp_tac (srw_ss()) [gmor_id_def, fagt_7_18_c1_aux_comp, restrict_def, FUN_EQ_THM] >>
      disch_then (qspec_then `e` mp_tac) >> rw[])
QED

(* aux for 7.18-c1: gr322_M is closed under precomposition with isomorphisms of Graphs *)
Theorem fagt_7_18_c1_aux_M_iso_closed:
  mprime_iso_closed Graphs gr322_M
Proof
  simp[mprime_iso_closed_def] >> rpt gen_tac >> strip_tac >>
  fs[fagt_A_9_def] >>
  drule fagt_7_18_c1_aux_iso_inj >> strip_tac >>
  `i IN Graphs.hom A B` by fs[] >>
  fs[Graphs_def] >>
  qpat_x_assum `p IN gr322_M` (assume_tac o REWRITE_RULE [fagt_7_18_c1_aux_M_char]) >>
  REWRITE_TAC [fagt_7_18_c1_aux_M_char] >>
  simp_tac (srw_ss()) [fagt_7_18_c1_aux_comp] >>
  conj_tac >> rpt gen_tac >> rpt (IF_CASES_TAC) >> simp[] >> strip_tac >>
  metis_tac[]
QED

(* aux for 7.18-c1: the graph on nodes 1,2 with edges es, all running 1 -> 2 *)
Definition g718_def:
  g718 (es : num set) : (num, num) graph =
    <| V := {1;2} ; E := es ; s := (\e. 1) ; t := (\e. 2) |>
End

(* aux for 7.18-c1 *)
Theorem fagt_7_18_c1_aux_wf:
  !es. wf_graph (g718 es)
Proof
  rw[fagt_2_1_def, g718_def]
QED

(* aux for 7.18-c1: the inclusion g718 es -> g718 es' is a graph morphism *)
Theorem fagt_7_18_c1_aux_inc:
  !es es'. es SUBSET es' ==> is_gmor (g718 es) (g718 es') (gmor_id (g718 es))
Proof
  rw[fagt_2_4_def, g718_def, gmor_id_def, restrict_def, SUBSET_DEF]
QED

(* aux for 7.18-c1: gluing two disjoint edge sets over the edgeless graph is a pushout *)
Theorem fagt_7_18_c1_aux_po_conc:
  !a b. DISJOINT a b ==>
    is_pushout Graphs (g718 {}, g718 a, g718 b, g718 (a UNION b))
      (gmor_id (g718 {}), gmor_id (g718 {}))
      (gmor_id (g718 b), gmor_id (g718 a))
Proof
  rpt strip_tac >>
  simp_tac (srw_ss()) [fagt_2_16_def, Graphs_def, fagt_7_18_c1_aux_comp_gen,
                       fagt_7_18_c1_aux_wf] >>
  rpt conj_tac
  >- (irule fagt_7_18_c1_aux_inc >> simp[])
  >- (irule fagt_7_18_c1_aux_inc >> simp[])
  >- (irule fagt_7_18_c1_aux_inc >> simp[])
  >- (irule fagt_7_18_c1_aux_inc >> simp[])
  >- (simp[gmor_comp_def, gmor_id_def, restrict_def, g718_def])
  >> rpt strip_tac >>
  fs[gmor_comp_def, gmor_id_def, restrict_def, g718_def, gmor_component_equality, FUN_EQ_THM,
     fagt_2_4_def] >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fV := h.fV ; fE := (\e. if e IN a then h.fE e else k.fE e) |>` >>
      rpt conj_tac >> rpt strip_tac >> fs[] >> rw[] >> fs[DISJOINT_DEF, EXTENSION] >>
      metis_tac[])
  >- (rpt strip_tac >> rpt (qpat_x_assum `gmor _ _ = _` (K ALL_TAC)) >>
      rw[gmor_component_equality, FUN_EQ_THM] >> rpt strip_tac >> fs[] >>
      metis_tac[])
QED

(* aux for 7.18-c1: associativity as a conditional rewrite *)
Theorem fagt_7_18_c1_aux_assoc:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)
Proof
  rw[fagt_2_10_def] >> metis_tac[]
QED

(* aux for 7.18-c1: identity laws as conditional rewrites *)
Theorem fagt_7_18_c1_aux_idl:
  !(C : ('o,'m) cat) A B f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    C.comp A B B (C.id B) f = f
Proof
  rw[fagt_2_10_def] >> metis_tac[]
QED

Theorem fagt_7_18_c1_aux_idr:
  !(C : ('o,'m) cat) A B f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    C.comp A A B f (C.id A) = f
Proof
  rw[fagt_2_10_def] >> metis_tac[]
QED

Theorem fagt_7_18_c1_aux_cmp:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    g IN C.hom B Cc /\ f IN C.hom A B ==> C.comp A B Cc g f IN C.hom A Cc
Proof
  rw[fagt_2_10_def] >> metis_tac[]
QED

(* aux for 7.18-c1: a pushout stays one when the third object is replaced by an iso one *)
Theorem fagt_7_18_c1_aux_po_cong:
  !(C : ('o,'m) cat) K0 L Z1 Z2 D l m1 a b d j.
    is_category C /\ is_pushout C (K0,L,Z1,D) (l,m1) (a,b) /\
    Z2 IN C.obj /\ d IN C.hom Z1 Z2 /\ j IN C.hom Z2 Z1 /\
    C.comp Z1 Z2 Z1 j d = C.id Z1 /\ C.comp Z2 Z1 Z2 d j = C.id Z2 ==>
    is_pushout C (K0,L,Z2,D) (l,C.comp K0 Z1 Z2 d m1) (C.comp Z2 Z1 D a j,b)
Proof
  rpt strip_tac >>
  `K0 IN C.obj /\ L IN C.obj /\ Z1 IN C.obj /\ D IN C.obj /\
   l IN C.hom K0 L /\ m1 IN C.hom K0 Z1 /\ a IN C.hom Z1 D /\ b IN C.hom L D /\
   C.comp K0 Z1 D a m1 = C.comp K0 L D b l /\
   !X h k. X IN C.obj /\ h IN C.hom L X /\ k IN C.hom Z1 X /\
      C.comp K0 Z1 X k m1 = C.comp K0 L X h l ==>
      ?!u. u IN C.hom D X /\ C.comp L D X u b = h /\ C.comp Z1 D X u a = k`
    by fs[fagt_2_16_def] >>
  `C.comp K0 Z1 Z2 d m1 IN C.hom K0 Z2` by metis_tac[fagt_7_18_c1_aux_cmp] >>
  `C.comp Z2 Z1 D a j IN C.hom Z2 D` by metis_tac[fagt_7_18_c1_aux_cmp] >>
  REWRITE_TAC[fagt_2_16_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (`C.comp K0 Z2 D (C.comp Z2 Z1 D a j) (C.comp K0 Z1 Z2 d m1) =
         C.comp K0 Z1 D (C.comp Z1 Z2 D (C.comp Z2 Z1 D a j) d) m1`
        by (irule (GSYM fagt_7_18_c1_aux_assoc) >> simp[]) >>
      `C.comp Z1 Z2 D (C.comp Z2 Z1 D a j) d = a` by
        (`C.comp Z1 Z2 D (C.comp Z2 Z1 D a j) d = C.comp Z1 Z1 D a (C.comp Z1 Z2 Z1 j d)`
           by (irule fagt_7_18_c1_aux_assoc >> simp[]) >>
         pop_assum SUBST1_TAC >> asm_rewrite_tac[] >>
         irule fagt_7_18_c1_aux_idr >> simp[]) >>
      asm_rewrite_tac[])
  >- (rpt strip_tac >>
      `C.comp Z1 Z2 X k d IN C.hom Z1 X` by metis_tac[fagt_7_18_c1_aux_cmp] >>
      `C.comp K0 Z1 X (C.comp Z1 Z2 X k d) m1 = C.comp K0 L X h l` by
        (`C.comp K0 Z1 X (C.comp Z1 Z2 X k d) m1 = C.comp K0 Z2 X k (C.comp K0 Z1 Z2 d m1)`
           by (irule fagt_7_18_c1_aux_assoc >> simp[]) >>
         metis_tac[]) >>
      qpat_x_assum `!X h k. _` (qspecl_then [`X`,`h`,`C.comp Z1 Z2 X k d`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >>
      `C.comp Z1 Z2 D (C.comp Z2 Z1 D a j) d = a` by
        (`C.comp Z1 Z2 D (C.comp Z2 Z1 D a j) d = C.comp Z1 Z1 D a (C.comp Z1 Z2 Z1 j d)`
           by (irule fagt_7_18_c1_aux_assoc >> simp[]) >>
         pop_assum SUBST1_TAC >> asm_rewrite_tac[] >>
         irule fagt_7_18_c1_aux_idr >> simp[]) >>
      `C.comp Z2 Z1 D a j IN C.hom Z2 D` by metis_tac[fagt_7_18_c1_aux_cmp] >>
      `!u. u IN C.hom D X ==>
         (C.comp Z2 D X u (C.comp Z2 Z1 D a j) = k <=>
          C.comp Z1 D X u a = C.comp Z1 Z2 X k d)` by
        (rpt strip_tac >> eq_tac >> strip_tac
         >- (`C.comp Z1 Z2 X (C.comp Z2 D X u (C.comp Z2 Z1 D a j)) d =
              C.comp Z1 D X u (C.comp Z1 Z2 D (C.comp Z2 Z1 D a j) d)`
               by (irule fagt_7_18_c1_aux_assoc >> simp[]) >>
             metis_tac[])
         >- (`C.comp Z2 Z1 X (C.comp Z1 D X u a) j =
              C.comp Z2 D X u (C.comp Z2 Z1 D a j)`
               by (irule fagt_7_18_c1_aux_assoc >> simp[]) >>
             `C.comp Z2 Z1 X (C.comp Z1 Z2 X k d) j =
              C.comp Z2 Z2 X k (C.comp Z2 Z1 Z2 d j)`
               by (irule fagt_7_18_c1_aux_assoc >> simp[]) >>
             `C.comp Z2 Z2 X k (C.id Z2) = k` by
               (irule fagt_7_18_c1_aux_idr >> simp[]) >>
             metis_tac[])) >>
      qpat_x_assum `?!u. _` (strip_assume_tac o REWRITE_RULE [EXISTS_UNIQUE_THM]) >>
      REWRITE_TAC[EXISTS_UNIQUE_THM] >> metis_tac[])
QED

(* aux for 7.18-c1: the square with an identity side is a pushout *)
Theorem fagt_7_18_c1_aux_po_id:
  !(C : ('o,'m) cat) K0 X x.
    is_category C /\ K0 IN C.obj /\ X IN C.obj /\ x IN C.hom K0 X ==>
    is_pushout C (K0,K0,X,X) (C.id K0,x) (C.id X,x)
Proof
  rpt strip_tac >>
  REWRITE_TAC[fagt_2_16_def] >>
  `C.id K0 IN C.hom K0 K0 /\ C.id X IN C.hom X X` by metis_tac[fagt_7_18_c1_aux_laws] >>
  `C.comp K0 X X (C.id X) x = x` by metis_tac[fagt_7_18_c1_aux_idl] >>
  `C.comp K0 K0 X x (C.id K0) = x` by metis_tac[fagt_7_18_c1_aux_idr] >>
  `C.comp K0 X X (C.id X) x = C.comp K0 K0 X x (C.id K0)` by asm_rewrite_tac[] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `C.comp K0 X X' k x = h` by
    (`C.comp K0 K0 X' h (C.id K0) = h` by metis_tac[fagt_7_18_c1_aux_idr] >> metis_tac[]) >>
  `C.comp X X X' k (C.id X) = k` by metis_tac[fagt_7_18_c1_aux_idr] >>
  `!y. y IN C.hom X X' ==> C.comp X X X' y (C.id X) = y` by metis_tac[fagt_7_18_c1_aux_idr] >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `k` >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (rpt strip_tac >> metis_tac[])
QED

(* aux for 7.18-c1: identities are isos *)
Theorem fagt_7_18_c1_aux_iso_id:
  !(C : ('o,'m) cat) A. is_category C /\ A IN C.obj ==> iso C A A (C.id A)
Proof
  rpt strip_tac >>
  `C.id A IN C.hom A A /\ C.comp A A A (C.id A) (C.id A) = C.id A` by
    metis_tac[fagt_7_18_c1_aux_laws, fagt_7_18_c1_aux_idl] >>
  REWRITE_TAC[fagt_A_9_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `C.id A` >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 7.18-c1: general form, with r = id the chosen construction agrees with any concrete one *)
Theorem fagt_7_18_c1_aux_main:
  !(C : ('o,'m) cat) (M : 'z set) (Mq : 'w set) (Mp : 'o set) K0 L X Y l r x a b cf xf cf' xf'.
    is_category C /\ mprime_iso_closed C Mp /\ r = C.id K0 /\
    is_pushout C (K0,L,X,Y) (l,x) (a,b) ==>
    acon_equiv C Mp L
      (lp_acon C M Mq L K0 K0 l r (acon_atom {} X x cf xf))
      (acon_atom {} Y b cf' xf')
Proof
  rpt strip_tac >> BasicProvers.VAR_EQ_TAC >>
  `K0 IN C.obj /\ L IN C.obj /\ X IN C.obj /\ Y IN C.obj /\ l IN C.hom K0 L /\
   x IN C.hom K0 X /\ a IN C.hom X Y /\ b IN C.hom L Y` by fs[fagt_2_16_def] >>
  `is_pushout C (K0,K0,X,X) (C.id K0,x) (C.id X,x)` by
    (irule fagt_7_18_c1_aux_po_id >> simp[]) >>
  `lp_pc_ex C K0 K0 X (C.id K0) x` by
    (rw[lp_pc_ex_def, fagt_A_20_def] >> metis_tac[]) >>
  drule fagt_7_17_c3_aux_pc >> strip_tac >>
  qabbrev_tac `Z0 = lp_pc_Z C K0 K0 X (C.id K0) x` >>
  qabbrev_tac `m0 = lp_pc_m C K0 K0 X (C.id K0) x` >>
  qabbrev_tac `g0 = lp_pc_g C K0 K0 X (C.id K0) x` >>
  `iso C K0 K0 (C.id K0)` by (irule fagt_7_18_c1_aux_iso_id >> simp[]) >>
  `iso C Z0 X g0` by (irule fagt_7_18_c1_aux_po_iso >> metis_tac[]) >>
  drule_all fagt_6_5_c1_aux_inv >> strip_tac >>
  rename1 `iso C X Z0 jj` >>
  `Z0 IN C.obj /\ g0 IN C.hom Z0 X /\ m0 IN C.hom K0 Z0 /\ jj IN C.hom X Z0 /\
   C.comp K0 Z0 X g0 m0 = C.comp K0 K0 X x (C.id K0) /\
   C.comp Z0 X Z0 jj g0 = C.id Z0 /\ C.comp X Z0 X g0 jj = C.id X` by
    (fs[fagt_2_16_def, fagt_A_9_def] >> metis_tac[]) >>
  `m0 = C.comp K0 X Z0 jj x` by
    (`C.comp K0 X Z0 jj x = C.comp K0 Z0 Z0 (C.comp Z0 X Z0 jj g0) m0` by
       (`C.comp K0 Z0 Z0 (C.comp Z0 X Z0 jj g0) m0 = C.comp K0 X Z0 jj (C.comp K0 Z0 X g0 m0)`
          by (irule fagt_7_18_c1_aux_assoc >> simp[]) >>
        `C.comp K0 K0 X x (C.id K0) = x` by (irule fagt_7_18_c1_aux_idr >> simp[]) >>
        metis_tac[]) >>
     `C.comp K0 Z0 Z0 (C.id Z0) m0 = m0` by (irule fagt_7_18_c1_aux_idl >> simp[]) >>
     metis_tac[]) >>
  `?a2. is_pushout C (K0,L,Z0,Y) (l,m0) (a2,b)` by
    (qexists_tac `C.comp Z0 X Y a g0` >>
     mp_tac (Q.SPECL [`C`,`K0`,`L`,`X`,`Z0`,`Y`,`l`,`x`,`a`,`b`,`jj`,`g0`] fagt_7_18_c1_aux_po_cong) >>
     impl_tac >- simp[] >>
     strip_tac >> qpat_x_assum `m0 = _` (fn th => REWRITE_TAC [th]) >> first_assum ACCEPT_TAC) >>
  `?D'' a3. is_pushout C (K0,L,Z0,D'') (l,m0) (a3,lp_po2_y C K0 L Z0 l m0) /\
            D'' = lp_po2_Y C K0 L Z0 l m0` by
    (mp_tac (Q.SPECL [`C`,`K0`,`L`,`Z0`,`l`,`m0`] fagt_7_17_c3_aux_po) >>
     impl_tac >- (qexists_tac `Y` >> qexists_tac `a2` >> qexists_tac `b` >> first_assum ACCEPT_TAC) >>
     strip_tac >> qexists_tac `lp_po2_Y C K0 L Z0 l m0` >>
     qexists_tac `lp_po2_lstar C K0 L Z0 l m0` >> simp[]) >>
  qspecl_then [`C`,`K0`,`L`,`Z0`,`Y`,`D''`,`l`,`m0`,`a2`,`b`,`a3`,`lp_po2_y C K0 L Z0 l m0`]
    mp_tac fagt_2_20_aux_3 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `lp_po2_y C K0 L Z0 l m0 = C.comp L Y D'' d b` by (pop_assum mp_tac >> simp[]) >>
  `iso C Y D'' d` by first_assum ACCEPT_TAC >>
  qpat_x_assum `lp_pc_ex _ _ _ _ _ _` mp_tac >>
  simp[fagt_7_16_def] >> strip_tac >>
  match_mp_tac (REWRITE_RULE [] fagt_7_18_c1_aux_transport |> SPEC_ALL |> Q.GENL [`i`]) >>
  qexists_tac `d` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  fs[] >> rfs[]
QED

(* aux for 7.18-c1: the claim for graphs, general attribute-free form *)
Theorem fagt_7_18_c1_aux_G:
  !(K0:(num,num) graph) (L:(num,num) graph) (X:(num,num) graph) (Y:(num,num) graph)
    (l:(num,num,num,num) gmor) (x:(num,num,num,num) gmor) (a:(num,num,num,num) gmor) (b:(num,num,num,num) gmor)
    (cf:num -> (num,num) graph) (xf:num -> (num,num,num,num) gmor)
    (cf':num -> (num,num) graph) (xf':num -> (num,num,num,num) gmor).
    is_pushout Graphs (K0,L,X,Y) (l,x) (a,b) ==>
    acon_equiv Graphs gr322_M L
      (lp_acon Graphs (gr322_M:('p,'p,'q,'q) gmor set) (gr322_M:('r,'r,'s,'s) gmor set) L K0 K0 l (Graphs.id K0)
         (acon_atom {} X x cf xf))
      (acon_atom {} Y b cf' xf')
Proof
  rpt strip_tac >>
  irule fagt_7_18_c1_aux_main >>
  simp[fagt_2_12_c2, fagt_7_18_c1_aux_M_iso_closed] >>
  metis_tac[]
QED

(* Claim 7.18-c1 p163 l9 | deps: Def 7.16, Thm 7.17, Fact 7.9, Def 7.8 | proof: book *)
Theorem fagt_7_18_c1:
  !e f.
    e <> f ==>
    acon_equiv Graphs gr322_M (g718 {e})
      (lp_acon Graphs gr322_M gr322_M (g718 {e}) (g718 {}) (g718 {})
         (gmor_id (g718 {})) (gmor_id (g718 {}))
         (acon_atom {} (g718 {f}) (gmor_id (g718 {}))
            (\i:num. ARB) (\i:num. ARB)))
      (acon_atom {} (g718 {e;f}) (gmor_id (g718 {e}))
         (\i:num. ARB) (\i:num. ARB))
Proof
  rpt strip_tac >>
  `DISJOINT {e} {f}` by (rw[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  drule fagt_7_18_c1_aux_po_conc >> strip_tac >>
  `{e;f} = {e} UNION {f}` by (rw[EXTENSION] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >>
  `is_pushout Graphs (g718 {},g718 {e},g718 {f},g718 ({e} UNION {f}))
     (gmor_id (g718 {}),gmor_id (g718 {})) (gmor_id (g718 {f}),gmor_id (g718 {e}))`
    by first_assum ACCEPT_TAC >>
  `is_category Graphs` by ACCEPT_TAC fagt_2_12_c2 >>
  first_assum (fn th => assume_tac (INST_TYPE [mk_vartype "'p" |-> mk_vartype "'a", mk_vartype "'q" |-> mk_vartype "'b", mk_vartype "'r" |-> mk_vartype "'c", mk_vartype "'s" |-> mk_vartype "'d"] (MATCH_MP fagt_7_18_c1_aux_G th))) >>
  `Graphs.id (g718 {}) = gmor_id (g718 {})` by rw[Graphs_def] >>
  pop_assum (fn eq => RULE_ASSUM_TAC (REWRITE_RULE [eq])) >>
  first_x_assum (qspecl_then [`\i. ARB`,`\i. ARB`,`\i. ARB`,`\i. ARB`] mp_tac) >> simp[]
QED
