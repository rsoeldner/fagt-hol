Theory catA_39

Ancestors graph2_2b graph2_2 catA_1 pred_set

(* aux for A.39: P(A), the power set as an object of Sets *)
Definition pow_set_def:
  pow_set (A : 'a set) = POW A
End

(* aux for A.39: P(f) on P(A), the direct image, extensional *)
Definition pow_map_def:
  pow_map (A : 'a set) (f : 'a -> 'a) =
    \Sb. if Sb IN POW A then IMAGE f Sb else ARB
End

(* aux for A.39 *)
Theorem fagt_A_39_aux_hom:
  !A B (f : 'a -> 'a). f IN Sets.hom A B ==>
    pow_map A f IN Sets.hom (pow_set A) (pow_set B)
Proof
  rw[Sets_def, pow_map_def, pow_set_def, IN_POW, SUBSET_DEF] >>
  metis_tac[]
QED

(* aux for A.39: P(f) on a subset of A *)
Theorem fagt_A_39_aux_map:
  !A (f : 'a -> 'a) B Sb. f IN Sets.hom A B /\ Sb SUBSET A ==>
    pow_map A f Sb = IMAGE f Sb /\ IMAGE f Sb SUBSET B
Proof
  rw[pow_map_def, IN_POW] >> fs[Sets_def, SUBSET_DEF] >> metis_tac[]
QED

(* aux for A.39: existence of the lifted subset *)
Theorem fagt_A_39_aux_ex:
  !(A : 'a set) B C f g f' g' Sb Tc.
    (!a. a IN A ==> f' a IN B /\ g' a IN C) /\
    (!b c. b IN B /\ c IN C /\ g b = f c ==>
           ?a. a IN A /\ f' a = b /\ g' a = c) /\
    Sb SUBSET B /\ Tc SUBSET C /\ IMAGE g Sb = IMAGE f Tc ==>
    ?U. U SUBSET A /\ IMAGE f' U = Sb /\ IMAGE g' U = Tc
Proof
  rpt strip_tac >>
  qexists_tac `{a | a IN A /\ f' a IN Sb /\ g' a IN Tc}` >>
  rw[SUBSET_DEF, EXTENSION] >> fs[SUBSET_DEF, EXTENSION] >> eq_tac >>
  rw[] >> rw[]
  >- (`?y. y IN Tc /\ g x = f y` by metis_tac[] >>
      `?a. a IN A /\ f' a = x /\ g' a = y` by metis_tac[] >>
      metis_tac[])
  >- (`?y. y IN Sb /\ f x = g y` by metis_tac[] >>
      `?a. a IN A /\ f' a = y /\ g' a = x` by metis_tac[] >>
      metis_tac[])
QED

(* aux for A.39: a direct image along a map injective on A is injective on P(A) *)
Theorem fagt_A_39_aux_inj:
  !(A : 'a set) (h : 'a -> 'a) U1 U2.
    (!a1 a2. a1 IN A /\ a2 IN A /\ h a1 = h a2 ==> a1 = a2) /\
    U1 SUBSET A /\ U2 SUBSET A /\ IMAGE h U1 = IMAGE h U2 ==> U1 = U2
Proof
  rw[EXTENSION, SUBSET_DEF] >> metis_tac[]
QED

(* Lem A.39 p347 l20 | deps: Def A.22, Fact A.23, Def A.33 | proof: own *)
Theorem fagt_A_39:
  !(A : 'a set) B C D f g f' g'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') /\
    ((!x y. x IN B /\ y IN B /\ g x = g y ==> x = y) \/
     (!x y. x IN C /\ y IN C /\ f x = f y ==> x = y)) ==>
    is_pullback Sets (pow_set A, pow_set B, pow_set C, pow_set D)
      (pow_map C f, pow_map B g) (pow_map A f', pow_map A g')
Proof
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `f IN Sets.hom C D /\ g IN Sets.hom B D /\
   f' IN Sets.hom A B /\ g' IN Sets.hom A C` by fs[fagt_2_22_def] >>
  `!a. a IN A ==> g (f' a) = f (g' a)` by
    (qpat_x_assum `is_pullback _ _ _ _` mp_tac >> rpt (pop_assum kall_tac) >>
     rw[fagt_2_22_def, Sets_def, FUN_EQ_THM] >> metis_tac[]) >>
  `!a. a IN A ==> f' a IN B /\ g' a IN C` by fs[Sets_def] >>
  `!b c. b IN B /\ c IN C /\ g b = f c ==>
         ?!a. a IN A /\ f' a = b /\ g' a = c` by
    (mp_tac pb_sets_sq >> simp[]) >>
  `!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2` by
    metis_tac[EXISTS_UNIQUE_THM] >>
  `!U1 U2. U1 SUBSET A /\ U2 SUBSET A /\ IMAGE f' U1 = IMAGE f' U2 /\
           IMAGE g' U1 = IMAGE g' U2 ==> U1 = U2` by
    (qpat_x_assum `_ \/ _` strip_assume_tac >> rpt strip_tac
     >- (irule fagt_A_39_aux_inj >> qexistsl_tac [`A`,`g'`] >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         rpt strip_tac >> metis_tac[])
     >- (irule fagt_A_39_aux_inj >> qexistsl_tac [`A`,`f'`] >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         rpt strip_tac >> metis_tac[])) >>
  `!U. U SUBSET A ==> pow_map A f' U = IMAGE f' U /\ IMAGE f' U SUBSET B /\
                      pow_map A g' U = IMAGE g' U /\ IMAGE g' U SUBSET C` by
    metis_tac[fagt_A_39_aux_map] >>
  `!Sb. Sb SUBSET B ==> pow_map B g Sb = IMAGE g Sb` by
    metis_tac[fagt_A_39_aux_map] >>
  `!Tc. Tc SUBSET C ==> pow_map C f Tc = IMAGE f Tc` by
    metis_tac[fagt_A_39_aux_map] >>
  irule (DISCH_ALL (iffRL (UNDISCH_ALL pb_sets_sq))) >>
  simp[fagt_A_39_aux_hom] >> PURE_REWRITE_TAC[pow_set_def, IN_POW] >> conj_tac
  >- (rpt strip_tac >>
      `IMAGE g b = IMAGE f c` by metis_tac[] >>
      `!b' c'. b' IN B /\ c' IN C /\ g b' = f c' ==>
              ?a. a IN A /\ f' a = b' /\ g' a = c'` by
        metis_tac[EXISTS_UNIQUE_THM] >>
      `?U. U SUBSET A /\ IMAGE f' U = b /\ IMAGE g' U = c` by
        (qspecl_then [`A`,`B`,`C`,`f`,`g`,`f'`,`g'`,`b`,`c`] mp_tac
           fagt_A_39_aux_ex >> simp[]) >>
      simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `U` >> metis_tac[])
      >- (rpt strip_tac >>
          qpat_x_assum `!U1 U2. _` irule >> metis_tac[]))
  >- (rpt strip_tac >>
      `pow_map A f' a = IMAGE f' a /\ IMAGE f' a SUBSET B /\
       pow_map A g' a = IMAGE g' a /\ IMAGE g' a SUBSET C` by metis_tac[] >>
      `pow_map B g (IMAGE f' a) = IMAGE g (IMAGE f' a) /\
       pow_map C f (IMAGE g' a) = IMAGE f (IMAGE g' a)` by metis_tac[] >>
      ASM_REWRITE_TAC[IMAGE_IMAGE] >>
      irule IMAGE_CONG >> simp[] >> metis_tac[SUBSET_DEF])
QED
