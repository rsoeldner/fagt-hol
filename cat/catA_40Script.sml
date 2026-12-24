Theory catA_40

Ancestors catA_4 catA_1b catA_1 graph2_2 graph2_2b graph2_1 pred_set


(* aux for A.40: fibre sums over a finite index set *)
Theorem fagt_A_40_aux_fib:
  !Y. FINITE Y ==>
    !Z (phi : 'a -> 'b) (h : 'a -> num).
      FINITE Z /\ (!x. x IN Z ==> phi x IN Y) ==>
      SUM_IMAGE (\y. SUM_IMAGE h {x | x IN Z /\ phi x = y}) Y = SUM_IMAGE h Z
Proof
  Induct_on `FINITE Y` >> rpt strip_tac
  >- (`Z = {}` by (simp[EXTENSION] >> metis_tac[NOT_IN_EMPTY]) >>
      simp[SUM_IMAGE_THM])
  >> qabbrev_tac `Fy = {x | x IN Z /\ phi x = e}`
  >> `FINITE Fy` by (`Fy SUBSET Z` by simp[Abbr`Fy`, SUBSET_DEF] >>
                     metis_tac[SUBSET_FINITE])
  >> qabbrev_tac `Z2 = Z DIFF Fy`
  >> `FINITE Z2` by simp[Abbr`Z2`, FINITE_DIFF]
  >> `!x. x IN Z2 ==> phi x IN Y`
       by (rw[Abbr`Z2`, Abbr`Fy`, IN_DIFF] >> metis_tac[IN_INSERT])
  >> first_x_assum (qspecl_then [`Z2`, `phi`, `h`] mp_tac)
  >> simp[] >> strip_tac
  >> `SUM_IMAGE (\y. SUM_IMAGE h {x | x IN Z /\ phi x = y}) Y =
      SUM_IMAGE (\y. SUM_IMAGE h {x | x IN Z2 /\ phi x = y}) Y`
       by (irule SUM_IMAGE_CONG >> rw[] >>
           AP_TERM_TAC >> rw[EXTENSION, Abbr`Z2`, Abbr`Fy`] >>
           metis_tac[])
  >> `SUM_IMAGE h Z = SUM_IMAGE h Fy + SUM_IMAGE h Z2`
       by (`Z = Fy UNION Z2` by (rw[Abbr`Z2`, Abbr`Fy`, EXTENSION] >> metis_tac[]) >>
           pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
           `Fy INTER Z2 = {}` by (simp[Abbr`Z2`, EXTENSION, IN_DIFF] >> metis_tac[]) >>
           simp[SUM_IMAGE_UNION, SUM_IMAGE_THM])
  >> `Y DELETE e = Y` by simp[DELETE_NON_ELEMENT_RWT]
  >> simp[SUM_IMAGE_THM]
QED

(* aux for A.40: the object part of the functor *)
Theorem fagt_A_40_aux_obj:
  w IN fagt_A_40_u1.fobj A <=> fcm_multiset A w
Proof
  simp[fagt_A_40_u1_def]
QED

(* aux for A.40: the morphism part is ARB off the multisets *)
Theorem fagt_A_40_aux_arb:
  ~fcm_multiset A w ==> fagt_A_40_u1.fmor A B f w = ARB
Proof
  simp[fagt_A_40_u1_def]
QED

(* aux for A.40: the pushforward of a multiset as a fibre sum *)
Theorem fagt_A_40_aux_val:
  fcm_multiset A w ==>
  fagt_A_40_u1.fmor A B f w b = SUM_IMAGE w {a | a IN A /\ w a <> 0 /\ f a = b}
Proof
  simp[fagt_A_40_u1_def] >> strip_tac >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM]
QED

(* aux for A.40: the fibres of a multiset are finite *)
Theorem fagt_A_40_aux_fin:
  fcm_multiset A w ==> FINITE {a | a IN A /\ w a <> 0 /\ P a}
Proof
  rw[fcm_multiset_def] >> irule SUBSET_FINITE >>
  qexists_tac `{x | w x <> 0}` >> simp[SUBSET_DEF]
QED

(* aux for A.40: a nonzero pushforward value has a preimage in the support *)
Theorem fagt_A_40_aux_nz:
  fcm_multiset A w /\ fagt_A_40_u1.fmor A B f w b <> 0 ==>
  ?a. a IN A /\ w a <> 0 /\ f a = b
Proof
  rpt strip_tac >> gvs[fagt_A_40_aux_val] >>
  `FINITE {a | a IN A /\ w a <> 0 /\ f a = b}` by simp[fagt_A_40_aux_fin] >>
  gvs[SUM_IMAGE_ZERO] >> metis_tac[]
QED

(* aux for A.40: a support point contributes to the pushforward *)
Theorem fagt_A_40_aux_pos:
  fcm_multiset A w /\ a IN A /\ w a <> 0 ==>
  fagt_A_40_u1.fmor A B f w (f a) <> 0
Proof
  rpt strip_tac >> gvs[fagt_A_40_aux_val] >>
  `FINITE {x | x IN A /\ w x <> 0 /\ f x = f a}` by simp[fagt_A_40_aux_fin] >>
  gvs[SUM_IMAGE_ZERO] >> metis_tac[]
QED

(* aux for A.40: the pushforward is a multiset on the codomain *)
Theorem fagt_A_40_aux_mem:
  fcm_multiset A w /\ (!x. x IN A ==> f x IN B) ==>
  fcm_multiset B (fagt_A_40_u1.fmor A B f w)
Proof
  rpt strip_tac >> simp[SimpR ``fcm_multiset``, fcm_multiset_def] >> conj_tac
  >- (rpt strip_tac >> CCONTR_TAC >> drule_all fagt_A_40_aux_nz >> metis_tac[])
  >> irule SUBSET_FINITE >> qexists_tac `IMAGE f {x | w x <> 0}` >>
  conj_tac >- fs[fcm_multiset_def] >>
  rw[SUBSET_DEF] >> drule_all fagt_A_40_aux_nz >> metis_tac[]
QED

(* aux for A.40: the pushforward along an injective map keeps the values *)
Theorem fagt_A_40_aux_injv:
  fcm_multiset A w /\ INJ f A B /\ a IN A ==>
  fagt_A_40_u1.fmor A B f w (f a) = w a
Proof
  rpt strip_tac >> simp[fagt_A_40_aux_val] >>
  Cases_on `w a = 0`
  >- (`{x | x IN A /\ w x <> 0 /\ f x = f a} = {}` by
        (rw[EXTENSION] >> metis_tac[INJ_DEF]) >> simp[SUM_IMAGE_THM])
  >> `{x | x IN A /\ w x <> 0 /\ f x = f a} = {a}` by
        (rw[EXTENSION] >> metis_tac[INJ_DEF]) >> simp[SUM_IMAGE_SING]
QED

(* aux for A.40: the pushforward along an injective map is injective *)
Theorem fagt_A_40_aux_inj:
  fcm_multiset A w /\ fcm_multiset A w' /\ INJ f A B /\
  fagt_A_40_u1.fmor A B f w = fagt_A_40_u1.fmor A B f w' ==> w = w'
Proof
  rw[FUN_EQ_THM] >> Cases_on `x IN A`
  >- metis_tac[fagt_A_40_aux_injv]
  >> fs[fcm_multiset_def]
QED

(* aux for A.40: pushforward along a composite *)
Theorem fagt_A_40_aux_comp:
  fcm_multiset A w /\ (!x. x IN A ==> f x IN B) ==>
  fagt_A_40_u1.fmor B D g (fagt_A_40_u1.fmor A B f w) d =
  SUM_IMAGE w {a | a IN A /\ w a <> 0 /\ g (f a) = d}
Proof
  rpt strip_tac >>
  drule_all fagt_A_40_aux_mem >> strip_tac >>
  qabbrev_tac `v = fagt_A_40_u1.fmor A B f w` >>
  `fagt_A_40_u1.fmor B D g v d = SUM_IMAGE v {b | b IN B /\ v b <> 0 /\ g b = d}`
    by simp[fagt_A_40_aux_val] >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac `Zd = {a | a IN A /\ w a <> 0 /\ g (f a) = d}` >>
  `SUM_IMAGE v {b | b IN B /\ v b <> 0 /\ g b = d} =
   SUM_IMAGE (\b. SUM_IMAGE w {a | a IN Zd /\ f a = b})
     {b | b IN B /\ v b <> 0 /\ g b = d}` by
    (irule SUM_IMAGE_CONG >> rw[Abbr`v`, fagt_A_40_aux_val] >>
     AP_TERM_TAC >> rw[EXTENSION, Abbr`Zd`] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >>
  irule fagt_A_40_aux_fib >>
  `FINITE Zd` by simp[Abbr`Zd`, fagt_A_40_aux_fin] >>
  `FINITE {b | b IN B /\ v b <> 0 /\ g b = d}` by simp[fagt_A_40_aux_fin] >>
  rw[Abbr`Zd`] >> metis_tac[fagt_A_40_aux_pos]
QED

(* aux for A.40: a pullback in Sets has a preimage for every matching pair *)
Theorem fagt_A_40_aux_pbel:
  is_pullback Sets (A,B,C,D) (g2,g1) (f1,f2) /\
  b IN B /\ c IN C /\ g1 b = g2 c ==>
  ?a. a IN A /\ f1 a = b /\ f2 a = c
Proof
  rw[fagt_A_22_def] >>
  first_x_assum (qspecl_then [`{c}`, `\x. if x = c then b else ARB`,
                              `\x. if x = c then c else ARB`] mp_tac) >>
  impl_tac >- (fs[Sets_def, FUN_EQ_THM] >> rw[]) >>
  rw[EXISTS_UNIQUE_THM] >> qexists_tac `x c` >>
  qpat_x_assum `!x x'. _` kall_tac >>
  rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = _` mp_tac) >>
  qpat_x_assum `x IN Sets.hom _ _` mp_tac >>
  simp[Sets_def, FUN_EQ_THM] >> rpt strip_tac >>
  first_x_assum (qspec_then `c` mp_tac) >> simp[] >>
  first_x_assum (qspec_then `c` mp_tac) >> simp[]
QED

(* aux for A.40: maps and commutativity of a pullback square in Sets *)
Theorem fagt_A_40_aux_pbf:
  is_pullback Sets (A,B,C,D) (g2,g1) (f1,f2) ==>
  (!a. a IN A ==> f1 a IN B /\ f2 a IN C /\ g1 (f1 a) = g2 (f2 a)) /\
  (!b. b IN B ==> g1 b IN D) /\ (!c. c IN C ==> g2 c IN D)
Proof
  rw[fagt_A_22_def] >> fs[Sets_def] >>
  qpat_x_assum `_ = _` (mp_tac o C AP_THM ``a:'a``) >> simp[]
QED

(* aux for A.40: the image square of a commuting square commutes on multisets *)
Theorem fagt_A_40_aux_sq:
  (!a. a IN A ==> f1 a IN B /\ f2 a IN C /\ g1 (f1 a) = g2 (f2 a)) /\
  fcm_multiset A w ==>
  fagt_A_40_u1.fmor B D g1 (fagt_A_40_u1.fmor A B f1 w) =
  fagt_A_40_u1.fmor C D g2 (fagt_A_40_u1.fmor A C f2 w)
Proof
  rw[FUN_EQ_THM] >>
  `fagt_A_40_u1.fmor B D g1 (fagt_A_40_u1.fmor A B f1 w) x =
   SUM_IMAGE w {a | a IN A /\ w a <> 0 /\ g1 (f1 a) = x}` by
    (irule fagt_A_40_aux_comp >> metis_tac[]) >>
  `fagt_A_40_u1.fmor C D g2 (fagt_A_40_u1.fmor A C f2 w) x =
   SUM_IMAGE w {a | a IN A /\ w a <> 0 /\ g2 (f2 a) = x}` by
    (irule fagt_A_40_aux_comp >> metis_tac[]) >>
  simp[] >> AP_TERM_TAC >> rw[EXTENSION] >> metis_tac[]
QED

(* aux for A.40: the mediating multiset for one pair of matching multisets *)
Theorem fagt_A_40_aux_med:
  is_pullback Sets (A,B,C,D) (g2,g1) (f1,f2) /\ INJ f2 A C /\ INJ g1 B D /\
  fcm_multiset B hb /\ fcm_multiset C kc /\
  fagt_A_40_u1.fmor B D g1 hb = fagt_A_40_u1.fmor C D g2 kc ==>
  fcm_multiset A (\a. if a IN A then kc (f2 a) else 0) /\
  fagt_A_40_u1.fmor A B f1 (\a. if a IN A then kc (f2 a) else 0) = hb /\
  fagt_A_40_u1.fmor A C f2 (\a. if a IN A then kc (f2 a) else 0) = kc
Proof
  strip_tac >> simp[] >>
  drule fagt_A_40_aux_pbf >> strip_tac >>
  qabbrev_tac `u = \a. if a IN A then kc (f2 a) else 0` >>
  `fcm_multiset A u` by
    (simp[fcm_multiset_def] >> conj_tac >- simp[Abbr`u`] >>
     `INJ f2 {x | u x <> 0} {c | kc c <> 0}` by
       (fs[INJ_DEF, Abbr`u`] >> rw[] >> gvs[AllCaseEqs()]) >>
     `FINITE {c | kc c <> 0}` by fs[fcm_multiset_def] >>
     metis_tac[FINITE_INJ]) >>
  `fagt_A_40_u1.fmor A C f2 u = kc` by
    (rw[FUN_EQ_THM] >> rename1 `_ c = kc c` >>
     Cases_on `?a. a IN A /\ f2 a = c`
     >- (gvs[] >> `u a = kc (f2 a)` by simp[Abbr`u`] >>
         metis_tac[fagt_A_40_aux_injv])
     >> Cases_on `kc c = 0`
     >- (simp[] >> CCONTR_TAC >> drule_all fagt_A_40_aux_nz >> metis_tac[])
     >> `c IN C` by metis_tac[fcm_multiset_def]
     >> `fagt_A_40_u1.fmor C D g2 kc (g2 c) <> 0` by metis_tac[fagt_A_40_aux_pos]
     >> `?b. b IN B /\ hb b <> 0 /\ g1 b = g2 c` by metis_tac[fagt_A_40_aux_nz]
     >> metis_tac[fagt_A_40_aux_pbel]) >>
  simp[] >>
  irule fagt_A_40_aux_inj >> qexists_tac `B` >> qexists_tac `D` >> qexists_tac `g1` >>
  `fcm_multiset B (fagt_A_40_u1.fmor A B f1 u)` by
    (irule fagt_A_40_aux_mem >> metis_tac[]) >>
  `fagt_A_40_u1.fmor B D g1 (fagt_A_40_u1.fmor A B f1 u) =
   fagt_A_40_u1.fmor C D g2 (fagt_A_40_u1.fmor A C f2 u)` by
    (irule fagt_A_40_aux_sq >> metis_tac[]) >>
  gvs[]
QED

(* aux for A.40: the functor maps a set map to a map of multiset sets *)
Theorem fagt_A_40_aux_hom:
  (!x. x IN X ==> f x IN Y) ==>
  fagt_A_40_u1.fmor X Y f IN Sets.hom (fagt_A_40_u1.fobj X) (fagt_A_40_u1.fobj Y)
Proof
  strip_tac >> simp[Sets_def, fagt_A_40_aux_obj, fagt_A_40_aux_arb] >>
  metis_tac[fagt_A_40_aux_mem]
QED

(* aux for A.40: a map into multisets composed with a pushforward, pointwise *)
Theorem fagt_A_40_aux_pt:
  u IN Sets.hom X Y /\ Sets.comp X Y Z g u = k ==>
  !y. y IN X ==> u y IN Y /\ g (u y) = k y
Proof
  rpt strip_tac >> gvs[Sets_def]
QED

(* aux for A.40: the image square commutes in Sets *)
Theorem fagt_A_40_aux_csq:
  (!a. a IN A ==> f1 a IN B /\ f2 a IN C /\ g1 (f1 a) = g2 (f2 a)) ==>
  Sets.comp (fagt_A_40_u1.fobj A) (fagt_A_40_u1.fobj B) (fagt_A_40_u1.fobj D)
    (fagt_A_40_u1.fmor B D g1) (fagt_A_40_u1.fmor A B f1) =
  Sets.comp (fagt_A_40_u1.fobj A) (fagt_A_40_u1.fobj C) (fagt_A_40_u1.fobj D)
    (fagt_A_40_u1.fmor C D g2) (fagt_A_40_u1.fmor A C f2)
Proof
  strip_tac >> simp[Sets_def, FUN_EQ_THM] >> gen_tac >>
  Cases_on `x IN fagt_A_40_u1.fobj A` >> simp[] >>
  fs[fagt_A_40_aux_obj] >> metis_tac[fagt_A_40_aux_sq]
QED

(* Lem A.40 p348 l15 | deps: A.40-u1, Def A.22, Fact A.23, Def A.33 | proof: book *)
Theorem fagt_A_40:
  !(A : 'a set) B C D f1 f2 g1 g2.
    is_pullback Sets (A,B,C,D) (g2,g1) (f1,f2) /\ INJ f2 A C /\ INJ g1 B D ==>
    is_pullback Sets
      (fagt_A_40_u1.fobj A, fagt_A_40_u1.fobj B, fagt_A_40_u1.fobj C, fagt_A_40_u1.fobj D)
      (fagt_A_40_u1.fmor C D g2, fagt_A_40_u1.fmor B D g1)
      (fagt_A_40_u1.fmor A B f1, fagt_A_40_u1.fmor A C f2)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_A_40_aux_pbf >> strip_tac >>
  `!X Y f. (!x. x IN X ==> f x IN Y) ==>
           fagt_A_40_u1.fmor X Y f IN Sets.hom (fagt_A_40_u1.fobj X) (fagt_A_40_u1.fobj Y)` by
    metis_tac[fagt_A_40_aux_hom] >>
  simp[fagt_A_22_def] >> rpt conj_tac >>
  TRY (simp[Sets_def] >> NO_TAC) >>
  TRY (metis_tac[fagt_A_40_aux_hom] >> NO_TAC) >>
  TRY (irule fagt_A_40_aux_csq >> metis_tac[] >> NO_TAC) >>
  rpt strip_tac >>
  `!y. y IN X ==> fcm_multiset B (h y) /\ fcm_multiset C (k y) /\
       fagt_A_40_u1.fmor B D g1 (h y) = fagt_A_40_u1.fmor C D g2 (k y)` by
    (rpt strip_tac >>
     qpat_x_assum `h IN _` mp_tac >> qpat_x_assum `k IN _` mp_tac >>
     qpat_x_assum `Sets.comp _ _ _ _ _ = _` (mp_tac o C AP_THM ``y:'a -> num``) >>
     simp[Sets_def, fagt_A_40_aux_obj]) >>
  `!x. x IN Sets.hom X (fagt_A_40_u1.fobj A) /\
       Sets.comp X (fagt_A_40_u1.fobj A) (fagt_A_40_u1.fobj C)
         (fagt_A_40_u1.fmor A C f2) x = k ==>
       !y. y IN X ==> fcm_multiset A (x y) /\ fagt_A_40_u1.fmor A C f2 (x y) = k y` by
    (rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
     qpat_x_assum `Sets.comp _ _ _ _ _ = _` (mp_tac o C AP_THM ``y:'a -> num``) >>
     qpat_x_assum `x IN _` mp_tac >>
     simp[Sets_def, fagt_A_40_aux_obj]) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `\y. if y IN X then (\a. if a IN A then k y (f2 a) else 0) else ARB` >>
      `!y. y IN X ==>
           fcm_multiset A (\a. if a IN A then k y (f2 a) else 0) /\
           fagt_A_40_u1.fmor A B f1 (\a. if a IN A then k y (f2 a) else 0) = h y /\
           fagt_A_40_u1.fmor A C f2 (\a. if a IN A then k y (f2 a) else 0) = k y` by
        (rpt gen_tac >> strip_tac >>
         `fcm_multiset B (h y) /\ fcm_multiset C (k y) /\
          fagt_A_40_u1.fmor B D g1 (h y) = fagt_A_40_u1.fmor C D g2 (k y)` by metis_tac[] >>
         drule_all fagt_A_40_aux_med >> simp[]) >>
      qpat_x_assum `!x. x IN Sets.hom _ _ /\ _ ==> _` kall_tac >>
      qpat_x_assum `!X Y f. _` kall_tac >>
      qpat_x_assum `h IN _` mp_tac >> qpat_x_assum `k IN _` mp_tac >>
      rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = _` kall_tac) >>
      simp[Sets_def, fagt_A_40_aux_obj] >> rpt strip_tac >>
      simp[FUN_EQ_THM] >> rw[] >> fs[])
  >> qx_genl_tac [`u1`, `u2`] >> strip_tac >>
  `(!y. y IN X ==> fcm_multiset A (u1 y) /\ fagt_A_40_u1.fmor A C f2 (u1 y) = k y) /\
   (!y. y IN X ==> fcm_multiset A (u2 y) /\ fagt_A_40_u1.fmor A C f2 (u2 y) = k y)` by
    (conj_tac >> rpt strip_tac >>
     metis_tac[fagt_A_40_aux_pt, fagt_A_40_aux_obj]) >>
  qpat_x_assum `u1 IN _` mp_tac >> qpat_x_assum `u2 IN _` mp_tac >>
  rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = _` kall_tac) >>
  qpat_x_assum `!x. x IN Sets.hom _ _ /\ _ ==> _` kall_tac >>
  simp_tac (srw_ss()) [Sets_def] >> rpt strip_tac >> simp[FUN_EQ_THM] >> qx_gen_tac `y` >>
  Cases_on `y IN X` >> simp[] >>
  metis_tac[fagt_A_40_aux_inj]
QED
