Theory hlr4_1

Ancestors hlr4_1b catA_1b graph2_2 graph2_2b graph2_3 catA_1

(* Def 4.1 p78 l7 | deps: Def 2.16, Def 2.22, Def A.17, Def A.22 | proof: book *)
Definition fagt_4_1_def:
  is_van_kampen_square C A B Cc D m f g n <=>
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
    (!A' B' Cc' D' a b c d m' f' g' n'.
       A' IN C.obj /\ B' IN C.obj /\ Cc' IN C.obj /\ D' IN C.obj /\
       a IN C.hom A' A /\ b IN C.hom B' B /\
       c IN C.hom Cc' Cc /\ d IN C.hom D' D /\
       m' IN C.hom A' B' /\ f' IN C.hom A' Cc' /\
       g' IN C.hom B' D' /\ n' IN C.hom Cc' D' /\
       C.comp A' A Cc f a = C.comp A' Cc' Cc c f' /\
       C.comp A' A B m a = C.comp A' B' B b m' /\
       C.comp A' B' D' g' m' = C.comp A' Cc' D' n' f' /\
       C.comp Cc' D' D d n' = C.comp Cc' Cc D n c /\
       C.comp B' D' D d g' = C.comp B' B D g b /\
       C.comp A B D g m = C.comp A Cc D n f /\
       is_pullback C (A',Cc',A,Cc) (f,c) (f',a) /\
       is_pullback C (A',B',A,B) (m,b) (m',a) ==>
       (is_pushout C (A',B',Cc',D') (m',f') (n',g') <=>
        is_pullback C (Cc',D',Cc,D) (n,d) (n',c) /\
        is_pullback C (B',D',B,D) (g,d) (g',b)))
End

(* Fact 4.2 p78 l33 | deps: Def 4.1, Def 2.16, Def 2.22, Fact 2.15, Fact 2.17, Fact 2.23, Fact 2.20, Fact 2.27 | proof: book *)
Theorem fagt_4_2:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    INFINITE univ(:'a) /\
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\
    mono Sets A B m ==>
    is_van_kampen_square Sets A B Cc D m f g n
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `INJ m A B /\ m IN Sets.hom A B` by metis_tac[fagt_2_15_aux_1] >>
  pop_assum strip_assume_tac >>
  qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac fagt_4_2_aux_mpo >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac fagt_4_2_aux_mpo_f >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then assume_tac >>
  PURE_REWRITE_TAC [fagt_4_1_def] >>
  conj_tac
  >- (qpat_assum `is_pushout Sets (A,B,Cc,D) (m,f) (n,g)` ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >>
      qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac fagt_4_2_aux_po >>
      impl_tac >- (qpat_assum `is_pushout Sets (A,B,Cc,D) (m,f) (n,g)` ACCEPT_TAC) >>
      strip_tac >>
      qspecl_then [`A'`,`B'`,`A`,`B`,`m`,`b`,`m'`,`a`] mp_tac fagt_4_2_aux_pb >>
      impl_tac >- (qpat_assum `is_pullback Sets (A',B',A,B) (m,b) (m',a)` ACCEPT_TAC) >>
      strip_tac >>
      qspecl_then [`A'`,`Cc'`,`A`,`Cc`,`f`,`c`,`f'`,`a`] mp_tac fagt_4_2_aux_pb >>
      impl_tac >- (qpat_assum `is_pullback Sets (A',Cc',A,Cc) (f,c) (f',a)` ACCEPT_TAC) >>
      strip_tac >>
      `!x. x IN A' ==> g' (m' x) = n' (f' x)` by
        (rpt strip_tac >>
         qspecl_then [`A'`,`B'`,`Cc'`,`D'`,`g'`,`m'`,`n'`,`f'`,`x`]
           mp_tac fagt_4_2_aux_comp_eq >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN B' ==> d (g' x) = g (b x)` by
        (rpt strip_tac >>
         qspecl_then [`B'`,`D'`,`B`,`D`,`d`,`g'`,`g`,`b`,`x`]
           mp_tac fagt_4_2_aux_comp_eq >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN Cc' ==> d (n' x) = n (c x)` by
        (rpt strip_tac >>
         qspecl_then [`Cc'`,`D'`,`Cc`,`D`,`d`,`n'`,`n`,`c`,`x`]
           mp_tac fagt_4_2_aux_comp_eq >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN A' ==> a x IN A` by
        (rpt strip_tac >>
         qspecl_then [`A'`,`A`,`a`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN B' ==> b x IN B` by
        (rpt strip_tac >>
         qspecl_then [`B'`,`B`,`b`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN Cc' ==> c x IN Cc` by
        (rpt strip_tac >>
         qspecl_then [`Cc'`,`Cc`,`c`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN D' ==> d x IN D` by
        (rpt strip_tac >>
         qspecl_then [`D'`,`D`,`d`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN A' ==> m' x IN B'` by
        (rpt strip_tac >>
         qspecl_then [`A'`,`B'`,`m'`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN A' ==> f' x IN Cc'` by
        (rpt strip_tac >>
         qspecl_then [`A'`,`Cc'`,`f'`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN Cc' ==> n' x IN D'` by
        (rpt strip_tac >>
         qspecl_then [`Cc'`,`D'`,`n'`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN A ==> m x IN B` by
        (rpt strip_tac >>
         qspecl_then [`A`,`B`,`m`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN A ==> f x IN Cc` by
        (rpt strip_tac >>
         qspecl_then [`A`,`Cc`,`f`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN B ==> g x IN D` by
        (rpt strip_tac >>
         qspecl_then [`B`,`D`,`g`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      `!x. x IN Cc ==> n x IN D` by
        (rpt strip_tac >>
         qspecl_then [`Cc`,`D`,`n`,`x`] mp_tac fagt_4_2_aux_hom_in >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      eq_tac
      >- (strip_tac >>
          `INJ m' A' B'` by
            (qspecl_then [`A'`,`B'`,`A`,`B`,`m`,`b`,`m'`,`a`]
               mp_tac fagt_4_2_aux_pb_inj >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          qspecl_then [`A'`,`B'`,`Cc'`,`D'`,`m'`,`f'`,`n'`,`g'`]
            mp_tac fagt_4_2_aux_mpo >>
          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
          strip_tac >>
          qspecl_then [`A'`,`B'`,`Cc'`,`D'`,`m'`,`f'`,`n'`,`g'`]
            mp_tac fagt_4_2_aux_mpo_f >>
          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then assume_tac >>
          `!x0 y0. x0 IN D' /\ y0 IN B /\ d x0 = g y0 ==>
                 ?!p. p IN B' /\ g' p = x0 /\ b p = y0` by
            (rpt strip_tac >>
             SIMP_TAC bool_ss [boolTheory.EXISTS_UNIQUE_DEF] >>
             conj_tac
             >- (`(?b0'. b0' IN B' /\ g' b0' = x0) \/
                   (?c'. c' IN Cc' /\ n' c' = x0)` by
                    (qpat_assum `!z. z IN D' ==> (?b. b IN B' /\ g' b = z) \/
                                         (?c. c IN Cc' /\ n' c = z)`
                       (qspec_then `x0` mp_tac) >>
                     impl_tac >- first_assum ACCEPT_TAC >>
                     disch_then ACCEPT_TAC)
                  >- (pop_assum strip_assume_tac >>
                      `b b0' IN B` by
                        (qpat_assum `!x. x IN B' ==> b x IN B`
                           (qspec_then `b0'` mp_tac) >>
                         impl_tac >- first_assum ACCEPT_TAC >>
                         strip_tac >> first_assum ACCEPT_TAC) >>
                      `d (g' b0') = g (b b0')` by
                        (qspecl_then [`B'`,`D'`,`B`,`D`,`d`,`g'`,`g`,`b`,`b0'`]
                           mp_tac fagt_4_2_aux_comp_eq >>
                         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                         strip_tac >> first_assum ACCEPT_TAC) >>
                      `g (b b0') = d x0` by
                        (qpat_assum `d (g' b0') = g (b b0')` (fn h1 =>
                         qpat_assum `g' b0' = x0` (fn h2 =>
                           ACCEPT_TAC (TRANS (SYM h1)
                             (AP_TERM ``d:'a -> 'a`` h2))))) >>
                      `g (b b0') = g y0` by
                        (qpat_assum `g (b b0') = d x0` (fn h1 =>
                         qpat_assum `d x0 = g y0` (fn h2 =>
                           ACCEPT_TAC (TRANS h1 h2)))) >>
                      Cases_on `y0 = b b0'`
                      >- (`b b0' = y0` by
                            (qpat_assum `y0 = b b0'` (fn th => ACCEPT_TAC (SYM th))) >>
                          qexists_tac `b0'` >>
                          rpt conj_tac >> first_assum ACCEPT_TAC)
                      >- (`g y0 = g (b b0')` by
                            (qpat_assum `g (b b0') = g y0` (fn th => ACCEPT_TAC (SYM th))) >>
                          `y0 IN IMAGE m A /\ b b0' IN IMAGE m A` by
                            (qpat_assum `!b1 b2. b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 ==>
                                              b1 IN IMAGE m A /\ b2 IN IMAGE m A`
                               (qspecl_then [`y0`, `b b0'`] mp_tac) >>
                             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                             strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
                          pop_assum strip_assume_tac >>
                          `?u0. u0 IN A /\ m u0 = y0` by
                            (qspecl_then [`A`,`m`,`y0`] mp_tac fagt_4_2_aux_in_image >>
                             impl_tac >- first_assum ACCEPT_TAC >>
                             strip_tac >> qexists_tac `u0` >>
                             rpt conj_tac >> first_assum ACCEPT_TAC) >>
                          pop_assum strip_assume_tac >>
                          `?v0. v0 IN A /\ m v0 = b b0'` by
                            (qspecl_then [`A`,`m`,`b b0'`] mp_tac fagt_4_2_aux_in_image_b >>
                             impl_tac >- first_assum ACCEPT_TAC >>
                             strip_tac >> qexists_tac `v0` >>
                             rpt conj_tac >> first_assum ACCEPT_TAC) >>
                          pop_assum strip_assume_tac >>
                          `f u0 = f v0` by
                            (qpat_assum `!b1 b2 a1 a2. b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 /\
                                             a1 IN A /\ a2 IN A /\ m a1 = b1 /\ m a2 = b2 ==> f a1 = f a2`
                               (qspecl_then [`y0`, `b b0'`, `u0`, `v0`] mp_tac) >>
                             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                             strip_tac >> first_assum ACCEPT_TAC) >>
                          `b b0' = m v0` by
                            (qpat_assum `m v0 = b b0'` (fn th => ACCEPT_TAC (SYM th))) >>
                          qpat_assum `!b' c. b' IN B' /\ c IN A /\ b b' = m c ==>
                                         ?!a'. a' IN A' /\ m' a' = b' /\ a a' = c`
                            (qspecl_then [`b0'`, `v0`] mp_tac) >>
                          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                          disch_then (fn th =>
                            assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th) >>
                            pop_assum strip_assume_tac) >>
                          `c (f' a') = f (a a')` by
                            (qpat_assum `!a'. a' IN A' ==> c (f' a') = f (a a')`
                               (qspec_then `a'` mp_tac) >>
                             impl_tac >- first_assum ACCEPT_TAC >>
                             strip_tac >> first_assum ACCEPT_TAC) >>
                          `f (a a') = f v0` by
                            (qpat_assum `a a' = v0`
                               (fn th => ACCEPT_TAC (AP_TERM ``f:'a -> 'a`` th))) >>
                          `c (f' a') = f u0` by
                            (qpat_assum `c (f' a') = f (a a')` (fn h1 =>
                             qpat_assum `f (a a') = f v0` (fn h2 =>
                             qpat_assum `f u0 = f v0` (fn h3 =>
                               ACCEPT_TAC (TRANS h1 (TRANS h2 (SYM h3))))))) >>
                          `f' a' IN Cc'` by
                            (qpat_assum `!x. x IN A' ==> f' x IN Cc'`
                               (qspec_then `a'` mp_tac) >>
                             impl_tac >- first_assum ACCEPT_TAC >>
                             strip_tac >> first_assum ACCEPT_TAC) >>
                          qpat_assum `!b c'. b IN Cc' /\ c' IN A /\ c b = f c' ==>
                                         ?!a'. a' IN A' /\ f' a' = b /\ a a' = c'`
                            (qspecl_then [`f' a'`, `u0`] mp_tac) >>
                          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                          disch_then (fn th =>
                            assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th) >>
                            pop_assum strip_assume_tac) >>
                          `m' a'' IN B'` by
                            (qpat_assum `!x. x IN A' ==> m' x IN B'`
                               (qspec_then `a''` mp_tac) >>
                             impl_tac >- first_assum ACCEPT_TAC >>
                             strip_tac >> first_assum ACCEPT_TAC) >>
                          `g' (m' a'') = n' (f' a'')` by
                            (qpat_assum `!x. x IN A' ==> g' (m' x) = n' (f' x)`
                               (qspec_then `a''` mp_tac) >>
                             impl_tac >- first_assum ACCEPT_TAC >>
                             strip_tac >> first_assum ACCEPT_TAC) >>
                          `n' (f' a'') = n' (f' a')` by
                            (qpat_assum `f' a'' = f' a'`
                               (fn th => ACCEPT_TAC (AP_TERM ``n':'a -> 'a`` th))) >>
                          `g' (m' a') = n' (f' a')` by
                            (qpat_assum `!x. x IN A' ==> g' (m' x) = n' (f' x)`
                               (qspec_then `a'` mp_tac) >>
                             impl_tac >- first_assum ACCEPT_TAC >>
                             strip_tac >> first_assum ACCEPT_TAC) >>
                          `g' (m' a') = g' b0'` by
                            (qpat_assum `m' a' = b0'`
                               (fn th => ACCEPT_TAC (AP_TERM ``g':'a -> 'a`` th))) >>
                          `g' (m' a'') = x0` by
                            (qpat_assum `g' (m' a'') = n' (f' a'')` (fn h1 =>
                             qpat_assum `n' (f' a'') = n' (f' a')` (fn h2 =>
                             qpat_assum `g' (m' a') = n' (f' a')` (fn h3 =>
                             qpat_assum `g' (m' a') = g' b0'` (fn h4 =>
                             qpat_assum `g' b0' = x0` (fn h5 =>
                               ACCEPT_TAC (TRANS h1 (TRANS h2 (TRANS (SYM h3) (TRANS h4 h5)))))))))) >>
                          `b (m' a'') = y0` by
                            (qpat_assum `!a'. a' IN A' ==> b (m' a') = m (a a')`
                               (qspec_then `a''` mp_tac) >>
                             impl_tac >- first_assum ACCEPT_TAC >>
                             strip_tac >>
                             qpat_assum `b (m' a'') = m (a a'')` (fn h1 =>
                             qpat_assum `a a'' = u0` (fn h2 =>
                             qpat_assum `m u0 = y0` (fn h3 =>
                               ACCEPT_TAC (TRANS h1 (TRANS (AP_TERM ``m:'a -> 'a`` h2) h3)))))) >>
                          qexists_tac `m' a''` >>
                          rpt conj_tac >> first_assum ACCEPT_TAC))
                  >- (pop_assum strip_assume_tac >>
                      `c c' IN Cc` by
                        (qpat_assum `!x. x IN Cc' ==> c x IN Cc`
                           (qspec_then `c'` mp_tac) >>
                         impl_tac >- first_assum ACCEPT_TAC >>
                         strip_tac >> first_assum ACCEPT_TAC) >>
                      `d (n' c') = n (c c')` by
                        (qpat_assum `!x. x IN Cc' ==> d (n' x) = n (c x)`
                           (qspec_then `c'` mp_tac) >>
                         impl_tac >- first_assum ACCEPT_TAC >>
                         strip_tac >> first_assum ACCEPT_TAC) >>
                      `g y0 = n (c c')` by
                        (qpat_assum `d (n' c') = n (c c')` (fn h1 =>
                         qpat_assum `n' c' = x0` (fn h2 =>
                         qpat_assum `d x0 = g y0` (fn h3 =>
                           ACCEPT_TAC (TRANS (SYM h3)
                             (TRANS (SYM (AP_TERM ``d:'a -> 'a`` h2)) h1)))))) >>
                      qpat_assum `!b c. b IN B /\ c IN Cc /\ g b = n c ==>
                                     ?!a. a IN A /\ m a = b /\ f a = c`
                        (qspecl_then [`y0`, `c c'`] mp_tac) >>
                      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                      disch_then (fn th =>
                        assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th) >>
                        pop_assum strip_assume_tac) >>
                      `c c' = f a'` by
                        (qpat_assum `f a' = c c'` (fn th => ACCEPT_TAC (SYM th))) >>
                      qpat_assum `!b c'. b IN Cc' /\ c' IN A /\ c b = f c' ==>
                                     ?!a'. a' IN A' /\ f' a' = b /\ a a' = c'`
                        (qspecl_then [`c'`, `a'`] mp_tac) >>
                      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                      disch_then (fn th =>
                        assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th) >>
                        pop_assum strip_assume_tac) >>
                      `m' a'' IN B'` by
                        (qpat_assum `!x. x IN A' ==> m' x IN B'`
                           (qspec_then `a''` mp_tac) >>
                         impl_tac >- first_assum ACCEPT_TAC >>
                         strip_tac >> first_assum ACCEPT_TAC) >>
                      `g' (m' a'') = n' (f' a'')` by
                        (qpat_assum `!x. x IN A' ==> g' (m' x) = n' (f' x)`
                           (qspec_then `a''` mp_tac) >>
                         impl_tac >- first_assum ACCEPT_TAC >>
                         strip_tac >> first_assum ACCEPT_TAC) >>
                      `n' (f' a'') = n' c'` by
                        (qpat_assum `f' a'' = c'`
                           (fn th => ACCEPT_TAC (AP_TERM ``n':'a -> 'a`` th))) >>
                      `g' (m' a'') = x0` by
                        (qpat_assum `g' (m' a'') = n' (f' a'')` (fn h1 =>
                         qpat_assum `n' (f' a'') = n' c'` (fn h2 =>
                         qpat_assum `n' c' = x0` (fn h3 =>
                           ACCEPT_TAC (TRANS h1 (TRANS h2 h3)))))) >>
                      `b (m' a'') = y0` by
                        (qpat_assum `!a'. a' IN A' ==> b (m' a') = m (a a')`
                           (qspec_then `a''` mp_tac) >>
                         impl_tac >- first_assum ACCEPT_TAC >>
                         strip_tac >>
                         qpat_assum `b (m' a'') = m (a a'')` (fn h1 =>
                         qpat_assum `a a'' = a'` (fn h2 =>
                         qpat_assum `m a' = y0` (fn h3 =>
                           ACCEPT_TAC (TRANS h1 (TRANS (AP_TERM ``m:'a -> 'a`` h2) h3)))))) >>
                      qexists_tac `m' a''` >>
                      rpt conj_tac >> first_assum ACCEPT_TAC))
             >- (rpt strip_tac >>
                 spose_not_then strip_assume_tac >>
                 `g' x = g' y` by
                   (qpat_assum `g' x = x0` (fn h1 =>
                    qpat_assum `g' y = x0` (fn h2 =>
                      ACCEPT_TAC (TRANS h1 (SYM h2))))) >>
                 `x IN IMAGE m' A' /\ y IN IMAGE m' A'` by
                   (qpat_assum `!b1 b2. b1 IN B' /\ b2 IN B' /\ b1 <> b2 /\ g' b1 = g' b2 ==>
                                   b1 IN IMAGE m' A' /\ b2 IN IMAGE m' A'`
                      (qspecl_then [`x`, `y`] mp_tac) >>
                    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    disch_then ACCEPT_TAC) >>
                 pop_assum strip_assume_tac >>
                 `?u0. u0 IN A' /\ m' u0 = x` by
                   (qspecl_then [`A'`,`m'`,`x`] mp_tac fagt_4_2_aux_in_image >>
                    impl_tac >- first_assum ACCEPT_TAC >>
                    strip_tac >> qexists_tac `u0` >>
                    rpt conj_tac >> first_assum ACCEPT_TAC) >>
                 pop_assum strip_assume_tac >>
                 `?v0. v0 IN A' /\ m' v0 = y` by
                   (qspecl_then [`A'`,`m'`,`y`] mp_tac fagt_4_2_aux_in_image_b >>
                    impl_tac >- first_assum ACCEPT_TAC >>
                    strip_tac >> qexists_tac `v0` >>
                    rpt conj_tac >> first_assum ACCEPT_TAC) >>
                 pop_assum strip_assume_tac >>
                 `f' u0 = f' v0` by
                   (qpat_assum `!b1 b2 a1 a2. b1 IN B' /\ b2 IN B' /\ b1 <> b2 /\ g' b1 = g' b2 /\
                                    a1 IN A' /\ a2 IN A' /\ m' a1 = b1 /\ m' a2 = b2 ==> f' a1 = f' a2`
                      (qspecl_then [`x`, `y`, `u0`, `v0`] mp_tac) >>
                    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 `b (m' u0) = m (a u0)` by
                   (qpat_assum `!a'. a' IN A' ==> b (m' a') = m (a a')`
                      (qspec_then `u0` mp_tac) >>
                    impl_tac >- first_assum ACCEPT_TAC >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 `m (a u0) = y0` by
                   (qpat_assum `b (m' u0) = m (a u0)` (fn h1 =>
                    qpat_assum `m' u0 = x` (fn h2 =>
                    qpat_assum `b x = y0` (fn h3 =>
                      ACCEPT_TAC (TRANS (SYM h1)
                        (TRANS (AP_TERM ``b:'a -> 'a`` h2) h3)))))) >>
                 `b (m' v0) = m (a v0)` by
                   (qpat_assum `!a'. a' IN A' ==> b (m' a') = m (a a')`
                      (qspec_then `v0` mp_tac) >>
                    impl_tac >- first_assum ACCEPT_TAC >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 `m (a v0) = y0` by
                   (qpat_assum `b (m' v0) = m (a v0)` (fn h1 =>
                    qpat_assum `m' v0 = y` (fn h2 =>
                    qpat_assum `b y = y0` (fn h3 =>
                      ACCEPT_TAC (TRANS (SYM h1)
                        (TRANS (AP_TERM ``b:'a -> 'a`` h2) h3)))))) >>
                 `m (a u0) = m (a v0)` by
                   (qpat_assum `m (a u0) = y0` (fn h1 =>
                    qpat_assum `m (a v0) = y0` (fn h2 =>
                      ACCEPT_TAC (TRANS h1 (SYM h2))))) >>
                 `a u0 IN A /\ a v0 IN A` by
                   (conj_tac
                    >- (qpat_assum `!x. x IN A' ==> a x IN A` (qspec_then `u0` mp_tac) >>
                        impl_tac >- first_assum ACCEPT_TAC >>
                        strip_tac >> first_assum ACCEPT_TAC)
                    >- (qpat_assum `!x. x IN A' ==> a x IN A` (qspec_then `v0` mp_tac) >>
                        impl_tac >- first_assum ACCEPT_TAC >>
                        strip_tac >> first_assum ACCEPT_TAC)) >>
                 pop_assum strip_assume_tac >>
                 `a u0 = a v0` by
                   (qspecl_then [`A`,`B`,`m`,`a u0`,`a v0`] mp_tac fagt_4_2_aux_inj_eq >>
                    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 `c (f' u0) = f (a u0)` by
                   (qpat_assum `!a'. a' IN A' ==> c (f' a') = f (a a')`
                      (qspec_then `u0` mp_tac) >>
                    impl_tac >- first_assum ACCEPT_TAC >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 `f' v0 = f' u0` by
                   (qpat_assum `f' u0 = f' v0` (fn th => ACCEPT_TAC (SYM th))) >>
                 `a v0 = a u0` by
                   (qpat_assum `a u0 = a v0` (fn th => ACCEPT_TAC (SYM th))) >>
                 `f' u0 IN Cc'` by
                   (qpat_assum `!x. x IN A' ==> f' x IN Cc'`
                      (qspec_then `u0` mp_tac) >>
                    impl_tac >- first_assum ACCEPT_TAC >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 `?!a'. a' IN A' /\ f' a' = f' u0 /\ a a' = a u0` by
                   (qpat_assum `!b c'. b IN Cc' /\ c' IN A /\ c b = f c' ==>
                                  ?!a'. a' IN A' /\ f' a' = b /\ a a' = c'`
                      (qspecl_then [`f' u0`, `a u0`] mp_tac) >>
                    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    disch_then ACCEPT_TAC) >>
                 qpat_assum `?!a'. a' IN A' /\ f' a' = f' u0 /\ a a' = a u0`
                   (fn th => assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th)) >>
                 pop_assum strip_assume_tac >>
                 `u0 = v0` by
                   (qpat_assum `!x y. (x IN A' /\ f' x = f' u0 /\ a x = a u0) /\
                                     y IN A' /\ f' y = f' u0 /\ a y = a u0 ==> x = y`
                      (qspecl_then [`u0`, `v0`] mp_tac) >>
                    impl_tac >- (rpt conj_tac
                      >- first_assum ACCEPT_TAC
                      >- SIMP_TAC bool_ss []
                      >- SIMP_TAC bool_ss []
                      >- first_assum ACCEPT_TAC
                      >- first_assum ACCEPT_TAC
                      >- first_assum ACCEPT_TAC) >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 `x = y` by
                   (qpat_assum `m' u0 = x` (fn h1 =>
                    qpat_assum `m' v0 = y` (fn h2 =>
                    qpat_assum `u0 = v0` (fn h3 =>
                      ACCEPT_TAC (TRANS (SYM h1)
                        (TRANS (AP_TERM ``m':'a -> 'a`` h3) h2)))))) >>
                 qpat_assum `x <> y` (fn neq =>
                   qpat_assum `x = y` (fn eq =>
                     ACCEPT_TAC (MP neq eq))))) >>
          `is_pullback Sets (B',D',B,D) (g,d) (g',b)` by
            (qspecl_then [`B'`,`D'`,`B`,`D`,`g`,`d`,`g'`,`b`]
               mp_tac fagt_4_2_aux_pb_mk >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          `!x0 y0. x0 IN D' /\ y0 IN Cc /\ d x0 = n y0 ==>
                 ?!p. p IN Cc' /\ n' p = x0 /\ c p = y0` by
            (rpt strip_tac >>
             SIMP_TAC bool_ss [boolTheory.EXISTS_UNIQUE_DEF] >>
             conj_tac
             >- (qpat_assum `!z. z IN D' ==> (?b. b IN B' /\ g' b = z) \/
                                         (?c. c IN Cc' /\ n' c = z)`
                    (qspec_then `x0` mp_tac) >>
                 impl_tac >- first_assum ACCEPT_TAC >>
                 disch_then DISJ_CASES_TAC
                 >- (pop_assum strip_assume_tac >>
                     Cases_on `b' IN IMAGE m' A'`
                     >- (`?u0. u0 IN A' /\ m' u0 = b'` by
                           (qspecl_then [`A'`,`m'`,`b'`] mp_tac fagt_4_2_aux_in_image >>
                            impl_tac >- first_assum ACCEPT_TAC >>
                            strip_tac >> qexists_tac `u0` >>
                            rpt conj_tac >> first_assum ACCEPT_TAC) >>
                         pop_assum strip_assume_tac >>
                         `f' u0 IN Cc'` by
                           (qpat_assum `!x. x IN A' ==> f' x IN Cc'`
                              (qspec_then `u0` mp_tac) >>
                            impl_tac >- first_assum ACCEPT_TAC >>
                            strip_tac >> first_assum ACCEPT_TAC) >>
                         `g' (m' u0) = n' (f' u0)` by
                           (qpat_assum `!x. x IN A' ==> g' (m' x) = n' (f' x)`
                              (qspec_then `u0` mp_tac) >>
                            impl_tac >- first_assum ACCEPT_TAC >>
                            strip_tac >> first_assum ACCEPT_TAC) >>
                         `n' (f' u0) = x0` by
                           (qpat_assum `g' (m' u0) = n' (f' u0)` (fn h1 =>
                            qpat_assum `m' u0 = b'` (fn h2 =>
                            qpat_assum `g' b' = x0` (fn h3 =>
                              ACCEPT_TAC (TRANS (SYM h1)
                                (TRANS (AP_TERM ``g':'a -> 'a`` h2) h3)))))) >>
                         `c (f' u0) IN Cc` by
                           (qpat_assum `!x. x IN Cc' ==> c x IN Cc`
                              (qspec_then `f' u0` mp_tac) >>
                            impl_tac >- first_assum ACCEPT_TAC >>
                            strip_tac >> first_assum ACCEPT_TAC) >>
                         `d (n' (f' u0)) = n (c (f' u0))` by
                           (qpat_assum `!x. x IN Cc' ==> d (n' x) = n (c x)`
                              (qspec_then `f' u0` mp_tac) >>
                            impl_tac >- first_assum ACCEPT_TAC >>
                            strip_tac >> first_assum ACCEPT_TAC) >>
                         `n (c (f' u0)) = n y0` by
                           (qpat_assum `d (n' (f' u0)) = n (c (f' u0))` (fn h1 =>
                            qpat_assum `n' (f' u0) = x0` (fn h2 =>
                            qpat_assum `d x0 = n y0` (fn h3 =>
                              ACCEPT_TAC (TRANS (SYM h1)
                                (TRANS (AP_TERM ``d:'a -> 'a`` h2) h3)))))) >>
                         `c (f' u0) = y0` by
                           (qspecl_then [`Cc`,`D`,`n`,`c (f' u0)`,`y0`] mp_tac fagt_4_2_aux_inj_eq >>
                            impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                            strip_tac >> first_assum ACCEPT_TAC) >>
                         qexists_tac `f' u0` >>
                         rpt conj_tac >> first_assum ACCEPT_TAC)
                     >- (spose_not_then strip_assume_tac >>
                         `b b' NOTIN IMAGE m A` by
                           (strip_tac >>
                            `?u0. u0 IN A /\ m u0 = b b'` by
                              (qspecl_then [`A`,`m`,`b b'`] mp_tac fagt_4_2_aux_in_image >>
                               impl_tac >- first_assum ACCEPT_TAC >>
                               strip_tac >> qexists_tac `u0` >>
                               rpt conj_tac >> first_assum ACCEPT_TAC) >>
                            pop_assum strip_assume_tac >>
                            `b b' = m u0` by
                              (qpat_assum `m u0 = b b'` (fn th => ACCEPT_TAC (SYM th))) >>
                            qpat_assum `!b' c. b' IN B' /\ c IN A /\ b b' = m c ==>
                                           ?!a'. a' IN A' /\ m' a' = b' /\ a a' = c`
                              (qspecl_then [`b'`, `u0`] mp_tac) >>
                            impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                            disch_then (fn th =>
                              assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th) >>
                              pop_assum strip_assume_tac) >>
                            `b' IN IMAGE m' A'` by
                              (`b' = m' a'` by
                                 (qpat_assum `m' a' = b'` (fn th => ACCEPT_TAC (SYM th))) >>
                               PURE_REWRITE_TAC [pred_setTheory.IN_IMAGE] >>
                               qexists_tac `a'` >>
                               rpt conj_tac >> first_assum ACCEPT_TAC) >>
                            qpat_assum `b' NOTIN IMAGE m' A'` (fn out =>
                              qpat_assum `b' IN IMAGE m' A'` (fn inn =>
                                ACCEPT_TAC (MP out inn)))) >>
                         `b b' IN B` by
                           (qpat_assum `!x. x IN B' ==> b x IN B`
                              (qspec_then `b'` mp_tac) >>
                            impl_tac >- first_assum ACCEPT_TAC >>
                            strip_tac >> first_assum ACCEPT_TAC) >>
                         `d (g' b') = g (b b')` by
                           (qpat_assum `!x. x IN B' ==> d (g' x) = g (b x)`
                              (qspec_then `b'` mp_tac) >>
                            impl_tac >- first_assum ACCEPT_TAC >>
                            strip_tac >> first_assum ACCEPT_TAC) >>
                         `g (b b') = n y0` by
                           (qpat_assum `d (g' b') = g (b b')` (fn h1 =>
                            qpat_assum `g' b' = x0` (fn h2 =>
                            qpat_assum `d x0 = n y0` (fn h3 =>
                              ACCEPT_TAC (TRANS (SYM h1)
                                (TRANS (AP_TERM ``d:'a -> 'a`` h2) h3)))))) >>
                         qpat_assum `!b c. b IN B /\ c IN Cc /\ g b = n c ==>
                                       ?!a. a IN A /\ m a = b /\ f a = c`
                           (qspecl_then [`b b'`, `y0`] mp_tac) >>
                         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                         disch_then (fn th =>
                           assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th) >>
                           pop_assum strip_assume_tac) >>
                         `b b' IN IMAGE m A` by
                           (`b b' = m a'` by
                              (qpat_assum `m a' = b b'` (fn th => ACCEPT_TAC (SYM th))) >>
                            PURE_REWRITE_TAC [pred_setTheory.IN_IMAGE] >>
                            qexists_tac `a'` >>
                            rpt conj_tac >> first_assum ACCEPT_TAC) >>
                         qpat_assum `b b' NOTIN IMAGE m A` (fn out =>
                           qpat_assum `b b' IN IMAGE m A` (fn inn =>
                             ACCEPT_TAC (MP out inn)))))
                 >- (pop_assum strip_assume_tac >>
                     `c c' IN Cc` by
                       (qpat_assum `!x. x IN Cc' ==> c x IN Cc`
                          (qspec_then `c'` mp_tac) >>
                        impl_tac >- first_assum ACCEPT_TAC >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `d (n' c') = n (c c')` by
                       (qpat_assum `!x. x IN Cc' ==> d (n' x) = n (c x)`
                          (qspec_then `c'` mp_tac) >>
                        impl_tac >- first_assum ACCEPT_TAC >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `n (c c') = n y0` by
                       (qpat_assum `d (n' c') = n (c c')` (fn h1 =>
                        qpat_assum `n' c' = x0` (fn h2 =>
                        qpat_assum `d x0 = n y0` (fn h3 =>
                          ACCEPT_TAC (TRANS (SYM h1)
                            (TRANS (AP_TERM ``d:'a -> 'a`` h2) h3)))))) >>
                     `c c' = y0` by
                       (qspecl_then [`Cc`,`D`,`n`,`c c'`,`y0`] mp_tac fagt_4_2_aux_inj_eq >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     qexists_tac `c'` >>
                     rpt conj_tac >> first_assum ACCEPT_TAC))
             >- (rpt strip_tac >>
                 `n' x = n' y` by
                   (qpat_assum `n' x = x0` (fn h1 =>
                    qpat_assum `n' y = x0` (fn h2 =>
                      ACCEPT_TAC (TRANS h1 (SYM h2))))) >>
                 qspecl_then [`Cc'`,`D'`,`n'`,`x`,`y`] mp_tac fagt_4_2_aux_inj_eq >>
                 impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                 strip_tac >> first_assum ACCEPT_TAC)) >>
          `is_pullback Sets (Cc',D',Cc,D) (n,d) (n',c)` by
            (qspecl_then [`Cc'`,`D'`,`Cc`,`D`,`n`,`d`,`n'`,`c`]
               mp_tac fagt_4_2_aux_pb_mk >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (rpt strip_tac >>
          `INJ m' A' B'` by
            (qspecl_then [`A'`,`B'`,`A`,`B`,`m`,`b`,`m'`,`a`]
               mp_tac fagt_4_2_aux_pb_inj >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          `INJ n' Cc' D'` by
            (qspecl_then [`Cc'`,`D'`,`Cc`,`D`,`n`,`d`,`n'`,`c`]
               mp_tac fagt_4_2_aux_pb_inj >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          qspecl_then [`A'`,`B'`,`Cc'`,`m'`,`f'`] mp_tac fagt_4_2_aux_can_po >>
          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
          strip_tac >>
          qspecl_then [`A'`,`B'`,`Cc'`,`D0`,`m'`,`f'`,`f0'`,`g0'`]
            mp_tac fagt_4_2_aux_1 >>
          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
          strip_tac >>
          `Sets.comp A' Cc' D' n' f' = Sets.comp A' B' D' g' m'` by
            (qpat_assum `Sets.comp A' B' D' g' m' = Sets.comp A' Cc' D' n' f'`
               (fn th => ACCEPT_TAC (SYM th))) >>
          qspecl_then [`Sets`,`A'`,`B'`,`Cc'`,`D0`,`m'`,`f'`,`f0'`,`g0'`,`D'`,`g'`,`n'`]
            mp_tac fagt_2_20_aux_2 >>
          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
          strip_tac >>
          `INJ h D0 (IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A'))` by
            (qspecl_then [`D0`,`IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')`,`h`]
               mp_tac fagt_4_2_aux_bij_inj >>
             impl_tac >- first_assum ACCEPT_TAC >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          `SURJ h D0 (IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A'))` by
            (qspecl_then [`D0`,`IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')`,`h`]
               mp_tac fagt_4_2_aux_bij_surj >>
             impl_tac >- first_assum ACCEPT_TAC >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          `!z1 z2. z1 IN D0 /\ z2 IN D0 /\ h z1 = h z2 ==> z1 = z2` by
            (rpt strip_tac >>
             qspecl_then [`D0`,`IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')`,`h`,`z1`,`z2`]
               mp_tac fagt_4_2_aux_inj_eq >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          `!z. z IN D0 ==> h z IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')` by
            (rpt strip_tac >>
             qspecl_then [`D0`,`IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')`,`h`,`z`]
               mp_tac fagt_4_2_aux_inj_in >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          `!c. c IN Cc' ==> x (f0' c) = n' c` by
            (rpt strip_tac >>
             `(Sets.comp Cc' D0 D' x f0') c' = n' c'` by
               (qpat_assum `Sets.comp Cc' D0 D' x f0' = n'`
                  (fn th => ACCEPT_TAC (AP_THM th ``c'``))) >>
             `(Sets.comp Cc' D0 D' x f0') c' = x (f0' c')` by
               (qspecl_then [`Cc'`,`D0`,`D'`,`x`,`f0'`,`c'`] mp_tac fagt_4_2_aux_comp >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             qpat_assum `(Sets.comp Cc' D0 D' x f0') c' = n' c'` (fn h1 =>
             qpat_assum `(Sets.comp Cc' D0 D' x f0') c' = x (f0' c')` (fn h2 =>
               ACCEPT_TAC (TRANS (SYM h2) h1)))) >>
          `!b. b IN B' ==> x (g0' b) = g' b` by
            (rpt strip_tac >>
             `(Sets.comp B' D0 D' x g0') b' = g' b'` by
               (qpat_assum `Sets.comp B' D0 D' x g0' = g'`
                  (fn th => ACCEPT_TAC (AP_THM th ``b'``))) >>
             `(Sets.comp B' D0 D' x g0') b' = x (g0' b')` by
               (qspecl_then [`B'`,`D0`,`D'`,`x`,`g0'`,`b'`] mp_tac fagt_4_2_aux_comp >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             qpat_assum `(Sets.comp B' D0 D' x g0') b' = g' b'` (fn h1 =>
             qpat_assum `(Sets.comp B' D0 D' x g0') b' = x (g0' b')` (fn h2 =>
               ACCEPT_TAC (TRANS (SYM h2) h1)))) >>
          `f0' IN Sets.hom Cc' D0 /\ g0' IN Sets.hom B' D0` by
            (qspecl_then [`A'`,`B'`,`Cc'`,`m'`,`f'`,`D0`,`f0'`,`g0'`]
               mp_tac fagt_4_2_aux_spo_hom >>
             impl_tac >- first_assum ACCEPT_TAC >>
             strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
          `!z0 c0. z0 IN D0 /\ h z0 = INR c0 ==> x z0 = n' c0` by
            (rpt strip_tac >>
             `h z0 IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')` by
               (qpat_assum `!z. z IN D0 ==> h z IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')`
                  (qspec_then `z0` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `INR c0 IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')` by
               (qpat_assum `h z0 = INR c0` (fn th => SUBST1_TAC (SYM th)) >>
                qpat_assum `h z0 IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')` ACCEPT_TAC) >>
             `c0 IN Cc'` by
               (qspecl_then [`Cc'`,`B'`,`A'`,`m'`,`c0`] mp_tac fagt_4_2_aux_inr_in >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `f0' c0 IN D0` by
               (qspecl_then [`Cc'`,`D0`,`f0'`,`c0`] mp_tac fagt_4_2_aux_hom_in >>
                impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `h (f0' c0) = INR c0` by
               (qpat_assum `!c. c IN Cc' ==> h (f0' c) = INR c`
                  (qspec_then `c0` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `h z0 = h (f0' c0)` by
               (qpat_assum `h z0 = INR c0` (fn h1 =>
                qpat_assum `h (f0' c0) = INR c0` (fn h2 =>
                  ACCEPT_TAC (TRANS h1 (SYM h2))))) >>
             `z0 = f0' c0` by
               (qpat_assum `!z1 z2. z1 IN D0 /\ z2 IN D0 /\ h z1 = h z2 ==> z1 = z2`
                  (qspecl_then [`z0`, `f0' c0`] mp_tac) >>
                impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `x z0 = x (f0' c0)` by
               (qpat_assum `z0 = f0' c0` (fn th => ACCEPT_TAC (AP_TERM ``x:'a -> 'a`` th))) >>
             `x (f0' c0) = n' c0` by
               (qpat_assum `!c. c IN Cc' ==> x (f0' c) = n' c`
                  (qspec_then `c0` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             qpat_assum `x z0 = x (f0' c0)` (fn h1 =>
             qpat_assum `x (f0' c0) = n' c0` (fn h2 =>
               ACCEPT_TAC (TRANS h1 h2)))) >>
          `!z0 b0. z0 IN D0 /\ h z0 = INL b0 ==> x z0 = g' b0` by
            (rpt strip_tac >>
             `h z0 IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')` by
               (qpat_assum `!z. z IN D0 ==> h z IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')`
                  (qspec_then `z0` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `INL b0 IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')` by
               (qpat_assum `h z0 = INL b0` (fn th => SUBST1_TAC (SYM th)) >>
                qpat_assum `h z0 IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')` ACCEPT_TAC) >>
             `b0 IN B' /\ b0 NOTIN IMAGE m' A'` by
               (qspecl_then [`Cc'`,`B'`,`A'`,`m'`,`b0`] mp_tac fagt_4_2_aux_inl_in >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
             pop_assum strip_assume_tac >>
             `g0' b0 IN D0` by
               (qspecl_then [`B'`,`D0`,`g0'`,`b0`] mp_tac fagt_4_2_aux_hom_in >>
                impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `h (g0' b0) = INL b0` by
               (qpat_assum `!b. b IN B' /\ b NOTIN IMAGE m' A' ==> h (g0' b) = INL b`
                  (qspec_then `b0` mp_tac) >>
                impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `h z0 = h (g0' b0)` by
               (qpat_assum `h z0 = INL b0` (fn h1 =>
                qpat_assum `h (g0' b0) = INL b0` (fn h2 =>
                  ACCEPT_TAC (TRANS h1 (SYM h2))))) >>
             `z0 = g0' b0` by
               (qpat_assum `!z1 z2. z1 IN D0 /\ z2 IN D0 /\ h z1 = h z2 ==> z1 = z2`
                  (qspecl_then [`z0`, `g0' b0`] mp_tac) >>
                impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `x z0 = x (g0' b0)` by
               (qpat_assum `z0 = g0' b0` (fn th => ACCEPT_TAC (AP_TERM ``x:'a -> 'a`` th))) >>
             `x (g0' b0) = g' b0` by
               (qpat_assum `!b. b IN B' ==> x (g0' b) = g' b`
                  (qspec_then `b0` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             qpat_assum `x z0 = x (g0' b0)` (fn h1 =>
             qpat_assum `x (g0' b0) = g' b0` (fn h2 =>
               ACCEPT_TAC (TRANS h1 h2)))) >>
          qspecl_then [`B'`,`D'`,`B`,`D`,`g`,`d`,`g'`,`b`] mp_tac fagt_4_2_aux_pb_cond >>
          impl_tac >- first_assum ACCEPT_TAC >>
          disch_then assume_tac >>
          qspecl_then [`Cc'`,`D'`,`Cc`,`D`,`n`,`d`,`n'`,`c`] mp_tac fagt_4_2_aux_pb_cond >>
          impl_tac >- first_assum ACCEPT_TAC >>
          disch_then assume_tac >>
          `!b1 b2. b1 IN B' /\ b2 IN B' /\ b1 NOTIN IMAGE m' A' /\
                    b2 NOTIN IMAGE m' A' /\ g' b1 = g' b2 ==> b1 = b2` by
            (rpt strip_tac >>
             spose_not_then strip_assume_tac >>
             `b b1 IN B` by
               (qpat_assum `!x. x IN B' ==> b x IN B`
                  (qspec_then `b1` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `b b2 IN B` by
               (qpat_assum `!x. x IN B' ==> b x IN B`
                  (qspec_then `b2` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `d (g' b1) = g (b b1)` by
               (qpat_assum `!x. x IN B' ==> d (g' x) = g (b x)`
                  (qspec_then `b1` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `d (g' b2) = g (b b2)` by
               (qpat_assum `!x. x IN B' ==> d (g' x) = g (b x)`
                  (qspec_then `b2` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `g (b b1) = g (b b2)` by
               (qpat_assum `d (g' b1) = g (b b1)` (fn h1 =>
                qpat_assum `d (g' b2) = g (b b2)` (fn h2 =>
                qpat_assum `g' b1 = g' b2` (fn hg =>
                  ACCEPT_TAC (TRANS (SYM h1)
                    (TRANS (AP_TERM ``d:'a -> 'a`` hg) h2)))))) >>
             Cases_on `b b1 = b b2`
             >- (`g' b1 IN D'` by
                   (qspecl_then [`B'`,`D'`,`g'`,`b1`] mp_tac fagt_4_2_aux_hom_in >>
                    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 `?!p. p IN B' /\ g' p = g' b1 /\ b p = b b1` by
                   (qpat_assum `!b' c. b' IN D' /\ c IN B /\ d b' = g c ==>
                                  ?!a. a IN B' /\ g' a = b' /\ b a = c`
                      (qspecl_then [`g' b1`, `b b1`] mp_tac) >>
                    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    disch_then ACCEPT_TAC) >>
                 qpat_assum `?!p. p IN B' /\ g' p = g' b1 /\ b p = b b1`
                   (fn th => assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th)) >>
                 pop_assum strip_assume_tac >>
                 `b1 = b2` by
                   (qpat_assum `!x y. (x IN B' /\ g' x = g' b1 /\ b x = b b1) /\
                                     y IN B' /\ g' y = g' b1 /\ b y = b b1 ==> x = y`
                      (qspecl_then [`b1`, `b2`] mp_tac) >>
                    impl_tac >- (rpt conj_tac
                      >- first_assum ACCEPT_TAC
                      >- SIMP_TAC bool_ss []
                      >- SIMP_TAC bool_ss []
                      >- first_assum ACCEPT_TAC
                      >- (qpat_assum `g' b1 = g' b2` (fn th => ACCEPT_TAC (SYM th)))
                      >- (qpat_assum `b b1 = b b2` (fn th => ACCEPT_TAC (SYM th)))) >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 qpat_assum `b1 <> b2` (fn neq =>
                   qpat_assum `b1 = b2` (fn eq =>
                     ACCEPT_TAC (MP neq eq))))
             >- (`b b1 IN IMAGE m A /\ b b2 IN IMAGE m A` by
                   (qpat_assum `!b1 b2. b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 ==>
                                   b1 IN IMAGE m A /\ b2 IN IMAGE m A`
                      (qspecl_then [`b b1`, `b b2`] mp_tac) >>
                    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
                 pop_assum strip_assume_tac >>
                 `b b1 NOTIN IMAGE m A` by
                   (strip_tac >>
                    `?u0. u0 IN A /\ m u0 = b b1` by
                      (qspecl_then [`A`,`m`,`b b1`] mp_tac fagt_4_2_aux_in_image >>
                       impl_tac >- first_assum ACCEPT_TAC >>
                       strip_tac >> qexists_tac `u0` >>
                       rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    pop_assum strip_assume_tac >>
                    `b b1 = m u0` by
                      (qpat_assum `m u0 = b b1` (fn th => ACCEPT_TAC (SYM th))) >>
                    qpat_assum `!b' c. b' IN B' /\ c IN A /\ b b' = m c ==>
                                   ?!a'. a' IN A' /\ m' a' = b' /\ a a' = c`
                      (qspecl_then [`b1`, `u0`] mp_tac) >>
                    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    disch_then (fn th =>
                      assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th) >>
                      pop_assum strip_assume_tac) >>
                    `b1 IN IMAGE m' A'` by
                      (`b1 = m' a'` by
                         (qpat_assum `m' a' = b1` (fn th => ACCEPT_TAC (SYM th))) >>
                       PURE_REWRITE_TAC [pred_setTheory.IN_IMAGE] >>
                       qexists_tac `a'` >>
                       rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    qpat_assum `b1 NOTIN IMAGE m' A'` (fn out =>
                      qpat_assum `b1 IN IMAGE m' A'` (fn inn =>
                        ACCEPT_TAC (MP out inn)))) >>
                 qpat_assum `b b1 NOTIN IMAGE m A` (fn out =>
                   qpat_assum `b b1 IN IMAGE m A` (fn inn =>
                     ACCEPT_TAC (MP out inn))))) >>
          `!c0 b0. c0 IN Cc' /\ b0 IN B' /\ b0 NOTIN IMAGE m' A' /\
                  n' c0 = g' b0 ==> F` by
            (rpt strip_tac >>
             `d (n' c0) = n (c c0)` by
               (qpat_assum `!x. x IN Cc' ==> d (n' x) = n (c x)`
                  (qspec_then `c0` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `d (g' b0) = g (b b0)` by
               (qpat_assum `!x. x IN B' ==> d (g' x) = g (b x)`
                  (qspec_then `b0` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `g (b b0) = n (c c0)` by
               (qpat_assum `d (g' b0) = g (b b0)` (fn h1 =>
                qpat_assum `d (n' c0) = n (c c0)` (fn h2 =>
                qpat_assum `n' c0 = g' b0` (fn hg =>
                  ACCEPT_TAC (TRANS (SYM h1)
                    (TRANS (SYM (AP_TERM ``d:'a -> 'a`` hg)) h2)))))) >>
             `b b0 IN B` by
               (qpat_assum `!x. x IN B' ==> b x IN B`
                  (qspec_then `b0` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `c c0 IN Cc` by
               (qpat_assum `!x. x IN Cc' ==> c x IN Cc`
                  (qspec_then `c0` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `?!a. a IN A /\ m a = b b0 /\ f a = c c0` by
               (qpat_assum `!b c. b IN B /\ c IN Cc /\ g b = n c ==>
                              ?!a. a IN A /\ m a = b /\ f a = c`
                  (qspecl_then [`b b0`, `c c0`] mp_tac) >>
                impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                disch_then ACCEPT_TAC) >>
             qpat_assum `?!a. a IN A /\ m a = b b0 /\ f a = c c0`
               (fn th => assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th)) >>
             pop_assum strip_assume_tac >>
             `b b0 = m a'` by
               (qpat_assum `m a' = b b0` (fn th => ACCEPT_TAC (SYM th))) >>
             qpat_assum `!b' c. b' IN B' /\ c IN A /\ b b' = m c ==>
                            ?!a'. a' IN A' /\ m' a' = b' /\ a a' = c`
               (qspecl_then [`b0`, `a'`] mp_tac) >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             disch_then (fn th =>
               assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th) >>
               pop_assum strip_assume_tac) >>
             `b0 IN IMAGE m' A'` by
               (`b0 = m' a''` by
                  (qpat_assum `m' a'' = b0` (fn th => ACCEPT_TAC (SYM th))) >>
                PURE_REWRITE_TAC [pred_setTheory.IN_IMAGE] >>
                qexists_tac `a''` >>
                rpt conj_tac >> first_assum ACCEPT_TAC) >>
             qpat_assum `b0 NOTIN IMAGE m' A'` (fn out =>
               qpat_assum `b0 IN IMAGE m' A'` (fn inn =>
                 ACCEPT_TAC (MP out inn)))) >>
          `!z1 z2. z1 IN D0 /\ z2 IN D0 /\ x z1 = x z2 ==> z1 = z2` by
            (rpt strip_tac >>
             spose_not_then strip_assume_tac >>
             `h z1 IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')` by
               (qpat_assum `!z. z IN D0 ==> h z IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')`
                  (qspec_then `z1` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             `h z2 IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')` by
               (qpat_assum `!z. z IN D0 ==> h z IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A')`
                  (qspec_then `z2` mp_tac) >>
                impl_tac >- first_assum ACCEPT_TAC >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             qspecl_then [`Cc'`,`B'`,`A'`,`m'`,`h z1`] mp_tac fagt_4_2_aux_sum_in_1 >>
             impl_tac >- first_assum ACCEPT_TAC >>
             disch_then DISJ_CASES_TAC
             >- (pop_assum strip_assume_tac >>
                 qspecl_then [`Cc'`,`B'`,`A'`,`m'`,`h z2`] mp_tac fagt_4_2_aux_sum_in_2 >>
                 impl_tac >- first_assum ACCEPT_TAC >>
                 disch_then DISJ_CASES_TAC
                 >- (pop_assum strip_assume_tac >>
                     `x z1 = n' c1` by
                       (qpat_assum `!z0 c0. z0 IN D0 /\ h z0 = INR c0 ==> x z0 = n' c0`
                          (qspecl_then [`z1`, `c1`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `x z2 = n' c2` by
                       (qpat_assum `!z0 c0. z0 IN D0 /\ h z0 = INR c0 ==> x z0 = n' c0`
                          (qspecl_then [`z2`, `c2`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `n' c1 = n' c2` by
                       (qpat_assum `x z1 = n' c1` (fn h1 =>
                        qpat_assum `x z2 = n' c2` (fn h2 =>
                        qpat_assum `x z1 = x z2` (fn hx =>
                          ACCEPT_TAC (TRANS (SYM h1) (TRANS hx h2)))))) >>
                     `c1 = c2` by
                       (qspecl_then [`Cc'`,`D'`,`n'`,`c1`,`c2`] mp_tac fagt_4_2_aux_inj_eq >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `h z1 = h z2` by
                       (qpat_assum `h z1 = INR c1` (fn h1 =>
                        qpat_assum `h z2 = INR c2` (fn h2 =>
                        qpat_assum `c1 = c2` (fn hc =>
                          ACCEPT_TAC (TRANS h1
                            (TRANS (AP_TERM ``INR:'a -> 'a + 'a`` hc) (SYM h2))))))) >>
                     `z1 = z2` by
                       (qpat_assum `!z1 z2. z1 IN D0 /\ z2 IN D0 /\ h z1 = h z2 ==> z1 = z2`
                          (qspecl_then [`z1`, `z2`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     qpat_assum `z1 <> z2` (fn neq =>
                       qpat_assum `z1 = z2` (fn eq =>
                         ACCEPT_TAC (MP neq eq))))
                 >- (pop_assum strip_assume_tac >>
                     `x z1 = n' c1` by
                       (qpat_assum `!z0 c0. z0 IN D0 /\ h z0 = INR c0 ==> x z0 = n' c0`
                          (qspecl_then [`z1`, `c1`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `x z2 = g' b2` by
                       (qpat_assum `!z0 b0. z0 IN D0 /\ h z0 = INL b0 ==> x z0 = g' b0`
                          (qspecl_then [`z2`, `b2`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `n' c1 = g' b2` by
                       (qpat_assum `x z1 = n' c1` (fn h1 =>
                        qpat_assum `x z2 = g' b2` (fn h2 =>
                        qpat_assum `x z1 = x z2` (fn hx =>
                          ACCEPT_TAC (TRANS (SYM h1) (TRANS hx h2)))))) >>
                     qpat_assum `!c0 b0. c0 IN Cc' /\ b0 IN B' /\ b0 NOTIN IMAGE m' A' /\
                                     n' c0 = g' b0 ==> F`
                       (qspecl_then [`c1`, `b2`] mp_tac) >>
                     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                     strip_tac >> first_assum ACCEPT_TAC))
             >- (pop_assum strip_assume_tac >>
                 qspecl_then [`Cc'`,`B'`,`A'`,`m'`,`h z2`] mp_tac fagt_4_2_aux_sum_in_2 >>
                 impl_tac >- first_assum ACCEPT_TAC >>
                 disch_then DISJ_CASES_TAC
                 >- (pop_assum strip_assume_tac >>
                     `x z1 = g' b1` by
                       (qpat_assum `!z0 b0. z0 IN D0 /\ h z0 = INL b0 ==> x z0 = g' b0`
                          (qspecl_then [`z1`, `b1`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `x z2 = n' c2` by
                       (qpat_assum `!z0 c0. z0 IN D0 /\ h z0 = INR c0 ==> x z0 = n' c0`
                          (qspecl_then [`z2`, `c2`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `n' c2 = g' b1` by
                       (qpat_assum `x z1 = g' b1` (fn h1 =>
                        qpat_assum `x z2 = n' c2` (fn h2 =>
                        qpat_assum `x z1 = x z2` (fn hx =>
                          ACCEPT_TAC (TRANS (SYM h2) (TRANS (SYM hx) h1)))))) >>
                     qpat_assum `!c0 b0. c0 IN Cc' /\ b0 IN B' /\ b0 NOTIN IMAGE m' A' /\
                                     n' c0 = g' b0 ==> F`
                       (qspecl_then [`c2`, `b1`] mp_tac) >>
                     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                     strip_tac >> first_assum ACCEPT_TAC)
                 >- (pop_assum strip_assume_tac >>
                     `x z1 = g' b1` by
                       (qpat_assum `!z0 b0. z0 IN D0 /\ h z0 = INL b0 ==> x z0 = g' b0`
                          (qspecl_then [`z1`, `b1`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `x z2 = g' b2` by
                       (qpat_assum `!z0 b0. z0 IN D0 /\ h z0 = INL b0 ==> x z0 = g' b0`
                          (qspecl_then [`z2`, `b2`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `g' b1 = g' b2` by
                       (qpat_assum `x z1 = g' b1` (fn h1 =>
                        qpat_assum `x z2 = g' b2` (fn h2 =>
                        qpat_assum `x z1 = x z2` (fn hx =>
                          ACCEPT_TAC (TRANS (SYM h1) (TRANS hx h2)))))) >>
                     `b1 = b2` by
                       (qpat_assum `!b1 b2. b1 IN B' /\ b2 IN B' /\ b1 NOTIN IMAGE m' A' /\
                                         b2 NOTIN IMAGE m' A' /\ g' b1 = g' b2 ==> b1 = b2`
                          (qspecl_then [`b1`, `b2`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `h z1 = h z2` by
                       (qpat_assum `h z1 = INL b1` (fn h1 =>
                        qpat_assum `h z2 = INL b2` (fn h2 =>
                        qpat_assum `b1 = b2` (fn hc =>
                          ACCEPT_TAC (TRANS h1
                            (TRANS (AP_TERM ``INL:'a -> 'a + 'a`` hc) (SYM h2))))))) >>
                     `z1 = z2` by
                       (qpat_assum `!z1 z2. z1 IN D0 /\ z2 IN D0 /\ h z1 = h z2 ==> z1 = z2`
                          (qspecl_then [`z1`, `z2`] mp_tac) >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     qpat_assum `z1 <> z2` (fn neq =>
                       qpat_assum `z1 = z2` (fn eq =>
                         ACCEPT_TAC (MP neq eq)))))) >>
          `!zz. zz IN D' ==> ?w. w IN D0 /\ x w = zz` by
            (rpt strip_tac >>
             Cases_on `?c'. c' IN Cc' /\ n' c' = zz`
             >- (pop_assum strip_assume_tac >>
                 `f0' c' IN D0` by
                   (qspecl_then [`Cc'`,`D0`,`f0'`,`c'`] mp_tac fagt_4_2_aux_hom_in >>
                    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 `x (f0' c') = n' c'` by
                   (qpat_assum `!c. c IN Cc' ==> x (f0' c) = n' c`
                      (qspec_then `c'` mp_tac) >>
                    impl_tac >- first_assum ACCEPT_TAC >>
                    strip_tac >> first_assum ACCEPT_TAC) >>
                 `x (f0' c') = zz` by
                   (qpat_assum `x (f0' c') = n' c'` (fn h1 =>
                    qpat_assum `n' c' = zz` (fn h2 =>
                      ACCEPT_TAC (TRANS h1 h2)))) >>
                 qexists_tac `f0' c'` >>
                 rpt conj_tac >> first_assum ACCEPT_TAC)
             >- (Cases_on `?b'. b' IN B' /\ g' b' = zz`
                 >- (pop_assum strip_assume_tac >>
                     `b' NOTIN IMAGE m' A'` by
                       (strip_tac >>
                        `?u0. u0 IN A' /\ m' u0 = b'` by
                          (qspecl_then [`A'`,`m'`,`b'`] mp_tac fagt_4_2_aux_in_image >>
                           impl_tac >- first_assum ACCEPT_TAC >>
                           strip_tac >> qexists_tac `u0` >>
                           rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        pop_assum strip_assume_tac >>
                        `b' = m' u0` by
                          (qpat_assum `m' u0 = b'` (fn th => ACCEPT_TAC (SYM th))) >>
                        `g' (m' u0) = n' (f' u0)` by
                          (qpat_assum `!x. x IN A' ==> g' (m' x) = n' (f' x)`
                             (qspec_then `u0` mp_tac) >>
                           impl_tac >- first_assum ACCEPT_TAC >>
                           strip_tac >> first_assum ACCEPT_TAC) >>
                        `f' u0 IN Cc'` by
                          (qpat_assum `!x. x IN A' ==> f' x IN Cc'`
                             (qspec_then `u0` mp_tac) >>
                           impl_tac >- first_assum ACCEPT_TAC >>
                           strip_tac >> first_assum ACCEPT_TAC) >>
                        `n' (f' u0) = zz` by
                          (qpat_assum `g' (m' u0) = n' (f' u0)` (fn h1 =>
                           qpat_assum `b' = m' u0` (fn h2 =>
                           qpat_assum `g' b' = zz` (fn h3 =>
                             ACCEPT_TAC (TRANS (SYM h1)
                               (TRANS (AP_TERM ``g':'a -> 'a`` (SYM h2)) h3)))))) >>
                        qspecl_then [`Cc'`,`n'`,`zz`,`f' u0`] mp_tac fagt_4_2_aux_neg_ex_c >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `g0' b' IN D0` by
                       (qspecl_then [`B'`,`D0`,`g0'`,`b'`] mp_tac fagt_4_2_aux_hom_in >>
                        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `x (g0' b') = g' b'` by
                       (qpat_assum `!b. b IN B' ==> x (g0' b) = g' b`
                          (qspec_then `b'` mp_tac) >>
                        impl_tac >- first_assum ACCEPT_TAC >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     `x (g0' b') = zz` by
                       (qpat_assum `x (g0' b') = g' b'` (fn h1 =>
                        qpat_assum `g' b' = zz` (fn h2 =>
                          ACCEPT_TAC (TRANS h1 h2)))) >>
                     qexists_tac `g0' b'` >>
                     rpt conj_tac >> first_assum ACCEPT_TAC)
                 >- (spose_not_then strip_assume_tac >>
                     `d zz IN D` by
                       (qpat_assum `!x. x IN D' ==> d x IN D`
                          (qspec_then `zz` mp_tac) >>
                        impl_tac >- first_assum ACCEPT_TAC >>
                        strip_tac >> first_assum ACCEPT_TAC) >>
                     qpat_assum `!z. z IN D ==> (∃b. b IN B /\ g b = z) \/ ∃c. c IN Cc /\ n c = z`
                       (qspec_then `d zz` mp_tac) >>
                     impl_tac >- first_assum ACCEPT_TAC >>
                     disch_then DISJ_CASES_TAC
                     >- (pop_assum strip_assume_tac >>
                         `?!a. a IN B' /\ g' a = zz /\ b a = b'` by
                           (qpat_assum `!b' c. b' IN D' /\ c IN B /\ d b' = g c ==>
                                          ?!a. a IN B' /\ g' a = b' /\ b a = c`
                              (qspecl_then [`zz`, `b'`] mp_tac) >>
                            impl_tac >- (rpt conj_tac
                              >- first_assum ACCEPT_TAC
                              >- first_assum ACCEPT_TAC
                              >- (qpat_assum `g b' = d zz` (fn th => ACCEPT_TAC (SYM th)))) >>
                            disch_then ACCEPT_TAC) >>
                         qpat_assum `?!a. a IN B' /\ g' a = zz /\ b a = b'`
                           (fn th => assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th)) >>
                         pop_assum strip_assume_tac >>
                         qspecl_then [`B'`,`g'`,`zz`,`a'`] mp_tac fagt_4_2_aux_neg_ex_b >>
                         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                         strip_tac >> first_assum ACCEPT_TAC)
                     >- (pop_assum strip_assume_tac >>
                         `?!a. a IN Cc' /\ n' a = zz /\ c a = c'` by
                           (qpat_assum `!b c'. b IN D' /\ c' IN Cc /\ d b = n c' ==>
                                          ?!a. a IN Cc' /\ n' a = b /\ c a = c'`
                              (qspecl_then [`zz`, `c'`] mp_tac) >>
                            impl_tac >- (rpt conj_tac
                              >- first_assum ACCEPT_TAC
                              >- first_assum ACCEPT_TAC
                              >- (qpat_assum `n c' = d zz` (fn th => ACCEPT_TAC (SYM th)))) >>
                            disch_then ACCEPT_TAC) >>
                         qpat_assum `?!a. a IN Cc' /\ n' a = zz /\ c a = c'`
                           (fn th => assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th)) >>
                         pop_assum strip_assume_tac >>
                         qspecl_then [`Cc'`,`n'`,`zz`,`a'`] mp_tac fagt_4_2_aux_neg_ex_c >>
                         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                         strip_tac >> first_assum ACCEPT_TAC)))) >>
          `!z. z IN D0 ==> x z IN D'` by
            (rpt strip_tac >>
             qspecl_then [`D0`,`D'`,`x`,`z`] mp_tac fagt_4_2_aux_hom_in >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          `INJ x D0 D'` by
            (qspecl_then [`D0`,`D'`,`x`] mp_tac fagt_4_2_aux_inj_mk >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          `SURJ x D0 D'` by
            (qspecl_then [`D0`,`D'`,`x`] mp_tac fagt_4_2_aux_surj_mk >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          `BIJ x D0 D'` by
            (qspecl_then [`D0`,`D'`,`x`] mp_tac fagt_4_2_aux_bij_mk >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             strip_tac >> first_assum ACCEPT_TAC) >>
          `iso Sets D0 D' x` by
            (REWRITE_TAC [fagt_2_15_aux_3] >>
             conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC) >>
          qspecl_then [`Sets`,`A'`,`B'`,`Cc'`,`D0`,`D'`,`m'`,`f'`,`f0'`,`g0'`,`n'`,`g'`,`x`]
            mp_tac fagt_4_2_aux_po_transfer >>
          impl_tac >- (rpt conj_tac
            >- (ACCEPT_TAC fagt_2_12_c1)
            >- first_assum ACCEPT_TAC
            >- first_assum ACCEPT_TAC
            >- first_assum ACCEPT_TAC
            >- first_assum ACCEPT_TAC) >>
          strip_tac >> first_assum ACCEPT_TAC))
QED
