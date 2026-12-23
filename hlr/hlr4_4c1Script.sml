Theory hlr4_4c1

Ancestors hlr4_1 hlr4_1b catA_1b graph2_1 graph2_2 graph2_2b graph2_3 catA_1 pred_set

(* aux for 4.4-c1 *)
Theorem fagt_4_4_c1_aux_1:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g (X : 'a set) (h : 'a -> 'a) (k : 'a -> 'a).
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\
    (!y. y IN B ==> h y IN X) /\ (!y. y IN Cc ==> k y IN X) /\
    (!a. a IN A ==> h (m a) = k (f a)) ==>
    ?x. (!z. z IN D ==> x z IN X) /\
        (!y. y IN B ==> x (g y) = h y) /\
        (!y. y IN Cc ==> x (n y) = k y)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fagt_4_2_aux_po >>
  qpat_x_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_x_assum (qspecl_then [`X`, `\y. if y IN B then h y else ARB`,
                              `\y. if y IN Cc then k y else ARB`] mp_tac) >>
  impl_tac
  >- (simp[Sets_def, FUN_EQ_THM] >> rw[] >>
      metis_tac[fagt_4_2_aux_hom_in]) >>
  disch_then (strip_assume_tac o CONJUNCT1 o
              SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  qexists_tac `x` >> rpt conj_tac
  >- metis_tac[fagt_4_2_aux_hom_in]
  >- (rpt strip_tac >>
      qpat_x_assum `Sets.comp B D X x g = _`
        (mp_tac o C AP_THM ``y:'a``) >>
      simp[Sets_def])
  >- (rpt strip_tac >>
      qpat_x_assum `Sets.comp Cc D X x n = _`
        (mp_tac o C AP_THM ``y:'a``) >>
      simp[Sets_def])
QED

(* aux for 4.4-c1 *)
Theorem fagt_4_4_c1_aux_2:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g (X : 'a set) (x1 : 'a -> 'a) (x2 : 'a -> 'a).
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\
    (!z. z IN D ==> x1 z IN X) /\ (!z. z IN D ==> x2 z IN X) /\
    (!y. y IN B ==> x1 (g y) = x2 (g y)) /\
    (!y. y IN Cc ==> x1 (n y) = x2 (n y)) ==>
    !z. z IN D ==> x1 z = x2 z
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fagt_4_2_aux_po >>
  `(!y. y IN B ==> g y IN D) /\ (!y. y IN Cc ==> n y IN D) /\
   (!y. y IN A ==> m y IN B) /\ (!y. y IN A ==> f y IN Cc)` by
    metis_tac[fagt_4_2_aux_hom_in] >>
  qpat_x_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_x_assum (qspecl_then [`X`, `\y. if y IN B then x1 (g y) else ARB`,
                              `\y. if y IN Cc then x1 (n y) else ARB`] mp_tac) >>
  impl_tac
  >- (simp[Sets_def, FUN_EQ_THM] >> rw[]) >>
  disch_then (assume_tac o CONJUNCT2 o
              SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  first_x_assum (qspecl_then [`\z. if z IN D then x1 z else ARB`,
                              `\z. if z IN D then x2 z else ARB`] mp_tac) >>
  impl_tac
  >- (simp[Sets_def, FUN_EQ_THM] >> rw[]) >>
  disch_then (fn th => rpt strip_tac >> mp_tac (AP_THM th ``z:'a``)) >>
  simp[]
QED

(* aux for 4.4-c1 *)
Theorem fagt_4_4_c1_aux_3:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g z.
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\ z IN D ==>
    (?y. y IN B /\ g y = z) \/ (?y. y IN Cc /\ n y = z)
Proof
  rpt gen_tac >> strip_tac >>
  spose_not_then strip_assume_tac >>
  `(!y. y IN B ==> g y IN D) /\ (!y. y IN Cc ==> n y IN D)` by
    metis_tac[fagt_4_2_aux_po, fagt_4_2_aux_hom_in] >>
  Cases_on `?w. w IN D /\ w <> z`
  >- (pop_assum strip_assume_tac >>
      qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,`D`,`\u. u`,
                   `\u. if u = z then w else u`] mp_tac fagt_4_4_c1_aux_2 >>
      impl_tac >- (rw[] >> metis_tac[]) >>
      disch_then (qspec_then `z` mp_tac) >> rw[])
  >- (`!w. w IN D ==> w = z` by metis_tac[] >>
      `(!y. y NOTIN B) /\ (!y. y NOTIN Cc)` by
        (conj_tac >> rpt strip_tac >> res_tac >> res_tac) >>
      qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,`{}`,`\u. u`,`\u. u`]
        mp_tac fagt_4_4_c1_aux_1 >>
      impl_tac >- (rw[] >> metis_tac[fagt_4_2_aux_po, fagt_4_2_aux_hom_in]) >>
      rw[] >> metis_tac[])
QED

(* aux for 4.4-c1 *)
Theorem fagt_4_4_c1_aux_4:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    m IN Sets.hom A B /\ f IN Sets.hom A Cc /\
    n IN Sets.hom Cc D /\ g IN Sets.hom B D /\
    (!a. a IN A ==> g (m a) = n (f a)) /\
    (!z. z IN D ==> (?y. y IN B /\ g y = z) \/ (?y. y IN Cc /\ n y = z)) /\
    (!X h k. h IN Sets.hom B X /\ k IN Sets.hom Cc X /\
             (!a. a IN A ==> h (m a) = k (f a)) ==>
             ?x. x IN Sets.hom D X /\
                 (!y. y IN B ==> x (g y) = h y) /\
                 (!y. y IN Cc ==> x (n y) = k y)) ==>
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g)
Proof
  rpt gen_tac >> strip_tac >>
  simp[fagt_2_16_def] >>
  rpt conj_tac
  >- simp[Sets_def]
  >- simp[Sets_def]
  >- simp[Sets_def]
  >- simp[Sets_def]
  >- (fs[Sets_def, FUN_EQ_THM] >> rw[])
  >- (rpt strip_tac >>
      `!a. a IN A ==> h (m a) = k (f a)` by
        (rpt strip_tac >>
         qspecl_then [`A`,`Cc`,`B`,`X`,`k`,`f`,`h`,`m`,`a`] mp_tac
           fagt_4_2_aux_comp_eq >> simp[]) >>
      first_x_assum (qspecl_then [`X`,`h`,`k`] mp_tac) >>
      impl_tac >- simp[] >>
      strip_tac >>
      simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `x` >> fs[Sets_def, FUN_EQ_THM] >> rw[] >> metis_tac[])
      >- (rpt strip_tac >> fs[Sets_def, FUN_EQ_THM] >>
          `!y. y IN B ==> x' (g y) = x'' (g y)` by
            (rpt strip_tac >>
             qpat_x_assum `!x. (if x IN B then x' (g x) else ARB) = h x`
               (qspec_then `y` mp_tac) >>
             qpat_x_assum `!x. (if x IN B then x'' (g x) else ARB) = h x`
               (qspec_then `y` mp_tac) >> simp[]) >>
          `!y. y IN Cc ==> x' (n y) = x'' (n y)` by
            (rpt strip_tac >>
             qpat_x_assum `!x. (if x IN Cc then x' (n x) else ARB) = k x`
               (qspec_then `y` mp_tac) >>
             qpat_x_assum `!x. (if x IN Cc then x'' (n x) else ARB) = k x`
               (qspec_then `y` mp_tac) >> simp[]) >>
          qx_gen_tac `w` >> Cases_on `w IN D`
          >- (qpat_x_assum `!z. z IN D ==> _ \/ _` (qspec_then `w` mp_tac) >>
              simp[] >> strip_tac >> res_tac >> gvs[])
          >- simp[]))
QED

(* aux for 4.4-c1 *)
Theorem fagt_4_4_c1_aux_5:
  !(A : 'a set) B C D (f : 'a -> 'a) g f' g'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') ==>
    (!a. a IN A ==> f' a IN B /\ g' a IN C /\ g (f' a) = f (g' a)) /\
    (!y. y IN B ==> g y IN D) /\ (!y. y IN C ==> f y IN D) /\
    (!y c. y IN B /\ c IN C /\ g y = f c ==>
           ?a. a IN A /\ f' a = y /\ g' a = c) /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_4_2_aux_pb >> strip_tac >>
  rpt conj_tac
  >- metis_tac[fagt_4_2_aux_hom_in]
  >- metis_tac[fagt_4_2_aux_hom_in]
  >- metis_tac[fagt_4_2_aux_hom_in]
  >- metis_tac[EXISTS_UNIQUE_THM]
  >- (rpt strip_tac >>
      `f' a1 IN B /\ g' a1 IN C /\ g (f' a1) = f (g' a1)` by
        metis_tac[fagt_4_2_aux_hom_in] >>
      first_x_assum (qspecl_then [`f' a1`,`g' a1`] mp_tac) >>
      simp[EXISTS_UNIQUE_THM])
QED

(* aux for 4.4-c1 *)
Theorem fagt_4_4_c1_aux_6:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g
   A' B' Cc' D' a b c d m' f' g' n' (h' : 'a -> 'a) k' z v (p : 'a) q.
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\
    is_pullback Sets (A',B',A,B) (m,b) (m',a) /\
    is_pullback Sets (Cc',D',Cc,D) (n,d) (n',c) /\
    is_pullback Sets (B',D',B,D) (g,d) (g',b) /\
    (!x. x IN A' ==> f' x IN Cc' /\ f (a x) = c (f' x) /\
                     g' (m' x) = n' (f' x) /\ h' (m' x) = k' (f' x)) /\
    p <> q ==>
    ?x. (!y. y IN B ==>
             (x (g y) = p <=>
              ?b'. b' IN B' /\ g' b' = z /\ b b' = y /\ h' b' = v)) /\
        (!y. y IN Cc ==>
             (x (n y) = p <=>
              ?c'. c' IN Cc' /\ n' c' = z /\ c c' = y /\ k' c' = v))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`A'`,`B'`,`A`,`B`,`m`,`b`,`m'`,`a`] mp_tac fagt_4_4_c1_aux_5 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`Cc'`,`D'`,`Cc`,`D`,`n`,`d`,`n'`,`c`] mp_tac fagt_4_4_c1_aux_5 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`B'`,`D'`,`B`,`D`,`g`,`d`,`g'`,`b`] mp_tac fagt_4_4_c1_aux_5 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `!a0. a0 IN A ==> g (m a0) = n (f a0)` by metis_tac[fagt_4_2_aux_po] >>
  `!a0. a0 IN A ==>
        ((?b'. b' IN B' /\ g' b' = z /\ b b' = m a0 /\ h' b' = v) <=>
         (?c'. c' IN Cc' /\ n' c' = z /\ c c' = f a0 /\ k' c' = v))` by
    (rpt strip_tac >> eq_tac >> strip_tac
     >- (`?a'. a' IN A' /\ m' a' = b' /\ a a' = a0` by metis_tac[] >>
         qexists_tac `f' a'` >> metis_tac[])
     >- (`z IN D'` by metis_tac[] >>
         `d z = g (m a0)` by metis_tac[] >>
         `m a0 IN B` by metis_tac[] >>
         `?b'. b' IN B' /\ g' b' = z /\ b b' = m a0` by metis_tac[] >>
         `?a'. a' IN A' /\ m' a' = b' /\ a a' = a0` by metis_tac[] >>
         `f' a' IN Cc' /\ n' (f' a') = z /\ c (f' a') = f a0` by metis_tac[] >>
         `f' a' = c'` by metis_tac[] >>
         qexists_tac `b'` >> metis_tac[])) >>
  qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,`{p;q}`,
    `\y. if ?b'. b' IN B' /\ g' b' = z /\ b b' = y /\ h' b' = v then p else q`,
    `\y. if ?c'. c' IN Cc' /\ n' c' = z /\ c c' = y /\ k' c' = v then p else q`]
    mp_tac fagt_4_4_c1_aux_1 >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- (rpt strip_tac >> BETA_TAC >> COND_CASES_TAC >>
          REWRITE_TAC [IN_INSERT])
      >- (rpt strip_tac >> BETA_TAC >> COND_CASES_TAC >>
          REWRITE_TAC [IN_INSERT])
      >- (rpt strip_tac >> BETA_TAC >>
          first_x_assum (qspec_then `a'` mp_tac) >>
          impl_tac >- first_assum ACCEPT_TAC >>
          disch_then (fn th => REWRITE_TAC [th]))) >>
  disch_then (qx_choose_then `x` strip_assume_tac) >>
  qexists_tac `x` >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!y. y IN B ==> x (g y) = _` (qspec_then `y` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      BETA_TAC >> disch_then (fn th => REWRITE_TAC [th]) >>
      COND_CASES_TAC >>
      qpat_x_assum `p <> q` (fn th => ASM_REWRITE_TAC [th, GSYM th]))
  >- (rpt strip_tac >>
      qpat_x_assum `!y. y IN Cc ==> x (n y) = _` (qspec_then `y` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      BETA_TAC >> disch_then (fn th => REWRITE_TAC [th]) >>
      COND_CASES_TAC >>
      qpat_x_assum `p <> q` (fn th => ASM_REWRITE_TAC [th, GSYM th]))
QED

(* aux for 4.4-c1 *)
Theorem fagt_4_4_c1_aux_7:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g
   A' B' Cc' D' a b c d m' f' g' n' (h' : 'a -> 'a) k' z v u.
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\
    is_pullback Sets (A',B',A,B) (m,b) (m',a) /\
    is_pullback Sets (Cc',D',Cc,D) (n,d) (n',c) /\
    is_pullback Sets (B',D',B,D) (g,d) (g',b) /\
    (!x. x IN A' ==> f' x IN Cc' /\ f (a x) = c (f' x) /\
                     g' (m' x) = n' (f' x) /\ h' (m' x) = k' (f' x)) /\
    ((?b'. b' IN B' /\ g' b' = z /\ h' b' = v) \/
     (?c'. c' IN Cc' /\ n' c' = z /\ k' c' = v)) /\
    ((?b'. b' IN B' /\ g' b' = z /\ h' b' = u) \/
     (?c'. c' IN Cc' /\ n' c' = z /\ k' c' = u)) ==>
    u = v
Proof
  rpt gen_tac >> disch_tac >>
  Cases_on `!p q : 'a. p = q`
  >- first_assum MATCH_ACCEPT_TAC >>
  pop_assum (strip_assume_tac o SIMP_RULE bool_ss []) >>
  qpat_x_assum `_ /\ _` strip_assume_tac >>
  qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,`A'`,`B'`,`Cc'`,`D'`,
               `a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`,`h'`,`k'`,`z`,`v`,`p`,`q`]
    mp_tac fagt_4_4_c1_aux_6 >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  qspecl_then [`Cc'`,`D'`,`Cc`,`D`,`n`,`d`,`n'`,`c`] mp_tac fagt_4_4_c1_aux_5 >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qspecl_then [`B'`,`D'`,`B`,`D`,`g`,`d`,`g'`,`b`] mp_tac fagt_4_4_c1_aux_5 >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `x (d z) = p` by metis_tac[] >>
  metis_tac[]
QED
(* Claim 4.4-c1 p84 l8 | deps: Def 4.1, Fact 2.17, Fact 2.23 | proof: own *)
Theorem fagt_4_4_c1:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) ==>
    !A' B' Cc' D' a b c d m' f' g' n'.
      A' IN Sets.obj /\ B' IN Sets.obj /\ Cc' IN Sets.obj /\ D' IN Sets.obj /\
      a IN Sets.hom A' A /\ b IN Sets.hom B' B /\
      c IN Sets.hom Cc' Cc /\ d IN Sets.hom D' D /\
      m' IN Sets.hom A' B' /\ f' IN Sets.hom A' Cc' /\
      g' IN Sets.hom B' D' /\ n' IN Sets.hom Cc' D' /\
      Sets.comp A' A Cc f a = Sets.comp A' Cc' Cc c f' /\
      Sets.comp A' A B m a = Sets.comp A' B' B b m' /\
      Sets.comp A' B' D' g' m' = Sets.comp A' Cc' D' n' f' /\
      Sets.comp Cc' D' D d n' = Sets.comp Cc' Cc D n c /\
      Sets.comp B' D' D d g' = Sets.comp B' B D g b /\
      Sets.comp A B D g m = Sets.comp A Cc D n f /\
      is_pullback Sets (A',Cc',A,Cc) (f,c) (f',a) /\
      is_pullback Sets (A',B',A,B) (m,b) (m',a) /\
      is_pullback Sets (Cc',D',Cc,D) (n,d) (n',c) /\
      is_pullback Sets (B',D',B,D) (g,d) (g',b) ==>
      is_pushout Sets (A',B',Cc',D') (m',f') (n',g')
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  qspecl_then [`Cc'`,`D'`,`Cc`,`D`,`n`,`d`,`n'`,`c`] mp_tac fagt_4_4_c1_aux_5 >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qspecl_then [`B'`,`D'`,`B`,`D`,`g`,`d`,`g'`,`b`] mp_tac fagt_4_4_c1_aux_5 >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `!x. x IN A' ==> f' x IN Cc' /\ f (a x) = c (f' x) /\
                   g' (m' x) = n' (f' x)` by
    (rpt strip_tac
     >- metis_tac[fagt_4_2_aux_hom_in]
     >- (qspecl_then [`A'`,`A`,`Cc'`,`Cc`,`f`,`a`,`c`,`f'`,`x`] mp_tac
           fagt_4_2_aux_comp_eq >>
         impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then ACCEPT_TAC)
     >- (qspecl_then [`A'`,`B'`,`Cc'`,`D'`,`g'`,`m'`,`n'`,`f'`,`x`] mp_tac
           fagt_4_2_aux_comp_eq >>
         impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then ACCEPT_TAC)) >>
  `!z. z IN D' ==>
       (?y. y IN B' /\ g' y = z) \/ (?y. y IN Cc' /\ n' y = z)` by
    (rpt strip_tac >>
     `d z IN D` by metis_tac[] >>
     qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,`d z`] mp_tac
       fagt_4_4_c1_aux_3 >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     strip_tac
     >- (disj1_tac >>
         qpat_x_assum `!y c. y IN D' /\ c IN B /\ d y = g c ==> _`
           (qspecl_then [`z`,`y`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                      first_assum (ACCEPT_TAC o SYM)) >>
         strip_tac >> qexists_tac `a'` >> conj_tac >> first_assum ACCEPT_TAC)
     >- (disj2_tac >>
         qpat_x_assum `!y c'. y IN D' /\ c' IN Cc /\ d y = n c' ==> _`
           (qspecl_then [`z`,`y`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                      first_assum (ACCEPT_TAC o SYM)) >>
         strip_tac >> qexists_tac `a'` >> conj_tac >> first_assum ACCEPT_TAC)) >>
  irule fagt_4_4_c1_aux_4 >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (rpt strip_tac >> res_tac)
  >- (rpt strip_tac >>
      `(!y. y IN B' ==> h y IN X) /\ (!y. y IN Cc' ==> k y IN X)` by
        metis_tac[fagt_4_2_aux_hom_in] >>
      `!x. x IN A' ==> f' x IN Cc' /\ f (a x) = c (f' x) /\
                       g' (m' x) = n' (f' x) /\ h (m' x) = k (f' x)` by
        (rpt strip_tac >> res_tac) >>
      qabbrev_tac `R = \z v. (?b'. b' IN B' /\ g' b' = z /\ h b' = v) \/
                             (?c'. c' IN Cc' /\ n' c' = z /\ k c' = v)` >>
      `!z u v. R z u /\ R z v ==> u = v` by
        (rpt gen_tac >> qunabbrev_tac `R` >> BETA_TAC >> strip_tac >>
         qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,`A'`,`B'`,`Cc'`,`D'`,
                      `a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`,`h`,`k`,`z`,`v`,`u`]
           mp_tac fagt_4_4_c1_aux_7 >>
         (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                       metis_tac[])) >>
         disch_then ACCEPT_TAC) >>
      `(!y. y IN B' ==> R (g' y) (h y)) /\ (!y. y IN Cc' ==> R (n' y) (k y))` by
        (qunabbrev_tac `R` >> BETA_TAC >> metis_tac[]) >>
      qexists_tac `\z. if z IN D' then @v. R z v else ARB` >>
      `(!y. y IN B' ==> (@v. R (g' y) v) = h y) /\
       (!y. y IN Cc' ==> (@v. R (n' y) v) = k y)` by
        (conj_tac >> rpt strip_tac >> SELECT_ELIM_TAC >> metis_tac[]) >>
      rpt conj_tac
      >- (PURE_REWRITE_TAC [fagt_4_2_aux_hom] >> BETA_TAC >>
          conj_tac >> rpt strip_tac >>
          pop_assum (fn th => REWRITE_TAC [th] >> assume_tac th) >>
          qpat_x_assum `!z. z IN D' ==> _ \/ _` (qspec_then `x` mp_tac) >>
          (impl_tac >- first_assum ACCEPT_TAC) >>
          strip_tac >> pop_assum (SUBST1_TAC o SYM)
          >- (qpat_x_assum `!y. y IN B' ==> (@v. R (g' y) v) = h y`
                (qspec_then `y` mp_tac) >>
              (impl_tac >- first_assum ACCEPT_TAC) >>
              disch_then SUBST1_TAC >>
              qpat_x_assum `!y. y IN B' ==> h y IN X` (qspec_then `y` mp_tac) >>
              (impl_tac >- first_assum ACCEPT_TAC) >>
              disch_then ACCEPT_TAC)
          >- (qpat_x_assum `!y. y IN Cc' ==> (@v. R (n' y) v) = k y`
                (qspec_then `y` mp_tac) >>
              (impl_tac >- first_assum ACCEPT_TAC) >>
              disch_then SUBST1_TAC >>
              qpat_x_assum `!y. y IN Cc' ==> k y IN X` (qspec_then `y` mp_tac) >>
              (impl_tac >- first_assum ACCEPT_TAC) >>
              disch_then ACCEPT_TAC))
      >- (rpt strip_tac >> BETA_TAC >>
          qpat_x_assum `!a. a IN B' ==> g' a IN D' /\ _`
            (qspec_then `y` mp_tac) >>
          (impl_tac >- first_assum ACCEPT_TAC) >>
          disch_then (fn th => REWRITE_TAC [CONJUNCT1 th]) >>
          qpat_x_assum `!y. y IN B' ==> (@v. R (g' y) v) = h y`
            (qspec_then `y` mp_tac) >>
          (impl_tac >- first_assum ACCEPT_TAC) >>
          disch_then ACCEPT_TAC)
      >- (rpt strip_tac >> BETA_TAC >>
          qpat_x_assum `!a. a IN Cc' ==> n' a IN D' /\ _`
            (qspec_then `y` mp_tac) >>
          (impl_tac >- first_assum ACCEPT_TAC) >>
          disch_then (fn th => REWRITE_TAC [CONJUNCT1 th]) >>
          qpat_x_assum `!y. y IN Cc' ==> (@v. R (n' y) v) = k y`
            (qspec_then `y` mp_tac) >>
          (impl_tac >- first_assum ACCEPT_TAC) >>
          disch_then ACCEPT_TAC))
QED
