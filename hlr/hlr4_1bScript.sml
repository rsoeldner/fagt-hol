Theory hlr4_1b

Ancestors catA_1b graph2_2 graph2_2b graph2_3 catA_1

(* aux for 4.2 *)
Theorem fagt_4_2_aux_1:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    INFINITE univ(:'a) /\
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\
    INJ m A B ==>
    INJ n Cc D /\
    (!z. z IN D ==> (?b. b IN B /\ g b = z) \/ (?c. c IN Cc /\ n c = z)) /\
    (!b c. b IN B /\ c IN Cc /\ g b = n c ==>
          ?!a. a IN A /\ m a = b /\ f a = c) /\
    (?h. BIJ h D (IMAGE INR Cc UNION IMAGE INL (B DIFF IMAGE m A)) /\
        (!c. c IN Cc ==> h (n c) = INR c) /\
        (!b. b IN B /\ b NOTIN IMAGE m A ==> h (g b) = INL b))
Proof
  rpt gen_tac >> disch_tac >>
  pop_assum strip_assume_tac >>
  qpat_assum `is_pushout Sets (A,B,Cc,D) (m,f) (n,g)`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  `m IN Sets.hom A B /\ f IN Sets.hom A Cc /\
   n IN Sets.hom Cc D /\ g IN Sets.hom B D` by metis_tac[] >>
  `?D0 f0' g0'. spo A B Cc m f D0 f0' g0'` by metis_tac[spo_exists] >>
  pop_assum strip_assume_tac >>
  `is_pushout Sets (A,B,Cc,D0) (m,f) (f0',g0') /\
   po_props A B Cc m f D0 f0' g0'` by
    metis_tac[fagt_2_17_aux_sets] >>
  pop_assum strip_assume_tac >>
  `?d. iso Sets D0 D d /\ Sets.comp Cc D0 D d f0' = n /\
       Sets.comp B D0 D d g0' = g` by
    metis_tac[fagt_2_20_aux_3, fagt_A_3_c1] >>
  pop_assum strip_assume_tac >>
  `d IN Sets.hom D0 D /\ BIJ d D0 D` by metis_tac[fagt_2_15_aux_3] >>
  `f0' IN Sets.hom Cc D0 /\ g0' IN Sets.hom B D0` by metis_tac[spo_hom] >>
  `!c. c IN Cc ==> d (f0' c) = n c` by
    (rpt strip_tac >>
     `d (f0' c) = (Sets.comp Cc D0 D d f0') c` by
       (PURE_REWRITE_TAC [Sets_def] >> rw[]) >>
     `(Sets.comp Cc D0 D d f0') c = n c` by
       (qpat_assum `Sets.comp Cc D0 D d f0' = n`
         (fn th => assume_tac (REWRITE_RULE [FUN_EQ_THM] th)) >>
        metis_tac[]) >>
     metis_tac[]) >>
  `!b. b IN B ==> d (g0' b) = g b` by
    (rpt strip_tac >>
     `d (g0' b) = (Sets.comp B D0 D d g0') b` by
       (PURE_REWRITE_TAC [Sets_def] >> rw[]) >>
     `(Sets.comp B D0 D d g0') b = g b` by
       (qpat_assum `Sets.comp B D0 D d g0' = g`
         (fn th => assume_tac (REWRITE_RULE [FUN_EQ_THM] th)) >>
        metis_tac[]) >>
     metis_tac[]) >>
  `!c. c IN Cc ==> f0' c IN D0` by
    (qpat_assum `f0' IN Sets.hom Cc D0`
      (fn th => assume_tac (REWRITE_RULE [Sets_def] th)) >> fs[]) >>
  `!b. b IN B ==> g0' b IN D0` by
    (qpat_assum `g0' IN Sets.hom B D0`
      (fn th => assume_tac (REWRITE_RULE [Sets_def] th)) >> fs[]) >>
  `!x. x IN D0 ==> d x IN D` by
    (qpat_assum `d IN Sets.hom D0 D`
      (fn th => assume_tac (REWRITE_RULE [Sets_def] th)) >> fs[]) >>
  `!c. c IN Cc ==> n c IN D` by
    (qpat_assum `n IN Sets.hom Cc D`
      (fn th => assume_tac (REWRITE_RULE [Sets_def] th)) >> fs[]) >>
  `!b. b IN B ==> g b IN D` by
    (qpat_assum `g IN Sets.hom B D`
      (fn th => assume_tac (REWRITE_RULE [Sets_def] th)) >> fs[]) >>
  `!a1 a2. a1 IN A /\ a2 IN A /\ m a1 = m a2 ==> a1 = a2` by
    fs[pred_setTheory.INJ_DEF] >>
  qpat_assum `po_props A B Cc m f D0 f0' g0'`
    (strip_assume_tac o REWRITE_RULE [po_props_def]) >>
  `!c1 c2. c1 IN Cc /\ c2 IN Cc /\ f0' c1 = f0' c2 ==> c1 = c2` by
    metis_tac[] >>
  `!z. z IN D0 ==> (?b. b IN B /\ g0' b = z) \/ (?c. c IN Cc /\ f0' c = z)` by
    metis_tac[] >>
  `!b c. b IN B /\ c IN Cc /\ g0' b = f0' c ==>
         ?!a. a IN A /\ m a = b /\ f a = c` by
    (qpat_assum `!a1 a2. a1 IN A /\ a2 IN A /\ m a1 = m a2 ==> a1 = a2`
      (fn inj =>
        qpat_assum `(!a1 a2. a1 IN A /\ a2 IN A /\ m a1 = m a2 ==> a1 = a2) ==>
                    (!b c. b IN B /\ c IN Cc /\ g0' b = f0' c ==>
                           ?!a. a IN A /\ m a = b /\ f a = c)`
          (fn th => ACCEPT_TAC (MATCH_MP th inj)))) >>
  `?h0. BIJ h0 D0 (IMAGE INR Cc UNION IMAGE INL (B DIFF IMAGE m A)) /\
         (!c. c IN Cc ==> h0 (f0' c) = INR c) /\
         (!b. b IN B /\ b NOTIN IMAGE m A ==> h0 (g0' b) = INL b)` by
    metis_tac[] >>
  pop_assum strip_assume_tac >>
  `!x y. x IN D0 /\ y IN D0 /\ d x = d y ==> x = y` by
    (qpat_assum `BIJ d D0 D`
      (fn th => assume_tac (REWRITE_RULE [pred_setTheory.BIJ_DEF,
        pred_setTheory.INJ_DEF] th)) >> metis_tac[]) >>
  `BIJ (LINV d D0) D D0` by metis_tac[pred_setTheory.BIJ_LINV_BIJ] >>
  `!z. z IN D ==> LINV d D0 z IN D0` by
    (qpat_assum `BIJ (LINV d D0) D D0`
      (strip_assume_tac o REWRITE_RULE [pred_setTheory.BIJ_DEF,
        pred_setTheory.INJ_DEF, pred_setTheory.SURJ_DEF]) >> fs[]) >>
  `!x. x IN D0 ==> LINV d D0 (d x) = x` by
    metis_tac[pred_setTheory.LINV_DEF, pred_setTheory.BIJ_DEF,
              pred_setTheory.INJ_DEF] >>
  `!z. z IN D ==> d (LINV d D0 z) = z` by
    metis_tac[pred_setTheory.BIJ_LINV_INV] >>
  `!c1 c2. c1 IN Cc /\ c2 IN Cc ==> n c1 = n c2 ==> c1 = c2` by
    (rpt strip_tac >>
     `d (f0' c1) = d (f0' c2)` by metis_tac[] >>
     `f0' c1 = f0' c2` by metis_tac[] >>
     metis_tac[]) >>
  rpt conj_tac
  >- (PURE_REWRITE_TAC [pred_setTheory.INJ_DEF] >> conj_tac
      >- (qpat_assum `!c. c IN Cc ==> n c IN D` ACCEPT_TAC)
      >- (qpat_assum `!c1 c2. c1 IN Cc /\ c2 IN Cc ==> n c1 = n c2 ==> c1 = c2` ACCEPT_TAC))
  >- (rpt strip_tac >>
      `z = d (LINV d D0 z)` by metis_tac[] >>
      `(?b. b IN B /\ g0' b = LINV d D0 z) \/
       (?c. c IN Cc /\ f0' c = LINV d D0 z)` by metis_tac[] >>
      Cases_on `(?b. b IN B /\ g0' b = LINV d D0 z)` >>
      metis_tac[])
  >- (rpt strip_tac >>
      `d (g0' b) = d (f0' c)` by metis_tac[] >>
      `g0' b = f0' c` by metis_tac[] >>
      qpat_assum `!b c. b IN B /\ c IN Cc /\ g0' b = f0' c ==>
                     ?!a. a IN A /\ m a = b /\ f a = c`
        (qspecl_then [`b`, `c`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> first_assum ACCEPT_TAC)
  >- (qabbrev_tac `h = \z. h0 (LINV d D0 z)` >>
      qexists_tac `h` >>
      `!y. y IN D0 ==> h0 y IN IMAGE INR Cc UNION IMAGE INL (B DIFF IMAGE m A)` by
        (qpat_assum `BIJ h0 D0 _`
          (strip_assume_tac o REWRITE_RULE [pred_setTheory.BIJ_DEF,
            pred_setTheory.INJ_DEF, pred_setTheory.SURJ_DEF]) >> metis_tac[]) >>
      `!y1 y2. y1 IN D0 /\ y2 IN D0 /\ h0 y1 = h0 y2 ==> y1 = y2` by
        (qpat_assum `BIJ h0 D0 _`
          (strip_assume_tac o REWRITE_RULE [pred_setTheory.BIJ_DEF,
            pred_setTheory.INJ_DEF, pred_setTheory.SURJ_DEF]) >> metis_tac[]) >>
      `!w. w IN IMAGE INR Cc UNION IMAGE INL (B DIFF IMAGE m A) ==>
            ?y. y IN D0 /\ h0 y = w` by
        (qpat_assum `BIJ h0 D0 _`
          (strip_assume_tac o REWRITE_RULE [pred_setTheory.BIJ_DEF,
            pred_setTheory.INJ_DEF, pred_setTheory.SURJ_DEF]) >> metis_tac[]) >>
      conj_tac
      >- (PURE_REWRITE_TAC [pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF,
                            pred_setTheory.SURJ_DEF] >>
          rpt conj_tac
          >- (rpt strip_tac >> qunabbrev_tac `h` >>
              `LINV d D0 x IN D0` by metis_tac[] >>
              metis_tac[])
          >- (rpt strip_tac >> qunabbrev_tac `h` >>
              `LINV d D0 x IN D0 /\ LINV d D0 y IN D0` by metis_tac[] >>
              `LINV d D0 x = LINV d D0 y` by metis_tac[] >>
              `d (LINV d D0 x) = d (LINV d D0 y)` by metis_tac[] >>
              metis_tac[])
          >- (rpt strip_tac >> qunabbrev_tac `h` >>
              `LINV d D0 x IN D0` by metis_tac[] >>
              metis_tac[])
          >- (rpt strip_tac >> qunabbrev_tac `h` >>
              `?y0. y0 IN D0 /\ h0 y0 = x` by metis_tac[] >>
              qexists_tac `d y0` >>
              `d y0 IN D` by metis_tac[] >>
              `LINV d D0 (d y0) = y0` by metis_tac[] >>
              metis_tac[]))
      >- (conj_tac
          >- (rpt strip_tac >> qunabbrev_tac `h` >>
              `LINV d D0 (n c) = f0' c` by metis_tac[] >>
              metis_tac[])
          >- (rpt strip_tac >> qunabbrev_tac `h` >>
              `LINV d D0 (g b) = g0' b` by metis_tac[] >>
              metis_tac[])))
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_comp:
  !(A : 'a set) (B : 'a set) (Cc : 'a set) (g : 'a -> 'a) (f : 'a -> 'a) x.
    x IN A ==> (Sets.comp A B Cc g f) x = g (f x)
Proof
  rw[Sets_def]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_hom:
  !(A : 'a set) (B : 'a set) (f : 'a -> 'a).
    f IN Sets.hom A B <=>
    (!x. x IN A ==> f x IN B) /\ (!x. x NOTIN A ==> f x = ARB)
Proof
  rw[Sets_def]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_po:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) ==>
    m IN Sets.hom A B /\ f IN Sets.hom A Cc /\
    n IN Sets.hom Cc D /\ g IN Sets.hom B D /\
    (!a. a IN A ==> g (m a) = n (f a))
Proof
  rpt gen_tac >> disch_tac >>
  qpat_assum `is_pushout Sets (A,B,Cc,D) (m,f) (n,g)`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  `m IN Sets.hom A B /\ f IN Sets.hom A Cc /\
   n IN Sets.hom Cc D /\ g IN Sets.hom B D` by metis_tac[] >>
  `!a. a IN A ==> g (m a) = n (f a)` by
    (rpt strip_tac >>
     qpat_x_assum `Sets.comp A Cc D n f = Sets.comp A B D g m`
       (fn th => mp_tac (REWRITE_RULE [FUN_EQ_THM] th)) >>
     disch_then (qspec_then `a` mp_tac) >>
     rw[fagt_4_2_aux_comp]) >>
  metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_pb:
  !(A : 'a set) B C D (f : 'a -> 'a) g f' g'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') ==>
    f IN Sets.hom C D /\ g IN Sets.hom B D /\
    f' IN Sets.hom A B /\ g' IN Sets.hom A C /\
    (!a. a IN A ==> g (f' a) = f (g' a)) /\
    (!b c. b IN B /\ c IN C /\ g b = f c ==>
          ?!a. a IN A /\ f' a = b /\ g' a = c)
Proof
  rpt gen_tac >> disch_tac >>
  qpat_assum `is_pullback Sets (A,B,C,D) (f,g) (f',g')`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  `f IN Sets.hom C D /\ g IN Sets.hom B D /\
   f' IN Sets.hom A B /\ g' IN Sets.hom A C` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  `!a. a IN A ==> g (f' a) = f (g' a)` by
    (rpt strip_tac >>
     qpat_x_assum `Sets.comp A B D g f' = Sets.comp A C D f g'`
       (fn th => mp_tac (REWRITE_RULE [FUN_EQ_THM] th)) >>
     disch_then (qspec_then `a` mp_tac) >>
     rw[fagt_4_2_aux_comp]) >>
  `is_pullback Sets (A,B,C,D) (f,g) (f',g') <=>
    !b c. b IN B /\ c IN C /\ g b = f c ==>
          ?!a. a IN A /\ f' a = b /\ g' a = c` by
    (mp_tac pb_sets_sq >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_pb_cond:
  !(A : 'a set) B C D f g f' g'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') ==>
    !b c. b IN B /\ c IN C /\ g b = f c ==>
          ?!a. a IN A /\ f' a = b /\ g' a = c
Proof
  metis_tac[fagt_4_2_aux_pb]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_pb_mk:
  !(A : 'a set) B C D (f : 'a -> 'a) g f' g'.
    f IN Sets.hom C D /\ g IN Sets.hom B D /\
    f' IN Sets.hom A B /\ g' IN Sets.hom A C /\
    (!a. a IN A ==> g (f' a) = f (g' a)) /\
    (!b c. b IN B /\ c IN C /\ g b = f c ==>
           ?!a. a IN A /\ f' a = b /\ g' a = c) ==>
    is_pullback Sets (A,B,C,D) (f,g) (f',g')
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  mp_tac pb_sets_sq >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_pb_inj:
  !(A : 'a set) B C D (f : 'a -> 'a) g f' g'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') /\ INJ f C D ==>
    INJ f' A B
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `f IN Sets.hom C D /\ g IN Sets.hom B D /\
   f' IN Sets.hom A B /\ g' IN Sets.hom A C /\
   (!a. a IN A ==> g (f' a) = f (g' a)) /\
   (!b c. b IN B /\ c IN C /\ g b = f c ==>
          ?!a. a IN A /\ f' a = b /\ g' a = c)` by
    metis_tac[fagt_4_2_aux_pb] >>
  `!x. x IN A ==> f' x IN B` by
    (qpat_assum `f' IN Sets.hom A B`
       (fn th => mp_tac (REWRITE_RULE [fagt_4_2_aux_hom] th)) >> fs[]) >>
  `!x. x IN A ==> g' x IN C` by
    (qpat_assum `g' IN Sets.hom A C`
       (fn th => mp_tac (REWRITE_RULE [fagt_4_2_aux_hom] th)) >> fs[]) >>
  `!x y. x IN C /\ y IN C /\ f x = f y ==> x = y` by
    (qpat_assum `INJ f C D`
       (strip_assume_tac o REWRITE_RULE [pred_setTheory.INJ_DEF]) >>
     rpt strip_tac >> metis_tac[]) >>
  `!x y. x IN A /\ y IN A /\ f' x = f' y ==> g' x = g' y` by
    (rpt strip_tac >>
     `g (f' x) = f (g' x) /\ g (f' y) = f (g' y)` by metis_tac[] >>
     `f (g' x) = f (g' y)` by metis_tac[] >>
     metis_tac[]) >>
  `!x y. x IN A /\ y IN A /\ f' x = f' y ==> x = y` by
    (rpt strip_tac >>
     `?!a. a IN A /\ f' a = f' x /\ g' a = g' x` by
       (qpat_assum `!b c. b IN B /\ c IN C /\ g b = f c ==>
                      ?!a. a IN A /\ f' a = b /\ g' a = c`
          (qspecl_then [`f' x`, `g' x`] mp_tac) >>
        impl_tac >- (rpt conj_tac >> metis_tac[]) >>
        strip_tac >> first_assum ACCEPT_TAC) >>
     metis_tac[]) >>
  rw[pred_setTheory.INJ_DEF]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_mpo:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    INFINITE univ(:'a) /\
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\
    INJ m A B ==>
    INJ n Cc D /\
    (!z. z IN D ==> (?b. b IN B /\ g b = z) \/ (?c. c IN Cc /\ n c = z)) /\
    (!b c. b IN B /\ c IN Cc /\ g b = n c ==> ?!a. a IN A /\ m a = b /\ f a = c) /\
    (!b1 b2. b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 ==>
       b1 IN IMAGE m A /\ b2 IN IMAGE m A)
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `m IN Sets.hom A B /\ f IN Sets.hom A Cc /\
   n IN Sets.hom Cc D /\ g IN Sets.hom B D /\
   (!a. a IN A ==> g (m a) = n (f a))` by
    metis_tac[fagt_4_2_aux_po] >>
  `!a. a IN A ==> m a IN B` by
    (qpat_assum `m IN Sets.hom A B`
       (fn th => mp_tac (REWRITE_RULE [fagt_4_2_aux_hom] th)) >> fs[]) >>
  `!a. a IN A ==> f a IN Cc` by
    (qpat_assum `f IN Sets.hom A Cc`
       (fn th => mp_tac (REWRITE_RULE [fagt_4_2_aux_hom] th)) >> fs[]) >>
  qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac fagt_4_2_aux_1 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `!b1 b2. b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 ==>
       b1 IN IMAGE m A` by
    (rpt strip_tac >>
     spose_not_then strip_assume_tac >>
     `h (g b1) = INL b1` by metis_tac[] >>
     `h (g b1) = h (g b2)` by metis_tac[] >>
     Cases_on `b2 IN IMAGE m A`
     >- (`?a2. a2 IN A /\ m a2 = b2` by (fs[pred_setTheory.IN_IMAGE] >> metis_tac[]) >>
         `g (m a2) = n (f a2)` by metis_tac[] >>
         `f a2 IN Cc` by metis_tac[] >>
         `h (n (f a2)) = INR (f a2)` by metis_tac[] >>
         `h (g b2) = INR (f a2)` by metis_tac[] >>
         `INL b1 = INR (f a2)` by metis_tac[] >>
         metis_tac[sumTheory.INR_neq_INL])
     >- (`h (g b2) = INL b2` by
           (qpat_assum `!b. b IN B /\ b NOTIN IMAGE m A ==> h (g b) = INL b`
              (qspec_then `b2` mp_tac) >>
            impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
            strip_tac >> first_assum ACCEPT_TAC) >>
         `b1 = b2` by
           (qpat_assum `h (g b1) = INL b1` (fn h1 =>
            qpat_assum `h (g b2) = INL b2` (fn h2 =>
            qpat_assum `h (g b1) = h (g b2)` (fn heq =>
              ACCEPT_TAC (REWRITE_RULE [sumTheory.INL_11]
                (TRANS (SYM h1) (TRANS heq h2))))))) >>
         qpat_assum `b1 <> b2` (fn neq =>
           qpat_assum `b1 = b2` (fn eq =>
             ACCEPT_TAC (MP neq eq))))) >>
  `!b1 b2. b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 ==>
       b1 IN IMAGE m A /\ b2 IN IMAGE m A` by
    (rpt strip_tac
     >- (qpat_assum `!b1 b2. b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 ==>
                          b1 IN IMAGE m A`
           (qspecl_then [`b1`,`b2`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> first_assum ACCEPT_TAC)
     >- (qpat_assum `!b1 b2. b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 ==>
                          b1 IN IMAGE m A`
           (qspecl_then [`b2`,`b1`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> metis_tac[]) >>
         strip_tac >> first_assum ACCEPT_TAC)) >>
  rpt conj_tac
  >- (qpat_assum `INJ n Cc D` ACCEPT_TAC)
  >- (qpat_assum `!z. z IN D ==> (?b. b IN B /\ g b = z) \/ (?c. c IN Cc /\ n c = z)`
        ACCEPT_TAC)
  >- (qpat_assum `!b c. b IN B /\ c IN Cc /\ g b = n c ==>
                     ?!a. a IN A /\ m a = b /\ f a = c` ACCEPT_TAC)
  >- (qpat_assum `!b1 b2. b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 ==>
                         b1 IN IMAGE m A /\ b2 IN IMAGE m A` ACCEPT_TAC)
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_mpo_f:
  !(A : 'a set) B Cc D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    INFINITE univ(:'a) /\
    is_pushout Sets (A,B,Cc,D) (m,f) (n,g) /\
    INJ m A B ==>
    !b1 b2 a1 a2.
      b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 /\
      a1 IN A /\ a2 IN A /\ m a1 = b1 /\ m a2 = b2 ==>
      f a1 = f a2
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `m IN Sets.hom A B /\ f IN Sets.hom A Cc /\
   n IN Sets.hom Cc D /\ g IN Sets.hom B D /\
   (!a. a IN A ==> g (m a) = n (f a))` by metis_tac[fagt_4_2_aux_po] >>
  `!a. a IN A ==> f a IN Cc` by
    (qpat_assum `f IN Sets.hom A Cc`
       (fn th => mp_tac (REWRITE_RULE [fagt_4_2_aux_hom] th)) >> fs[]) >>
  qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac fagt_4_2_aux_1 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  rpt strip_tac >>
  `g b1 = n (f a1)` by metis_tac[] >>
  `g b2 = n (f a2)` by metis_tac[] >>
  `h (g b1) = INR (f a1)` by metis_tac[] >>
  `h (g b2) = INR (f a2)` by metis_tac[] >>
  `INR (f a1) = INR (f a2)` by
    (qpat_assum `h (g b1) = INR (f a1)` (fn h1 =>
     qpat_assum `h (g b2) = INR (f a2)` (fn h2 =>
     qpat_assum `g b1 = g b2` (fn geq =>
       assume_tac (TRANS (SYM h1)
         (TRANS (AP_TERM ``h:'a -> 'a + 'a`` geq) h2))))) >>
     rw[]) >>
  rw[sumTheory.INR_11]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_comp_eq:
  !(A : 'a set) B B' D (g f g' f' : 'a -> 'a) x.
    x IN A /\
    Sets.comp A B D g f = Sets.comp A B' D g' f' ==>
    g (f x) = g' (f' x)
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `(Sets.comp A B D g f) x = g (f x)` by
    (irule fagt_4_2_aux_comp >> first_assum ACCEPT_TAC) >>
  `(Sets.comp A B' D g' f') x = g' (f' x)` by
    (irule fagt_4_2_aux_comp >> first_assum ACCEPT_TAC) >>
  `(Sets.comp A B D g f) x = (Sets.comp A B' D g' f') x` by
    (qpat_assum `Sets.comp A B D g f = Sets.comp A B' D g' f'`
       (fn th => ACCEPT_TAC (AP_THM th ``x``))) >>
  metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_hom_in:
  !(A : 'a set) B (f : 'a -> 'a) x.
    f IN Sets.hom A B /\ x IN A ==> f x IN B
Proof
  rw[fagt_4_2_aux_hom]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_hom_out:
  !(A : 'a set) B (f : 'a -> 'a) x.
    f IN Sets.hom A B /\ x NOTIN A ==> f x = ARB
Proof
  rw[fagt_4_2_aux_hom]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_in_image:
  !(A : 'a set) (m : 'a -> 'a) y.
    y IN IMAGE m A ==> ?u0. u0 IN A /\ m u0 = y
Proof
  rw[pred_setTheory.IN_IMAGE] >> metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_in_image_b:
  !(A : 'a set) (m : 'a -> 'a) y.
    y IN IMAGE m A ==> ?v0. v0 IN A /\ m v0 = y
Proof
  rw[pred_setTheory.IN_IMAGE] >> metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_inj_eq:
  !(A : 'a set) (B : 'b set) (f : 'a -> 'b) x y.
    INJ f A B /\ x IN A /\ y IN A /\ f x = f y ==> x = y
Proof
  rw[pred_setTheory.INJ_DEF]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_inj_in:
  !(A : 'a set) (B : 'b set) (f : 'a -> 'b) x.
    INJ f A B /\ x IN A ==> f x IN B
Proof
  rw[pred_setTheory.INJ_DEF]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_bij_inj:
  !(A : 'a set) (B : 'b set) (f : 'a -> 'b).
    BIJ f A B ==> INJ f A B
Proof
  rw[pred_setTheory.BIJ_DEF]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_bij_surj:
  !(A : 'a set) (B : 'b set) (f : 'a -> 'b).
    BIJ f A B ==> SURJ f A B
Proof
  rw[pred_setTheory.BIJ_DEF]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_surj_ex:
  !(A : 'a set) (B : 'b set) (f : 'a -> 'b) y.
    SURJ f A B /\ y IN B ==> ?x. x IN A /\ f x = y
Proof
  rw[pred_setTheory.SURJ_DEF] >> metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_inl_in:
  !(Cc' : 'a set) B' A' (m' : 'a -> 'a) b.
    INL b IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A') ==>
    b IN B' /\ b NOTIN IMAGE m' A'
Proof
  rw[pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE, pred_setTheory.IN_DIFF]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_inr_in:
  !(Cc' : 'a set) B' A' (m' : 'a -> 'a) c.
    INR c IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A') ==>
    c IN Cc'
Proof
  rw[pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE, pred_setTheory.IN_DIFF]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_spo_hom:
  !(A : 'a set) B C (f g : 'a -> 'a) D f' g'.
    spo A B C f g D f' g' ==>
    f' IN Sets.hom C D /\ g' IN Sets.hom B D
Proof
  rw[spo_def, Sets_def] >> metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_sum_in_1:
  !(Cc' : 'a set) B' A' (m' : 'a -> 'a) (u : 'a + 'a).
    u IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A') ==>
    (?c1. c1 IN Cc' /\ u = INR c1) \/
    (?b1. b1 IN B' /\ b1 NOTIN IMAGE m' A' /\ u = INL b1)
Proof
  rw[pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE, pred_setTheory.IN_DIFF] >>
  metis_tac[sumTheory.INR_neq_INL]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_sum_in_2:
  !(Cc' : 'a set) B' A' (m' : 'a -> 'a) (u : 'a + 'a).
    u IN IMAGE INR Cc' UNION IMAGE INL (B' DIFF IMAGE m' A') ==>
    (?c2. c2 IN Cc' /\ u = INR c2) \/
    (?b2. b2 IN B' /\ b2 NOTIN IMAGE m' A' /\ u = INL b2)
Proof
  rw[pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE, pred_setTheory.IN_DIFF] >>
  metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_neg_ex_c:
  !(A : 'a set) (f : 'a -> 'a) y x.
    (~(?c'. c' IN A /\ f c' = y)) /\ x IN A /\ f x = y ==> F
Proof
  rw[] >> metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_neg_ex_b:
  !(A : 'a set) (f : 'a -> 'a) y x.
    (~(?b'. b' IN A /\ f b' = y)) /\ x IN A /\ f x = y ==> F
Proof
  rw[] >> metis_tac[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_inj_mk:
  !(A : 'a set) (B : 'b set) (f : 'a -> 'b).
    (!z. z IN A ==> f z IN B) /\
    (!z1 z2. z1 IN A /\ z2 IN A /\ f z1 = f z2 ==> z1 = z2) ==>
    INJ f A B
Proof
  rw[pred_setTheory.INJ_DEF]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_surj_mk:
  !(A : 'a set) (B : 'b set) (f : 'a -> 'b).
    (!z. z IN A ==> f z IN B) /\
    (!zz. zz IN B ==> ?w. w IN A /\ f w = zz) ==>
    SURJ f A B
Proof
  rw[pred_setTheory.SURJ_DEF]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_bij_mk:
  !(A : 'a set) (B : 'b set) (f : 'a -> 'b).
    INJ f A B /\ SURJ f A B ==> BIJ f A B
Proof
  rw[pred_setTheory.BIJ_DEF]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_can_po:
  !(A : 'a set) B Cc (m : 'a -> 'a) f.
    INFINITE univ(:'a) /\
    m IN Sets.hom A B /\ f IN Sets.hom A Cc ==>
    ?D0 f0' g0'. spo A B Cc m f D0 f0' g0' /\
      is_pushout Sets (A,B,Cc,D0) (m,f) (f0',g0')
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `?D0 f0' g0'. spo A B Cc m f D0 f0' g0'` by metis_tac[spo_exists] >>
  pop_assum strip_assume_tac >>
  `is_pushout Sets (A,B,Cc,D0) (m,f) (f0',g0')` by
    metis_tac[spo_sets_pushout] >>
  qexistsl_tac [`D0`,`f0'`,`g0'`] >> simp[]
QED

(* aux for 4.2 *)
Theorem fagt_4_2_aux_po_transfer:
  !(C : ('o,'m) cat) A B Cc D0 D' f g f0' g0' f' g' d.
    is_category C /\
    is_pushout C (A,B,Cc,D0) (f,g) (f0',g0') /\
    iso C D0 D' d /\
    C.comp Cc D0 D' d f0' = f' /\
    C.comp B D0 D' d g0' = g' ==>
    is_pushout C (A,B,Cc,D') (f,g) (f',g')
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_assum `is_pushout C (A,B,Cc,D0) (f,g) (f0',g0')`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_assum `iso C D0 D' d`
    (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  rewrite_tac[fagt_2_16_def] >>
  rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!X h k. X IN C.obj /\ h IN C.hom B X /\ k IN C.hom Cc X /\
                            C.comp A Cc X k g = C.comp A B X h f ==>
                            ?!x. x IN C.hom D0 X /\
                                 C.comp B D0 X x g0' = h /\
                                 C.comp Cc D0 X x f0' = k`
        (qspecl_then [`X`, `h`, `k`] mp_tac) >>
      impl_tac >- metis_tac[] >>
      disch_then (fn th =>
        assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_DEF] th) >>
        pop_assum strip_assume_tac) >>
      simp_tac bool_ss [EXISTS_UNIQUE_THM] >>
      conj_tac
      >- (qexists_tac `C.comp D' D0 X x j` >>
          rpt conj_tac >> metis_tac[])
      >- (rpt strip_tac >>
          qpat_assum `!x y. (x IN C.hom D0 X /\ C.comp B D0 X x g0' = h /\
                              C.comp Cc D0 X x f0' = k) /\
                             y IN C.hom D0 X /\ C.comp B D0 X y g0' = h /\
                             C.comp Cc D0 X y f0' = k ==> x = y`
            (qspecl_then [`C.comp D0 D' X x' d`, `x`] mp_tac) >>
          impl_tac >- metis_tac[] >>
          strip_tac >> metis_tac[]))
QED
