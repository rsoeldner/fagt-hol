Theory hlr4_21b

Ancestors hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 4.21: objects, morphisms and composition of PTNets *)
Theorem fagt_4_21_aux_51:
  (!N. N IN PTNets.obj <=> wf_ptnet N) /\
  (!A B f. f IN PTNets.hom A B <=> is_ptmor A B f) /\
  (!X Y Z q p. PTNets.comp X Y Z q p = ptmor_comp X q p)
Proof
  simp[fagt_4_21_u1_cat_def]
QED

(* aux for 4.21: equal composites, elementwise *)
Theorem fagt_4_21_aux_52:
  (!X q p q' p'.
     ptmor_comp X q p = ptmor_comp X q' p' <=>
     (!x. x IN X.places ==> q.fP (p.fP x) = q'.fP (p'.fP x)) /\
     (!t. t IN X.trans ==> q.fT (p.fT t) = q'.fT (p'.fT t))) /\
  (!X W r.
     is_ptmor X W r ==>
     !q p.
     (ptmor_comp X q p = r <=>
      (!x. x IN X.places ==> q.fP (p.fP x) = r.fP x) /\
      (!t. t IN X.trans ==> q.fT (p.fT t) = r.fT t)))
Proof
  rw[ptmor_comp_def, fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM,
     fagt_4_21_u1_ptmor_def, restrict_def] >> eq_tac >> rw[] >>
  TRY (first_x_assum (qspec_then `x` mp_tac) >> rw[] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `t` mp_tac) >> rw[] >> NO_TAC) >>
  rw[] >> metis_tac[]
QED

(* aux for 4.21: a composite equal to a given morphism, elementwise *)
Theorem fagt_4_21_aux_57:
  !(X : ('p,'t) ptnet) (q : ('p,'p,'t,'t) ptmor) (p : ('p,'p,'t,'t) ptmor) r.
    ptmor_comp X q p = r <=>
    (!x. x IN X.places ==> q.fP (p.fP x) = r.fP x) /\
    (!t. t IN X.trans ==> q.fT (p.fT t) = r.fT t) /\
    (!x. x NOTIN X.places ==> r.fP x = ARB) /\
    (!t. t NOTIN X.trans ==> r.fT t = ARB)
Proof
  rw[ptmor_comp_def, fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM,
     restrict_def] >> eq_tac >> rw[] >> rw[] >> metis_tac[]
QED

(* aux for 4.21: the components of composites and identities are those of Sets *)
Theorem fagt_4_21_aux_20:
  (!(X : ('p,'t) ptnet) (q : ('p,'p,'t,'t) ptmor) (p : ('p,'p,'t,'t) ptmor) Y Z.
     (ptmor_comp X q p).fP = Sets.comp X.places Y Z q.fP p.fP) /\
  (!(X : ('p,'t) ptnet) (q : ('p,'p,'t,'t) ptmor) (p : ('p,'p,'t,'t) ptmor) Y Z.
     (ptmor_comp X q p).fT = Sets.comp X.trans Y Z q.fT p.fT) /\
  (!(G : ('p,'t) ptnet). (ptmor_id G).fP = Sets.id G.places) /\
  (!(G : ('p,'t) ptnet). (ptmor_id G).fT = Sets.id G.trans)
Proof
  simp[ptmor_comp_def, ptmor_id_def, restrict_def, Sets_def]
QED

(* aux for 4.21: the components of a net morphism are morphisms of Sets *)
Theorem fagt_4_21_aux_21:
  !(G : ('p,'t) ptnet) (H : ('p,'t) ptnet) (f : ('p,'p,'t,'t) ptmor).
    is_ptmor G H f ==>
    f.fP IN Sets.hom G.places H.places /\ f.fT IN Sets.hom G.trans H.trans
Proof
  simp[fagt_4_21_u1_ptmor_def, Sets_def]
QED

(* aux for 4.21: equal composites have equal components *)
Theorem fagt_4_21_aux_22:
  !(X : ('p,'t) ptnet) (q : ('p,'p,'t,'t) ptmor) (p : ('p,'p,'t,'t) ptmor)
     q' p' Y Z Y' Z' V W V' W'.
    ptmor_comp X q p = ptmor_comp X q' p' ==>
    Sets.comp X.places Y Z q.fP p.fP = Sets.comp X.places Y' Z' q'.fP p'.fP /\
    Sets.comp X.trans V W q.fT p.fT = Sets.comp X.trans V' W' q'.fT p'.fT
Proof
  rpt gen_tac >> strip_tac >>
  metis_tac[fagt_4_21_aux_20]
QED

(* aux for 4.21: pushforward along an injective map reflects equality *)
Theorem fagt_4_21_aux_24:
  !(A : 'a set) (p : 'a -> 'b) S1 S2.
    (!a1 a2. a1 IN A /\ a2 IN A /\ p a1 = p a2 ==> a1 = a2) /\
    fcm_multiset A S1 /\ fcm_multiset A S2 /\
    ms_push A p S1 = ms_push A p S2 ==> S1 = S2
Proof
  rpt strip_tac >>
  `!w x. fcm_multiset A w /\ x IN A ==> ms_push A p w (p x) = w x` by
    (rpt strip_tac >> simp[ms_push_def] >> Cases_on `w x = 0`
     >- (`{a | a IN A /\ w a <> 0 /\ p a = p x} = {}` by
           (simp[EXTENSION] >> metis_tac[]) >> simp[SUM_IMAGE_THM])
     >> `{a | a IN A /\ w a <> 0 /\ p a = p x} = {x}` by
          (simp[EXTENSION] >> metis_tac[]) >> simp[SUM_IMAGE_SING]) >>
  simp[FUN_EQ_THM] >> gen_tac >> Cases_on `x IN A`
  >- metis_tac[]
  >> fs[fcm_multiset_def]
QED

(* aux for 4.21: the pushforward along a composite *)
Theorem fagt_4_21_aux_25:
  !S (X : 'x set) (A : 'a set) (x : 'x -> 'a) (p : 'a -> 'b) h.
    fcm_multiset X S /\ (!v. v IN X ==> x v IN A) /\
    (!v. v IN X ==> p (x v) = h v) ==>
    ms_push A p (ms_push X x S) = ms_push X h S
Proof
  rpt strip_tac >>
  `ms_push A p (ms_push X x S') = ms_push X (\v. p (x v)) S'` by
    (irule fagt_4_21_aux_1 >> metis_tac[]) >>
  pop_assum SUBST1_TAC >> AP_THM_TAC >> irule fagt_4_21_aux_3 >> simp[]
QED

(* aux for 4.21: pre and post domains along a net morphism *)
Theorem fagt_4_21_aux_26:
  !(G : ('p,'t) ptnet) (H : ('p,'t) ptnet) (f : ('p,'p,'t,'t) ptmor) e.
    is_ptmor G H f /\ wf_ptnet G /\ e IN G.trans ==>
    H.pre (f.fT e) = ms_push G.places f.fP (G.pre e) /\
    H.post (f.fT e) = ms_push G.places f.fP (G.post e) /\
    fcm_multiset G.places (G.pre e) /\ fcm_multiset G.places (G.post e) /\
    f.fT e IN H.trans
Proof
  simp[fagt_4_21_u1_ptmor_def, fagt_4_21_u1_def]
QED

(* aux for 4.21: in a pullback of sets along an injective map, a multiset on
   the corner is given by its pushforward under the opposite projection *)
Theorem fagt_4_21_aux_27:
  (!(A : 'a set) (B : 'b set) (C : 'c set) (f : 'c -> 'd) g f' g' S1 S2.
     (!a. a IN A ==> f' a IN B /\ g' a IN C /\ g (f' a) = f (g' a)) /\
     (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2) /\
     (!x y. x IN C /\ y IN C /\ f x = f y ==> x = y) /\
     fcm_multiset A S1 /\ fcm_multiset A S2 /\
      ms_push A f' S1 = ms_push A f' S2 ==> S1 = S2) /\
  (!(A : 'a set) (B : 'b set) (C : 'c set) (f : 'c -> 'd) g f' g' S1 S2.
     (!a. a IN A ==> f' a IN B /\ g' a IN C /\ g (f' a) = f (g' a)) /\
     (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2) /\
     (!x y. x IN B /\ y IN B /\ g x = g y ==> x = y) /\
     fcm_multiset A S1 /\ fcm_multiset A S2 /\
      ms_push A g' S1 = ms_push A g' S2 ==> S1 = S2)
Proof
  conj_tac >> rpt strip_tac
  >- (`!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 ==> a1 = a2` by
        (rpt strip_tac >> `g' a1 = g' a2` suffices_by metis_tac[] >>
         `f (g' a1) = f (g' a2)` by metis_tac[] >> metis_tac[]) >>
      qspecl_then [`A`,`f'`,`S1`,`S2`] mp_tac fagt_4_21_aux_24 >>
      asm_simp_tac bool_ss [])
  >> `!a1 a2. a1 IN A /\ a2 IN A /\ g' a1 = g' a2 ==> a1 = a2` by
       (rpt strip_tac >> `f' a1 = f' a2` suffices_by metis_tac[] >>
        `g (f' a1) = g (f' a2)` by metis_tac[] >> metis_tac[]) >>
  qspecl_then [`A`,`g'`,`S1`,`S2`] mp_tac fagt_4_21_aux_24 >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.21: a square of nets that is a pullback on places and on
   transitions, when multisets on the corner are given by their two pushforwards *)
Theorem fagt_4_21_aux_23:
  !(A : ('p,'t) ptnet) B C D f g f' g'.
    wf_ptnet A /\ wf_ptnet B /\ wf_ptnet C /\ wf_ptnet D /\
    is_ptmor C D f /\ is_ptmor B D g /\ is_ptmor A B f' /\ is_ptmor A C g' /\
    ptmor_comp A g f' = ptmor_comp A f g' /\
    is_pullback Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pullback Sets (A.trans,B.trans,C.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT) /\
    (!S1 S2. fcm_multiset A.places S1 /\ fcm_multiset A.places S2 /\
             ms_push A.places f'.fP S1 = ms_push A.places f'.fP S2 /\ ms_push A.places g'.fP S1 = ms_push A.places g'.fP S2 ==>
             S1 = S2) ==>
    is_pullback PTNets (A,B,C,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_pullback Sets (A.places,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  qpat_x_assum `is_pullback Sets (A.trans,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  asm_simp_tac bool_ss [fagt_2_22_def, fagt_4_21_aux_51] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `ptmor_comp X _ _ = _`
    (strip_assume_tac o REWRITE_RULE [cj 1 fagt_4_21_aux_52]) >>
  qpat_x_assum `ptmor_comp A _ _ = _` kall_tac >>
  `(!v. v IN X.places ==> h.fP v IN B.places /\ k.fP v IN C.places) /\
   (!e. e IN X.trans ==> h.fT e IN B.trans /\ k.fT e IN C.trans)` by
    metis_tac[fagt_4_21_u1_ptmor_def] >>
  `?xP. (!v. v IN X.places ==> xP v IN A.places /\ f'.fP (xP v) = h.fP v /\
                          g'.fP (xP v) = k.fP v) /\
        (!v. v NOTIN X.places ==> xP v = ARB)` by
    (qspecl_then [`X.places`,`\v a. a IN A.places /\ f'.fP a = h.fP v /\ g'.fP a = k.fP v`]
       mp_tac fagt_4_17_aux_12 >> simp_tac bool_ss [] >> disch_then irule >>
     metis_tac[]) >>
  `?xT. (!e. e IN X.trans ==> xT e IN A.trans /\ f'.fT (xT e) = h.fT e /\
                          g'.fT (xT e) = k.fT e) /\
        (!e. e NOTIN X.trans ==> xT e = ARB)` by
    (qspecl_then [`X.trans`,`\v a. a IN A.trans /\ f'.fT a = h.fT v /\ g'.fT a = k.fT v`]
       mp_tac fagt_4_17_aux_12 >> simp_tac bool_ss [] >> disch_then irule >>
     metis_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fP := xP ; fT := xT |>` >>
      `is_ptmor X A <| fP := xP ; fT := xT |>` by
        (simp_tac (srw_ss()) [fagt_4_21_u1_ptmor_def] >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
         TRY (res_tac >> NO_TAC) >>
         qspecl_then [`X`,`B`,`h`,`tr`] mp_tac fagt_4_21_aux_26 >>
         qspecl_then [`X`,`C`,`k`,`tr`] mp_tac fagt_4_21_aux_26 >>
         qspecl_then [`A`,`B`,`f'`,`xT tr`] mp_tac fagt_4_21_aux_26 >>
         qspecl_then [`A`,`C`,`g'`,`xT tr`] mp_tac fagt_4_21_aux_26 >>
         `xT tr IN A.trans /\ f'.fT (xT tr) = h.fT tr /\ g'.fT (xT tr) = k.fT tr` by
           (res_tac >> asm_rewrite_tac[]) >>
         asm_rewrite_tac[] >> rpt strip_tac >>
         `ms_push A.places f'.fP (A.pre (xT tr)) = ms_push X.places h.fP (X.pre tr) /\
          ms_push A.places g'.fP (A.pre (xT tr)) = ms_push X.places k.fP (X.pre tr) /\
          ms_push A.places f'.fP (A.post (xT tr)) = ms_push X.places h.fP (X.post tr) /\
          ms_push A.places g'.fP (A.post (xT tr)) = ms_push X.places k.fP (X.post tr)` by
           (rpt (qpat_x_assum `_ = ms_push _ _ (A.pre _)` (SUBST1_TAC o SYM)) >>
            rpt (qpat_x_assum `_ = ms_push _ _ (A.post _)` (SUBST1_TAC o SYM)) >>
            asm_rewrite_tac[]) >>
         `!S. fcm_multiset X.places S ==>
              fcm_multiset A.places (ms_push X.places xP S) /\
              ms_push A.places f'.fP (ms_push X.places xP S) = ms_push X.places h.fP S /\
              ms_push A.places g'.fP (ms_push X.places xP S) = ms_push X.places k.fP S` by
           (gen_tac >> strip_tac >> rpt conj_tac
            >- (irule fagt_4_21_aux_mem >> metis_tac[])
            >> irule fagt_4_21_aux_25 >> metis_tac[]) >>
         first_assum (qspec_then `X.pre tr` mp_tac) >>
         first_x_assum (qspec_then `X.post tr` mp_tac) >>
         asm_rewrite_tac[] >> rpt strip_tac >>
         qpat_x_assum `!S1 S2. fcm_multiset _ S1 /\ _ ==> _` irule >> asm_rewrite_tac[]) >>
      qpat_x_assum `!S1 S2. fcm_multiset _ S1 /\ _ ==> _` kall_tac >>
      qpat_x_assum `is_ptmor X B h` (assume_tac o MATCH_MP (cj 2 fagt_4_21_aux_52)) >>
      qpat_x_assum `is_ptmor X C k` (assume_tac o MATCH_MP (cj 2 fagt_4_21_aux_52)) >>
      asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
      rpt strip_tac >> res_tac >> asm_rewrite_tac[])
  >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!S1 S2. fcm_multiset _ S1 /\ _ ==> _` kall_tac >>
  ntac 4 (qpat_x_assum `ptmor_comp X _ _ = _` mp_tac) >>
  qpat_assum `is_ptmor X B h` (assume_tac o MATCH_MP (cj 2 fagt_4_21_aux_52)) >>
  qpat_assum `is_ptmor X C k` (assume_tac o MATCH_MP (cj 2 fagt_4_21_aux_52)) >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >>
  `(!v. v IN X.places ==> x.fP v IN A.places /\ x'.fP v IN A.places) /\
   (!e. e IN X.trans ==> x.fT e IN A.trans /\ x'.fT e IN A.trans) /\
   (!v. v NOTIN X.places ==> x.fP v = ARB /\ x'.fP v = ARB) /\
   (!e. e NOTIN X.trans ==> x.fT e = ARB /\ x'.fT e = ARB)` by
    (rpt (qpat_x_assum `is_ptmor X A _`
            (strip_assume_tac o REWRITE_RULE [fagt_4_21_u1_ptmor_def])) >>
     asm_simp_tac bool_ss []) >>
  rpt (qpat_x_assum `!q p. ptmor_comp _ _ _ = _ <=> _` kall_tac) >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
  conj_tac >> gen_tac
  >- (Cases_on `x'' IN X.places` >- (first_x_assum irule >> asm_simp_tac bool_ss []) >>
      asm_simp_tac bool_ss [])
  >> Cases_on `x'' IN X.trans` >- (first_x_assum irule >> asm_simp_tac bool_ss []) >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.21: a square of nets that is a pullback on places and on
   transitions, along a morphism injective on places *)
Theorem fagt_4_21_aux_29:
  !(A : ('p,'t) ptnet) B C D f g f' g'.
    wf_ptnet A /\ wf_ptnet B /\ wf_ptnet C /\ wf_ptnet D /\
    is_ptmor C D f /\ is_ptmor B D g /\ is_ptmor A B f' /\ is_ptmor A C g' /\
    ptmor_comp A g f' = ptmor_comp A f g' /\
    is_pullback Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pullback Sets (A.trans,B.trans,C.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT) /\
    ((!x y. x IN C.places /\ y IN C.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) ==>
    is_pullback PTNets (A,B,C,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  irule fagt_4_21_aux_23 >> asm_rewrite_tac[] >>
  qpat_x_assum `is_pullback Sets (A.places,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  rpt strip_tac >>
  FIRST (map (fn th =>
    qspecl_then [`A.places`,`B.places`,`C.places`,`f.fP`,`g.fP`,`f'.fP`,
                 `g'.fP`,`S1`,`S2`] mp_tac th >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    disch_then ACCEPT_TAC) (CONJUNCTS fagt_4_21_aux_27))
QED
