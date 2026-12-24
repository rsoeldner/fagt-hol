Theory hlr4_25b

Ancestors hlr4_25a hlr4_25u1 hlr4_24u1 hlr4_21d hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_4 hlr4_1 algB_14 algB_7 algB_1 catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pair pred_set

(* aux for 4.25: equal composites, elementwise *)
Theorem fagt_4_25_aux_52:
  (!X q p q' p'.
     ahlmor_comp X q p = ahlmor_comp X q' p' <=>
     (!x. x IN X.places ==> q.fP (p.fP x) = q'.fP (p'.fP x)) /\
     (!t. t IN X.trans ==> q.fT (p.fT t) = q'.fT (p'.fT t))) /\
  (!X W r.
     is_ahlmor X W r ==>
     !q p.
     (ahlmor_comp X q p = r <=>
      (!x. x IN X.places ==> q.fP (p.fP x) = r.fP x) /\
      (!t. t IN X.trans ==> q.fT (p.fT t) = r.fT t)))
Proof
  conj_tac
  >- (simp[ahlmor_comp_def, fetch "hlr4_21u1" "ptmor_component_equality",
           FUN_EQ_THM, restrict_def] >> metis_tac[])
  >> simp[fagt_4_25_aux_3, ahlmor_comp_def, FUN_EQ_THM, restrict_def,
          fetch "hlr4_21u1" "ptmor_component_equality"] >> metis_tac[]
QED

(* aux for 4.25: the components of composites and identities are those of Sets *)
Theorem fagt_4_25_aux_20:
  (!X (q : ('p,'p,'t,'t) ptmor) (p : ('p,'p,'t,'t) ptmor) Y Z.
     (ahlmor_comp X q p).fP = Sets.comp X.places Y Z q.fP p.fP) /\
  (!X (q : ('p,'p,'t,'t) ptmor) (p : ('p,'p,'t,'t) ptmor) Y Z.
     (ahlmor_comp X q p).fT = Sets.comp X.trans Y Z q.fT p.fT) /\
  (!G. (ahlmor_id G).fP = Sets.id G.places) /\
  (!G. (ahlmor_id G).fT = Sets.id G.trans)
Proof
  simp[ahlmor_comp_def, ahlmor_id_def, restrict_def, Sets_def]
QED

(* aux for 4.25: the components of a net morphism are morphisms of Sets *)
Theorem fagt_4_25_aux_21:
  !G H (f : ('p,'p,'t,'t) ptmor).
    is_ahlmor G H f ==>
    f.fP IN Sets.hom G.places H.places /\ f.fT IN Sets.hom G.trans H.trans
Proof
  simp[fagt_4_25_aux_3, Sets_def]
QED

(* aux for 4.25: pushforward along a map injective on places reflects equality *)
Theorem fagt_4_25_aux_17:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (f : 'p -> 'q) S1 S2.
    (!x y. x IN A.places /\ y IN A.places /\ f x = f y ==> x = y) /\
    fcm_multiset (tp_set A) S1 /\ fcm_multiset (tp_set A) S2 /\
    ms_push (tp_set A) (I ## f) S1 = ms_push (tp_set A) (I ## f) S2 ==> S1 = S2
Proof
  rpt strip_tac >>
  drule_then assume_tac (cj 1 fagt_4_25_aux_15) >>
  Q.ISPECL_THEN [`tp_set (A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet)`,
                 `(I ## f) : ('oo,'ss,'vv) sigma_term # 'p -> ('oo,'ss,'vv) sigma_term # 'q`,
                 `S1 : ('oo,'ss,'vv) sigma_term # 'p -> num`,
                 `S2 : ('oo,'ss,'vv) sigma_term # 'p -> num`]
    mp_tac fagt_4_21_aux_24 >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.25: a marking on the corner of a pullback along an injective map
   is given by its two pushforwards *)
Theorem fagt_4_25_aux_18:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (B : 'p set) (C : 'p set) (f : 'p -> 'p) g f' g' S1 S2.
    (!a. a IN A.places ==> f' a IN B /\ g' a IN C /\ g (f' a) = f (g' a)) /\
    (!a1 a2. a1 IN A.places /\ a2 IN A.places /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==>
             a1 = a2) /\
    ((!x y. x IN C /\ y IN C /\ f x = f y ==> x = y) \/
     (!x y. x IN B /\ y IN B /\ g x = g y ==> x = y)) /\
    fcm_multiset (tp_set A) S1 /\ fcm_multiset (tp_set A) S2 /\
    ms_push (tp_set A) (I ## f') S1 = ms_push (tp_set A) (I ## f') S2 /\
    ms_push (tp_set A) (I ## g') S1 = ms_push (tp_set A) (I ## g') S2 ==>
    S1 = S2
Proof
  rpt strip_tac
  >- (`!x y. x IN A.places /\ y IN A.places /\ f' x = f' y ==> x = y` by
        metis_tac[] >>
      Q.ISPECL_THEN [`A`,`f'`,`S1`,`S2`] mp_tac fagt_4_25_aux_17 >>
      asm_simp_tac bool_ss [])
  >> `!x y. x IN A.places /\ y IN A.places /\ g' x = g' y ==> x = y` by
       metis_tac[] >>
  Q.ISPECL_THEN [`A`,`g'`,`S1`,`S2`] mp_tac fagt_4_25_aux_17 >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.25: a map determined on places and transitions is a net morphism
   into the corner of a pullback *)
Theorem fagt_4_25_aux_22:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (B : ('aa,'oo,'p,'ss,'t,'vv) ahlnet)
   (C : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (D : ('aa,'oo,'p,'ss,'t,'vv) ahlnet)
   (X : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) f g f' g' h k xP xT.
    ahl_ob sp al A /\ ahl_ob sp al B /\ ahl_ob sp al C /\ ahl_ob sp al D /\
    ahl_ob sp al X /\
    is_ahlmor C D f /\ is_ahlmor B D g /\ is_ahlmor A B f' /\ is_ahlmor A C g' /\
    is_ahlmor X B h /\ is_ahlmor X C k /\
    is_pullback Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    ((!x y. x IN C.places /\ y IN C.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) /\
    (!v. v IN X.places ==> xP v IN A.places /\ f'.fP (xP v) = h.fP v /\
                           g'.fP (xP v) = k.fP v) /\
    (!v. v NOTIN X.places ==> xP v = ARB) /\
    (!e. e IN X.trans ==> xT e IN A.trans /\ f'.fT (xT e) = h.fT e /\
                          g'.fT (xT e) = k.fT e) /\
    (!e. e NOTIN X.trans ==> xT e = ARB) ==>
    is_ahlmor X A <| fP := xP ; fT := xT |>
Proof
  rpt gen_tac >> strip_tac >>
  `A.sig = X.sig /\ A.eqns = X.eqns /\ A.vars = X.vars /\ A.alg = X.alg /\
   B.sig = X.sig /\ B.vars = X.vars /\ C.sig = X.sig /\ C.vars = X.vars /\
   D.sig = X.sig /\ D.vars = X.vars` by metis_tac[fagt_4_25_aux_1] >>
  drule fagt_4_17_aux_11 >> strip_tac >>
  `(!p. p IN A.places ==> B.typ (f'.fP p) = A.typ p) /\
   (!p. p IN A.places ==> C.typ (g'.fP p) = A.typ p) /\
   (!p. p IN C.places ==> D.typ (f.fP p) = C.typ p) /\
   (!p. p IN B.places ==> D.typ (g.fP p) = B.typ p) /\
   (!p. p IN X.places ==> B.typ (h.fP p) = X.typ p)` by
    (rpt conj_tac >> metis_tac[fagt_4_25_aux_16]) >>
  `!p. p IN X.places ==> A.typ (xP p) = X.typ p` by metis_tac[] >>
  `!S1 S2. fcm_multiset (tp_set A) S1 /\ fcm_multiset (tp_set A) S2 /\
           ms_push (tp_set A) (I ## f'.fP) S1 = ms_push (tp_set A) (I ## f'.fP) S2 /\
           ms_push (tp_set A) (I ## g'.fP) S1 = ms_push (tp_set A) (I ## g'.fP) S2 ==>
           S1 = S2` by
    (rpt gen_tac >> strip_tac >>
     Q.ISPECL_THEN [`A`,`B.places`,`C.places`,`f.fP`,`g.fP`,`f'.fP`,`g'.fP`,`S1`,`S2`]
       mp_tac fagt_4_25_aux_18 >>
     asm_rewrite_tac[] >> disch_then irule >> asm_rewrite_tac[] >>
     first_assum ACCEPT_TAC) >>
  `!S1. fcm_multiset (tp_set X) S1 ==>
        fcm_multiset (tp_set A) (ms_push (tp_set X) (I ## xP) S1) /\
        ms_push (tp_set A) (I ## f'.fP) (ms_push (tp_set X) (I ## xP) S1) =
        ms_push (tp_set X) (I ## h.fP) S1 /\
        ms_push (tp_set A) (I ## g'.fP) (ms_push (tp_set X) (I ## xP) S1) =
        ms_push (tp_set X) (I ## k.fP) S1` by
    (gen_tac >> strip_tac >> rpt conj_tac
     >- (irule fagt_4_25_aux_6 >> asm_simp_tac bool_ss [])
     >> irule fagt_4_25_aux_7 >> asm_simp_tac bool_ss []) >>
  `!tr. tr IN X.trans ==>
        A.cond (xT tr) = X.cond tr /\
        A.pre (xT tr) = ms_push (tp_set X) (I ## xP) (X.pre tr) /\
        A.post (xT tr) = ms_push (tp_set X) (I ## xP) (X.post tr)` by
    (gen_tac >> strip_tac >>
     `xT tr IN A.trans /\ f'.fT (xT tr) = h.fT tr /\ g'.fT (xT tr) = k.fT tr` by
       (res_tac >> asm_rewrite_tac[]) >>
     qspecl_then [`X`,`B`,`h`,`tr`] mp_tac fagt_4_25_aux_26 >>
     qspecl_then [`X`,`C`,`k`,`tr`] mp_tac fagt_4_25_aux_26 >>
     qspecl_then [`A`,`B`,`f'`,`xT tr`] mp_tac fagt_4_25_aux_26 >>
     qspecl_then [`A`,`C`,`g'`,`xT tr`] mp_tac fagt_4_25_aux_26 >>
     asm_rewrite_tac[] >> rpt strip_tac
     >- metis_tac[]
     >> qpat_x_assum `!S1 S2. _` irule >> asm_simp_tac bool_ss [] >>
     metis_tac[]) >>
  simp_tac (srw_ss()) [fagt_4_25_aux_3] >> asm_simp_tac bool_ss []
QED

(* aux for 4.25: a square of nets that is a pullback on places and on
   transitions, along a morphism injective on places *)
Theorem fagt_4_25_aux_29:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) B C D (f : ('p,'p,'t,'t) ptmor) g f' g'.
    ahl_ob sp al A /\ ahl_ob sp al B /\ ahl_ob sp al C /\ ahl_ob sp al D /\
    is_ahlmor C D f /\ is_ahlmor B D g /\ is_ahlmor A B f' /\ is_ahlmor A C g' /\
    ahlmor_comp A g f' = ahlmor_comp A f g' /\
    is_pullback Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pullback Sets (A.trans,B.trans,C.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT) /\
    ((!x y. x IN C.places /\ y IN C.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) ==>
    is_pullback (AHLNets sp al) (A,B,C,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  (qpat_assum `is_pullback Sets (A.places,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  qpat_x_assum `is_pullback Sets (A.trans,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  asm_simp_tac bool_ss [fagt_2_22_def, fagt_4_25_aux_51] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `ahlmor_comp X _ _ = _`
    (strip_assume_tac o REWRITE_RULE [cj 1 fagt_4_25_aux_52]) >>
  qpat_x_assum `ahlmor_comp A _ _ = _` kall_tac >>
  `(!v. v IN X.places ==> h.fP v IN B.places /\ k.fP v IN C.places) /\
   (!e. e IN X.trans ==> h.fT e IN B.trans /\ k.fT e IN C.trans)` by
    metis_tac[fagt_4_25_aux_16] >>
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
      `is_ahlmor X A <| fP := xP ; fT := xT |>` by
        (irule fagt_4_25_aux_22 >> asm_rewrite_tac[] >>
         qexistsl_tac [`B`,`C`,`D`,`al`,`f`,`f'`,`g`,`g'`,`h`,`k`,`sp`] >>
         asm_rewrite_tac[]) >>
      qpat_x_assum `is_ahlmor X B h` (assume_tac o MATCH_MP (cj 2 fagt_4_25_aux_52)) >>
      qpat_x_assum `is_ahlmor X C k` (assume_tac o MATCH_MP (cj 2 fagt_4_25_aux_52)) >>
      asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
      rpt strip_tac >> res_tac >> asm_rewrite_tac[])
  >> rpt gen_tac >> strip_tac >>
  ntac 4 (qpat_x_assum `ahlmor_comp X _ _ = _` mp_tac) >>
  qpat_assum `is_ahlmor X B h` (assume_tac o MATCH_MP (cj 2 fagt_4_25_aux_52)) >>
  qpat_assum `is_ahlmor X C k` (assume_tac o MATCH_MP (cj 2 fagt_4_25_aux_52)) >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >>
  `(!v. v IN X.places ==> x.fP v IN A.places /\ x'.fP v IN A.places) /\
   (!e. e IN X.trans ==> x.fT e IN A.trans /\ x'.fT e IN A.trans) /\
   (!v. v NOTIN X.places ==> x.fP v = ARB /\ x'.fP v = ARB) /\
   (!e. e NOTIN X.trans ==> x.fT e = ARB /\ x'.fT e = ARB)` by
    (rpt (qpat_x_assum `is_ahlmor X A _`
            (strip_assume_tac o REWRITE_RULE [fagt_4_25_aux_3])) >>
     asm_simp_tac bool_ss []) >>
  rpt (qpat_x_assum `!q p. ahlmor_comp _ _ _ = _ <=> _` kall_tac) >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
  conj_tac >> qx_gen_tac `u`
  >- (Cases_on `u IN X.places` >- (first_x_assum irule >> asm_simp_tac bool_ss []) >>
      asm_simp_tac bool_ss [])
  >> Cases_on `u IN X.trans` >- (first_x_assum irule >> asm_simp_tac bool_ss []) >>
  asm_simp_tac bool_ss [])
QED
