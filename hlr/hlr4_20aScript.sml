Theory hlr4_20a

Ancestors hlr4_20 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 4.20: the components of composites and identities are those of Sets *)
Theorem fagt_4_20_aux_20:
  (!(X : ('p,'t) enet) (q : ('p,'p,'t,'t) enmor) (p : ('p,'p,'t,'t) enmor) Y Z.
     (enmor_comp X q p).fP = Sets.comp X.places Y Z q.fP p.fP) /\
  (!(X : ('p,'t) enet) (q : ('p,'p,'t,'t) enmor) (p : ('p,'p,'t,'t) enmor) Y Z.
     (enmor_comp X q p).fT = Sets.comp X.trans Y Z q.fT p.fT) /\
  (!(G : ('p,'t) enet). (enmor_id G).fP = Sets.id G.places) /\
  (!(G : ('p,'t) enet). (enmor_id G).fT = Sets.id G.trans)
Proof
  simp[enmor_comp_def, enmor_id_def, restrict_def, Sets_def]
QED

(* aux for 4.20: the components of a net morphism are morphisms of Sets *)
Theorem fagt_4_20_aux_21:
  !(G : ('p,'t) enet) (H : ('p,'t) enet) (f : ('p,'p,'t,'t) enmor).
    is_enmor G H f ==>
    f.fP IN Sets.hom G.places H.places /\ f.fT IN Sets.hom G.trans H.trans
Proof
  simp[fagt_4_20_u1_enmor_def, Sets_def]
QED

(* aux for 4.20: equal composites have equal components *)
Theorem fagt_4_20_aux_22:
  !(X : ('p,'t) enet) (q : ('p,'p,'t,'t) enmor) (p : ('p,'p,'t,'t) enmor)
     q' p' Y Z Y' Z' V W V' W'.
    enmor_comp X q p = enmor_comp X q' p' ==>
    Sets.comp X.places Y Z q.fP p.fP = Sets.comp X.places Y' Z' q'.fP p'.fP /\
    Sets.comp X.trans V W q.fT p.fT = Sets.comp X.trans V' W' q'.fT p'.fT
Proof
  rpt gen_tac >> strip_tac >>
  metis_tac[fagt_4_20_aux_20]
QED

(* aux for 4.20: an injective map reflects equality of images *)
Theorem fagt_4_20_aux_24:
  !(A : 'a set) (p : 'a -> 'b) S1 S2.
    (!a1 a2. a1 IN A /\ a2 IN A /\ p a1 = p a2 ==> a1 = a2) /\
    S1 SUBSET A /\ S2 SUBSET A /\ IMAGE p S1 = IMAGE p S2 ==> S1 = S2
Proof
  rw[EXTENSION, SUBSET_DEF] >> metis_tac[]
QED

(* aux for 4.20: the image under a composite *)
Theorem fagt_4_20_aux_25:
  !S (X : 'x set) (x : 'x -> 'a) (p : 'a -> 'b) h.
    S SUBSET X /\ (!v. v IN X ==> p (x v) = h v) ==>
    IMAGE p (IMAGE x S) = IMAGE h S
Proof
  rw[EXTENSION, SUBSET_DEF] >> metis_tac[]
QED

(* aux for 4.20: pre and post domains along a net morphism *)
Theorem fagt_4_20_aux_26:
  !(G : ('p,'t) enet) (H : ('p,'t) enet) (f : ('p,'p,'t,'t) enmor) e.
    is_enmor G H f /\ wf_enet G /\ e IN G.trans ==>
    H.pre (f.fT e) = IMAGE f.fP (G.pre e) /\
    H.post (f.fT e) = IMAGE f.fP (G.post e) /\
    G.pre e SUBSET G.places /\ G.post e SUBSET G.places /\ f.fT e IN H.trans
Proof
  simp[fagt_4_20_u1_enmor_def, fagt_4_20_u1_def]
QED

(* aux for 4.20: the two images of the set of pairs over two subsets *)
Theorem fagt_4_20_aux_28:
  !(A : 'a set) (B : 'b set) (C : 'c set) (f : 'c -> 'd) g f' g' SB SC.
    (!b c. b IN B /\ c IN C /\ g b = f c ==> ?a. a IN A /\ f' a = b /\ g' a = c) /\
    SB SUBSET B /\ SC SUBSET C /\ IMAGE g SB = IMAGE f SC ==>
    IMAGE f' {a | a IN A /\ f' a IN SB /\ g' a IN SC} = SB /\
    IMAGE g' {a | a IN A /\ f' a IN SB /\ g' a IN SC} = SC
Proof
  rw[EXTENSION, SUBSET_DEF] >> metis_tac[]
QED

(* aux for 4.20: in a pullback of sets along an injective map, a subset of
   the corner is given by its image under the opposite projection *)
Theorem fagt_4_20_aux_27:
  (!(A : 'a set) (B : 'b set) (C : 'c set) (f : 'c -> 'd) g f' g' S1 S2.
     (!a. a IN A ==> f' a IN B /\ g' a IN C /\ g (f' a) = f (g' a)) /\
     (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2) /\
     (!x y. x IN C /\ y IN C /\ f x = f y ==> x = y) /\
     S1 SUBSET A /\ S2 SUBSET A /\ IMAGE f' S1 = IMAGE f' S2 ==> S1 = S2) /\
  (!(A : 'a set) (B : 'b set) (C : 'c set) (f : 'c -> 'd) g f' g' S1 S2.
     (!a. a IN A ==> f' a IN B /\ g' a IN C /\ g (f' a) = f (g' a)) /\
     (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2) /\
     (!x y. x IN B /\ y IN B /\ g x = g y ==> x = y) /\
     S1 SUBSET A /\ S2 SUBSET A /\ IMAGE g' S1 = IMAGE g' S2 ==> S1 = S2)
Proof
  conj_tac >> rpt strip_tac
  >- (`!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 ==> a1 = a2` by
        (rpt strip_tac >> `g' a1 = g' a2` suffices_by metis_tac[] >>
         `f (g' a1) = f (g' a2)` by metis_tac[] >> metis_tac[]) >>
      qspecl_then [`A`,`f'`,`S1`,`S2`] mp_tac fagt_4_20_aux_24 >>
      asm_simp_tac bool_ss [])
  >> `!a1 a2. a1 IN A /\ a2 IN A /\ g' a1 = g' a2 ==> a1 = a2` by
       (rpt strip_tac >> `f' a1 = f' a2` suffices_by metis_tac[] >>
        `g (f' a1) = g (f' a2)` by metis_tac[] >> metis_tac[]) >>
  qspecl_then [`A`,`g'`,`S1`,`S2`] mp_tac fagt_4_20_aux_24 >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.20: a square of nets that is a pullback on places and on
   transitions, when subsets of the corner are given by their two images *)
Theorem fagt_4_20_aux_23:
  !(A : ('p,'t) enet) B C D f g f' g'.
    wf_enet A /\ wf_enet B /\ wf_enet C /\ wf_enet D /\
    is_enmor C D f /\ is_enmor B D g /\ is_enmor A B f' /\ is_enmor A C g' /\
    enmor_comp A g f' = enmor_comp A f g' /\
    is_pullback Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pullback Sets (A.trans,B.trans,C.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT) /\
    (!S1 S2. S1 SUBSET A.places /\ S2 SUBSET A.places /\
             IMAGE f'.fP S1 = IMAGE f'.fP S2 /\ IMAGE g'.fP S1 = IMAGE g'.fP S2 ==>
             S1 = S2) ==>
    is_pullback ElemNets (A,B,C,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_pullback Sets (A.places,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  qpat_x_assum `is_pullback Sets (A.trans,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  asm_simp_tac bool_ss [fagt_2_22_def, fagt_4_20_aux_1] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `enmor_comp X _ _ = _`
    (strip_assume_tac o REWRITE_RULE [cj 1 fagt_4_20_aux_2]) >>
  qpat_x_assum `enmor_comp A _ _ = _` kall_tac >>
  `(!v. v IN X.places ==> h.fP v IN B.places /\ k.fP v IN C.places) /\
   (!e. e IN X.trans ==> h.fT e IN B.trans /\ k.fT e IN C.trans)` by
    metis_tac[fagt_4_20_u1_enmor_def] >>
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
      `is_enmor X A <| fP := xP ; fT := xT |>` by
        (simp_tac (srw_ss()) [fagt_4_20_u1_enmor_def] >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
         TRY (res_tac >> NO_TAC) >>
         qspecl_then [`X`,`B`,`h`,`tr`] mp_tac fagt_4_20_aux_26 >>
         qspecl_then [`X`,`C`,`k`,`tr`] mp_tac fagt_4_20_aux_26 >>
         qspecl_then [`A`,`B`,`f'`,`xT tr`] mp_tac fagt_4_20_aux_26 >>
         qspecl_then [`A`,`C`,`g'`,`xT tr`] mp_tac fagt_4_20_aux_26 >>
         `xT tr IN A.trans /\ f'.fT (xT tr) = h.fT tr /\ g'.fT (xT tr) = k.fT tr` by
           (res_tac >> asm_rewrite_tac[]) >>
         asm_rewrite_tac[] >> rpt strip_tac >>
         `IMAGE f'.fP (A.pre (xT tr)) = IMAGE h.fP (X.pre tr) /\
          IMAGE g'.fP (A.pre (xT tr)) = IMAGE k.fP (X.pre tr) /\
          IMAGE f'.fP (A.post (xT tr)) = IMAGE h.fP (X.post tr) /\
          IMAGE g'.fP (A.post (xT tr)) = IMAGE k.fP (X.post tr)` by
           (rpt (qpat_x_assum `_ = IMAGE _ (A.pre _)` (SUBST1_TAC o SYM)) >>
            rpt (qpat_x_assum `_ = IMAGE _ (A.post _)` (SUBST1_TAC o SYM)) >>
            asm_rewrite_tac[]) >>
         `!S. S SUBSET X.places ==>
              IMAGE xP S SUBSET A.places /\
              IMAGE f'.fP (IMAGE xP S) = IMAGE h.fP S /\
              IMAGE g'.fP (IMAGE xP S) = IMAGE k.fP S` by
           (rpt strip_tac
            >- (fs[SUBSET_DEF] >> metis_tac[])
            >> irule fagt_4_20_aux_25 >> qexists_tac `X.places` >>
            (conj_tac >- (rpt strip_tac >>
                qpat_x_assum `!v. v IN X.places ==> xP v IN _ /\ _` drule >>
                strip_tac >> first_assum ACCEPT_TAC) >>
             first_assum ACCEPT_TAC)) >>
         first_assum (qspec_then `X.pre tr` mp_tac) >>
         first_x_assum (qspec_then `X.post tr` mp_tac) >>
         asm_rewrite_tac[] >> rpt strip_tac >>
         qpat_x_assum `!S1 S2. S1 SUBSET _ /\ _ ==> _` irule >> asm_rewrite_tac[]) >>
      qpat_x_assum `!S1 S2. S1 SUBSET _ /\ _ ==> _` kall_tac >>
      qpat_x_assum `is_enmor X B h` (assume_tac o MATCH_MP (cj 2 fagt_4_20_aux_2)) >>
      qpat_x_assum `is_enmor X C k` (assume_tac o MATCH_MP (cj 2 fagt_4_20_aux_2)) >>
      asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
      rpt strip_tac >> res_tac >> asm_rewrite_tac[])
  >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!S1 S2. S1 SUBSET _ /\ _ ==> _` kall_tac >>
  ntac 4 (qpat_x_assum `enmor_comp X _ _ = _` mp_tac) >>
  qpat_assum `is_enmor X B h` (assume_tac o MATCH_MP (cj 2 fagt_4_20_aux_2)) >>
  qpat_assum `is_enmor X C k` (assume_tac o MATCH_MP (cj 2 fagt_4_20_aux_2)) >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >>
  `(!v. v IN X.places ==> x.fP v IN A.places /\ x'.fP v IN A.places) /\
   (!e. e IN X.trans ==> x.fT e IN A.trans /\ x'.fT e IN A.trans) /\
   (!v. v NOTIN X.places ==> x.fP v = ARB /\ x'.fP v = ARB) /\
   (!e. e NOTIN X.trans ==> x.fT e = ARB /\ x'.fT e = ARB)` by
    (rpt (qpat_x_assum `is_enmor X A _`
            (strip_assume_tac o REWRITE_RULE [fagt_4_20_u1_enmor_def])) >>
     asm_simp_tac bool_ss []) >>
  rpt (qpat_x_assum `!q p. enmor_comp _ _ _ = _ <=> _` kall_tac) >>
  simp[fetch "hlr4_6" "enmor_component_equality", FUN_EQ_THM] >>
  conj_tac >> gen_tac
  >- (Cases_on `x'' IN X.places` >- (first_x_assum irule >> asm_simp_tac bool_ss []) >>
      asm_simp_tac bool_ss [])
  >> Cases_on `x'' IN X.trans` >- (first_x_assum irule >> asm_simp_tac bool_ss []) >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.20: a square of nets that is a pullback on places and on
   transitions, along a morphism injective on places *)
Theorem fagt_4_20_aux_29:
  !(A : ('p,'t) enet) B C D f g f' g'.
    wf_enet A /\ wf_enet B /\ wf_enet C /\ wf_enet D /\
    is_enmor C D f /\ is_enmor B D g /\ is_enmor A B f' /\ is_enmor A C g' /\
    enmor_comp A g f' = enmor_comp A f g' /\
    is_pullback Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pullback Sets (A.trans,B.trans,C.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT) /\
    ((!x y. x IN C.places /\ y IN C.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) ==>
    is_pullback ElemNets (A,B,C,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  irule fagt_4_20_aux_23 >> asm_rewrite_tac[] >>
  qpat_x_assum `is_pullback Sets (A.places,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  rpt strip_tac >>
  FIRST (map (fn th =>
    qspecl_then [`A.places`,`B.places`,`C.places`,`f.fP`,`g.fP`,`f'.fP`,
                 `g'.fP`,`S1`,`S2`] mp_tac th >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    disch_then ACCEPT_TAC) (CONJUNCTS fagt_4_20_aux_27))
QED
