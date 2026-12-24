Theory hlr4_25e

Ancestors hlr4_25d hlr4_25c hlr4_25b hlr4_25a hlr4_25u1 hlr4_24u1 hlr4_21d hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b algB_14 algB_7 algB_1 catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pair pred_set

(* aux for 4.25: the pullback net and its two morphisms *)
Theorem fagt_4_25_aux_38:
  !(B : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (C : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (P : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) bV cV bE cE.
    ahl_ob sp al B /\ ahl_ob sp al C /\
    P.sig = B.sig /\ P.eqns = B.eqns /\ P.vars = B.vars /\ P.alg = B.alg /\
    (!p. p IN P.places ==> bV p IN B.places /\ B.typ (bV p) = P.typ p) /\
    (!p. p IN P.places ==> cV p IN C.places /\ C.typ (cV p) = P.typ p) /\
    (!p. p NOTIN P.places ==> bV p = ARB) /\ (!p. p NOTIN P.places ==> cV p = ARB) /\
    (!e. e NOTIN P.trans ==> bE e = ARB) /\ (!e. e NOTIN P.trans ==> cE e = ARB) /\
    (!e. e IN P.trans ==>
         fcm_multiset (tp_set P) (P.pre e) /\ fcm_multiset (tp_set P) (P.post e) /\
         bE e IN B.trans /\ cE e IN C.trans /\
         B.cond (bE e) = P.cond e /\ C.cond (cE e) = P.cond e /\
         ms_push (tp_set P) (I ## bV) (P.pre e) = B.pre (bE e) /\
         ms_push (tp_set P) (I ## cV) (P.pre e) = C.pre (cE e) /\
         ms_push (tp_set P) (I ## bV) (P.post e) = B.post (bE e) /\
         ms_push (tp_set P) (I ## cV) (P.post e) = C.post (cE e)) ==>
    ahl_ob sp al P /\ is_ahlmor P B <| fP := bV ; fT := bE |> /\
    is_ahlmor P C <| fP := cV ; fT := cE |>
Proof
  rpt gen_tac >> strip_tac >>
  `C.sig = B.sig /\ C.eqns = B.eqns /\ C.vars = B.vars /\ C.alg = B.alg` by
    metis_tac[fagt_4_25_aux_1] >>
  conj_tac
  >- (qpat_x_assum `ahl_ob _ _ C` kall_tac >>
      qpat_x_assum `ahl_ob _ _ _`
        (strip_assume_tac o REWRITE_RULE [ahl_ob_def, fagt_4_25_u1_def]) >>
      rewrite_tac[ahl_ob_def, fagt_4_25_u1_def] >> asm_rewrite_tac[] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])
  >> simp_tac (srw_ss()) [fagt_4_25_aux_3] >> asm_simp_tac bool_ss []
QED

(* aux for 4.25: AHLNets has pullbacks along morphisms injective on places,
   built on places and on transitions *)
Theorem fagt_4_25_aux_39:
  !(B : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (Cc : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (D : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) f g.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    ahl_ob sp al B /\ ahl_ob sp al Cc /\ ahl_ob sp al D /\
    is_ahlmor Cc D f /\ is_ahlmor B D g /\
    ((!x y. x IN Cc.places /\ y IN Cc.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) ==>
    ?A f' g'.
      is_pullback (AHLNets sp al) (A,B,Cc,D) (f,g) (f',g') /\
      is_pullback Sets (A.places,B.places,Cc.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
      is_pullback Sets (A.trans,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)
Proof
  rpt gen_tac >> strip_tac >>
  (`?pv : 'p # 'p -> 'p. pb_inj pv` by metis_tac[pb_exists_p] >>
   `?pe : 't # 't -> 't. pb_inj pe` by metis_tac[pb_exists_p] >>
   imp_res_tac fagt_4_25_aux_21 >>
   qabbrev_tac `PV = pb_set pv Cc.places B.places f.fP g.fP` >>
   qabbrev_tac `PE = pb_set pe Cc.trans B.trans f.fT g.fT` >>
   qabbrev_tac `bV = pb_pr2 pv PV` >> qabbrev_tac `cV = pb_pr1 pv PV` >>
   qabbrev_tac `bE = pb_pr2 pe PE` >> qabbrev_tac `cE = pb_pr1 pe PE` >>
   `is_pullback Sets (PV,B.places,Cc.places,D.places) (f.fP,g.fP) (bV,cV) /\
    is_pullback Sets (PE,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (bE,cE)` by
     (unabbrev_all_tac >> conj_tac >> irule pb_sets_pb >> asm_rewrite_tac[]) >>
   rpt (qpat_x_assum `Abbrev _` kall_tac) >>
   qpat_assum `is_pullback Sets (PV,_,_,_) _ _`
     (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
   qpat_assum `is_pullback Sets (PE,_,_,_) _ _`
     (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
   `(!v. v NOTIN PV ==> bV v = ARB) /\ (!v. v NOTIN PV ==> cV v = ARB) /\
    (!e. e NOTIN PE ==> bE e = ARB) /\ (!e. e NOTIN PE ==> cE e = ARB)` by
     (rpt (qpat_x_assum `is_pullback Sets _ _ _`
             (strip_assume_tac o REWRITE_RULE [fagt_2_22_def, cj 3 fagt_4_17_aux_2])) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
   `B.sig = D.sig /\ B.eqns = D.eqns /\ B.vars = D.vars /\ B.alg = D.alg /\
    Cc.sig = D.sig /\ Cc.eqns = D.eqns /\ Cc.vars = D.vars /\ Cc.alg = D.alg` by
     metis_tac[fagt_4_25_aux_1] >>
   imp_res_tac fagt_4_25_aux_16 >>
   qabbrev_tac `Q = <| sig := D.sig ; eqns := D.eqns ; vars := D.vars ;
                       places := PV ; trans := PE ; pre := ARB ; post := ARB ;
                       cond := (\e. B.cond (bE e)) ;
                       typ := (\v. B.typ (bV v)) ; alg := D.alg |> : ('aa,'oo,'p,'ss,'t,'vv) ahlnet` >>
   `Q.sig = D.sig /\ Q.eqns = D.eqns /\ Q.vars = D.vars /\ Q.alg = D.alg /\
    Q.places = PV /\ Q.trans = PE /\ Q.cond = (\e. B.cond (bE e)) /\
    Q.typ = (\v. B.typ (bV v))` by simp[Abbr `Q`] >>
   qpat_x_assum `Abbrev _` kall_tac >>
   `(!p. p IN PV ==> B.typ (bV p) = Q.typ p) /\
    (!p. p IN PV ==> Cc.typ (cV p) = Q.typ p)` by
     (asm_simp_tac bool_ss [] >> metis_tac[]) >>
   qpat_x_assum `Q.typ = _` kall_tac >>
   `!e. ?sw tw. e IN PE ==>
        fcm_multiset (tp_set Q) sw /\ fcm_multiset (tp_set Q) tw /\
        ms_push (tp_set Q) (I ## bV) sw = B.pre (bE e) /\
        ms_push (tp_set Q) (I ## cV) sw = Cc.pre (cE e) /\
        ms_push (tp_set Q) (I ## bV) tw = B.post (bE e) /\
        ms_push (tp_set Q) (I ## cV) tw = Cc.post (cE e) /\
        Cc.cond (cE e) = B.cond (bE e)` by
     (gen_tac >> Cases_on `e IN PE` >> asm_rewrite_tac[] >>
      `bE e IN B.trans /\ cE e IN Cc.trans /\ g.fT (bE e) = f.fT (cE e)` by
        (qpat_x_assum `!a. a IN PE ==> _` drule >> strip_tac >>
         asm_rewrite_tac[]) >>
      qspecl_then [`B`,`D`,`g`,`bE e`] mp_tac fagt_4_25_aux_26 >>
      qspecl_then [`Cc`,`D`,`f`,`cE e`] mp_tac fagt_4_25_aux_26 >>
      asm_rewrite_tac[] >> ntac 2 strip_tac >>
      `!wB wC. fcm_multiset (tp_set B) wB /\ fcm_multiset (tp_set Cc) wC /\
               ms_push (tp_set B) (I ## g.fP) wB = ms_push (tp_set Cc) (I ## f.fP) wC ==>
               ?w. fcm_multiset (tp_set Q) w /\ ms_push (tp_set Q) (I ## bV) w = wB /\
                   ms_push (tp_set Q) (I ## cV) w = wC` by
        (rpt gen_tac >> strip_tac >>
         Q.ISPECL_THEN [`Q`,`B`,`Cc`,`D`,`f.fP`,`g.fP`,`bV`,`cV`,`wB`,`wC`]
           mp_tac fagt_4_25_aux_12 >>
         disch_then irule >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         asm_rewrite_tac[] >> first_assum ACCEPT_TAC) >>
      first_assum (qspecl_then [`B.pre (bE e)`,`Cc.pre (cE e)`] mp_tac) >>
      first_x_assum (qspecl_then [`B.post (bE e)`,`Cc.post (cE e)`] mp_tac) >>
      (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >> strip_tac >>
      (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >> strip_tac >>
      qexistsl_tac [`w'`,`w`] >> asm_rewrite_tac[] >> metis_tac[]) >>
   qpat_x_assum `!e. ?sw tw. _`
     (qx_choosel_then [`sw`,`tw`] assume_tac o SIMP_RULE bool_ss [SKOLEM_THM]) >>
   qabbrev_tac `P = Q with <| pre := sw ; post := tw |>` >>
   `P.sig = D.sig /\ P.eqns = D.eqns /\ P.vars = D.vars /\ P.alg = D.alg /\
    P.places = PV /\ P.trans = PE /\ P.pre = sw /\ P.post = tw /\
    P.cond = (\e. B.cond (bE e)) /\ P.typ = Q.typ /\ tp_set P = tp_set Q` by
     simp[Abbr `P`, tp_set_def] >>
   qpat_x_assum `Abbrev _` kall_tac >>
   `ahl_ob sp al P /\ is_ahlmor P B <| fP := bV ; fT := bE |> /\
    is_ahlmor P Cc <| fP := cV ; fT := cE |>` by
     (irule fagt_4_25_aux_38 >> asm_rewrite_tac[] >> asm_simp_tac bool_ss []) >>
   qexistsl_tac [`P`,`<| fP := bV ; fT := bE |>`,`<| fP := cV ; fT := cE |>`] >>
   simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >>
   irule fagt_4_25_aux_29 >> asm_rewrite_tac[] >>
   simp_tac (srw_ss()) [cj 1 fagt_4_25_aux_52] >> asm_rewrite_tac[] >>
   asm_simp_tac bool_ss [])
QED

(* aux for 4.25: a pullback in (AHLNets sp al) along a morphism injective on places
   is one on places and on transitions *)
Theorem fagt_4_25_aux_40:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) B C D f g f' g'.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pullback (AHLNets sp al) (A,B,C,D) (f,g) (f',g') /\
    ((!x y. x IN C.places /\ y IN C.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) ==>
    is_pullback Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pullback Sets (A.trans,B.trans,C.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)
Proof
  rpt gen_tac >> strip_tac >>
  (`ahl_ob sp al B /\ ahl_ob sp al C /\ ahl_ob sp al D /\ is_ahlmor C D f /\ is_ahlmor B D g` by
     fs[fagt_2_22_def, fagt_4_25_aux_51] >>
   qspecl_then [`B`,`C`,`D`,`f`,`g`] mp_tac fagt_4_25_aux_39 >>
   impl_tac >- asm_rewrite_tac[] >>
   disch_then (qx_choosel_then [`P`,`p1`,`p2`] strip_assume_tac) >>
   qspecl_then [`AHLNets sp al`,`P`,`A`,`B`,`C`,`D`,`f`,`g`,`p1`,`p2`,`f'`,`g'`]
     mp_tac (cj 1 fagt_2_27) >>
   asm_rewrite_tac[fagt_4_25_aux_cat] >> strip_tac >>
   imp_res_tac fagt_4_25_aux_36 >>
   `f'.fP = Sets.comp A.places P.places B.places p1.fP d.fP /\
    g'.fP = Sets.comp A.places P.places C.places p2.fP d.fP /\
    f'.fT = Sets.comp A.trans P.trans B.trans p1.fT d.fT /\
    g'.fT = Sets.comp A.trans P.trans C.trans p2.fT d.fT` by
     metis_tac[fagt_4_25_aux_20, fagt_4_25_aux_51] >>
   asm_rewrite_tac[] >> conj_tac >> irule fagt_4_15_c4_aux_pbiso >>
   asm_rewrite_tac[fagt_2_12_c1])
QED
