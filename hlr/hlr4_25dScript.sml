Theory hlr4_25d

Ancestors hlr4_25c hlr4_25b hlr4_25a hlr4_25u1 hlr4_24u1 hlr4_21d hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b algB_14 algB_7 algB_1 catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pair pred_set

(* aux for 4.25: pushforwards of a marking along two equal composites *)
Theorem fagt_4_25_aux_33:
  !(X : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (Y : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (Z : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) S1 p q p' q'.
    fcm_multiset (tp_set X) S1 /\
    Y.sig = X.sig /\ Y.vars = X.vars /\ Z.sig = X.sig /\ Z.vars = X.vars /\
    (!v. v IN X.places ==> q v IN Y.places /\ Y.typ (q v) = X.typ v) /\
    (!v. v IN X.places ==> q' v IN Z.places /\ Z.typ (q' v) = X.typ v) /\
    (!v. v IN X.places ==> p (q v) = p' (q' v)) ==>
    ms_push (tp_set Y) (I ## p) (ms_push (tp_set X) (I ## q) S1) =
    ms_push (tp_set Z) (I ## p') (ms_push (tp_set X) (I ## q') S1)
Proof
  rpt strip_tac >>
  `ms_push (tp_set Y) (I ## p) (ms_push (tp_set X) (I ## q) S1) =
   ms_push (tp_set X) (I ## (\v. p' (q' v))) S1` by
    (irule fagt_4_25_aux_7 >> asm_simp_tac bool_ss []) >>
  `ms_push (tp_set Z) (I ## p') (ms_push (tp_set X) (I ## q') S1) =
   ms_push (tp_set X) (I ## (\v. p' (q' v))) S1` by
    (irule fagt_4_25_aux_7 >> asm_simp_tac bool_ss []) >>
  asm_rewrite_tac[]
QED

(* aux for 4.25: the pushout net and its two morphisms *)
Theorem fagt_4_25_aux_34:
  !(B : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (C : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (P : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) bV cV bE cE.
    ahl_ob sp al B /\ ahl_ob sp al C /\
    P.sig = B.sig /\ P.eqns = B.eqns /\ P.vars = B.vars /\ P.alg = B.alg /\
    (!p. p IN B.places ==> bV p IN P.places /\ P.typ (bV p) = B.typ p) /\
    (!p. p IN C.places ==> cV p IN P.places /\ P.typ (cV p) = C.typ p) /\
    (!p. p NOTIN B.places ==> bV p = ARB) /\ (!p. p NOTIN C.places ==> cV p = ARB) /\
    (!e. e NOTIN B.trans ==> bE e = ARB) /\ (!e. e NOTIN C.trans ==> cE e = ARB) /\
    (!z. z IN P.places ==> (?b. b IN B.places /\ bV b = z) \/
                           (?c. c IN C.places /\ cV c = z)) /\
    (!z. z IN P.trans ==> (?b. b IN B.trans /\ bE b = z) \/
                          (?c. c IN C.trans /\ cE c = z)) /\
    (!e. e IN B.trans ==>
         bE e IN P.trans /\ P.cond (bE e) = B.cond e /\
         P.pre (bE e) = ms_push (tp_set B) (I ## bV) (B.pre e) /\
         P.post (bE e) = ms_push (tp_set B) (I ## bV) (B.post e)) /\
    (!e. e IN C.trans ==>
         cE e IN P.trans /\ P.cond (cE e) = C.cond e /\
         P.pre (cE e) = ms_push (tp_set C) (I ## cV) (C.pre e) /\
         P.post (cE e) = ms_push (tp_set C) (I ## cV) (C.post e)) ==>
    ahl_ob sp al P /\ is_ahlmor B P <| fP := bV ; fT := bE |> /\
    is_ahlmor C P <| fP := cV ; fT := cE |>
Proof
  rpt gen_tac >> strip_tac >>
  `C.sig = B.sig /\ C.eqns = B.eqns /\ C.vars = B.vars /\ C.alg = B.alg` by
    metis_tac[fagt_4_25_aux_1] >>
  `(!S1. fcm_multiset (tp_set B) S1 ==>
         fcm_multiset (tp_set P) (ms_push (tp_set B) (I ## bV) S1)) /\
   (!S1. fcm_multiset (tp_set C) S1 ==>
         fcm_multiset (tp_set P) (ms_push (tp_set C) (I ## cV) S1))` by
    (conj_tac >> gen_tac >> strip_tac >> irule fagt_4_25_aux_6 >>
     asm_simp_tac bool_ss []) >>
  conj_tac
  >- (rpt (qpat_x_assum `ahl_ob _ _ _`
             (strip_assume_tac o REWRITE_RULE [ahl_ob_def, fagt_4_25_u1_def])) >>
      `!p. p IN P.places ==> P.typ p IN B.sig.sorts` by metis_tac[] >>
      `!tr. tr IN P.trans ==>
            fcm_multiset (tp_set P) (P.pre tr) /\ fcm_multiset (tp_set P) (P.post tr) /\
            FINITE (P.cond tr) /\
            (!e. e IN P.cond tr ==> FST e = B.vars /\ is_eqn B.sig e)` by
        (gen_tac >> strip_tac >>
         qpat_x_assum `!z. z IN P.trans ==> _ \/ _` (qspec_then `tr` mp_tac) >>
         asm_rewrite_tac[] >> strip_tac >> pop_assum (SUBST_ALL_TAC o SYM) >>
         asm_simp_tac bool_ss [] >> metis_tac[]) >>
      `spec_alg B.sig B.eqns al` by metis_tac[] >>
      rewrite_tac[ahl_ob_def, fagt_4_25_u1_def] >> asm_rewrite_tac[])
  >> simp_tac (srw_ss()) [fagt_4_25_aux_3] >> asm_simp_tac bool_ss []
QED

(* aux for 4.25: AHLNets has pushouts, built on places and on transitions *)
Theorem fagt_4_25_aux_35:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (B : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (Cc : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) f g.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    ahl_ob sp al A /\ ahl_ob sp al B /\ ahl_ob sp al Cc /\
    is_ahlmor A B f /\ is_ahlmor A Cc g ==>
    ?D f' g'.
      is_pushout (AHLNets sp al) (A,B,Cc,D) (f,g) (f',g') /\
      is_pushout Sets (A.places,B.places,Cc.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
      is_pushout Sets (A.trans,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)
Proof
  rpt strip_tac >>
  `?DV cV bV. spo A.places B.places Cc.places f.fP g.fP DV cV bV` by
    metis_tac[spo_exists] >>
  `?DE cE bE. spo A.trans B.trans Cc.trans f.fT g.fT DE cE bE` by
    metis_tac[spo_exists] >>
  imp_res_tac fagt_4_25_aux_21 >>
  `is_pushout Sets (A.places,B.places,Cc.places,DV) (f.fP,g.fP) (cV,bV) /\
   is_pushout Sets (A.trans,B.trans,Cc.trans,DE) (f.fT,g.fT) (cE,bE)` by
    metis_tac[spo_sets_pushout] >>
  imp_res_tac fagt_4_25_aux_16 >>
  `!a. a IN A.places ==> bV (f.fP a) = cV (g.fP a)` by
    (rpt strip_tac >> irule (GSYM spo_comm) >>
     qexistsl_tac [`A.places`,`B.places`,`Cc.places`,`DV`] >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  `!a. a IN A.trans ==> bE (f.fT a) = cE (g.fT a)` by
    (rpt strip_tac >> irule (GSYM spo_comm) >>
     qexistsl_tac [`A.trans`,`B.trans`,`Cc.trans`,`DE`] >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  `B.sig = A.sig /\ B.eqns = A.eqns /\ B.vars = A.vars /\ B.alg = A.alg /\
   Cc.sig = A.sig /\ Cc.eqns = A.eqns /\ Cc.vars = A.vars /\ Cc.alg = A.alg` by
    metis_tac[fagt_4_25_aux_1] >>
  `!a. a IN A.trans ==>
       B.cond (f.fT a) = Cc.cond (g.fT a) /\
       ms_push (tp_set B) (I ## bV) (B.pre (f.fT a)) =
       ms_push (tp_set Cc) (I ## cV) (Cc.pre (g.fT a)) /\
       ms_push (tp_set B) (I ## bV) (B.post (f.fT a)) =
       ms_push (tp_set Cc) (I ## cV) (Cc.post (g.fT a))` by
    (gen_tac >> strip_tac >>
     qspecl_then [`A`,`B`,`f`,`a`] mp_tac fagt_4_25_aux_26 >>
     qspecl_then [`A`,`Cc`,`g`,`a`] mp_tac fagt_4_25_aux_26 >>
     asm_rewrite_tac[] >> rpt strip_tac >> asm_rewrite_tac[] >>
     irule fagt_4_25_aux_33 >> asm_simp_tac bool_ss []) >>
  `?ty. (!b. b IN B.places ==> ty (bV b) = B.typ b) /\
        (!c. c IN Cc.places ==> ty (cV c) = Cc.typ c)` by
    (qexists_tac `po_med B.places Cc.places DV cV bV Cc.typ B.typ` >>
     irule fagt_4_17_aux_med >> qexistsl_tac [`A.places`,`f.fP`,`g.fP`] >>
     asm_simp_tac bool_ss []) >>
  `?co. (!b. b IN B.trans ==> co (bE b) = B.cond b) /\
        (!c. c IN Cc.trans ==> co (cE c) = Cc.cond c)` by
    (qexists_tac `po_med B.trans Cc.trans DE cE bE Cc.cond B.cond` >>
     irule fagt_4_17_aux_med >> qexistsl_tac [`A.trans`,`f.fT`,`g.fT`] >>
     asm_simp_tac bool_ss []) >>
  `?sD. (!b. b IN B.trans ==> sD (bE b) = (\b. ms_push (tp_set B) (I ## bV) (B.pre b)) b) /\
        (!c. c IN Cc.trans ==> sD (cE c) = (\c. ms_push (tp_set Cc) (I ## cV) (Cc.pre c)) c)` by
    (qexists_tac `po_med B.trans Cc.trans DE cE bE
        (\c. ms_push (tp_set Cc) (I ## cV) (Cc.pre c))
        (\b. ms_push (tp_set B) (I ## bV) (B.pre b))` >>
     irule fagt_4_17_aux_med >> qexistsl_tac [`A.trans`,`f.fT`,`g.fT`] >>
     asm_simp_tac bool_ss []) >>
  `?tD. (!b. b IN B.trans ==> tD (bE b) = (\b. ms_push (tp_set B) (I ## bV) (B.post b)) b) /\
        (!c. c IN Cc.trans ==> tD (cE c) = (\c. ms_push (tp_set Cc) (I ## cV) (Cc.post c)) c)` by
    (qexists_tac `po_med B.trans Cc.trans DE cE bE
        (\c. ms_push (tp_set Cc) (I ## cV) (Cc.post c))
        (\b. ms_push (tp_set B) (I ## bV) (B.post b))` >>
     irule fagt_4_17_aux_med >> qexistsl_tac [`A.trans`,`f.fT`,`g.fT`] >>
     asm_simp_tac bool_ss []) >>
  rpt (qpat_x_assum `spo _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [spo_def])) >>
  qabbrev_tac `P = <| sig := A.sig ; eqns := A.eqns ; vars := A.vars ;
                      places := DV ; trans := DE ; pre := sD ; post := tD ;
                      cond := co ; typ := ty ; alg := A.alg |> : ('aa,'oo,'p,'ss,'t,'vv) ahlnet` >>
  `P.sig = A.sig /\ P.eqns = A.eqns /\ P.vars = A.vars /\ P.alg = A.alg /\
   P.places = DV /\ P.trans = DE /\ P.pre = sD /\ P.post = tD /\
   P.cond = co /\ P.typ = ty` by simp[Abbr `P`] >>
  qpat_x_assum `Abbrev _` kall_tac >>
  `ahl_ob sp al P /\ is_ahlmor B P <| fP := bV ; fT := bE |> /\
   is_ahlmor Cc P <| fP := cV ; fT := cE |>` by
    (irule fagt_4_25_aux_34 >> asm_rewrite_tac[] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     asm_simp_tac bool_ss []) >>
  qexistsl_tac [`P`,`<| fP := cV ; fT := cE |>`,`<| fP := bV ; fT := bE |>`] >>
  simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >>
  irule fagt_4_25_aux_30 >> asm_rewrite_tac[] >>
  simp_tac (srw_ss()) [cj 1 fagt_4_25_aux_52] >> asm_simp_tac bool_ss []
QED

(* aux for 4.25: the components of an isomorphism of nets *)
Theorem fagt_4_25_aux_36:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) P d.
    iso (AHLNets sp al) A P d ==>
    iso Sets A.places P.places d.fP /\ iso Sets A.trans P.trans d.fT
Proof
  rw[fagt_A_9_def, fagt_4_25_aux_51, fagt_4_17_aux_10] >>
  imp_res_tac fagt_4_25_aux_21 >> asm_rewrite_tac[]
  >- (qexists_tac `j.fP` >> asm_rewrite_tac[] >> metis_tac[fagt_4_25_aux_20])
  >> qexists_tac `j.fT` >> asm_rewrite_tac[] >> metis_tac[fagt_4_25_aux_20]
QED

(* aux for 4.25: a pushout in (AHLNets sp al) is one on places and on transitions *)
Theorem fagt_4_25_aux_37:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) B Cc D f g f' g'.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pushout (AHLNets sp al) (A,B,Cc,D) (f,g) (f',g') ==>
    is_pushout Sets (A.places,B.places,Cc.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pushout Sets (A.trans,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)
Proof
  rpt gen_tac >> strip_tac >>
  `ahl_ob sp al A /\ ahl_ob sp al B /\ ahl_ob sp al Cc /\ is_ahlmor A B f /\ is_ahlmor A Cc g` by
    fs[fagt_2_16_def, fagt_4_25_aux_51] >>
  qspecl_then [`A`,`B`,`Cc`,`f`,`g`] mp_tac fagt_4_25_aux_35 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`P`,`p1`,`p2`] strip_assume_tac) >>
  qspecl_then [`AHLNets sp al`,`A`,`B`,`Cc`,`P`,`D`,`f`,`g`,`p1`,`p2`,`f'`,`g'`]
    mp_tac (cj 1 fagt_A_18_c1) >>
  asm_rewrite_tac[fagt_4_25_aux_cat] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
  qpat_x_assum `!x x'. _` kall_tac >>
  imp_res_tac fagt_4_25_aux_36 >>
  `f'.fP = Sets.comp Cc.places P.places D.places x.fP p1.fP /\
   g'.fP = Sets.comp B.places P.places D.places x.fP p2.fP /\
   f'.fT = Sets.comp Cc.trans P.trans D.trans x.fT p1.fT /\
   g'.fT = Sets.comp B.trans P.trans D.trans x.fT p2.fT` by
    metis_tac[fagt_4_25_aux_20, fagt_4_25_aux_51] >>
  asm_rewrite_tac[] >> conj_tac >> irule (cj 2 fagt_A_18_c1) >>
  asm_rewrite_tac[fagt_2_12_c1]
QED
