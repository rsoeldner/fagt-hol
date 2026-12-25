Theory hlr4_25c

Ancestors hlr4_25b hlr4_25a hlr4_25u1 hlr4_24u1 hlr4_21d hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_4 hlr4_1 algB_14 algB_7 algB_1 catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pair pred_set

(* aux for 4.25: a map determined on places and transitions is a net morphism
   out of the corner of a pushout *)
Theorem fagt_4_25_aux_31:
  !(B : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (C : ('aa,'oo,'p,'ss,'t,'vv) ahlnet)
   (D : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (X : ('aa,'oo,'p,'ss,'t,'vv) ahlnet)
   f' g' h k xV xE.
    ahl_ob sp al B /\ ahl_ob sp al C /\ ahl_ob sp al D /\ ahl_ob sp al X /\
    is_ahlmor C D f' /\ is_ahlmor B D g' /\ is_ahlmor B X h /\ is_ahlmor C X k /\
    (!z. z IN D.places ==> (?b. b IN B.places /\ g'.fP b = z) \/
                           (?c. c IN C.places /\ f'.fP c = z)) /\
    (!z. z IN D.trans ==> (?b. b IN B.trans /\ g'.fT b = z) \/
                          (?c. c IN C.trans /\ f'.fT c = z)) /\
    (!v. v IN B.places ==> xV (g'.fP v) = h.fP v) /\
    (!v. v IN C.places ==> xV (f'.fP v) = k.fP v) /\
    (!e. e IN B.trans ==> xE (g'.fT e) = h.fT e) /\
    (!e. e IN C.trans ==> xE (f'.fT e) = k.fT e) /\
    (!v. v NOTIN D.places ==> xV v = ARB) /\
    (!e. e NOTIN D.trans ==> xE e = ARB) ==>
    is_ahlmor D X <| fP := xV ; fT := xE |>
Proof
  rpt gen_tac >> strip_tac >>
  `X.sig = D.sig /\ X.eqns = D.eqns /\ X.vars = D.vars /\ X.alg = D.alg /\
   D.sig = B.sig /\ D.vars = B.vars /\ D.sig = C.sig /\ D.vars = C.vars` by
    metis_tac[fagt_4_25_aux_1] >>
  `(!p. p IN B.places ==> g'.fP p IN D.places /\ D.typ (g'.fP p) = B.typ p /\
                          h.fP p IN X.places /\ X.typ (h.fP p) = B.typ p) /\
   (!p. p IN C.places ==> f'.fP p IN D.places /\ D.typ (f'.fP p) = C.typ p /\
                          k.fP p IN X.places /\ X.typ (k.fP p) = C.typ p)` by
    metis_tac[fagt_4_25_aux_16] >>
  `!p. p IN D.places ==> xV p IN X.places /\ X.typ (xV p) = D.typ p` by
    metis_tac[] >>
  `!tr. tr IN D.trans ==>
        xE tr IN X.trans /\ X.cond (xE tr) = D.cond tr /\
        X.pre (xE tr) = ms_push (tp_set D) (I ## xV) (D.pre tr) /\
        X.post (xE tr) = ms_push (tp_set D) (I ## xV) (D.post tr)` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!z. z IN D.trans ==> _ \/ _` (qspec_then `tr` mp_tac) >>
     asm_rewrite_tac[] >> strip_tac >> pop_assum (SUBST_ALL_TAC o SYM)
     >- (qspecl_then [`B`,`D`,`g'`,`b`] mp_tac fagt_4_25_aux_26 >>
         qspecl_then [`B`,`X`,`h`,`b`] mp_tac fagt_4_25_aux_26 >>
         asm_rewrite_tac[] >> rpt strip_tac >>
         `xE (g'.fT b) = h.fT b` by res_tac >> asm_rewrite_tac[] >>
         irule (GSYM fagt_4_25_aux_7) >> asm_simp_tac bool_ss [] >>
         metis_tac[])
     >> qspecl_then [`C`,`D`,`f'`,`c`] mp_tac fagt_4_25_aux_26 >>
     qspecl_then [`C`,`X`,`k`,`c`] mp_tac fagt_4_25_aux_26 >>
     asm_rewrite_tac[] >> rpt strip_tac >>
     `xE (f'.fT c) = k.fT c` by res_tac >> asm_rewrite_tac[] >>
     irule (GSYM fagt_4_25_aux_7) >> asm_simp_tac bool_ss [] >>
     metis_tac[]) >>
  simp_tac (srw_ss()) [fagt_4_25_aux_3] >> asm_simp_tac bool_ss []
QED

(* aux for 4.25: a square of nets that is a pushout on places and on transitions *)
Theorem fagt_4_25_aux_30:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) B C D (f : ('p,'p,'t,'t) ptmor) g f' g'.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    ahl_ob sp al A /\ ahl_ob sp al B /\ ahl_ob sp al C /\ ahl_ob sp al D /\
    is_ahlmor A B f /\ is_ahlmor A C g /\ is_ahlmor C D f' /\ is_ahlmor B D g' /\
    ahlmor_comp A f' g = ahlmor_comp A g' f /\
    is_pushout Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pushout Sets (A.trans,B.trans,C.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT) ==>
    is_pushout (AHLNets sp al) (A,B,C,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  asm_simp_tac bool_ss [fagt_2_16_def, fagt_4_25_aux_51] >>
  rpt gen_tac >> strip_tac >>
  imp_res_tac fagt_4_25_aux_21 >>
  `Sets.comp A.places C.places X.places k.fP g.fP =
   Sets.comp A.places B.places X.places h.fP f.fP /\
   Sets.comp A.trans C.trans X.trans k.fT g.fT =
   Sets.comp A.trans B.trans X.trans h.fT f.fT` by
    (qpat_x_assum `ahlmor_comp A k g = ahlmor_comp A h f` mp_tac >>
     rewrite_tac[cj 1 fagt_4_25_aux_52, cj 1 fagt_4_17_aux_2] >>
     strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  `?xV. xV IN Sets.hom D.places X.places /\
        Sets.comp B.places D.places X.places xV g'.fP = h.fP /\
        Sets.comp C.places D.places X.places xV f'.fP = k.fP` by
    (qspecl_then [`Sets`,`A.places`,`B.places`,`C.places`,`D.places`,`f.fP`,
                  `g.fP`,`f'.fP`,`g'.fP`,`X.places`,`h.fP`,`k.fP`]
       mp_tac fagt_2_20_aux_2 >>
     asm_rewrite_tac[fagt_4_17_aux_10]) >>
  `?xE. xE IN Sets.hom D.trans X.trans /\
        Sets.comp B.trans D.trans X.trans xE g'.fT = h.fT /\
        Sets.comp C.trans D.trans X.trans xE f'.fT = k.fT` by
    (qspecl_then [`Sets`,`A.trans`,`B.trans`,`C.trans`,`D.trans`,`f.fT`,
                  `g.fT`,`f'.fT`,`g'.fT`,`X.trans`,`h.fT`,`k.fT`]
       mp_tac fagt_2_20_aux_2 >>
     asm_rewrite_tac[fagt_4_17_aux_10]) >>
  `(!v. v IN B.places ==> xV (g'.fP v) = h.fP v) /\
   (!v. v IN C.places ==> xV (f'.fP v) = k.fP v) /\
   (!e. e IN B.trans ==> xE (g'.fT e) = h.fT e) /\
   (!e. e IN C.trans ==> xE (f'.fT e) = k.fT e)` by
    (rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = (_ : ('p,'p,'t,'t) ptmor).fP`
            (SUBST1_TAC o SYM)) >>
     rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = (_ : ('p,'p,'t,'t) ptmor).fT`
            (SUBST1_TAC o SYM)) >>
     simp[Sets_def]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fP := xV ; fT := xE |>` >>
      `is_ahlmor D X <| fP := xV ; fT := xE |>` by
        (qspecl_then [`A.trans`,`B.trans`,`C.trans`,`D.trans`,`f.fT`,`g.fT`,
                      `f'.fT`,`g'.fT`] mp_tac fagt_4_17_aux_19 >>
         qspecl_then [`A.places`,`B.places`,`C.places`,`D.places`,`f.fP`,`g.fP`,
                      `f'.fP`,`g'.fP`] mp_tac fagt_4_17_aux_19 >>
         asm_rewrite_tac[] >> ntac 2 strip_tac >>
         rpt (qpat_x_assum `_ IN Sets.hom D.places X.places`
                (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
         rpt (qpat_x_assum `_ IN Sets.hom D.trans X.trans`
                (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
         irule fagt_4_25_aux_31 >> asm_rewrite_tac[] >>
         qexistsl_tac [`B`,`C`,`al`,`f'`,`g'`,`h`,`k`,`sp`] >> asm_rewrite_tac[]) >>
      qpat_x_assum `is_ahlmor B X h` (assume_tac o MATCH_MP (cj 2 fagt_4_25_aux_52)) >>
      qpat_x_assum `is_ahlmor C X k` (assume_tac o MATCH_MP (cj 2 fagt_4_25_aux_52)) >>
      asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
      rpt conj_tac >> first_assum ACCEPT_TAC)
  >> rpt gen_tac >> strip_tac >>
  `x.fP IN Sets.hom D.places X.places /\ x.fT IN Sets.hom D.trans X.trans /\
   x'.fP IN Sets.hom D.places X.places /\ x'.fT IN Sets.hom D.trans X.trans` by
    metis_tac[fagt_4_25_aux_21] >>
  `Sets.comp B.places D.places X.places x.fP g'.fP =
   Sets.comp B.places D.places X.places x'.fP g'.fP /\
   Sets.comp C.places D.places X.places x.fP f'.fP =
   Sets.comp C.places D.places X.places x'.fP f'.fP /\
   Sets.comp B.trans D.trans X.trans x.fT g'.fT =
   Sets.comp B.trans D.trans X.trans x'.fT g'.fT /\
   Sets.comp C.trans D.trans X.trans x.fT f'.fT =
   Sets.comp C.trans D.trans X.trans x'.fT f'.fT` by
    (rewrite_tac[GSYM fagt_4_25_aux_20] >> asm_rewrite_tac[]) >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality"] >> conj_tac
  >- (qspecl_then [`Sets`,`A.places`,`B.places`,`C.places`,`D.places`,`f.fP`,
                   `g.fP`,`f'.fP`,`g'.fP`,`X.places`,`x.fP`,`x'.fP`]
        mp_tac fagt_2_20_aux_1 >>
      asm_rewrite_tac[fagt_4_17_aux_10, fagt_2_12_c1])
  >> qspecl_then [`Sets`,`A.trans`,`B.trans`,`C.trans`,`D.trans`,`f.fT`,
                  `g.fT`,`f'.fT`,`g'.fT`,`X.trans`,`x.fT`,`x'.fT`]
       mp_tac fagt_2_20_aux_1 >>
  asm_rewrite_tac[fagt_4_17_aux_10, fagt_2_12_c1]
QED
