Theory hlr4_17b

Ancestors hlr4_17a hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_1b catA_1 graph2_3 graph2_2b graph2_2 pred_set list

(* aux for 4.17: the legs of a pushout of sets are jointly surjective *)
Theorem fagt_4_17_aux_19:
  !(A : 'a set) B C D f g f' g'.
    INFINITE univ(:'a) /\ is_pushout Sets (A,B,C,D) (f,g) (f',g') ==>
    !z. z IN D ==> (?b. b IN B /\ g' b = z) \/ (?c. c IN C /\ f' c = z)
Proof
  rpt gen_tac >> strip_tac >>
  `f IN Sets.hom A B /\ g IN Sets.hom A C` by fs[fagt_2_16_def] >>
  `?D0 f0 g0. spo A B C f g D0 f0 g0` by metis_tac[spo_exists] >>
  `is_pushout Sets (A,B,C,D0) (f,g) (f0,g0)` by metis_tac[spo_sets_pushout] >>
  qspecl_then [`Sets`,`A`,`B`,`C`,`D0`,`D`,`f`,`g`,`f0`,`g0`,`f'`,`g'`]
    mp_tac (cj 1 fagt_A_18_c1) >>
  asm_rewrite_tac[fagt_2_12_c1] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM, fagt_2_15_aux_3] >> strip_tac >>
  `(!b. b IN B ==> x (g0 b) = g' b) /\ (!c. c IN C ==> x (f0 c) = f' c)` by
    (rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = _` (SUBST1_TAC o SYM)) >>
     simp[Sets_def]) >>
  rpt strip_tac >>
  `?z0. z0 IN D0 /\ x z0 = z` by
    (qpat_x_assum `BIJ x D0 D` mp_tac >> rewrite_tac[BIJ_DEF, SURJ_DEF] >>
     metis_tac[]) >>
  qpat_x_assum `!x x'. _` kall_tac >>
  `(?b. b IN B /\ g0 b = z0) \/ (?c. c IN C /\ f0 c = z0)` by
    (qpat_x_assum `spo _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [spo_def]) >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 4.17: source and target lists along a hypergraph morphism *)
Theorem fagt_4_17_aux_hs:
  !G H f e. is_hmor G H f /\ wf_hgraph G /\ e IN G.E ==>
    H.s (f.fE e) = MAP f.fV (G.s e) /\ H.t (f.fE e) = MAP f.fV (G.t e) /\
    set (G.s e) SUBSET G.V /\ set (G.t e) SUBSET G.V /\ f.fE e IN H.E
Proof
  simp[fagt_4_17_u1_hmor_def, fagt_4_17_u1_def]
QED

(* aux for 4.17: a square of hypergraphs that is a pushout on nodes and on edges *)
Theorem fagt_4_17_aux_20:
  !(A : ('e,'v) hgraph) B C D f g f' g'.
    INFINITE univ(:'e) /\
    wf_hgraph A /\ wf_hgraph B /\ wf_hgraph C /\ wf_hgraph D /\
    is_hmor A B f /\ is_hmor A C g /\ is_hmor C D f' /\ is_hmor B D g' /\
    HyperGraphs.comp A C D f' g = HyperGraphs.comp A B D g' f /\
    is_pushout Sets (A.V,B.V,C.V,D.V) (f.fV,g.fV) (f'.fV,g'.fV) /\
    is_pushout Sets (A.E,B.E,C.E,D.E) (f.fE,g.fE) (f'.fE,g'.fE) ==>
    is_pushout HyperGraphs (A,B,C,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  asm_simp_tac bool_ss [fagt_2_16_def, fagt_4_17_aux_1] >>
  rpt gen_tac >> strip_tac >>
  imp_res_tac fagt_4_17_aux_5 >>
  drule fagt_4_17_aux_6 >> strip_tac >>
  `?xV. xV IN Sets.hom D.V X.V /\ Sets.comp B.V D.V X.V xV g'.fV = h.fV /\
        Sets.comp C.V D.V X.V xV f'.fV = k.fV` by
    (qspecl_then [`Sets`,`A.V`,`B.V`,`C.V`,`D.V`,`f.fV`,`g.fV`,`f'.fV`,`g'.fV`,
                  `X.V`,`h.fV`,`k.fV`] mp_tac fagt_2_20_aux_2 >>
     asm_rewrite_tac[fagt_4_17_aux_10]) >>
  `?xE. xE IN Sets.hom D.E X.E /\ Sets.comp B.E D.E X.E xE g'.fE = h.fE /\
        Sets.comp C.E D.E X.E xE f'.fE = k.fE` by
    (qspecl_then [`Sets`,`A.E`,`B.E`,`C.E`,`D.E`,`f.fE`,`g.fE`,`f'.fE`,`g'.fE`,
                  `X.E`,`h.fE`,`k.fE`] mp_tac fagt_2_20_aux_2 >>
     asm_rewrite_tac[fagt_4_17_aux_10]) >>
  `(!v. v IN B.V ==> xV (g'.fV v) = h.fV v) /\
   (!v. v IN C.V ==> xV (f'.fV v) = k.fV v) /\
   (!e. e IN B.E ==> xE (g'.fE e) = h.fE e) /\
   (!e. e IN C.E ==> xE (f'.fE e) = k.fE e)` by
    (rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = (_ : ('e,'e,'v,'v) hmor).fV`
            (SUBST1_TAC o SYM)) >>
     rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = (_ : ('e,'e,'v,'v) hmor).fE`
            (SUBST1_TAC o SYM)) >>
     simp[Sets_def]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fV := xV ; fE := xE |>` >>
      `is_hmor D X <| fV := xV ; fE := xE |>` by
        (qspecl_then [`A.E`,`B.E`,`C.E`,`D.E`,`f.fE`,`g.fE`,`f'.fE`,`g'.fE`]
           mp_tac fagt_4_17_aux_19 >>
         asm_rewrite_tac[] >> strip_tac >>
         rpt (qpat_x_assum `_ IN Sets.hom D.V X.V`
                (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
         rpt (qpat_x_assum `_ IN Sets.hom D.E X.E`
                (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
         simp[fagt_4_17_u1_hmor_def] >> conj_tac >> rpt strip_tac >>
         qpat_x_assum `!z. z IN D.E ==> _ \/ _` (qspec_then `e` mp_tac) >>
         asm_rewrite_tac[] >> strip_tac >>
         pop_assum (SUBST_ALL_TAC o SYM)
         >- (qspecl_then [`B`,`D`,`g'`,`b`] mp_tac fagt_4_17_aux_hs >>
             qspecl_then [`B`,`X`,`h`,`b`] mp_tac fagt_4_17_aux_hs >>
             asm_rewrite_tac[] >> rpt strip_tac >> asm_simp_tac bool_ss [] >>
             irule (cj 3 fagt_4_17_aux_7) >> qexists_tac `B.V` >>
             asm_simp_tac bool_ss [])
         >- (qspecl_then [`C`,`D`,`f'`,`c`] mp_tac fagt_4_17_aux_hs >>
             qspecl_then [`C`,`X`,`k`,`c`] mp_tac fagt_4_17_aux_hs >>
             asm_rewrite_tac[] >> rpt strip_tac >> asm_simp_tac bool_ss [] >>
             irule (cj 3 fagt_4_17_aux_7) >> qexists_tac `C.V` >>
             asm_simp_tac bool_ss [])
         >- (qspecl_then [`B`,`D`,`g'`,`b`] mp_tac fagt_4_17_aux_hs >>
             qspecl_then [`B`,`X`,`h`,`b`] mp_tac fagt_4_17_aux_hs >>
             asm_rewrite_tac[] >> rpt strip_tac >> asm_simp_tac bool_ss [] >>
             irule (cj 3 fagt_4_17_aux_7) >> qexists_tac `B.V` >>
             asm_simp_tac bool_ss [])
         >> qspecl_then [`C`,`D`,`f'`,`c`] mp_tac fagt_4_17_aux_hs >>
             qspecl_then [`C`,`X`,`k`,`c`] mp_tac fagt_4_17_aux_hs >>
             asm_rewrite_tac[] >> rpt strip_tac >> asm_simp_tac bool_ss [] >>
             irule (cj 3 fagt_4_17_aux_7) >> qexists_tac `C.V` >>
             asm_simp_tac bool_ss []) >>
      qpat_x_assum `is_hmor B X h` (assume_tac o MATCH_MP (cj 2 fagt_4_17_aux_3)) >>
      qpat_x_assum `is_hmor C X k` (assume_tac o MATCH_MP (cj 2 fagt_4_17_aux_3)) >>
      asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> asm_simp_tac bool_ss [])
  >> rpt gen_tac >> strip_tac >>
  `x.fV IN Sets.hom D.V X.V /\ x.fE IN Sets.hom D.E X.E /\
   x'.fV IN Sets.hom D.V X.V /\ x'.fE IN Sets.hom D.E X.E` by
    metis_tac[fagt_4_17_aux_5] >>
  `Sets.comp B.V D.V X.V x.fV g'.fV = Sets.comp B.V D.V X.V x'.fV g'.fV /\
   Sets.comp C.V D.V X.V x.fV f'.fV = Sets.comp C.V D.V X.V x'.fV f'.fV /\
   Sets.comp B.E D.E X.E x.fE g'.fE = Sets.comp B.E D.E X.E x'.fE g'.fE /\
   Sets.comp C.E D.E X.E x.fE f'.fE = Sets.comp C.E D.E X.E x'.fE f'.fE` by
    metis_tac[fagt_4_17_aux_4] >>
  simp[hlr4_6Theory.hmor_component_equality] >> conj_tac
  >- (qspecl_then [`Sets`,`A.V`,`B.V`,`C.V`,`D.V`,`f.fV`,`g.fV`,`f'.fV`,`g'.fV`,
                   `X.V`,`x.fV`,`x'.fV`] mp_tac fagt_2_20_aux_1 >>
      asm_rewrite_tac[fagt_4_17_aux_10, fagt_2_12_c1])
  >> qspecl_then [`Sets`,`A.E`,`B.E`,`C.E`,`D.E`,`f.fE`,`g.fE`,`f'.fE`,`g'.fE`,
                  `X.E`,`x.fE`,`x'.fE`] mp_tac fagt_2_20_aux_1 >>
  asm_rewrite_tac[fagt_4_17_aux_10, fagt_2_12_c1]
QED

(* aux for 4.17: the mediating map of a pushout of sets *)
Theorem fagt_4_17_aux_med:
  !A B C f g D f' g' (kB : 'a -> 'b) kC.
    spo A B C f g D f' g' /\ (!a. a IN A ==> kB (f a) = kC (g a)) ==>
    (!b. b IN B ==> po_med B C D f' g' kC kB (g' b) = kB b) /\
    (!c. c IN C ==> po_med B C D f' g' kC kB (f' c) = kC c)
Proof
  metis_tac[spo_med_INL, spo_med_INR]
QED

(* aux for 4.17: HyperGraphs has pushouts, built on nodes and on edges *)
Theorem fagt_4_17_aux_21:
  !(A : ('e,'v) hgraph) B Cc f g.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    wf_hgraph A /\ wf_hgraph B /\ wf_hgraph Cc /\
    is_hmor A B f /\ is_hmor A Cc g ==>
    ?D f' g'.
      is_pushout HyperGraphs (A,B,Cc,D) (f,g) (f',g') /\
      is_pushout Sets (A.V,B.V,Cc.V,D.V) (f.fV,g.fV) (f'.fV,g'.fV) /\
      is_pushout Sets (A.E,B.E,Cc.E,D.E) (f.fE,g.fE) (f'.fE,g'.fE)
Proof
  rpt strip_tac >>
  `?DV cV bV. spo A.V B.V Cc.V f.fV g.fV DV cV bV` by metis_tac[spo_exists] >>
  `?DE cE bE. spo A.E B.E Cc.E f.fE g.fE DE cE bE` by metis_tac[spo_exists] >>
  imp_res_tac fagt_4_17_aux_5 >>
  `is_pushout Sets (A.V,B.V,Cc.V,DV) (f.fV,g.fV) (cV,bV) /\
   is_pushout Sets (A.E,B.E,Cc.E,DE) (f.fE,g.fE) (cE,bE)` by
    metis_tac[spo_sets_pushout] >>
  `cV IN Sets.hom Cc.V DV /\ bV IN Sets.hom B.V DV /\
   cE IN Sets.hom Cc.E DE /\ bE IN Sets.hom B.E DE` by metis_tac[spo_hom] >>
  `!a. a IN A.V ==> bV (f.fV a) = cV (g.fV a)` by
    (rpt strip_tac >> irule (GSYM spo_comm) >>
     qexistsl_tac [`A.V`,`B.V`,`Cc.V`,`DV`] >> asm_rewrite_tac[] >>
     metis_tac[fagt_4_17_u1_hmor_def]) >>
  `!a. a IN A.E ==> bE (f.fE a) = cE (g.fE a)` by
    (rpt strip_tac >> irule (GSYM spo_comm) >>
     qexistsl_tac [`A.E`,`B.E`,`Cc.E`,`DE`] >> asm_rewrite_tac[] >>
     metis_tac[fagt_4_17_u1_hmor_def]) >>
  `!a. a IN A.E ==>
       MAP bV (B.s (f.fE a)) = MAP cV (Cc.s (g.fE a)) /\
       MAP bV (B.t (f.fE a)) = MAP cV (Cc.t (g.fE a))` by
    (gen_tac >> strip_tac >>
     qspecl_then [`A`,`B`,`f`,`a`] mp_tac fagt_4_17_aux_hs >>
     qspecl_then [`A`,`Cc`,`g`,`a`] mp_tac fagt_4_17_aux_hs >>
     asm_rewrite_tac[] >> rpt strip_tac >> asm_simp_tac bool_ss [] >>
     simp_tac bool_ss [MAP_MAP_o] >> irule MAP_CONG >> simp_tac bool_ss [] >>
     rpt strip_tac >> simp_tac bool_ss [combinTheory.o_THM] >>
     first_x_assum irule >> metis_tac[SUBSET_DEF]) >>
  qspecl_then [`A.E`,`B.E`,`Cc.E`,`f.fE`,`g.fE`,`DE`,`cE`,`bE`,
               `\b. MAP bV (B.s b)`,`\c. MAP cV (Cc.s c)`] mp_tac fagt_4_17_aux_med >>
  qspecl_then [`A.E`,`B.E`,`Cc.E`,`f.fE`,`g.fE`,`DE`,`cE`,`bE`,
               `\b. MAP bV (B.t b)`,`\c. MAP cV (Cc.t c)`] mp_tac fagt_4_17_aux_med >>
  asm_simp_tac bool_ss [] >>
  qabbrev_tac `sD = po_med B.E Cc.E DE cE bE (\c. MAP cV (Cc.s c)) (\b. MAP bV (B.s b))` >>
  qabbrev_tac `tD = po_med B.E Cc.E DE cE bE (\c. MAP cV (Cc.t c)) (\b. MAP bV (B.t b))` >>
  ntac 2 strip_tac >>
  `!z. z IN DE ==> (?b. b IN B.E /\ bE b = z) \/ (?c. c IN Cc.E /\ cE c = z)` by
    (qpat_x_assum `spo A.E _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [spo_def]) >> metis_tac[]) >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  rpt (qpat_x_assum `spo _ _ _ _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `_ IN Sets.hom _ DV`
         (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
  rpt (qpat_x_assum `_ IN Sets.hom _ DE`
         (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
  `!l S. set l SUBSET S ==> (!x. x IN S ==> bV x IN DV) ==> set (MAP bV l) SUBSET DV` by
    (simp[SUBSET_DEF, MEM_MAP] >> metis_tac[]) >>
  `!l S. set l SUBSET S ==> (!x. x IN S ==> cV x IN DV) ==> set (MAP cV l) SUBSET DV` by
    (simp[SUBSET_DEF, MEM_MAP] >> metis_tac[]) >>
  `!b. b IN B.E ==> set (B.s b) SUBSET B.V /\ set (B.t b) SUBSET B.V` by
    metis_tac[fagt_4_17_u1_def] >>
  `!c. c IN Cc.E ==> set (Cc.s c) SUBSET Cc.V /\ set (Cc.t c) SUBSET Cc.V` by
    metis_tac[fagt_4_17_u1_def] >>
  qexistsl_tac [`<| V := DV ; E := DE ; s := sD ; t := tD |>`,
                `<| fV := cV ; fE := cE |>`, `<| fV := bV ; fE := bE |>`] >>
  simp[] >> irule fagt_4_17_aux_20 >> simp[] >>
  simp_tac (srw_ss()) [fagt_4_17_u1_hmor_def, fagt_4_17_u1_def,
                       cj 1 fagt_4_17_aux_3] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
  TRY (res_tac >> asm_rewrite_tac[] >> NO_TAC) >>
  TRY (qpat_x_assum `!z. z IN DE ==> _` drule >> strip_tac >>
       pop_assum (SUBST_ALL_TAC o SYM) >> res_tac >> asm_rewrite_tac[] >>
       res_tac >> NO_TAC) >>
  metis_tac[]
QED
