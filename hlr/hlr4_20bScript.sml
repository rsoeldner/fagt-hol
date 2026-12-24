Theory hlr4_20b

Ancestors hlr4_20a hlr4_20 hlr4_17b hlr4_17a agraph11_11 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 4.20: images under two equal composites *)
Theorem fagt_4_20_aux_33:
  !S (X : 'x set) (p : 'a -> 'b) (q : 'x -> 'a) (p' : 'c -> 'b) q'.
    S SUBSET X /\ (!v. v IN X ==> p (q v) = p' (q' v)) ==>
    IMAGE p (IMAGE q S) = IMAGE p' (IMAGE q' S)
Proof
  rw[EXTENSION, SUBSET_DEF] >> metis_tac[]
QED

(* aux for 4.20: the image of a subset lies in the codomain *)
Theorem fagt_4_20_aux_34:
  !S (X : 'x set) (p : 'x -> 'a) Y.
    S SUBSET X /\ (!v. v IN X ==> p v IN Y) ==> IMAGE p S SUBSET Y
Proof
  rw[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 4.20: a square of nets that is a pushout on places and on transitions *)
Theorem fagt_4_20_aux_30:
  !(A : ('p,'t) enet) B C D f g f' g'.
    INFINITE univ(:'t) /\
    wf_enet A /\ wf_enet B /\ wf_enet C /\ wf_enet D /\
    is_enmor A B f /\ is_enmor A C g /\ is_enmor C D f' /\ is_enmor B D g' /\
    enmor_comp A f' g = enmor_comp A g' f /\
    is_pushout Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pushout Sets (A.trans,B.trans,C.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT) ==>
    is_pushout ElemNets (A,B,C,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  asm_simp_tac bool_ss [fagt_2_16_def, fagt_4_20_aux_1] >>
  rpt gen_tac >> strip_tac >>
  imp_res_tac fagt_4_20_aux_21 >>
  `Sets.comp A.places C.places X.places k.fP g.fP =
   Sets.comp A.places B.places X.places h.fP f.fP /\
   Sets.comp A.trans C.trans X.trans k.fT g.fT =
   Sets.comp A.trans B.trans X.trans h.fT f.fT` by
    (qpat_x_assum `enmor_comp A k g = enmor_comp A h f` mp_tac >>
     rewrite_tac[cj 1 fagt_4_20_aux_2, cj 1 fagt_4_17_aux_2] >>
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
    (rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = (_ : ('p,'p,'t,'t) enmor).fP`
            (SUBST1_TAC o SYM)) >>
     rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = (_ : ('p,'p,'t,'t) enmor).fT`
            (SUBST1_TAC o SYM)) >>
     simp[Sets_def]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fP := xV ; fT := xE |>` >>
      `is_enmor D X <| fP := xV ; fT := xE |>` by
        (qspecl_then [`A.trans`,`B.trans`,`C.trans`,`D.trans`,`f.fT`,`g.fT`,
                      `f'.fT`,`g'.fT`] mp_tac fagt_4_17_aux_19 >>
         asm_rewrite_tac[] >> strip_tac >>
         rpt (qpat_x_assum `_ IN Sets.hom D.places X.places`
                (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
         rpt (qpat_x_assum `_ IN Sets.hom D.trans X.trans`
                (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
         simp_tac (srw_ss()) [fagt_4_20_u1_enmor_def] >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
         qpat_x_assum `!z. z IN D.trans ==> _ \/ _` (qspec_then `tr` mp_tac) >>
         asm_rewrite_tac[] >> strip_tac >>
         pop_assum (SUBST_ALL_TAC o SYM)
         >- (qspecl_then [`B`,`D`,`g'`,`b`] mp_tac fagt_4_20_aux_26 >>
             qspecl_then [`B`,`X`,`h`,`b`] mp_tac fagt_4_20_aux_26 >>
             asm_rewrite_tac[] >> rpt strip_tac >>
             `xE (g'.fT b) = h.fT b` by res_tac >> asm_rewrite_tac[] >>
             irule fagt_4_20_aux_25 >> qexists_tac `B.places` >>
             asm_rewrite_tac[])
         >- (qspecl_then [`C`,`D`,`f'`,`c`] mp_tac fagt_4_20_aux_26 >>
             qspecl_then [`C`,`X`,`k`,`c`] mp_tac fagt_4_20_aux_26 >>
             asm_rewrite_tac[] >> rpt strip_tac >>
             `xE (f'.fT c) = k.fT c` by res_tac >> asm_rewrite_tac[] >>
             irule fagt_4_20_aux_25 >> qexists_tac `C.places` >>
             asm_rewrite_tac[])
         >- (qspecl_then [`B`,`D`,`g'`,`b`] mp_tac fagt_4_20_aux_26 >>
             qspecl_then [`B`,`X`,`h`,`b`] mp_tac fagt_4_20_aux_26 >>
             asm_rewrite_tac[] >> rpt strip_tac >>
             `xE (g'.fT b) = h.fT b` by res_tac >> asm_rewrite_tac[] >>
             irule fagt_4_20_aux_25 >> qexists_tac `B.places` >>
             asm_rewrite_tac[])
         >> qspecl_then [`C`,`D`,`f'`,`c`] mp_tac fagt_4_20_aux_26 >>
         qspecl_then [`C`,`X`,`k`,`c`] mp_tac fagt_4_20_aux_26 >>
         asm_rewrite_tac[] >> rpt strip_tac >>
         `xE (f'.fT c) = k.fT c` by res_tac >> asm_rewrite_tac[] >>
         irule fagt_4_20_aux_25 >> qexists_tac `C.places` >>
         asm_rewrite_tac[]) >>
      qpat_x_assum `is_enmor B X h` (assume_tac o MATCH_MP (cj 2 fagt_4_20_aux_2)) >>
      qpat_x_assum `is_enmor C X k` (assume_tac o MATCH_MP (cj 2 fagt_4_20_aux_2)) >>
      asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
      rpt conj_tac >> first_assum ACCEPT_TAC)
  >> rpt gen_tac >> strip_tac >>
  `x.fP IN Sets.hom D.places X.places /\ x.fT IN Sets.hom D.trans X.trans /\
   x'.fP IN Sets.hom D.places X.places /\ x'.fT IN Sets.hom D.trans X.trans` by
    metis_tac[fagt_4_20_aux_21] >>
  `Sets.comp B.places D.places X.places x.fP g'.fP =
   Sets.comp B.places D.places X.places x'.fP g'.fP /\
   Sets.comp C.places D.places X.places x.fP f'.fP =
   Sets.comp C.places D.places X.places x'.fP f'.fP /\
   Sets.comp B.trans D.trans X.trans x.fT g'.fT =
   Sets.comp B.trans D.trans X.trans x'.fT g'.fT /\
   Sets.comp C.trans D.trans X.trans x.fT f'.fT =
   Sets.comp C.trans D.trans X.trans x'.fT f'.fT` by
    (rewrite_tac[GSYM fagt_4_20_aux_20] >> asm_rewrite_tac[]) >>
  simp[fetch "hlr4_6" "enmor_component_equality"] >> conj_tac
  >- (qspecl_then [`Sets`,`A.places`,`B.places`,`C.places`,`D.places`,`f.fP`,
                   `g.fP`,`f'.fP`,`g'.fP`,`X.places`,`x.fP`,`x'.fP`]
        mp_tac fagt_2_20_aux_1 >>
      asm_rewrite_tac[fagt_4_17_aux_10, fagt_2_12_c1])
  >> qspecl_then [`Sets`,`A.trans`,`B.trans`,`C.trans`,`D.trans`,`f.fT`,
                  `g.fT`,`f'.fT`,`g'.fT`,`X.trans`,`x.fT`,`x'.fT`]
       mp_tac fagt_2_20_aux_1 >>
  asm_rewrite_tac[fagt_4_17_aux_10, fagt_2_12_c1]
QED

(* aux for 4.20: ElemNets has pushouts, built on places and on transitions *)
Theorem fagt_4_20_aux_35:
  !(A : ('p,'t) enet) B Cc f g.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    wf_enet A /\ wf_enet B /\ wf_enet Cc /\
    is_enmor A B f /\ is_enmor A Cc g ==>
    ?D f' g'.
      is_pushout ElemNets (A,B,Cc,D) (f,g) (f',g') /\
      is_pushout Sets (A.places,B.places,Cc.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
      is_pushout Sets (A.trans,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)
Proof
  rpt strip_tac >>
  `?DV cV bV. spo A.places B.places Cc.places f.fP g.fP DV cV bV` by
    metis_tac[spo_exists] >>
  `?DE cE bE. spo A.trans B.trans Cc.trans f.fT g.fT DE cE bE` by
    metis_tac[spo_exists] >>
  imp_res_tac fagt_4_20_aux_21 >>
  `is_pushout Sets (A.places,B.places,Cc.places,DV) (f.fP,g.fP) (cV,bV) /\
   is_pushout Sets (A.trans,B.trans,Cc.trans,DE) (f.fT,g.fT) (cE,bE)` by
    metis_tac[spo_sets_pushout] >>
  `cV IN Sets.hom Cc.places DV /\ bV IN Sets.hom B.places DV /\
   cE IN Sets.hom Cc.trans DE /\ bE IN Sets.hom B.trans DE` by metis_tac[spo_hom] >>
  `!a. a IN A.places ==> bV (f.fP a) = cV (g.fP a)` by
    (rpt strip_tac >> irule (GSYM spo_comm) >>
     qexistsl_tac [`A.places`,`B.places`,`Cc.places`,`DV`] >> asm_rewrite_tac[] >>
     metis_tac[fagt_4_20_u1_enmor_def]) >>
  `!a. a IN A.trans ==> bE (f.fT a) = cE (g.fT a)` by
    (rpt strip_tac >> irule (GSYM spo_comm) >>
     qexistsl_tac [`A.trans`,`B.trans`,`Cc.trans`,`DE`] >> asm_rewrite_tac[] >>
     metis_tac[fagt_4_20_u1_enmor_def]) >>
  `!a. a IN A.trans ==>
       IMAGE bV (B.pre (f.fT a)) = IMAGE cV (Cc.pre (g.fT a)) /\
       IMAGE bV (B.post (f.fT a)) = IMAGE cV (Cc.post (g.fT a))` by
    (gen_tac >> strip_tac >>
     qspecl_then [`A`,`B`,`f`,`a`] mp_tac fagt_4_20_aux_26 >>
     qspecl_then [`A`,`Cc`,`g`,`a`] mp_tac fagt_4_20_aux_26 >>
     asm_rewrite_tac[] >> rpt strip_tac >> asm_rewrite_tac[] >>
     irule fagt_4_20_aux_33 >> qexists_tac `A.places` >> asm_rewrite_tac[]) >>
  qspecl_then [`A.trans`,`B.trans`,`Cc.trans`,`f.fT`,`g.fT`,`DE`,`cE`,`bE`,
               `\b. IMAGE bV (B.pre b)`,`\c. IMAGE cV (Cc.pre c)`]
    mp_tac fagt_4_17_aux_med >>
  qspecl_then [`A.trans`,`B.trans`,`Cc.trans`,`f.fT`,`g.fT`,`DE`,`cE`,`bE`,
               `\b. IMAGE bV (B.post b)`,`\c. IMAGE cV (Cc.post c)`]
    mp_tac fagt_4_17_aux_med >>
  asm_simp_tac bool_ss [] >>
  qabbrev_tac `sD = po_med B.trans Cc.trans DE cE bE
                      (\c. IMAGE cV (Cc.pre c)) (\b. IMAGE bV (B.pre b))` >>
  qabbrev_tac `tD = po_med B.trans Cc.trans DE cE bE
                      (\c. IMAGE cV (Cc.post c)) (\b. IMAGE bV (B.post b))` >>
  ntac 2 strip_tac >>
  `!z. z IN DE ==> (?b. b IN B.trans /\ bE b = z) \/ (?c. c IN Cc.trans /\ cE c = z)` by
    (qpat_x_assum `spo A.trans _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [spo_def]) >> metis_tac[]) >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  rpt (qpat_x_assum `spo _ _ _ _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `_ IN Sets.hom _ DV`
         (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
  rpt (qpat_x_assum `_ IN Sets.hom _ DE`
         (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
  `!b. b IN B.trans ==> B.pre b SUBSET B.places /\ B.post b SUBSET B.places` by
    metis_tac[fagt_4_20_u1_def] >>
  `!c. c IN Cc.trans ==> Cc.pre c SUBSET Cc.places /\ Cc.post c SUBSET Cc.places` by
    metis_tac[fagt_4_20_u1_def] >>
  `!b. b IN B.trans ==> IMAGE bV (B.pre b) SUBSET DV /\ IMAGE bV (B.post b) SUBSET DV` by
    (rpt strip_tac >> irule fagt_4_20_aux_34 >> qexists_tac `B.places` >>
     asm_simp_tac bool_ss []) >>
  `!c. c IN Cc.trans ==> IMAGE cV (Cc.pre c) SUBSET DV /\ IMAGE cV (Cc.post c) SUBSET DV` by
    (rpt strip_tac >> irule fagt_4_20_aux_34 >> qexists_tac `Cc.places` >>
     asm_simp_tac bool_ss []) >>
  `!z. z IN DE ==> sD z SUBSET DV /\ tD z SUBSET DV` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!z. z IN DE ==> _ \/ _` drule >> strip_tac >>
     pop_assum (SUBST_ALL_TAC o SYM) >> asm_simp_tac bool_ss []) >>
  qexistsl_tac [`<| places := DV ; trans := DE ; pre := sD ; post := tD |>`,
                `<| fP := cV ; fT := cE |>`, `<| fP := bV ; fT := bE |>`] >>
  simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >>
  irule fagt_4_20_aux_30 >> asm_rewrite_tac[] >>
  simp_tac (srw_ss()) [fagt_4_20_u1_enmor_def, fagt_4_20_u1_def,
                       cj 1 fagt_4_20_aux_2] >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.20: the components of an isomorphism of nets *)
Theorem fagt_4_20_aux_36:
  !(A : ('p,'t) enet) P d.
    iso ElemNets A P d ==>
    iso Sets A.places P.places d.fP /\ iso Sets A.trans P.trans d.fT
Proof
  rw[fagt_A_9_def, fagt_4_20_aux_1, fagt_4_17_aux_10] >> fs[ElemNets_def] >>
  imp_res_tac fagt_4_20_aux_21 >> asm_rewrite_tac[]
  >- (qexists_tac `j.fP` >> asm_rewrite_tac[] >> metis_tac[fagt_4_20_aux_20])
  >> qexists_tac `j.fT` >> asm_rewrite_tac[] >> metis_tac[fagt_4_20_aux_20]
QED

(* aux for 4.20: a pushout in ElemNets is one on places and on transitions *)
Theorem fagt_4_20_aux_37:
  !(A : ('p,'t) enet) B Cc D f g f' g'.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pushout ElemNets (A,B,Cc,D) (f,g) (f',g') ==>
    is_pushout Sets (A.places,B.places,Cc.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pushout Sets (A.trans,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_enet A /\ wf_enet B /\ wf_enet Cc /\ is_enmor A B f /\ is_enmor A Cc g` by
    fs[fagt_2_16_def, fagt_4_20_aux_1] >>
  qspecl_then [`A`,`B`,`Cc`,`f`,`g`] mp_tac fagt_4_20_aux_35 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`P`,`p1`,`p2`] strip_assume_tac) >>
  qspecl_then [`ElemNets`,`A`,`B`,`Cc`,`P`,`D`,`f`,`g`,`p1`,`p2`,`f'`,`g'`]
    mp_tac (cj 1 fagt_A_18_c1) >>
  asm_rewrite_tac[fagt_4_20_aux_cat] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
  qpat_x_assum `!x x'. _` kall_tac >>
  imp_res_tac fagt_4_20_aux_36 >>
  `f'.fP = Sets.comp Cc.places P.places D.places x.fP p1.fP /\
   g'.fP = Sets.comp B.places P.places D.places x.fP p2.fP /\
   f'.fT = Sets.comp Cc.trans P.trans D.trans x.fT p1.fT /\
   g'.fT = Sets.comp B.trans P.trans D.trans x.fT p2.fT` by
    metis_tac[fagt_4_20_aux_20, fagt_4_20_aux_1] >>
  asm_rewrite_tac[] >> conj_tac >> irule (cj 2 fagt_A_18_c1) >>
  asm_rewrite_tac[fagt_2_12_c1]
QED

(* aux for 4.20: pre and post domains of the pullback net *)
Theorem fagt_4_20_aux_38:
  !(B : ('p,'t) enet) (Cc : ('p,'t) enet) (D : ('p,'t) enet)
     (f : ('p,'p,'t,'t) enmor) (g : ('p,'p,'t,'t) enmor) b c (PV : 'p set)
     (bV : 'p -> 'p) (cV : 'p -> 'p).
    wf_enet B /\ wf_enet Cc /\ is_enmor Cc D f /\ is_enmor B D g /\
    b IN B.trans /\ c IN Cc.trans /\ g.fT b = f.fT c /\
    (!x y. x IN B.places /\ y IN Cc.places /\ g.fP x = f.fP y ==>
           ?a. a IN PV /\ bV a = x /\ cV a = y) ==>
    IMAGE bV {p | p IN PV /\ bV p IN B.pre b /\ cV p IN Cc.pre c} = B.pre b /\
    IMAGE cV {p | p IN PV /\ bV p IN B.pre b /\ cV p IN Cc.pre c} = Cc.pre c /\
    IMAGE bV {p | p IN PV /\ bV p IN B.post b /\ cV p IN Cc.post c} = B.post b /\
    IMAGE cV {p | p IN PV /\ bV p IN B.post b /\ cV p IN Cc.post c} = Cc.post c
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`B`,`D`,`g`,`b`] mp_tac fagt_4_20_aux_26 >>
  qspecl_then [`Cc`,`D`,`f`,`c`] mp_tac fagt_4_20_aux_26 >>
  asm_rewrite_tac[] >> ntac 2 strip_tac >>
  `IMAGE g.fP (B.pre b) = IMAGE f.fP (Cc.pre c) /\
   IMAGE g.fP (B.post b) = IMAGE f.fP (Cc.post c)` by metis_tac[] >>
  qspecl_then [`PV`,`B.places`,`Cc.places`,`f.fP`,`g.fP`,`bV`,`cV`,
               `B.pre b`,`Cc.pre c`] mp_tac fagt_4_20_aux_28 >>
  qspecl_then [`PV`,`B.places`,`Cc.places`,`f.fP`,`g.fP`,`bV`,`cV`,
               `B.post b`,`Cc.post c`] mp_tac fagt_4_20_aux_28 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
