Theory hlr4_20c

Ancestors hlr4_20b hlr4_20a hlr4_20 hlr4_17b hlr4_17a agraph11_11 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 4.20: ElemNets has pullbacks along morphisms injective on places,
   built on places and on transitions *)
Theorem fagt_4_20_aux_39:
  !(B : ('p,'t) enet) Cc D f g.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    wf_enet B /\ wf_enet Cc /\ wf_enet D /\
    is_enmor Cc D f /\ is_enmor B D g /\
    ((!x y. x IN Cc.places /\ y IN Cc.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) ==>
    ?A f' g'.
      is_pullback ElemNets (A,B,Cc,D) (f,g) (f',g') /\
      is_pullback Sets (A.places,B.places,Cc.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
      is_pullback Sets (A.trans,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)
Proof
  rpt gen_tac >> strip_tac >>
  (`?pv : 'p # 'p -> 'p. pb_inj pv` by metis_tac[pb_exists_p] >>
   `?pe : 't # 't -> 't. pb_inj pe` by metis_tac[pb_exists_p] >>
   imp_res_tac fagt_4_20_aux_21 >>
   qabbrev_tac `PV = pb_set pv Cc.places B.places f.fP g.fP` >>
   qabbrev_tac `PE = pb_set pe Cc.trans B.trans f.fT g.fT` >>
   qabbrev_tac `bV = pb_pr2 pv PV` >> qabbrev_tac `cV = pb_pr1 pv PV` >>
   qabbrev_tac `bE = pb_pr2 pe PE` >> qabbrev_tac `cE = pb_pr1 pe PE` >>
   `is_pullback Sets (PV,B.places,Cc.places,D.places) (f.fP,g.fP) (bV,cV) /\
    is_pullback Sets (PE,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (bE,cE)` by
     (unabbrev_all_tac >> conj_tac >> irule pb_sets_pb >> asm_rewrite_tac[]) >>
   qpat_assum `is_pullback Sets (PV,_,_,_) _ _`
     (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
   qpat_assum `is_pullback Sets (PE,_,_,_) _ _`
     (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
   `bV IN Sets.hom PV B.places /\ cV IN Sets.hom PV Cc.places /\
    bE IN Sets.hom PE B.trans /\ cE IN Sets.hom PE Cc.trans` by fs[fagt_2_22_def] >>
   qabbrev_tac `sA = \e. {p | p IN PV /\ bV p IN B.pre (bE e) /\ cV p IN Cc.pre (cE e)}` >>
   qabbrev_tac `tA = \e. {p | p IN PV /\ bV p IN B.post (bE e) /\ cV p IN Cc.post (cE e)}` >>
   `!e. e IN PE ==>
        IMAGE bV (sA e) = B.pre (bE e) /\ IMAGE cV (sA e) = Cc.pre (cE e) /\
        IMAGE bV (tA e) = B.post (bE e) /\ IMAGE cV (tA e) = Cc.post (cE e)` by
     (gen_tac >> strip_tac >> simp_tac bool_ss [Abbr `sA`, Abbr `tA`] >>
      irule fagt_4_20_aux_38 >>
      `bE e IN B.trans /\ cE e IN Cc.trans /\ g.fT (bE e) = f.fT (cE e)` by
        (qpat_x_assum `!a. a IN PE ==> _` drule >> strip_tac >>
         asm_rewrite_tac[]) >>
      asm_rewrite_tac[] >> qexistsl_tac [`D`,`f`,`g`] >> asm_rewrite_tac[]) >>
   `!e. sA e SUBSET PV /\ tA e SUBSET PV` by
     simp[Abbr `sA`, Abbr `tA`, SUBSET_DEF] >>
   qexistsl_tac [`<| places := PV ; trans := PE ; pre := sA ; post := tA |>`,
                 `<| fP := bV ; fT := bE |>`, `<| fP := cV ; fT := cE |>`] >>
   simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >>
   irule fagt_4_20_aux_29 >>
   simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >>
   rpt (qpat_x_assum `_ IN Sets.hom _ _`
          (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
   rpt (qpat_x_assum `Abbrev _` kall_tac) >>
   rpt (qpat_x_assum `is_pullback _ _ _ _` kall_tac) >>
   simp_tac (srw_ss()) [fagt_4_20_u1_enmor_def, fagt_4_20_u1_def,
                        cj 1 fagt_4_20_aux_2] >>
   rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
   TRY (asm_rewrite_tac[] >> NO_TAC) >>
   TRY (qpat_x_assum `!e. e IN PE ==> IMAGE _ _ = _ /\ _` drule >>
        strip_tac >> asm_rewrite_tac[] >> NO_TAC) >>
   TRY (qpat_x_assum `!a. a IN PV ==> _ /\ _ /\ g.fP _ = _` drule >>
        strip_tac >> asm_rewrite_tac[] >> NO_TAC) >>
   qpat_x_assum `!a. a IN PE ==> _ /\ _ /\ g.fT _ = _` drule >>
   strip_tac >> asm_rewrite_tac[])
QED

(* aux for 4.20: a pullback in ElemNets along a morphism injective on places
   is one on places and on transitions *)
Theorem fagt_4_20_aux_40:
  !(A : ('p,'t) enet) B C D f g f' g'.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pullback ElemNets (A,B,C,D) (f,g) (f',g') /\
    ((!x y. x IN C.places /\ y IN C.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) ==>
    is_pullback Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pullback Sets (A.trans,B.trans,C.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)
Proof
  rpt gen_tac >> strip_tac >>
  (`wf_enet B /\ wf_enet C /\ wf_enet D /\ is_enmor C D f /\ is_enmor B D g` by
     fs[fagt_2_22_def, fagt_4_20_aux_1] >>
   qspecl_then [`B`,`C`,`D`,`f`,`g`] mp_tac fagt_4_20_aux_39 >>
   impl_tac >- asm_rewrite_tac[] >>
   disch_then (qx_choosel_then [`P`,`p1`,`p2`] strip_assume_tac) >>
   qspecl_then [`ElemNets`,`P`,`A`,`B`,`C`,`D`,`f`,`g`,`p1`,`p2`,`f'`,`g'`]
     mp_tac (cj 1 fagt_2_27) >>
   asm_rewrite_tac[fagt_4_20_aux_cat] >> strip_tac >>
   imp_res_tac fagt_4_20_aux_36 >>
   `f'.fP = Sets.comp A.places P.places B.places p1.fP d.fP /\
    g'.fP = Sets.comp A.places P.places C.places p2.fP d.fP /\
    f'.fT = Sets.comp A.trans P.trans B.trans p1.fT d.fT /\
    g'.fT = Sets.comp A.trans P.trans C.trans p2.fT d.fT` by
     metis_tac[fagt_4_20_aux_20, fagt_4_20_aux_1] >>
   asm_rewrite_tac[] >> conj_tac >> irule fagt_4_15_c4_aux_pbiso >>
   asm_rewrite_tac[fagt_2_12_c1])
QED
