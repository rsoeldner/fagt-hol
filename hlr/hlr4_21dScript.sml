Theory hlr4_21d

Ancestors hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 4.21: matching multisets lift to a pullback of sets along an
   injective map (Lem A.40) *)
Theorem fagt_4_21_aux_28:
  !(A : 'a set) B C D f g f' g' wB wC.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') /\
    ((!x y. x IN C /\ y IN C /\ f x = f y ==> x = y) \/
     (!x y. x IN B /\ y IN B /\ g x = g y ==> x = y)) /\
    fcm_multiset B wB /\ fcm_multiset C wC /\ ms_push B g wB = ms_push C f wC ==>
    ?w. fcm_multiset A w /\ ms_push A f' w = wB /\ ms_push A g' w = wC
Proof
  `!(A : 'a set) B C D f g f' g' wB wC.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') /\
    (!x y. x IN B /\ y IN B /\ g x = g y ==> x = y) /\
    fcm_multiset B wB /\ fcm_multiset C wC /\ ms_push B g wB = ms_push C f wC ==>
    ?w. fcm_multiset A w /\ ms_push A f' w = wB /\ ms_push A g' w = wC` by
    (rpt strip_tac >> drule fagt_A_40_aux_pbf >> strip_tac >>
     drule fagt_4_17_aux_11 >> strip_tac >>
     `INJ g B D` by (simp[INJ_DEF] >> metis_tac[]) >>
     `INJ g' A C` by (simp[INJ_DEF] >> metis_tac[]) >>
     qexists_tac `\a. if a IN A then wC (g' a) else 0` >>
     qspecl_then [`A`,`B`,`C`,`D`,`f'`,`g`,`f`,`g'`,`wB`,`wC`] mp_tac
       (Q.GENL [`A`,`B`,`C`,`D`,`f1`,`g1`,`g2`,`f2`,`hb`,`kc`] fagt_A_40_aux_med) >>
     metis_tac[fagt_4_21_u1_aux_1]) >>
  rpt strip_tac
  >- (`is_pullback Sets (A,C,B,D) (g,f) (g',f')` by
        (irule fagt_4_26_c1_aux_1 >> first_assum ACCEPT_TAC) >>
      first_x_assum (qspecl_then [`A`,`C`,`B`,`D`,`g`,`f`,`g'`,`f'`,`wC`,`wB`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      qexists_tac `w` >> asm_rewrite_tac[])
  >> first_x_assum irule >> asm_rewrite_tac[] >>
  qexistsl_tac [`B`,`C`,`D`,`f`,`g`] >> asm_rewrite_tac[]
QED

(* aux for 4.21: pre and post domains of the pullback net *)
Theorem fagt_4_21_aux_38:
  !(B : ('p,'t) ptnet) (Cc : ('p,'t) ptnet) (D : ('p,'t) ptnet)
     (f : ('p,'p,'t,'t) ptmor) (g : ('p,'p,'t,'t) ptmor) b c (PV : 'p set)
     (bV : 'p -> 'p) (cV : 'p -> 'p).
    wf_ptnet B /\ wf_ptnet Cc /\ is_ptmor Cc D f /\ is_ptmor B D g /\
    b IN B.trans /\ c IN Cc.trans /\ g.fT b = f.fT c /\
    is_pullback Sets (PV,B.places,Cc.places,D.places) (f.fP,g.fP) (bV,cV) /\
    ((!x y. x IN Cc.places /\ y IN Cc.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) ==>
    (?w. fcm_multiset PV w /\ ms_push PV bV w = B.pre b /\
         ms_push PV cV w = Cc.pre c) /\
    (?w. fcm_multiset PV w /\ ms_push PV bV w = B.post b /\
         ms_push PV cV w = Cc.post c)
Proof
  rpt gen_tac >> strip_tac >>
  (qspecl_then [`B`,`D`,`g`,`b`] mp_tac fagt_4_21_aux_26 >>
   qspecl_then [`Cc`,`D`,`f`,`c`] mp_tac fagt_4_21_aux_26 >>
   asm_rewrite_tac[] >> ntac 2 strip_tac >> conj_tac
   >- (qspecl_then [`PV`,`B.places`,`Cc.places`,`D.places`,`f.fP`,`g.fP`,`bV`,
                    `cV`,`B.pre b`,`Cc.pre c`] mp_tac fagt_4_21_aux_28 >>
       disch_then irule >> asm_rewrite_tac[] >> metis_tac[])
   >> qspecl_then [`PV`,`B.places`,`Cc.places`,`D.places`,`f.fP`,`g.fP`,`bV`,
                   `cV`,`B.post b`,`Cc.post c`] mp_tac fagt_4_21_aux_28 >>
   disch_then irule >> asm_rewrite_tac[] >> metis_tac[])
QED

(* aux for 4.21: PTNets has pullbacks along morphisms injective on places,
   built on places and on transitions *)
Theorem fagt_4_21_aux_39:
  !(B : ('p,'t) ptnet) Cc D f g.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    wf_ptnet B /\ wf_ptnet Cc /\ wf_ptnet D /\
    is_ptmor Cc D f /\ is_ptmor B D g /\
    ((!x y. x IN Cc.places /\ y IN Cc.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) ==>
    ?A f' g'.
      is_pullback PTNets (A,B,Cc,D) (f,g) (f',g') /\
      is_pullback Sets (A.places,B.places,Cc.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
      is_pullback Sets (A.trans,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)
Proof
  rpt gen_tac >> strip_tac >>
  (`?pv : 'p # 'p -> 'p. pb_inj pv` by metis_tac[pb_exists_p] >>
   `?pe : 't # 't -> 't. pb_inj pe` by metis_tac[pb_exists_p] >>
   imp_res_tac fagt_4_21_aux_21 >>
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
   `!e. ?sw tw. e IN PE ==>
        fcm_multiset PV sw /\ fcm_multiset PV tw /\
        ms_push PV bV sw = B.pre (bE e) /\ ms_push PV cV sw = Cc.pre (cE e) /\
        ms_push PV bV tw = B.post (bE e) /\ ms_push PV cV tw = Cc.post (cE e)` by
     (gen_tac >> Cases_on `e IN PE` >> asm_rewrite_tac[] >>
      `bE e IN B.trans /\ cE e IN Cc.trans /\ g.fT (bE e) = f.fT (cE e)` by
        (qpat_x_assum `!a. a IN PE ==> _` drule >> strip_tac >>
         asm_rewrite_tac[]) >>
      qspecl_then [`B`,`Cc`,`D`,`f`,`g`,`bE e`,`cE e`,`PV`,`bV`,`cV`] mp_tac
        fagt_4_21_aux_38 >>
      (impl_tac >- asm_rewrite_tac[]) >> metis_tac[]) >>
   qpat_x_assum `!e. ?sw tw. _`
     (qx_choosel_then [`sw`,`tw`] assume_tac o SIMP_RULE bool_ss [SKOLEM_THM]) >>
   qexistsl_tac [`<| places := PV ; trans := PE ; pre := sw ; post := tw |>`,
                 `<| fP := bV ; fT := bE |>`, `<| fP := cV ; fT := cE |>`] >>
   simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >>
   irule fagt_4_21_aux_29 >>
   simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >>
   rpt (qpat_x_assum `_ IN Sets.hom _ _`
          (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
   rpt (qpat_x_assum `Abbrev _` kall_tac) >>
   rpt (qpat_x_assum `is_pullback _ _ _ _` kall_tac) >>
   simp_tac (srw_ss()) [fagt_4_21_u1_ptmor_def, fagt_4_21_u1_def,
                        cj 1 fagt_4_21_aux_52] >>
   rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
   TRY (asm_rewrite_tac[] >> NO_TAC) >>
   TRY (qpat_x_assum `!e. e IN PE ==> fcm_multiset _ _ /\ _` drule >>
        strip_tac >> asm_rewrite_tac[] >> NO_TAC) >>
   TRY (qpat_x_assum `!a. a IN PV ==> _ /\ _ /\ g.fP _ = _` drule >>
        strip_tac >> asm_rewrite_tac[] >> NO_TAC) >>
   qpat_x_assum `!a. a IN PE ==> _ /\ _ /\ g.fT _ = _` drule >>
   strip_tac >> asm_rewrite_tac[])
QED

(* aux for 4.21: a pullback in PTNets along a morphism injective on places
   is one on places and on transitions *)
Theorem fagt_4_21_aux_40:
  !(A : ('p,'t) ptnet) B C D f g f' g'.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pullback PTNets (A,B,C,D) (f,g) (f',g') /\
    ((!x y. x IN C.places /\ y IN C.places /\ f.fP x = f.fP y ==> x = y) \/
     (!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y)) ==>
    is_pullback Sets (A.places,B.places,C.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
    is_pullback Sets (A.trans,B.trans,C.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)
Proof
  rpt gen_tac >> strip_tac >>
  (`wf_ptnet B /\ wf_ptnet C /\ wf_ptnet D /\ is_ptmor C D f /\ is_ptmor B D g` by
     fs[fagt_2_22_def, fagt_4_21_aux_51] >>
   qspecl_then [`B`,`C`,`D`,`f`,`g`] mp_tac fagt_4_21_aux_39 >>
   impl_tac >- asm_rewrite_tac[] >>
   disch_then (qx_choosel_then [`P`,`p1`,`p2`] strip_assume_tac) >>
   qspecl_then [`PTNets`,`P`,`A`,`B`,`C`,`D`,`f`,`g`,`p1`,`p2`,`f'`,`g'`]
     mp_tac (cj 1 fagt_2_27) >>
   asm_rewrite_tac[fagt_4_21_aux_cat] >> strip_tac >>
   imp_res_tac fagt_4_21_aux_36 >>
   `f'.fP = Sets.comp A.places P.places B.places p1.fP d.fP /\
    g'.fP = Sets.comp A.places P.places C.places p2.fP d.fP /\
    f'.fT = Sets.comp A.trans P.trans B.trans p1.fT d.fT /\
    g'.fT = Sets.comp A.trans P.trans C.trans p2.fT d.fT` by
     metis_tac[fagt_4_21_aux_20, fagt_4_21_aux_51] >>
   asm_rewrite_tac[] >> conj_tac >> irule fagt_4_15_c4_aux_pbiso >>
   asm_rewrite_tac[fagt_2_12_c1])
QED
