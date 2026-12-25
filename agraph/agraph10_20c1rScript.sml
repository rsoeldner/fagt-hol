Theory agraph10_20c1r

Ancestors agraph9_11 agraph9_9 agraph9_8 agraph9_7 agraph9_2 agraph9_1 agraph8_16 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c8 catA_1b catA_1 pred_set

(* aux for 10.20-c1: the context object of a match m, G without the deleted items, typed as in G *)
Definition c1020_D_def:
  c1020_D (SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad GL GK G tG l m =
    (ctx_ag (GK,Ad) (GL,Ad) G l m,
     (AGraphs SIG Sd).comp (ctx_ag (GK,Ad) (GL,Ad) G l m) G (TG, final_alg_on zc SIG)
       tG (ctx_f_ag (ctx_ag (GK,Ad) (GL,Ad) G l m)))
End

(* aux for 10.20-c1: (X,tX) with legs f', g' is the componentwise gluing of the context of m and R along K *)
Definition c1020_nf_def:
  c1020_nf (SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad GL GK GR tR
           l r G tG m X tX f' g' <=>
    apo (GK,Ad) (GR,Ad) (ctx_ag (GK,Ad) (GL,Ad) G l m) r (ctx_k_ag (GK,Ad) l m) X f' g' /\
    tX IN (AGraphs SIG Sd).hom X (TG, final_alg_on zc SIG) /\
    (AGraphs SIG Sd).comp (GR,Ad) X (TG, final_alg_on zc SIG) tX g' = tR /\
    (AGraphs SIG Sd).comp (ctx_ag (GK,Ad) (GL,Ad) G l m) X (TG, final_alg_on zc SIG) tX f' =
      SND (c1020_D SIG Sd zc TG Ad GL GK G tG l m)
End

(* aux for 10.20-c1: pushout (1) of the context, and the hypotheses of Fact 8.12 for pushout (2) *)
Theorem fagt_10_20_c1_aux_rctx:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
     GL tL GK tK GR tR l r G tG m D tD.
    is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r /\
    (((GL,Ad),tL),(m,(G,tG))) IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Ad),tL) (G,tG) /\
    gluing_condition_AGraphs SIG Sd (GL,Ad) (GK,Ad) (GR,Ad) G l r m /\
    c1020_D SIG Sd zc TG Ad GL GK G tG l m = (D,tD) ==>
    D = ctx_ag (GK,Ad) (GL,Ad) G l m /\
    is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GR,Ad) tR r /\
    is_typed_attr_gmor SIG Sd zc TG (GK,Ad) tK D tD (ctx_k_ag (GK,Ad) l m) /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GL,Ad),tL),(D,tD),(G,tG))
      ((((GK,Ad),tK),(l,((GL,Ad),tL))), (((GK,Ad),tK),(ctx_k_ag (GK,Ad) l m,(D,tD))))
      (((D,tD),(ctx_f_ag D,(G,tG))), (((GL,Ad),tL),(m,(G,tG))))
Proof
  rpt gen_tac >> strip_tac >>
  `is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GL,Ad) tL l /\
   is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GR,Ad) tR r` by fs[fagt_9_1_def] >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `is_typed_attr_gmor SIG Sd zc TG (GL,Ad) tL G tG m` by
    (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd zc TG).hom _ _` mp_tac >>
     simp[fagt_4_11_c8_aux_hom]) >>
  qpat_x_assum `c1020_D _ _ _ _ _ _ _ _ _ _ _ = _`
    (strip_assume_tac o GSYM o REWRITE_RULE [c1020_D_def, pairTheory.PAIR_EQ]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,Ad)`,`tK`,`(GL,Ad)`,`tL`,`(GR,Ad)`,`G`,`tG`,
               `l`,`r`,`m`,`D`,`tD`] mp_tac fagt_9_9_aux_7 >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac[]) >>
  strip_tac >>
  `(((GK,Ad),tK),(ctx_k_ag (GK,Ad) l m,(D,tD))) IN
     (AGraphs_ATG SIG Sd zc TG).hom ((GK,Ad),tK) (D,tD)` by
    (qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `_ IN (AGraphs_ATG _ _ _ _).hom _ (D,tD)`
    (strip_assume_tac o
     REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz, pairTheory.PAIR_EQ])) >>
  BasicProvers.VAR_EQ_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 10.20-c1: every normal form is the result of a direct transformation with match m, with the context as D *)
Theorem fagt_10_20_c1_aux_rstep:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
     GL tL GK tK GR tR l r G tG m X tX f' g'.
    is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r /\
    (((GL,Ad),tL),(m,(G,tG))) IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Ad),tL) (G,tG) /\
    gluing_condition_AGraphs SIG Sd (GL,Ad) (GK,Ad) (GR,Ad) G l r m /\
    c1020_nf SIG Sd zc TG Ad GL GK GR tR l r G tG m X tX f' g' ==>
    attr_dpo_step SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r (G,tG) m
      (c1020_D SIG Sd zc TG Ad GL GK G tG l m)
      (((GK,Ad),tK),(ctx_k_ag (GK,Ad) l m, c1020_D SIG Sd zc TG Ad GL GK G tG l m))
      (c1020_D SIG Sd zc TG Ad GL GK G tG l m,
         (ctx_f_ag (ctx_ag (GK,Ad) (GL,Ad) G l m),(G,tG)))
      (X,tX) g'
      (c1020_D SIG Sd zc TG Ad GL GK G tG l m,(f',(X,tX)))
Proof
  rpt gen_tac >> strip_tac >>
  `?D tD. c1020_D SIG Sd zc TG Ad GL GK G tG l m = (D,tD)` by metis_tac[pairTheory.pair_CASES] >>
  drule_all fagt_10_20_c1_aux_rctx >> strip_tac >>
  qpat_x_assum `c1020_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [c1020_nf_def]) >>
  qpat_x_assum `D = _` (assume_tac o SYM) >>
  qpat_x_assum `c1020_D _ _ _ _ _ _ _ _ _ _ _ = _` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  qpat_x_assum `ctx_ag _ _ _ _ _ = _` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  RULE_ASSUM_TAC (REWRITE_RULE [pairTheory.SND]) >>
  REWRITE_TAC [fagt_9_2_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,Ad)`,`tK`,`(GR,Ad)`,`tR`,`D`,`tD`,`r`,
               `ctx_k_ag (GK,Ad) l m`,`X`,`f'`,`g'`] mp_tac fagt_8_12_aux_typed >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (irule o CONJUNCT2) >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 10.20-c1: under the gluing condition the normal form exists, its typing is unique, and it is the result of a direct transformation *)
Theorem fagt_10_20_c1_aux_rex:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
     GL tL GK tK GR tR l r G tG m.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r /\
    (((GL,Ad),tL),(m,(G,tG))) IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Ad),tL) (G,tG) /\
    gluing_condition_AGraphs SIG Sd (GL,Ad) (GK,Ad) (GR,Ad) G l r m ==>
    (?X f' g'. apo (GK,Ad) (GR,Ad) (ctx_ag (GK,Ad) (GL,Ad) G l m) r (ctx_k_ag (GK,Ad) l m) X f' g') /\
    !X f' g'.
      apo (GK,Ad) (GR,Ad) (ctx_ag (GK,Ad) (GL,Ad) G l m) r (ctx_k_ag (GK,Ad) l m) X f' g' ==>
      ?!tX. c1020_nf SIG Sd zc TG Ad GL GK GR tR l r G tG m X tX f' g' /\
            attr_dpo_step SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r (G,tG) m
              (c1020_D SIG Sd zc TG Ad GL GK G tG l m)
              (((GK,Ad),tK),(ctx_k_ag (GK,Ad) l m, c1020_D SIG Sd zc TG Ad GL GK G tG l m))
              (c1020_D SIG Sd zc TG Ad GL GK G tG l m,
                 (ctx_f_ag (ctx_ag (GK,Ad) (GL,Ad) G l m),(G,tG)))
              (X,tX) g'
              (c1020_D SIG Sd zc TG Ad GL GK G tG l m,(f',(X,tX)))
Proof
  rpt gen_tac >> strip_tac >>
  `?D tD. c1020_D SIG Sd zc TG Ad GL GK G tG l m = (D,tD)` by metis_tac[pairTheory.pair_CASES] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ad`,`GL`,`tL`,`GK`,`tK`,`GR`,`tR`,`l`,`r`,`G`,`tG`,`m`,
               `D`,`tD`] mp_tac fagt_10_20_c1_aux_rctx >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `D = _` (assume_tac o SYM) >> conj_tac
  >- (asm_rewrite_tac[] >> irule (cj 1 fagt_8_12) >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >>
      qexistsl_tac [`SIG`,`Sd`] >> fs[fagt_8_10_typed_def, fagt_8_7_mor_def]) >>
  rpt strip_tac >>
  `!tX. c1020_nf SIG Sd zc TG Ad GL GK GR tR l r G tG m X tX f' g' <=>
        tX IN (AGraphs SIG Sd).hom X (TG, final_alg_on zc SIG) /\
        (AGraphs SIG Sd).comp (GR,Ad) X (TG, final_alg_on zc SIG) tX g' = tR /\
        (AGraphs SIG Sd).comp D X (TG, final_alg_on zc SIG) tX f' = tD` by
    (gen_tac >> REWRITE_TAC [c1020_nf_def] >> asm_rewrite_tac[] >>
     qpat_x_assum `apo _ _ _ _ _ _ _ _` mp_tac >> asm_rewrite_tac[] >>
     disch_then (fn th => REWRITE_TAC [th])) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,Ad)`,`tK`,`(GR,Ad)`,`tR`,`D`,`tD`,`r`,
               `ctx_k_ag (GK,Ad) l m`,`X`,`f'`,`g'`] mp_tac fagt_8_12_aux_typed >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qpat_x_assum `apo _ _ _ _ _ _ _ _` mp_tac >> asm_rewrite_tac[]) >>
  disch_then (mp_tac o CONJUNCT1) >>
  qpat_x_assum `!tX. _ <=> _` (fn th => REWRITE_TAC [GSYM th]) >>
  CONV_TAC (DEPTH_CONV EXISTS_UNIQUE_CONV) >> strip_tac >> conj_tac
  >- (qexists_tac `t3` >> conj_tac >- first_assum ACCEPT_TAC >>
      irule fagt_10_20_c1_aux_rstep >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >> rpt strip_tac >> first_x_assum irule >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 10.20-c1: the match of a direct transformation satisfies the gluing condition *)
Theorem fagt_10_20_c1_aux_rglue:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
     GL tL GK tK GR tR l r G tG m D k f H n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    attr_dpo_step SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r (G,tG) m D k f H n g ==>
    gluing_condition_AGraphs SIG Sd (GL,Ad) (GK,Ad) (GR,Ad) G l r m
Proof
  rpt strip_tac >>
  qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_9_2_def]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ad`,`GL`,`tL`,`GK`,`tK`,`GR`,`tR`,`l`,`r`,`(G,tG)`,`m`]
    mp_tac (MATCH_MP (cj 2 fagt_9_9)
      (LIST_CONJ (map ASSUME [``INFINITE univ(:'vg)``,``INFINITE univ(:'eg)``,
                              ``INFINITE univ(:'ena)``,``INFINITE univ(:'eea)``]))) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  impl_tac >- (qexistsl_tac [`D`,`k`,`f`] >> first_assum ACCEPT_TAC) >>
  REWRITE_TAC [fagt_9_8_atg_def, pairTheory.FST, pairTheory.SND]
QED

(* aux for 10.20-c1: the result of a direct transformation is isomorphic to every normal form of its match, compatibly with the comatch and the context *)
Theorem fagt_10_20_c1_aux_rnf:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
     GL tL GK tK GR tR l r G tG m D k f H n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) /\
    attr_dpo_step SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r (G,tG) m D k f H n g ==>
    gluing_condition_AGraphs SIG Sd (GL,Ad) (GK,Ad) (GR,Ad) G l r m /\
    (?X tX f' g'. c1020_nf SIG Sd zc TG Ad GL GK GR tR l r G tG m X tX f' g') /\
    !X tX f' g'.
      c1020_nf SIG Sd zc TG Ad GL GK GR tR l r G tG m X tX f' g' ==>
      ?i j.
        iso (AGraphs_ATG SIG Sd zc TG) D (c1020_D SIG Sd zc TG Ad GL GK G tG l m) i /\
        iso (AGraphs_ATG SIG Sd zc TG) H (X,tX) j /\
        (AGraphs_ATG SIG Sd zc TG).comp ((GK,Ad),tK) D (c1020_D SIG Sd zc TG Ad GL GK G tG l m) i k =
          (((GK,Ad),tK),(ctx_k_ag (GK,Ad) l m, c1020_D SIG Sd zc TG Ad GL GK G tG l m)) /\
        (AGraphs_ATG SIG Sd zc TG).comp D (c1020_D SIG Sd zc TG Ad GL GK G tG l m) (G,tG)
          (c1020_D SIG Sd zc TG Ad GL GK G tG l m,
             (ctx_f_ag (ctx_ag (GK,Ad) (GL,Ad) G l m),(G,tG))) i = f /\
        (AGraphs_ATG SIG Sd zc TG).comp ((GR,Ad),tR) H (X,tX) j (((GR,Ad),tR),(n,H)) =
          (((GR,Ad),tR),(g',(X,tX))) /\
        (AGraphs_ATG SIG Sd zc TG).comp D H (X,tX) j g =
          (AGraphs_ATG SIG Sd zc TG).comp D (c1020_D SIG Sd zc TG Ad GL GK G tG l m) (X,tX)
            (c1020_D SIG Sd zc TG Ad GL GK G tG l m,(f',(X,tX))) i
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_10_20_c1_aux_rglue >> strip_tac >>
  `is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r /\
   (((GL,Ad),tL),(m,(G,tG))) IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Ad),tL) (G,tG)` by
    (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_9_2_def]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ad`,`GL`,`tL`,`GK`,`tK`,`GR`,`tR`,`l`,`r`,`G`,`tG`,`m`]
        mp_tac fagt_10_20_c1_aux_rex >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      first_x_assum drule >>
      disch_then (strip_assume_tac o CONJUNCT1 o CONV_RULE EXISTS_UNIQUE_CONV) >>
      qexistsl_tac [`X`,`tX`,`f'`,`g'`] >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `is_attr_type_graph SIG Sd zc TG` by
    fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  `attr_applicable SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r (G,tG) m` by
    (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_9_2_def]) >>
     asm_rewrite_tac[fagt_9_7_def] >> qexistsl_tac [`D`,`k`,`f`] >> first_assum ACCEPT_TAC) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ad`,`GL`,`tL`,`GK`,`tK`,`GR`,`tR`,`l`,`r`,`G`,`tG`,`m`,
               `X`,`tX`,`f'`,`g'`] mp_tac fagt_10_20_c1_aux_rstep >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  mp_tac fagt_9_11 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ad`,`GL`,`tL`,`GK`,`tK`,`GR`,`tR`,`l`,`r`,
                           `(G,tG)`,`m`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (irule o CONJUNCT2) >> conj_tac >> first_assum ACCEPT_TAC
QED
