Theory graph3_33t

Ancestors graph3_20 hlr4_6t hlr4_4 hlr4_1 hlr4_1b hlr4_26c1 hlr4_15c3 graph3_18 graph3_2 graph3_1 graph2_3b graph2_3 graph2_2b graph2_2 graph2_1 catA_1b catA_1 pred_set pair

(* aux for 3.33: typing of the pushout graph *)
Theorem fagt_3_33_aux_11:
  wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph (TG : ('vt,'et) graph) /\
  is_gmor A B f /\ is_gmor A C g /\ gpo A B C f g D f' g' /\
  is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG A tA C tC g ==>
  is_gmor D TG (gmed B C D f' g' tC tB) /\
  (!b. b IN B.V ==> (gmed B C D f' g' tC tB).fV (g'.fV b) = tB.fV b) /\
  (!c. c IN C.V ==> (gmed B C D f' g' tC tB).fV (f'.fV c) = tC.fV c) /\
  (!b. b IN B.E ==> (gmed B C D f' g' tC tB).fE (g'.fE b) = tB.fE b) /\
  (!c. c IN C.E ==> (gmed B C D f' g' tC tB).fE (f'.fE c) = tC.fE c)
Proof
  strip_tac >>
  `gcompat A f g tB tC` by
    (fs[gcompat_def, fagt_2_6_mor_def] >> metis_tac[]) >>
  `is_gmor B TG tB /\ is_gmor C TG tC` by
    fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  `wf_graph A` by simp[] >>
  imp_res_tac gmed_gens >> rpt (pop_assum mp_tac) >> rpt strip_tac >>
  simp[] >> irule fagt_2_17_aux_gmed_mor >> simp[] >> metis_tac[]
QED

(* aux for 3.33: the pushout graph with the induced typing is a pushout in GraphsTG *)
Theorem fagt_3_33_aux_12:
  wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph (TG : ('vt,'et) graph) /\
  is_gmor A B f /\ is_gmor A C g /\ gpo A B C f g D f' g' /\
  is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG A tA C tC g ==>
  is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,gmed B C D f' g' tC tB)) (f,g) (f',g')
Proof
  strip_tac >>
  qpat_x_assum `gpo _ _ _ _ _ _ _ _` (fn th => assume_tac th >> assume_tac th) >>
  drule_all fagt_3_33_aux_11 >> strip_tac >>
  `wf_graph D /\ is_gmor C D f' /\ is_gmor B D g'` by fs[gpo_def] >>
  `spo A.V B.V C.V f.fV g.fV D.V f'.fV g'.fV /\
   spo A.E B.E C.E f.fE g.fE D.E f'.fE g'.fE` by fs[gpo_def] >>
  qabbrev_tac `tD = gmed B C D f' g' tC tB` >>
  `is_typed_graph TG D tD` by fs[fagt_2_6_def] >>
  `is_typed_gmor TG C tC D tD f'` by
    (fs[fagt_2_6_mor_def, fagt_2_6_def] >> metis_tac[]) >>
  `is_typed_gmor TG B tB D tD g'` by
    (fs[fagt_2_6_mor_def, fagt_2_6_def] >> metis_tac[]) >>
  `is_pushout Graphs (A,B,C,D) (f,g) (f',g')` by metis_tac[fagt_2_17_aux_graphs] >>
  qpat_x_assum `is_pushout Graphs _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  fs[Graphs_def] >>
  simp[fagt_2_16_def, GraphsTG_def] >>
  `is_typed_graph TG A tA /\ is_typed_graph TG B tB /\ is_typed_graph TG C tC` by
    fs[fagt_2_6_mor_def] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `X` >> fs[] >> rename1 `is_typed_gmor TG B tB G tG h` >>
  qpat_x_assum `!X h k. _` (qspecl_then [`G`,`h`,`k`] mp_tac) >>
  impl_tac >- fs[fagt_2_6_mor_def] >>
  strip_tac >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `gpo A B C f g D f' g'` by first_assum ACCEPT_TAC >>
  CONV_TAC EXISTS_UNIQUE_CONV >> conj_tac
  >- (qexists_tac `x` >> rpt conj_tac
      >- (qunabbrev_tac `tD` >>
          qspecl_then [`A`,`B`,`C`,`f`,`g`,`D`,`f'`,`g'`,`G`,`x`,`h`,`k`,`tB`,`tC`,`tG`,`TG`]
            mp_tac fagt_2_17_aux_tg_med >>
          impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[], simp[]]) >>
          simp[])
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >>
      first_x_assum irule >> fs[fagt_2_6_mor_def] >> metis_tac[])
QED

(* aux for 3.33: a Graphs pullback of typed morphisms is one in GraphsTG *)
Theorem fagt_3_33_aux_13:
  !(TG : ('vt,'et) graph) (A : ('v,'e) graph) tA (B : ('v,'e) graph) tB (C : ('v,'e) graph) tC
      (D : ('v,'e) graph) tD f g f' g'.
    is_pullback Graphs (A,B,C,D) (f,g) (f',g') /\
    is_typed_gmor TG C tC D tD f /\ is_typed_gmor TG B tB D tD g /\
    is_typed_gmor TG A tA B tB f' /\ is_typed_gmor TG A tA C tC g' ==>
    is_pullback (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f,g) (f',g')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  fs[Graphs_def] >>
  `is_typed_graph TG A tA /\ is_typed_graph TG B tB /\ is_typed_graph TG C tC /\
   is_typed_graph TG D tD` by fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  simp[fagt_2_22_def, GraphsTG_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `X` >> fs[] >> rename1 `is_typed_gmor TG Xg tX B tB h` >>
  qpat_x_assum `!X h k. _` (qspecl_then [`Xg`,`h`,`k`] mp_tac) >>
  impl_tac >- fs[fagt_2_6_mor_def] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `x` >> ASM_REWRITE_TAC [] >>
      `(!v. v IN Xg.V ==> f'.fV (x.fV v) = h.fV v) /\
       (!e. e IN Xg.E ==> f'.fE (x.fE e) = h.fE e)` by
        metis_tac[fagt_2_25_c1_aux_comp] >>
      `(!v. v IN Xg.V ==> x.fV v IN A.V) /\ (!e. e IN Xg.E ==> x.fE e IN A.E)` by
        metis_tac[fagt_2_4_def] >>
      `(!v. v IN A.V ==> tB.fV (f'.fV v) = tA.fV v) /\
       (!e. e IN A.E ==> tB.fE (f'.fE e) = tA.fE e) /\
       (!v. v IN Xg.V ==> tB.fV (h.fV v) = tX.fV v) /\
       (!e. e IN Xg.E ==> tB.fE (h.fE e) = tX.fE e)` by metis_tac[fagt_2_6_mor_def] >>
      ASM_REWRITE_TAC [fagt_2_6_mor_def] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> first_x_assum irule >>
      metis_tac[fagt_2_6_mor_def])
QED

(* aux for 3.33: the pullback graph with the typing tB o f' is a pullback in GraphsTG *)
Theorem fagt_3_33_aux_14:
  pb_inj pv /\ pb_inj pe /\ wf_graph (B : ('v,'e) graph) /\ wf_graph (C : ('v,'e) graph) /\
  wf_graph (D : ('v,'e) graph) /\ wf_graph (TG : ('vt,'et) graph) /\
  is_typed_gmor TG C tC D tD f /\ is_typed_gmor TG B tB D tD g ==>
  is_pullback (GraphsTG TG)
    ((pgraph pv pe C B f g, gmor_comp (pgraph pv pe C B f g) tB (pgpr2 pv pe C B f g)),
     (B,tB), (C,tC), (D,tD)) (f,g) (pgpr2 pv pe C B f g, pgpr1 pv pe C B f g)
Proof
  strip_tac >>
  `is_gmor C D f /\ is_gmor B D g /\ is_gmor B TG tB /\ is_gmor C TG tC /\ is_gmor D TG tD /\
   (!v. v IN C.V ==> tD.fV (f.fV v) = tC.fV v) /\ (!e. e IN C.E ==> tD.fE (f.fE e) = tC.fE e) /\
   (!v. v IN B.V ==> tD.fV (g.fV v) = tB.fV v) /\ (!e. e IN B.E ==> tD.fE (g.fE e) = tB.fE e)` by
    fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  `is_pullback Graphs (pgraph pv pe C B f g, B, C, D) (f,g) (pgpr2 pv pe C B f g, pgpr1 pv pe C B f g)` by (irule pg_pullback >> asm_rewrite_tac[]) >>
  `wf_graph (pgraph pv pe C B f g) /\ is_gmor (pgraph pv pe C B f g) C (pgpr1 pv pe C B f g) /\ is_gmor (pgraph pv pe C B f g) B (pgpr2 pv pe C B f g)` by (irule pg_graph >> asm_rewrite_tac[] >> metis_tac[]) >>
  qabbrev_tac `PG = pgraph pv pe C B f g` >>
  qabbrev_tac `tA = gmor_comp PG tB (pgpr2 pv pe C B f g)` >>
  `is_gmor PG TG tA` by
    (qunabbrev_tac `tA` >>
     simp[gmor_comp_def] >> metis_tac[fagt_2_5]) >>
  `(!v. v IN PG.V ==> tA.fV v = tB.fV (pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) v)) /\
   (!e. e IN PG.E ==> tA.fE e = tB.fE (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e))` by
    simp[Abbr `tA`, gmor_comp_def, restrict_def, pgpr2_def] >>
  `is_typed_gmor TG PG tA B tB (pgpr2 pv pe C B f g)` by
    (simp[fagt_2_6_mor_def, fagt_2_6_def, pgpr2_def] >> metis_tac[]) >>
  `PG.V = pb_set pv C.V B.V f.fV g.fV /\ PG.E = pb_set pe C.E B.E f.fE g.fE` by
    simp[Abbr `PG`, pgraph_def] >>
  `!v. v IN PG.V ==> tC.fV (pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) v) =
                     tB.fV (pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) v)` by
    (rpt strip_tac >>
     `pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) v IN C.V /\
      pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) v IN B.V` by metis_tac[pb_pr_in] >>
     `f.fV (pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) v) =
      g.fV (pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) v)` by metis_tac[pb_pr_eq] >>
     metis_tac[]) >>
  `!e. e IN PG.E ==> tC.fE (pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) e) =
                     tB.fE (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e)` by
    (rpt strip_tac >>
     `pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) e IN C.E /\
      pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e IN B.E` by metis_tac[pb_pr_in] >>
     `f.fE (pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) e) =
      g.fE (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e)` by metis_tac[pb_pr_eq] >>
     metis_tac[]) >>
  `is_typed_gmor TG PG tA C tC (pgpr1 pv pe C B f g)` by
    (simp[fagt_2_6_mor_def, fagt_2_6_def, pgpr1_def] >> metis_tac[]) >>
  qpat_x_assum `is_pullback Graphs _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  fs[Graphs_def] >>
  simp[fagt_2_22_def, GraphsTG_def] >>
  `is_typed_graph TG PG tA /\ is_typed_graph TG B tB /\ is_typed_graph TG C tC /\
   is_typed_graph TG D tD` by fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `X` >> fs[] >> rename1 `is_typed_gmor TG Xg tX B tB h` >>
  qpat_x_assum `!X h k. _` (qspecl_then [`Xg`,`h`,`k`] mp_tac) >>
  impl_tac >- fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  strip_tac >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC EXISTS_UNIQUE_CONV >> conj_tac
  >- (qexists_tac `x` >>
      `is_gmor Xg PG x` by first_assum ACCEPT_TAC >>
      `(!v. v IN Xg.V ==> pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (x.fV v) = h.fV v) /\
       (!e. e IN Xg.E ==> pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) (x.fE e) = h.fE e)` by
        (imp_res_tac pg_uniq_aux >> metis_tac[]) >>
      `(!v. v IN Xg.V ==> pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) (x.fV v) = k.fV v) /\
       (!e. e IN Xg.E ==> pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) (x.fE e) = k.fE e)` by
        (imp_res_tac pg_uniq_aux >> metis_tac[]) >>
      `(!v. v IN Xg.V ==> tB.fV (h.fV v) = tX.fV v) /\ (!e. e IN Xg.E ==> tB.fE (h.fE e) = tX.fE e)` by
        (qpat_x_assum `is_typed_gmor TG Xg tX B tB h` (strip_assume_tac o REWRITE_RULE [fagt_2_6_mor_def]) >>
         conj_tac >> rpt strip_tac >> res_tac) >>
      `(!v. v IN Xg.V ==> x.fV v IN PG.V) /\ (!e. e IN Xg.E ==> x.fE e IN PG.E)` by
        (conj_tac >> rpt strip_tac >> qpat_x_assum `is_gmor Xg PG x` (strip_assume_tac o REWRITE_RULE [fagt_2_4_def]) >> res_tac >> fs[]) >>
      `is_typed_gmor TG Xg tX PG tA x` by
        (simp[fagt_2_6_mor_def] >> rpt conj_tac >>
         TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
         rpt strip_tac
         >- (`x.fV v IN PG.V` by res_tac >>
             `x.fV v IN pb_set pv C.V B.V f.fV g.fV` by metis_tac[] >>
             `tA.fV (x.fV v) = tB.fV (pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (x.fV v))` by res_tac >>
             `pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (x.fV v) = h.fV v` by res_tac >>
             `tB.fV (h.fV v) = tX.fV v` by res_tac >>
             simp[])
         >- (`x.fE e IN PG.E` by res_tac >>
             `x.fE e IN pb_set pe C.E B.E f.fE g.fE` by metis_tac[] >>
             `tA.fE (x.fE e) = tB.fE (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) (x.fE e))` by res_tac >>
             `pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) (x.fE e) = h.fE e` by res_tac >>
             `tB.fE (h.fE e) = tX.fE e` by res_tac >>
             simp[])) >>
      metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!x x'. (is_gmor _ _ x /\ _) /\ _ ==> x = x'` irule >>
      rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
      metis_tac[fagt_2_6_mor_def])
QED

(* aux for 3.33: a GraphsTG pushout is iso to the constructed one *)
Theorem fagt_3_33_aux_15:
  !(TG : ('vt,'et) graph) (Kc : ('v,'e) graph) tK L tL D tD G tG l k f m.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    is_pushout (GraphsTG TG) ((Kc,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m) ==>
    wf_graph Kc /\ wf_graph L /\ wf_graph D /\ wf_graph G /\
    is_typed_gmor TG Kc tK L tL l /\ is_typed_gmor TG Kc tK D tD k /\
    is_typed_gmor TG D tD G tG f /\ is_typed_gmor TG L tL G tG m /\
    gmor_comp Kc f k = gmor_comp Kc m l /\
    ?D0 f0 m0 d. gpo Kc L D l k D0 f0 m0 /\ gmor_iso D0 G d /\
                 gmor_comp D d f0 = f /\ gmor_comp L d m0 = m
Proof
  rpt gen_tac >> strip_tac >>
  `wf_graph Kc /\ wf_graph L /\ wf_graph D /\ wf_graph G /\
   is_typed_graph TG G tG /\
   is_typed_gmor TG Kc tK L tL l /\ is_typed_gmor TG Kc tK D tD k /\
   is_typed_gmor TG D tD G tG f /\ is_typed_gmor TG L tL G tG m /\
   gmor_comp Kc f k = gmor_comp Kc m l`
    by fs[fagt_2_16_def, GraphsTG_def] >>
  simp[] >>
  `is_gmor Kc L l /\ is_gmor Kc D k` by fs[fagt_2_6_mor_def] >>
  `?D0 f0 m0. gpo Kc L D l k D0 f0 m0` by metis_tac[fagt_2_17_aux_gex] >>
  qabbrev_tac `tD0 = gmed L D D0 f0 m0 tD tL` >>
  `is_pushout (GraphsTG TG) ((Kc,tK),(L,tL),(D,tD),(D0,tD0)) (l,k) (f0,m0)`
    by (qunabbrev_tac `tD0` >> irule fagt_3_33_aux_12 >> simp[]) >>
  `wf_graph D0 /\ is_typed_graph TG D0 tD0`
    by fs[fagt_2_16_def, GraphsTG_def] >>
  qspecl_then [`GraphsTG TG`,`(Kc,tK)`,`(L,tL)`,`(D,tD)`,`(D0,tD0)`,`(G,tG)`,
               `l`,`k`,`f0`,`m0`,`f`,`m`]
    mp_tac (CONJUNCT1 fagt_2_20) >>
  simp[fagt_2_12_c3] >> strip_tac >>
  `gmor_iso D0 G d` by metis_tac[fagt_2_15] >>
  qexistsl_tac [`D0`,`f0`,`m0`,`d`] >> fs[GraphsTG_def]
QED

(* aux for 3.33: the facts of a typed step *)
Theorem fagt_3_33_aux_16:
  !(TG : ('vt,'et) graph) L tL Kc tK R tR l r (G : ('v,'e) graph) tG m D tD k f H tH n g.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    tdpo_step TG L tL Kc tK R tR l r G tG m D tD k f H tH n g ==>
    step_facts L Kc D G l k f m /\
    is_typed_gmor TG L tL G tG m /\ is_typed_gmor TG D tD G tG f
Proof
  rpt gen_tac >> strip_tac >>
  fs[tdpo_step_def, is_tprod_def] >>
  qspecl_then [`TG`,`Kc`,`tK`,`L`,`tL`,`D`,`tD`,`G`,`tG`,`l`,`k`,`f`,`m`]
    mp_tac fagt_3_33_aux_15 >>
  simp[] >> strip_tac >> simp[] >>
  `is_gmor Kc D k /\ is_gmor D G f /\ is_gmor L G m`
    by fs[fagt_2_6_mor_def] >>
  qspecl_then [`Kc`,`L`,`D`,`G`,`l`,`k`,`f`,`m`,`D0`,`f0`,`m0`,`d`]
    mp_tac fagt_3_18_aux_transfer >> simp[]
QED

(* aux for 3.33: objects, morphisms and composition of GraphsTG in Graphs *)
Theorem fagt_3_33_aux_17:
  (!TG (P : ('v,'e) graph # ('v,'vt,'e,'et) gmor).
     P IN (GraphsTG TG).obj ==> FST P IN Graphs.obj) /\
  (!TG (P : ('v,'e) graph # ('v,'vt,'e,'et) gmor) Q f.
     f IN (GraphsTG TG).hom P Q ==> f IN Graphs.hom (FST P) (FST Q)) /\
  (!TG (P : ('v,'e) graph # ('v,'vt,'e,'et) gmor) Q R g f.
     (GraphsTG TG).comp P Q R g f = Graphs.comp (FST P) (FST Q) (FST R) g f)
Proof
  simp[GraphsTG_def, Graphs_def, fagt_2_6_mor_def]
QED

(* aux for 3.33: a pushout in GraphsTG is one in Graphs *)
Theorem fagt_3_33_aux_18:
  !(TG : ('vt,'et) graph) (PA : ('v,'e) graph # ('v,'vt,'e,'et) gmor) PB PC PD f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    is_pushout (GraphsTG TG) (PA,PB,PC,PD) (f,g) (f',g') ==>
    is_pushout Graphs (FST PA,FST PB,FST PC,FST PD) (f,g) (f',g')
Proof
  rpt gen_tac >>
  map_every PairCases_on [`PA`,`PB`,`PC`,`PD`] >> strip_tac >>
  rewrite_tac[FST] >>
  drule_at (Pos last) fagt_3_33_aux_15 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `is_gmor PA0 PB0 f /\ is_gmor PA0 PC0 g` by fs[fagt_2_6_mor_def] >>
  `is_pushout Graphs (PA0,PB0,PC0,D0) (f,g) (f0,m0)` by
    metis_tac[fagt_2_17_aux_graphs] >>
  `wf_graph D0` by fs[gpo_def] >>
  `iso Graphs D0 PD0 d` by metis_tac[fagt_2_15_aux_18] >>
  qspecl_then [`Graphs`,`PA0`,`PB0`,`PC0`,`D0`,`PD0`,`f`,`g`,`f0`,`m0`,`d`]
    mp_tac (cj 2 fagt_A_18_c1) >>
  asm_rewrite_tac[fagt_2_12_c2] >>
  `Graphs.comp PC0 D0 PD0 d f0 = f' /\ Graphs.comp PB0 D0 PD0 d m0 = g'` by
    fs[Graphs_def] >>
  asm_rewrite_tac[]
QED

(* aux for 3.33: a pullback in GraphsTG is one in Graphs *)
Theorem fagt_3_33_aux_19:
  !(TG : ('vt,'et) graph) (PA : ('v,'e) graph # ('v,'vt,'e,'et) gmor) PB PC PD f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    is_pullback (GraphsTG TG) (PA,PB,PC,PD) (f,g) (f',g') ==>
    is_pullback Graphs (FST PA,FST PB,FST PC,FST PD) (f,g) (f',g')
Proof
  rpt gen_tac >>
  map_every PairCases_on [`PA`,`PB`,`PC`,`PD`] >> strip_tac >>
  rewrite_tac[FST] >>
  `?pv : 'e # 'e -> 'e. pb_inj pv` by metis_tac[pb_exists_p] >>
  `?pe : 'v # 'v -> 'v. pb_inj pe` by metis_tac[pb_exists_p] >>
  `wf_graph PA0 /\ wf_graph PB0 /\ wf_graph PC0 /\ wf_graph PD0 /\
   is_typed_graph TG PA0 PA1 /\
   is_typed_gmor TG PC0 PC1 PD0 PD1 f /\ is_typed_gmor TG PB0 PB1 PD0 PD1 g` by
    fs[fagt_2_22_def, GraphsTG_def] >>
  `is_gmor PC0 PD0 f /\ is_gmor PB0 PD0 g` by fs[fagt_2_6_mor_def] >>
  qabbrev_tac `P = pgraph pv pe PC0 PB0 f g` >>
  qabbrev_tac `tP = gmor_comp P PB1 (pgpr2 pv pe PC0 PB0 f g)` >>
  `is_pullback (GraphsTG TG) ((P,tP),(PB0,PB1),(PC0,PC1),(PD0,PD1)) (f,g)
     (pgpr2 pv pe PC0 PB0 f g, pgpr1 pv pe PC0 PB0 f g)` by
    (map_every qunabbrev_tac [`tP`,`P`] >> irule fagt_3_33_aux_14 >>
     asm_rewrite_tac[]) >>
  `is_pullback Graphs (P,PB0,PC0,PD0) (f,g)
     (pgpr2 pv pe PC0 PB0 f g, pgpr1 pv pe PC0 PB0 f g)` by
    (qunabbrev_tac `P` >> irule pg_pullback >> asm_rewrite_tac[]) >>
  `wf_graph P /\ is_typed_graph TG P tP` by
    (qpat_x_assum `is_pullback (GraphsTG TG) ((P,tP),_,_,_) _ _` mp_tac >>
     simp[fagt_2_22_def, GraphsTG_def]) >>
  qspecl_then [`GraphsTG TG`,`(P,tP)`,`(PA0,PA1)`,`(PB0,PB1)`,`(PC0,PC1)`,
               `(PD0,PD1)`,`f`,`g`,`pgpr2 pv pe PC0 PB0 f g`,
               `pgpr1 pv pe PC0 PB0 f g`,`f'`,`g'`] mp_tac (cj 1 fagt_2_27) >>
  asm_rewrite_tac[fagt_2_12_c3] >> strip_tac >>
  `gmor_iso PA0 P d` by metis_tac[fagt_2_15_aux_21] >>
  `iso Graphs PA0 P d` by metis_tac[fagt_2_15_aux_18] >>
  qspecl_then [`Graphs`,`P`,`PA0`,`PB0`,`PC0`,`PD0`,`f`,`g`,
               `pgpr2 pv pe PC0 PB0 f g`,`pgpr1 pv pe PC0 PB0 f g`,`d`]
    mp_tac fagt_4_15_c3_aux_pbiso >>
  asm_rewrite_tac[fagt_2_12_c2] >>
  `Graphs.comp PA0 P PB0 (pgpr2 pv pe PC0 PB0 f g) d = f' /\
   Graphs.comp PA0 P PC0 (pgpr1 pv pe PC0 PB0 f g) d = g'` by
    (rpt (qpat_x_assum `(GraphsTG TG).comp _ _ _ _ _ = _` mp_tac) >>
     simp[GraphsTG_def, Graphs_def]) >>
  asm_rewrite_tac[]
QED

(* aux for 3.33: a Graphs pullback of typed morphisms is one in GraphsTG *)
Theorem fagt_3_33_aux_20:
  !(TG : ('vt,'et) graph) (PA : ('v,'e) graph # ('v,'vt,'e,'et) gmor) PB PC PD f g f' g'.
    is_pullback Graphs (FST PA,FST PB,FST PC,FST PD) (f,g) (f',g') /\
    f IN (GraphsTG TG).hom PC PD /\ g IN (GraphsTG TG).hom PB PD /\
    f' IN (GraphsTG TG).hom PA PB /\ g' IN (GraphsTG TG).hom PA PC ==>
    is_pullback (GraphsTG TG) (PA,PB,PC,PD) (f,g) (f',g')
Proof
  rpt gen_tac >>
  map_every PairCases_on [`PA`,`PB`,`PC`,`PD`] >>
  simp[GraphsTG_def] >> strip_tac >>
  irule (SIMP_RULE (srw_ss()) [GraphsTG_def] fagt_3_33_aux_13) >>
  asm_rewrite_tac[]
QED

(* aux for 3.33: a Graphs pushout of typed morphisms is one in GraphsTG *)
Theorem fagt_3_33_aux_21:
  !(TG : ('vt,'et) graph) (A : ('v,'e) graph) tA B tB C tC D tD f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    is_pushout Graphs (A,B,C,D) (f,g) (f',g') /\
    is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG A tA C tC g /\
    is_typed_gmor TG C tC D tD f' /\ is_typed_gmor TG B tB D tD g' ==>
    is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  `wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
   is_gmor A B f /\ is_gmor A C g` by fs[fagt_2_16_def, Graphs_def] >>
  `?D0 f0 g0. gpo A B C f g D0 f0 g0` by metis_tac[fagt_2_17_aux_gex] >>
  qabbrev_tac `tD0 = gmed B C D0 f0 g0 tC tB` >>
  `is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D0,tD0)) (f,g) (f0,g0)` by
    (qunabbrev_tac `tD0` >> irule fagt_3_33_aux_12 >> asm_rewrite_tac[]) >>
  `is_gmor D0 TG tD0 /\
   (!b. b IN B.V ==> tD0.fV (g0.fV b) = tB.fV b) /\
   (!c. c IN C.V ==> tD0.fV (f0.fV c) = tC.fV c) /\
   (!b. b IN B.E ==> tD0.fE (g0.fE b) = tB.fE b) /\
   (!c. c IN C.E ==> tD0.fE (f0.fE c) = tC.fE c)` by
    (qunabbrev_tac `tD0` >> irule fagt_3_33_aux_11 >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `is_pushout Graphs (A,B,C,D0) (f,g) (f0,g0)` by
    metis_tac[fagt_2_17_aux_graphs] >>
  `wf_graph D0` by fs[gpo_def] >>
  qspecl_then [`Graphs`,`A`,`B`,`C`,`D0`,`D`,`f`,`g`,`f0`,`g0`,`f'`,`g'`]
    mp_tac (cj 1 fagt_2_20) >>
  asm_rewrite_tac[fagt_2_12_c2] >> strip_tac >>
  `gmor_iso D0 D d` by metis_tac[fagt_2_15_aux_18] >>
  `is_gmor D0 D d` by fs[fagt_2_4_iso_def, fagt_2_4_inj_def] >>
  `gmor_comp C d f0 = f' /\ gmor_comp B d g0 = g'` by fs[Graphs_def] >>
  `(!v. v IN C.V ==> d.fV (f0.fV v) = f'.fV v) /\
   (!e. e IN C.E ==> d.fE (f0.fE e) = f'.fE e) /\
   (!v. v IN B.V ==> d.fV (g0.fV v) = g'.fV v) /\
   (!e. e IN B.E ==> d.fE (g0.fE e) = g'.fE e)` by
    metis_tac[fagt_2_25_c1_aux_comp] >>
  `(!z. z IN D0.V ==> (?b. b IN B.V /\ g0.fV b = z) \/
                      (?c. c IN C.V /\ f0.fV c = z)) /\
   (!z. z IN D0.E ==> (?b. b IN B.E /\ g0.fE b = z) \/
                      (?c. c IN C.E /\ f0.fE c = z))` by
    (qpat_x_assum `gpo _ _ _ _ _ _ _ _` mp_tac >>
     simp[gpo_def, spo_def]) >>
  `is_typed_graph TG D tD /\
   (!v. v IN C.V ==> tD.fV (f'.fV v) = tC.fV v) /\
   (!e. e IN C.E ==> tD.fE (f'.fE e) = tC.fE e) /\
   (!v. v IN B.V ==> tD.fV (g'.fV v) = tB.fV v) /\
   (!e. e IN B.E ==> tD.fE (g'.fE e) = tB.fE e)` by
    (rpt (qpat_x_assum `is_typed_gmor _ _ _ D tD _` mp_tac) >>
     simp[fagt_2_6_mor_def]) >>
  `is_typed_gmor TG D0 tD0 D tD d` by
    (asm_rewrite_tac[fagt_2_6_mor_def, fagt_2_6_def] >> metis_tac[]) >>
  `is_typed_graph TG D0 tD0` by asm_rewrite_tac[fagt_2_6_def] >>
  `iso (GraphsTG TG) (D0,tD0) (D,tD) d` by metis_tac[fagt_2_15_aux_21] >>
  qspecl_then [`GraphsTG TG`,`(A,tA)`,`(B,tB)`,`(C,tC)`,`(D0,tD0)`,`(D,tD)`,
               `f`,`g`,`f0`,`g0`,`d`] mp_tac (cj 2 fagt_A_18_c1) >>
  asm_rewrite_tac[fagt_2_12_c3] >>
  `(GraphsTG TG).comp (C,tC) (D0,tD0) (D,tD) d f0 = f' /\
   (GraphsTG TG).comp (B,tB) (D0,tD0) (D,tD) d g0 = g'` by
    asm_simp_tac (srw_ss()) [GraphsTG_def] >>
  asm_rewrite_tac[]
QED

(* aux for 3.33: the same, for objects given as pairs *)
Theorem fagt_3_33_aux_22:
  !(TG : ('vt,'et) graph) (PA : ('v,'e) graph # ('v,'vt,'e,'et) gmor) PB PC PD f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    is_pushout Graphs (FST PA,FST PB,FST PC,FST PD) (f,g) (f',g') /\
    f IN (GraphsTG TG).hom PA PB /\ g IN (GraphsTG TG).hom PA PC /\
    f' IN (GraphsTG TG).hom PC PD /\ g' IN (GraphsTG TG).hom PB PD ==>
    is_pushout (GraphsTG TG) (PA,PB,PC,PD) (f,g) (f',g')
Proof
  rpt gen_tac >>
  map_every PairCases_on [`PA`,`PB`,`PC`,`PD`] >>
  simp[GraphsTG_def] >> strip_tac >>
  irule (SIMP_RULE (srw_ss()) [GraphsTG_def] fagt_3_33_aux_21) >>
  asm_rewrite_tac[]
QED

(* aux for 3.33: pushouts along injective morphisms in GraphsTG are VK squares *)
Theorem fagt_3_33_aux_23:
  !(TG : ('vt,'et) graph) (A : ('v,'e) graph # ('v,'vt,'e,'et) gmor) B Cc D m f n g.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    is_pushout (GraphsTG TG) (A,B,Cc,D) (m,f) (n,g) /\
    gmor_inj (FST A) (FST B) m ==>
    is_van_kampen_square (GraphsTG TG) A B Cc D m f g n
Proof
  rpt gen_tac >> strip_tac >>
  `is_pushout Graphs (FST A,FST B,FST Cc,FST D) (m,f) (n,g)` by
    (irule fagt_3_33_aux_18 >> asm_rewrite_tac[] >> metis_tac[]) >>
  `is_van_kampen_square Graphs (FST A) (FST B) (FST Cc) (FST D) m f g n` by
    (irule fagt_4_6_aux_11 >> asm_rewrite_tac[]) >>
  `n IN (GraphsTG TG).hom Cc D /\ g IN (GraphsTG TG).hom B D` by
    (qpat_x_assum `is_pushout (GraphsTG TG) _ _ _` mp_tac >>
     rewrite_tac[fagt_2_16_def] >> strip_tac >> asm_rewrite_tac[]) >>
  rewrite_tac[fagt_4_1_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_van_kampen_square Graphs _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fagt_4_1_def]) >>
  disch_then (qspecl_then [`FST A'`,`FST B'`,`FST Cc'`,`FST D'`,`a`,`b`,`c`,
    `d`,`m'`,`f'`,`g'`,`n'`] mp_tac) >>
  impl_tac
  >- (rpt (qpat_x_assum `(GraphsTG TG).comp _ _ _ _ _ = _`
             (assume_tac o REWRITE_RULE [fagt_3_33_aux_17])) >>
      imp_res_tac (cj 1 fagt_3_33_aux_17) >>
      imp_res_tac (cj 2 fagt_3_33_aux_17) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      irule fagt_3_33_aux_19 >> asm_rewrite_tac[] >>
      qexists_tac `TG` >> asm_rewrite_tac[]) >>
  strip_tac >> eq_tac >> strip_tac
  >- (`is_pushout Graphs (FST A',FST B',FST Cc',FST D') (m',f') (n',g')` by
        (irule fagt_3_33_aux_18 >> asm_rewrite_tac[] >>
         qexists_tac `TG` >> asm_rewrite_tac[]) >>
      qpat_x_assum `_ <=> _`
        (fn th => first_x_assum (strip_assume_tac o EQ_MP th)) >>
      conj_tac >> irule fagt_3_33_aux_20 >> asm_rewrite_tac[])
  >> irule fagt_3_33_aux_22 >> asm_rewrite_tac[] >>
  conj_tac >> irule fagt_3_33_aux_19 >> asm_rewrite_tac[] >>
  qexists_tac `TG` >> asm_rewrite_tac[]
QED

(* aux for 3.33: GraphsTG is adhesive *)
Theorem fagt_3_33_aux_24:
  !(TG : ('vt,'et) graph).
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG ==>
    is_adhesive_category
      (GraphsTG TG : (('v,'v,'e,'e) gmor,
                      ('v,'e) graph # ('v,'vt,'e,'et) gmor) cat)
Proof
  rpt strip_tac >> rewrite_tac[fagt_4_5_def] >> rpt conj_tac
  >- (rpt gen_tac >> map_every PairCases_on [`A`,`B`,`Cc`] >>
      simp[GraphsTG_def] >> strip_tac >>
      (`is_gmor A0 B0 m /\ is_gmor A0 Cc0 f` by fs[fagt_2_6_mor_def] >>
       `?D0 f0 g0. gpo A0 B0 Cc0 m f D0 f0 g0` by
         metis_tac[fagt_2_17_aux_gex] >>
       qexistsl_tac [`(D0, gmed B0 Cc0 D0 f0 g0 Cc1 B1)`,`f0`,`g0`] >>
       irule (SIMP_RULE (srw_ss()) [GraphsTG_def] fagt_3_33_aux_12) >>
       asm_rewrite_tac[]))
  >- (rpt gen_tac >> map_every PairCases_on [`B`,`Cc`,`D`] >>
      simp[GraphsTG_def] >> strip_tac >>
      `?pv : 'e # 'e -> 'e. pb_inj pv` by metis_tac[pb_exists_p] >>
      `?pe : 'v # 'v -> 'v. pb_inj pe` by metis_tac[pb_exists_p] >>
      qexistsl_tac [`(pgraph pv pe Cc0 B0 f g,
                      gmor_comp (pgraph pv pe Cc0 B0 f g) B1
                        (pgpr2 pv pe Cc0 B0 f g))`,
                    `pgpr2 pv pe Cc0 B0 f g`,`pgpr1 pv pe Cc0 B0 f g`] >>
      irule (SIMP_RULE (srw_ss()) [GraphsTG_def] fagt_3_33_aux_14) >>
      asm_rewrite_tac[])
  >> rpt gen_tac >> strip_tac
  >- (irule fagt_3_33_aux_23 >> asm_rewrite_tac[] >>
      qpat_x_assum `mono _ _ _ _` mp_tac >>
      map_every PairCases_on [`A`,`B`] >>
      qpat_x_assum `is_pushout _ _ _ _` mp_tac >>
      simp[fagt_2_16_def, GraphsTG_def] >> strip_tac >>
      simp[GSYM GraphsTG_def] >> metis_tac[fagt_2_15_aux_19])
  >> irule fagt_4_6_aux_1 >> rewrite_tac[fagt_2_12_c3] >>
  irule fagt_3_33_aux_23 >> asm_rewrite_tac[] >>
  reverse conj_tac >- metis_tac[fagt_4_26_c1, fagt_2_12_c3] >>
  qpat_x_assum `mono _ _ _ _` mp_tac >>
  map_every PairCases_on [`A`,`Cc`] >>
  qpat_x_assum `is_pushout _ _ _ _` mp_tac >>
  simp[fagt_2_16_def, GraphsTG_def] >> strip_tac >>
  simp[GSYM GraphsTG_def] >> metis_tac[fagt_2_15_aux_19]
QED

(* aux for 3.33: a direct typed graph transformation is a double pushout over monomorphisms *)
Theorem fagt_3_33_aux_25:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('vt,'et) graph) L tL Kc tKc R tR l r (G : ('v,'e) graph) tG m D tD k f H tH n g.
    wf_graph TG ==>
    (tdpo_step TG L tL Kc tKc R tR l r G tG m D tD k f H tH n g <=>
     mono_dpo (GraphsTG TG) ((L,tL),(Kc,tKc),(R,tR),l,r) ((G,tG),(D,tD),(H,tH))
       (m,k,n,f,g))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  rewrite_tac[tdpo_step_def, is_tprod_def, mono_dpo_def] >>
  eq_tac >> strip_tac >> asm_rewrite_tac[]
  >- metis_tac[fagt_2_15_aux_19]
  >> `wf_graph Kc /\ wf_graph L /\ wf_graph R /\ is_typed_graph TG Kc tKc /\
      is_typed_graph TG L tL /\ is_typed_graph TG R tR /\
      m IN (GraphsTG TG).hom (L,tL) (G,tG)`
       by fs[fagt_2_16_def, GraphsTG_def] >>
  metis_tac[fagt_2_15_aux_19]
QED

(* aux for 3.33: Def 3.15 in morphism form (Fact 3.18), typed *)
Theorem fagt_3_33_aux_26:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('vt,'et) graph) L1 tL1 K1 tK1 R1 tR1 l1 r1 (G : ('v,'e) graph) tG m1 D1 tD1 k1 f1
   H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2.
    wf_graph TG ==>
    (tparallel_independent TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 <=>
     tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 /\
     tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2 D2 tD2 k2 f2 H2 tH2 n2 g2 /\
     ?i j. i IN (GraphsTG TG).hom (L1,tL1) (D2,tD2) /\
           j IN (GraphsTG TG).hom (L2,tL2) (D1,tD1) /\
           (GraphsTG TG).comp (L1,tL1) (D2,tD2) (G,tG) f2 i = m1 /\
           (GraphsTG TG).comp (L2,tL2) (D1,tD1) (G,tG) f1 j = m2)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  rewrite_tac[fagt_3_15_tparallel_def] >>
  Cases_on `tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1` >>
  asm_rewrite_tac[] >>
  Cases_on `tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2 D2 tD2 k2 f2 H2 tH2 n2 g2` >>
  asm_rewrite_tac[] >>
  imp_res_tac fagt_3_33_aux_16 >>
  qpat_x_assum `step_facts L1 _ _ _ _ _ _ _` (fn a =>
    qpat_x_assum `step_facts L2 _ _ _ _ _ _ _` (fn b =>
      assume_tac (MATCH_MP fagt_3_18_aux_core (CONJ a b)))) >>
  simp[GraphsTG_def] >>
  eq_tac >> strip_tac
  >- (qexistsl_tac [`i`,`j`] >> simp[] >>
      metis_tac[fagt_3_18_aux_ty])
  >> metis_tac[fagt_2_6_mor_def]
QED
