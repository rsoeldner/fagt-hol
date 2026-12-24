Theory graph3_37a

Ancestors graph2_1 graph2_2 graph2_3 graph2_3b graph3_1 graph3_2 graph3_3 graph3_18 graph3_48c2 graph3_36u1 catA_1 pred_set

(* aux for 3.37: a graph morphism maps carriers into carriers *)
Theorem fagt_3_37_aux_0:
  !G1 G2 f. is_gmor G1 G2 f ==>
    (!v. v IN G1.V ==> f.fV v IN G2.V) /\ (!e. e IN G1.E ==> f.fE e IN G2.E)
Proof
  simp[fagt_2_4_def]
QED

(* aux for 3.37: the facts of a typed pushout along an injective morphism *)
Theorem fagt_3_37_aux_1:
  !TG (A : ('v,'e) graph) tA B tB C tC D tD f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f,g) (f',g') /\
    gmor_inj A B f ==>
    step_facts B A C D f g f' g'
Proof
  rpt strip_tac >>
  drule_all fagt_3_18_aux_tgpo >> strip_tac >>
  irule fagt_3_18_aux_transfer >> fs[fagt_2_6_mor_def] >> metis_tac[]
QED

(* aux for 3.37: the facts of a typed direct transformation at an injective match *)
Theorem fagt_3_37_aux_2:
  !TG L tL Kc tK R tR l r (G : ('v,'e) graph) tG m D tD k f H tH n g.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    tdpo_step TG L tL Kc tK R tR l r G tG m D tD k f H tH n g /\
    gmor_inj L G m ==>
    step_facts L Kc D G l k f m /\ step_facts R Kc D H r k g n /\
    step_facts D Kc R H k r n g /\
    is_typed_gmor TG L tL G tG m /\ is_typed_gmor TG D tD G tG f /\
    is_typed_gmor TG R tR H tH n /\ is_typed_gmor TG D tD H tH g
Proof
  rpt gen_tac >> strip_tac >>
  fs[tdpo_step_def, is_tprod_def] >>
  `step_facts L Kc D G l k f m` by (irule fagt_3_37_aux_1 >> metis_tac[]) >>
  `step_facts R Kc D H r k g n` by (irule fagt_3_37_aux_1 >> metis_tac[]) >>
  `is_typed_gmor TG D tD G tG f /\ is_typed_gmor TG R tR H tH n /\
   is_typed_gmor TG D tD H tH g /\ is_typed_gmor TG Kc tK D tD k`
    by fs[fagt_2_16_def, GraphsTG_def] >>
  `is_typed_gmor TG L tL G tG m` by fs[GraphsTG_def] >>
  asm_rewrite_tac[] >>
  `gmor_inj Kc D k` by
    (`is_gmor Kc D k /\ is_gmor Kc L l` by fs[fagt_2_6_mor_def] >>
     `(!a. a IN Kc.V ==> f.fV (k.fV a) = m.fV (l.fV a)) /\
      (!a. a IN Kc.E ==> f.fE (k.fE a) = m.fE (l.fE a))` by
       (qpat_x_assum `step_facts L _ _ _ _ _ _ _` mp_tac >>
        rewrite_tac[step_facts_def] >> strip_tac >>
        qpat_x_assum `gmor_comp Kc f k = gmor_comp Kc m l`
          (strip_assume_tac o MATCH_MP fagt_3_18_aux_compeq) >>
        asm_rewrite_tac[]) >>
     `(!a. a IN Kc.V ==> l.fV a IN L.V) /\ (!a. a IN Kc.E ==> l.fE a IN L.E)`
       by (qpat_x_assum `is_gmor Kc L l` mp_tac >> simp[fagt_2_4_def]) >>
     rpt (qpat_x_assum `step_facts _ _ _ _ _ _ _ _` kall_tac) >>
     rpt (qpat_x_assum `is_pushout _ _ _ _` kall_tac) >>
     rpt (qpat_x_assum `is_typed_gmor _ _ _ _ _ _` kall_tac) >>
     rpt (qpat_x_assum `is_typed_graph _ _ _` kall_tac) >>
     rpt (qpat_x_assum `gmor_inj _ _ _` (strip_assume_tac o REWRITE_RULE[fagt_2_4_inj_def])) >>
     asm_rewrite_tac[fagt_2_4_inj_def] >> metis_tac[]) >>
  irule fagt_3_37_aux_1 >>
  metis_tac[fagt_2_25_c1_aux_po_swap]
QED

(* aux for 3.37: the facts of a direct transformation on one sort of items *)
Definition g337_facts_def:
  g337_facts KS LS RS DS GS HS l r m f g n tL tR tD tG tH <=>
    (!c. c IN DS ==> f c IN GS /\ g c IN HS /\ tG (f c) = tD c /\ tH (g c) = tD c) /\
    (!c1 c2. c1 IN DS /\ c2 IN DS /\ f c1 = f c2 ==> c1 = c2) /\
    (!c1 c2. c1 IN DS /\ c2 IN DS /\ g c1 = g c2 ==> c1 = c2) /\
    (!b. b IN LS ==> m b IN GS /\ tG (m b) = tL b) /\
    (!b. b IN RS ==> n b IN HS /\ tH (n b) = tR b) /\
    (!b1 b2. b1 IN RS /\ b2 IN RS /\ n b1 = n b2 ==> b1 = b2) /\
    (!a. a IN KS ==> ?c. c IN DS /\ f c = m (l a) /\ g c = n (r a)) /\
    (!a. a IN KS ==> l a IN LS /\ r a IN RS) /\
    (!b c. b IN LS /\ c IN DS /\ m b = f c ==> ?a. a IN KS /\ l a = b) /\
    (!z. z IN GS ==> (?c. c IN DS /\ f c = z) \/ ?b. b IN LS /\ m b = z) /\
    (!y. y IN HS ==> (?c. c IN DS /\ g c = y) \/ ?b. b IN RS /\ n b = y)
End

(* aux for 3.37: a direct transformation at an injective match has the facts on nodes and on edges *)
Theorem fagt_3_37_aux_3:
  !TG L tL Kc tK R tR l r (G : ('v,'e) graph) tG m D tD k f H tH n g.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    tdpo_step TG L tL Kc tK R tR l r G tG m D tD k f H tH n g /\
    gmor_inj L G m ==>
    wf_graph L /\ wf_graph R /\ wf_graph D /\ wf_graph G /\ wf_graph H /\
    is_typed_graph TG G tG /\ is_typed_graph TG H tH /\
    is_gmor D G f /\ is_gmor D H g /\
    g337_facts Kc.V L.V R.V D.V G.V H.V l.fV r.fV m.fV f.fV g.fV n.fV
               tL.fV tR.fV tD.fV tG.fV tH.fV /\
    g337_facts Kc.E L.E R.E D.E G.E H.E l.fE r.fE m.fE f.fE g.fE n.fE
               tL.fE tR.fE tD.fE tG.fE tH.fE
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_3_37_aux_2 >> strip_tac >>
  `(!b1 b2. b1 IN R.V /\ b2 IN R.V /\ n.fV b1 = n.fV b2 ==> b1 = b2) /\
   (!b1 b2. b1 IN R.E /\ b2 IN R.E /\ n.fE b1 = n.fE b2 ==> b1 = b2)` by
    (qpat_x_assum `step_facts D _ _ _ _ _ _ _` mp_tac >>
     rewrite_tac[step_facts_def] >> strip_tac >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `step_facts D _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `tdpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
  rpt (qpat_x_assum `step_facts _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [step_facts_def])) >>
  rpt (qpat_x_assum `gmor_comp _ _ _ = gmor_comp _ _ _`
       (strip_assume_tac o MATCH_MP fagt_3_18_aux_compeq)) >>
  rpt (qpat_x_assum `is_typed_gmor _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_6_mor_def])) >>
  rpt (qpat_x_assum `gmor_inj _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_4_inj_def])) >>
  asm_rewrite_tac[] >>
  imp_res_tac fagt_3_37_aux_0 >>
  rpt (qpat_x_assum `is_gmor _ _ _` kall_tac) >>
  rpt (qpat_x_assum `wf_graph _` kall_tac) >>
  rpt (qpat_x_assum `is_typed_graph _ _ _` kall_tac) >>
  rpt (qpat_x_assum `INFINITE _` kall_tac) >>
  rewrite_tac[g337_facts_def] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> metis_tac[]
QED

(* aux for 3.37: on one sort, a step that deletes nothing embeds G into H, onto the items of low creation layer *)
Theorem fagt_3_37_aux_4:
  !KS LS RS DS GS HS l r m f g n tL tR tD tG tH (w : 'c -> num) k.
    g337_facts KS LS RS DS GS HS l r m f g n tL tR tD tG tH /\
    (!b. b IN LS ==> ?a. a IN KS /\ l a = b) /\
    (!b. b IN RS /\ (!a. a IN KS ==> r a <> b) ==> k < w (tR b)) ==>
    ?h. (!c. c IN DS ==> h (f c) = g c) /\
        (!z. z IN GS ==> ?c. c IN DS /\ f c = z) /\
        (!z. z IN GS ==> h z IN HS /\ tH (h z) = tG z) /\
        (!z1 z2. z1 IN GS /\ z2 IN GS /\ h z1 = h z2 ==> z1 = z2) /\
        (!a. a IN KS ==> h (m (l a)) = n (r a)) /\
        (!y. y IN HS /\ w (tH y) <= k ==> ?z. z IN GS /\ h z = y)
Proof
  rewrite_tac[g337_facts_def] >> rpt strip_tac >>
  qexists_tac `\z. g (@c. c IN DS /\ f c = z)` >> BETA_TAC >>
  `!c. c IN DS ==> (@c'. c' IN DS /\ f c' = f c) = c` by
    (rpt strip_tac >> SELECT_ELIM_TAC >> metis_tac[]) >>
  `!z. z IN GS ==> ?c. c IN DS /\ f c = z` by metis_tac[] >>
  rpt conj_tac
  >- simp[]
  >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >> res_tac >> gvs[])
  >- (rpt strip_tac >>
      `?c1. c1 IN DS /\ f c1 = z1` by metis_tac[] >>
      `?c2. c2 IN DS /\ f c2 = z2` by metis_tac[] >>
      gvs[] >> metis_tac[])
  >- (rpt strip_tac >>
      `?c. c IN DS /\ f c = m (l a) /\ g c = n (r a)` by metis_tac[] >>
      qpat_x_assum `f c = _` (SUBST1_TAC o SYM) >> simp[])
  >> rpt strip_tac >>
  `(?c. c IN DS /\ g c = y) \/ ?b. b IN RS /\ n b = y` by metis_tac[]
  >- (qexists_tac `f c` >> simp[])
  >> Cases_on `?a. a IN KS /\ r a = b`
  >- (fs[] >>
      `?c. c IN DS /\ f c = m (l a) /\ g c = n (r a)` by metis_tac[] >>
      qexists_tac `f c` >> simp[] >> metis_tac[])
  >> `k < w (tR b)` by metis_tac[] >>
  `tH (n b) = tR b` by metis_tac[] >>
  gvs[]
QED

(* aux for 3.37: on one sort, the items of low deletion layer do not grow, and shrink when one is deleted *)
Theorem fagt_3_37_aux_5:
  !KS LS RS DS GS HS l r m f g n tL tR tD tG tH (w : 'c -> num) k.
    g337_facts KS LS RS DS GS HS l r m f g n tL tR tD tG tH /\
    FINITE GS /\ FINITE RS /\
    (!b. b IN RS /\ (!a. a IN KS ==> r a <> b) ==> k < w (tR b)) ==>
    FINITE HS /\
    CARD {y | y IN HS /\ w (tH y) <= k} <= CARD {x | x IN GS /\ w (tG x) <= k} /\
    (!b. b IN LS /\ (!a. a IN KS ==> l a <> b) /\ w (tL b) <= k ==>
         CARD {y | y IN HS /\ w (tH y) <= k} < CARD {x | x IN GS /\ w (tG x) <= k})
Proof
  rewrite_tac[g337_facts_def] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `XG = {x | x IN GS /\ w (tG x) <= k}` >>
  qabbrev_tac `XH = {y | y IN HS /\ w (tH y) <= k}` >>
  qabbrev_tac `Dk = {c | c IN DS /\ w (tD c) <= k}` >>
  `FINITE XG` by (irule SUBSET_FINITE >> qexists_tac `GS` >> simp[Abbr `XG`, SUBSET_DEF]) >>
  `INJ f DS GS` by (simp[INJ_DEF] >> metis_tac[]) >>
  `FINITE DS` by metis_tac[FINITE_INJ] >>
  `FINITE Dk` by (irule SUBSET_FINITE >> qexists_tac `DS` >> simp[Abbr `Dk`, SUBSET_DEF]) >>
  `HS SUBSET IMAGE g DS UNION IMAGE n RS` by (simp[SUBSET_DEF] >> metis_tac[]) >>
  `FINITE HS` by (irule SUBSET_FINITE >> qexists_tac `IMAGE g DS UNION IMAGE n RS` >> simp[]) >>
  `XH SUBSET IMAGE g Dk` by
    (simp[SUBSET_DEF, Abbr `XH`, Abbr `Dk`] >> rpt strip_tac >>
     `(?c. c IN DS /\ g c = x) \/ ?b. b IN RS /\ n b = x` by metis_tac[]
     >- (qexists_tac `c` >> gvs[] >> metis_tac[])
     >> Cases_on `?a. a IN KS /\ r a = b`
     >- (fs[] >>
         `?c. c IN DS /\ f c = m (l a) /\ g c = n (r a)` by metis_tac[] >>
         qexists_tac `c` >> gvs[] >> metis_tac[])
     >> `k < w (tR b)` by metis_tac[] >>
     `tH (n b) = tR b` by metis_tac[] >> gvs[]) >>
  `CARD XH <= CARD Dk` by
    (irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `CARD (IMAGE g Dk)` >>
     simp[CARD_IMAGE] >> irule CARD_SUBSET >> simp[]) >>
  `!z. z IN XG /\ (!c. c IN Dk ==> f c <> z) ==> CARD Dk < CARD XG` by
    (rpt strip_tac >>
     `INJ f Dk (XG DELETE z)` by
       (simp[INJ_DEF, Abbr `Dk`, Abbr `XG`] >> metis_tac[]) >>
     `CARD Dk <= CARD (XG DELETE z)` by (irule INJ_CARD >> simp[] >> metis_tac[]) >>
     `CARD XG <> 0` by (strip_tac >> gvs[CARD_EQ_0]) >>
     `CARD (XG DELETE z) = CARD XG - 1` by simp[CARD_DELETE] >>
     decide_tac) >>
  `CARD Dk <= CARD XG` by
    (`INJ f Dk XG` by (simp[INJ_DEF, Abbr `Dk`, Abbr `XG`] >> metis_tac[]) >>
     irule INJ_CARD >> simp[] >> metis_tac[]) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- decide_tac
  >> rpt strip_tac >>
  `CARD Dk < CARD XG` suffices_by decide_tac >>
  first_x_assum irule >> qexists_tac `m b` >>
  conj_tac
  >- (simp[Abbr `Dk`] >> rpt strip_tac >> metis_tac[])
  >> simp[Abbr `XG`] >> metis_tac[]
QED

(* aux for 3.37: a map defined through the injective f : D -> G preserves sources and targets *)
Theorem fagt_3_37_aux_6a:
  !(D : ('v,'e) graph) (G : ('v,'e) graph) (H : ('v,'e) graph) f g hV hE.
    wf_graph D /\ is_gmor D G f /\ is_gmor D H g /\
    (!c. c IN D.V ==> hV (f.fV c) = g.fV c) /\
    (!c. c IN D.E ==> hE (f.fE c) = g.fE c) /\
    (!z. z IN G.E ==> ?c. c IN D.E /\ f.fE c = z) ==>
    !e. e IN G.E ==> hV (G.s e) = H.s (hE e) /\ hV (G.t e) = H.t (hE e)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `?c. c IN D.E /\ f.fE c = e` by metis_tac[] >>
  fs[fagt_2_1_def, fagt_2_4_def] >> metis_tac[]
QED

(* aux for 3.37: an injective typed morphism from its two maps *)
Theorem fagt_3_37_aux_6b:
  !TG (G : ('v,'e) graph) tG (H : ('v,'e) graph) tH hV hE.
    wf_graph G /\ is_typed_graph TG G tG /\ is_typed_graph TG H tH /\
    (!z. z IN G.V ==> hV z IN H.V /\ tH.fV (hV z) = tG.fV z) /\
    (!z. z IN G.E ==> hE z IN H.E /\ tH.fE (hE z) = tG.fE z) /\
    (!z1 z2. z1 IN G.V /\ z2 IN G.V /\ hV z1 = hV z2 ==> z1 = z2) /\
    (!z1 z2. z1 IN G.E /\ z2 IN G.E /\ hE z1 = hE z2 ==> z1 = z2) /\
    (!e. e IN G.E ==> hV (G.s e) = H.s (hE e) /\ hV (G.t e) = H.t (hE e)) ==>
    gmor_inj G H <| fV := restrict G.V hV ; fE := restrict G.E hE |> /\
    is_typed_gmor TG G tG H tH <| fV := restrict G.V hV ; fE := restrict G.E hE |>
Proof
  rpt gen_tac >> strip_tac >>
  `!e. e IN G.E ==> G.s e IN G.V /\ G.t e IN G.V` by fs[fagt_2_1_def] >>
  `is_gmor G H <| fV := restrict G.V hV ; fE := restrict G.E hE |>` by
    simp[fagt_2_4_def, restrict_def] >>
  asm_rewrite_tac[fagt_2_4_inj_def, fagt_2_6_mor_def] >>
  simp[restrict_def] >> metis_tac[]
QED

(* aux for 3.37: a step that deletes nothing embeds G into H, onto the items of low creation layer *)
Theorem fagt_3_37_aux_6:
  !TG L tL Kc tK R tR l r (G : ('v,'e) graph) tG m D tD kk f H tH n g
     (wV : 'vt -> num) (wE : 'et -> num) k.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    tdpo_step TG L tL Kc tK R tR l r G tG m D tD kk f H tH n g /\
    gmor_inj L G m /\
    (!b. b IN L.V ==> ?a. a IN Kc.V /\ l.fV a = b) /\
    (!b. b IN L.E ==> ?a. a IN Kc.E /\ l.fE a = b) /\
    (!b. b IN R.V /\ (!a. a IN Kc.V ==> r.fV a <> b) ==> k < wV (tR.fV b)) /\
    (!b. b IN R.E /\ (!a. a IN Kc.E ==> r.fE a <> b) ==> k < wE (tR.fE b)) ==>
    ?h. gmor_inj G H h /\ is_typed_gmor TG G tG H tH h /\
        (!a. a IN Kc.V ==> h.fV (m.fV (l.fV a)) = n.fV (r.fV a)) /\
        (!a. a IN Kc.E ==> h.fE (m.fE (l.fE a)) = n.fE (r.fE a)) /\
        (!y. y IN H.V /\ wV (tH.fV y) <= k ==> ?z. z IN G.V /\ h.fV z = y) /\
        (!y. y IN H.E /\ wE (tH.fE y) <= k ==> ?z. z IN G.E /\ h.fE z = y)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_3_37_aux_3 >> strip_tac >>
  `(!a. a IN Kc.V ==> m.fV (l.fV a) IN G.V) /\
   (!a. a IN Kc.E ==> m.fE (l.fE a) IN G.E)` by
    (rpt (qpat_x_assum `g337_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
          (strip_assume_tac o REWRITE_RULE [g337_facts_def])) >>
     rpt strip_tac >> res_tac >> res_tac) >>
  qpat_x_assum `tdpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `gmor_inj L G m` kall_tac >>
  rpt (qpat_x_assum `INFINITE _` kall_tac) >>
  qpat_x_assum `g337_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (fn thE =>
  qpat_x_assum `g337_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (fn thV =>
    qspecl_then [`wV`,`k`] mp_tac
      (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] fagt_3_37_aux_4) thV) >>
    (impl_tac >- (first_assum ACCEPT_TAC ORELSE (rpt strip_tac >> res_tac >> metis_tac[]))) >>
    (impl_tac >- (first_assum ACCEPT_TAC ORELSE (rpt strip_tac >> res_tac >> metis_tac[]))) >>
    disch_then (qx_choose_then `hV` strip_assume_tac) >>
    qspecl_then [`wE`,`k`] mp_tac
      (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] fagt_3_37_aux_4) thE) >>
    (impl_tac >- (first_assum ACCEPT_TAC ORELSE (rpt strip_tac >> res_tac >> metis_tac[]))) >>
    (impl_tac >- (first_assum ACCEPT_TAC ORELSE (rpt strip_tac >> res_tac >> metis_tac[]))) >>
    disch_then (qx_choose_then `hE` strip_assume_tac))) >>
  rpt (qpat_x_assum `!b. b IN _ ==> ?a. _ /\ l._ a = b` kall_tac) >>
  rpt (qpat_x_assum `!b. b IN _ /\ _ ==> k < _` kall_tac) >>
  qexists_tac `<| fV := restrict G.V hV ; fE := restrict G.E hE |>` >>
  qspecl_then [`D`,`G`,`H`,`f`,`g`,`hV`,`hE`] mp_tac fagt_3_37_aux_6a >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qspecl_then [`TG`,`G`,`tG`,`H`,`tH`,`hV`,`hE`] mp_tac fagt_3_37_aux_6b >>
  (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >> strip_tac >>
  asm_rewrite_tac[] >> simp_tac (srw_ss()) [restrict_def] >>
  rpt (qpat_x_assum `gmor_inj _ _ _` kall_tac) >>
  rpt (qpat_x_assum `is_typed_gmor _ _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `is_gmor _ _ _` kall_tac) >>
  rpt (qpat_x_assum `wf_graph _` kall_tac) >>
  metis_tac[]
QED
