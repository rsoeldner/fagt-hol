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
