Theory graph3_37c

Ancestors graph3_37b graph3_37a graph2_1 graph2_2 graph3_1 graph3_2 graph3_18 graph3_36u1 pred_set

(* aux for 3.37: what Def 3.36-u1 gives for one production *)
Theorem fagt_3_37_aux_13:
  !TG P S tS pl k0 NACp cl dl del (L : ('v,'e) graph) tL Kc tK R tR l r.
    fagt_3_36_u1 (TG,P,S,tS) pl k0 NACp cl dl del /\
    ((L,tL),(Kc,tK),(R,tR),l,r) IN P ==>
    wf_graph TG /\ is_tprod TG L tL Kc tK R tR l r /\
    g336_fin_graph L /\ g336_fin_graph R /\
    (!N tN x. (N,tN,x) IN NACp ((L,tL),(Kc,tK),(R,tR),l,r) ==>
              wf_graph N /\ is_gmor L N x) /\
    (!b. b IN R.V /\ (!a. a IN Kc.V ==> r.fV a <> b) ==>
         pl ((L,tL),(Kc,tK),(R,tR),l,r) < cl (G336Node (tR.fV b))) /\
    (!b. b IN R.E /\ (!a. a IN Kc.E ==> r.fE a <> b) ==>
         pl ((L,tL),(Kc,tK),(R,tR),l,r) < cl (G336Edge (tR.fE b))) /\
    (del (pl ((L,tL),(Kc,tK),(R,tR),l,r)) ==>
       (!t. cl t <= dl t) /\
       ((?b. b IN L.V /\ (!a. a IN Kc.V ==> l.fV a <> b) /\
             dl (G336Node (tL.fV b)) <= pl ((L,tL),(Kc,tK),(R,tR),l,r)) \/
        (?b. b IN L.E /\ (!a. a IN Kc.E ==> l.fE a <> b) /\
             dl (G336Edge (tL.fE b)) <= pl ((L,tL),(Kc,tK),(R,tR),l,r)))) /\
    (~del (pl ((L,tL),(Kc,tK),(R,tR),l,r)) ==>
       (!b. b IN L.V ==> ?a. a IN Kc.V /\ l.fV a = b) /\
       (!b. b IN L.E ==> ?a. a IN Kc.E /\ l.fE a = b) /\
       (!b. b IN L.V ==> cl (G336Node (tL.fV b)) <= pl ((L,tL),(Kc,tK),(R,tR),l,r)) /\
       (!b. b IN L.E ==> cl (G336Edge (tL.fE b)) <= pl ((L,tL),(Kc,tK),(R,tR),l,r)) /\
       ?N tN x n'. (N,tN,x) IN NACp ((L,tL),(Kc,tK),(R,tR),l,r) /\
          is_typed_gmor TG N tN R tR n' /\ gmor_inj N R n' /\
          (!v. v IN Kc.V ==> n'.fV (x.fV (l.fV v)) = r.fV v) /\
          (!e. e IN Kc.E ==> n'.fE (x.fE (l.fE e)) = r.fE e))
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `p = ((L,tL),(Kc,tK),(R,tR),l,r)` >>
  fs[fagt_3_36_u1_def, is_typed_graph_grammar_def, is_tgts_def] >>
  first_x_assum (qspecl_then [`L`,`tL`,`Kc`,`tK`,`R`,`tR`,`l`,`r`] mp_tac) >>
  first_x_assum (qspecl_then [`L`,`tL`,`Kc`,`tK`,`R`,`tR`,`l`,`r`] mp_tac) >>
  simp[] >> ntac 2 strip_tac >>
  conj_tac >- (rpt strip_tac >> res_tac >> fs[fagt_2_6_mor_def]) >>
  Cases_on `del (pl p)` >> fs[]
  >- (fs[g336_del_conds_def, Abbr `p`, g336_deletes_def, g336_creates_def,
         arithmeticTheory.GREATER_DEF] >>
      rpt strip_tac >> gvs[] >> metis_tac[])
  >> fs[g336_nondel_conds_def, Abbr `p`, g336_deletes_def, g336_creates_def,
        g336_item_of_def, arithmeticTheory.GREATER_DEF] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 3.37: the comatch of a step at an injective match is injective and typed *)
Theorem fagt_3_37_aux_14:
  !TG L tL Kc tK R tR l r (G : ('v,'e) graph) tG m D tD k f H tH n g.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    tdpo_step TG L tL Kc tK R tR l r G tG m D tD k f H tH n g /\
    gmor_inj L G m ==>
    gmor_inj R H n /\ is_typed_gmor TG R tR H tH n /\ is_typed_gmor TG L tL G tG m
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_3_37_aux_2 >> strip_tac >> asm_rewrite_tac[] >>
  qpat_x_assum `step_facts D _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[step_facts_def, fagt_2_4_inj_def] >> strip_tac >>
  asm_rewrite_tac[]
QED

(* aux for 3.37: a set that embeds into a finite set missing one element is smaller *)
Theorem fagt_3_37_aux_15:
  !(SG : 'a set) (SH : 'b set) phi z.
    FINITE SG /\ z IN SG /\
    (!y. y IN SH ==> phi y IN SG /\ phi y <> z) /\
    (!y1 y2. y1 IN SH /\ y2 IN SH /\ phi y1 = phi y2 ==> y1 = y2) ==>
    CARD SH < CARD SG
Proof
  rpt strip_tac >>
  `INJ phi SH (SG DELETE z)` by (simp[INJ_DEF] >> metis_tac[]) >>
  `FINITE (SG DELETE z)` by simp[] >>
  `CARD SH <= CARD (SG DELETE z)` by metis_tac[INJ_CARD] >>
  `CARD (SG DELETE z) = CARD SG - 1` by simp[CARD_DELETE] >>
  `CARD SG <> 0` by (strip_tac >> gvs[CARD_EQ_0]) >>
  decide_tac
QED

(* aux for 3.37: a NAC-satisfying match of a nondeletion-layer production into H comes from one into G *)
Theorem fagt_3_37_aux_16:
  !TG P S tS pl k0 NACp cl dl del (G : ('v,'e) graph) tG (H : ('v,'e) graph) tH h p m' k.
    fagt_3_36_u1 (TG,P,S,tS) pl k0 NACp cl dl del /\ ~del k /\
    wf_graph G /\ wf_graph H /\
    gmor_inj G H h /\ is_typed_gmor TG G tG H tH h /\
    (!y. y IN H.V /\ cl (G336Node (tH.fV y)) <= k ==> ?z. z IN G.V /\ h.fV z = y) /\
    (!y. y IN H.E /\ cl (G336Edge (tH.fE y)) <= k ==> ?z. z IN G.E /\ h.fE z = y) /\
    (p,m') IN g337_pm TG P pl NACp k H tH ==>
    ?m0. (p,m0) IN g337_pm TG P pl NACp k G tG /\
         gmor_comp (FST (FST p)) h m0 = m'
Proof
  rpt gen_tac >> strip_tac >>
  PairCases_on `p` >>
  rename1 `(((L,tL),(Kc,tK),(R,tR),l,r),m')` >>
  fs[g337_pm_def] >>
  drule_all fagt_3_37_aux_13 >> strip_tac >> rfs[] >>
  `wf_graph L` by fs[is_tprod_def] >>
  qpat_x_assum `g337_msat _ _ _ _ H _ _` (fn th =>
    strip_assume_tac (REWRITE_RULE [g337_msat_def] th) >> assume_tac th) >>
  `(!v. v IN L.V ==> m'.fV v IN H.V /\ tH.fV (m'.fV v) = tL.fV v) /\
   (!e. e IN L.E ==> m'.fE e IN H.E /\ tH.fE (m'.fE e) = tL.fE e)` by
    (qpat_x_assum `is_typed_gmor TG L tL H tH m'` mp_tac >>
     simp[fagt_2_6_mor_def, fagt_2_4_def]) >>
  qspecl_then [`TG`,`L`,`tL`,`G`,`tG`,`H`,`tH`,`h`,`m'`] mp_tac fagt_3_37_aux_10 >>
  (impl_tac >- (asm_rewrite_tac[] >> rpt strip_tac >> first_x_assum irule >> simp[])) >>
  strip_tac >> qexists_tac `m` >> asm_rewrite_tac[] >>
  irule fagt_3_37_aux_11 >> asm_rewrite_tac[] >>
  qexistsl_tac [`H`,`h`,`tH`] >> asm_rewrite_tac[] >> metis_tac[]
QED
