Theory graph3_37

Ancestors graph3_37c graph3_37b graph3_37a graph2_1 graph2_2 graph3_1 graph3_2 graph3_18 graph3_36u1 pred_set

(* aux for 3.37: G => H by a production of layer k, injective match m, m |= NACs *)
Definition g337_step_def:
  g337_step TG P pl NACp k (G,tG) (H,tH) <=>
    ?L tL K tK R tR l r m D tD kk f n g.
      ((L,tL),(K,tK),(R,tR),l,r) IN P /\
      pl ((L,tL),(K,tK),(R,tR),l,r) = k /\
      tdpo_step TG L tL K tK R tR l r G tG m D tD kk f H tH n g /\
      gmor_inj L G m /\
      !N tN x. (N,tN,x) IN NACp ((L,tL),(K,tK),(R,tR),l,r) ==>
        ~(?q. gmor_inj N G q /\ is_typed_gmor TG N tN G tG q /\
              gmor_comp L q x = m)
End

(* aux for 3.37: an infinite layer-ordered sequence of steps from G0 *)
Definition g337_inf_seq_def:
  g337_inf_seq TG P pl NACp k0 G0 seq lay <=>
    seq 0 = G0 /\
    (!k. k < lay 0 ==> !H. ~g337_step TG P pl NACp k G0 H) /\
    (!i. g337_step TG P pl NACp (lay i) (seq i) (seq (SUC i)) /\
         lay i <= lay (SUC i) /\ lay (SUC i) <= k0 /\
         !k. lay i <= k /\ k < lay (SUC i) ==>
             !H. ~g337_step TG P pl NACp k (seq (SUC i)) H)
End

(* aux for 3.37: the number of items of G with deletion layer at most k *)
Definition g337_mu_def:
  g337_mu dl k (G : ('v,'e) graph, tG : ('v,'vt,'e,'et) gmor) =
    CARD {v | v IN G.V /\ dl (G336Node (tG.fV v) : ('vt,'et) g336_item) <= k} +
    CARD {e | e IN G.E /\ dl (G336Edge (tG.fE e) : ('vt,'et) g336_item) <= k}
End

(* aux for 3.37: a step keeps the graph well-formed and finite, and in a deletion layer the number of items of low deletion layer drops *)
Theorem fagt_3_37_aux_17:
  !TG P S tS pl k0 NACp cl dl del k (G : ('v,'e) graph) tG H tH.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    fagt_3_36_u1 (TG,P,S,tS) pl k0 NACp cl dl del /\
    wf_graph G /\ g336_fin_graph G /\
    g337_step TG P pl NACp k (G,tG) (H,tH) ==>
    wf_graph H /\ g336_fin_graph H /\
    (del k ==> g337_mu dl k (H,tH) < g337_mu dl k (G,tG))
Proof
  rpt gen_tac >> strip_tac >>
  fs[g337_step_def] >>
  rename1 `((L,tL),(Kc,tK),(R,tR),l,r) IN P` >>
  drule_all fagt_3_37_aux_13 >>
  qpat_x_assum `pl _ = k` (fn th => rewrite_tac[th]) >> strip_tac >>
  drule_all fagt_3_37_aux_3 >> strip_tac >>
  `FINITE G.V /\ FINITE G.E /\ FINITE R.V /\ FINITE R.E` by fs[g336_fin_graph_def] >>
  asm_rewrite_tac[] >>
  qpat_x_assum `g337_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (fn thE =>
  qpat_x_assum `g337_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (fn thV =>
    reverse (Cases_on `del k`)
    >- (qspecl_then [`\t. 1n`,`0`] mp_tac
          (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] fagt_3_37_aux_5) thV) >>
        qspecl_then [`\t. 1n`,`0`] mp_tac
          (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] fagt_3_37_aux_5) thE) >>
        asm_simp_tac (srw_ss()) [g336_fin_graph_def])
    >> qspecl_then [`\t. dl (G336Node t)`,`k`] mp_tac
          (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] fagt_3_37_aux_5) thV) >>
       qspecl_then [`\t. dl (G336Edge t)`,`k`] mp_tac
          (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] fagt_3_37_aux_5) thE))) >>
  asm_rewrite_tac[] >> BETA_TAC >>
  `!t. cl t <= dl t` by rfs[] >>
  (impl_tac >- (rpt strip_tac >> irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
                qexists_tac `cl (G336Edge (tR.fE b))` >> simp[])) >>
  strip_tac >>
  (impl_tac >- (rpt strip_tac >> irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
                qexists_tac `cl (G336Node (tR.fV b))` >> simp[])) >>
  strip_tac >>
  asm_rewrite_tac[g336_fin_graph_def, g337_mu_def] >>
  `(?b. b IN L.V /\ (!a. a IN Kc.V ==> l.fV a <> b) /\ dl (G336Node (tL.fV b)) <= k) \/
   (?b. b IN L.E /\ (!a. a IN Kc.E ==> l.fE a <> b) /\ dl (G336Edge (tL.fE b)) <= k)`
    by rfs[]
  >- (`CARD {y | y IN H.V /\ dl (G336Node (tH.fV y)) <= k} <
       CARD {x | x IN G.V /\ dl (G336Node (tG.fV x)) <= k}` by metis_tac[] >>
      decide_tac)
  >> `CARD {y | y IN H.E /\ dl (G336Edge (tH.fE y)) <= k} <
      CARD {x | x IN G.E /\ dl (G336Edge (tG.fE x)) <= k}` by metis_tac[] >>
  decide_tac
QED

(* aux for 3.37: in a nondeletion layer the number of pairs (p, NAC-satisfying match) drops at every step *)
Theorem fagt_3_37_aux_18:
  !TG P S tS pl k0 NACp cl dl del k (G : ('v,'e) graph) tG H tH.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    fagt_3_36_u1 (TG,P,S,tS) pl k0 NACp cl dl del /\
    wf_graph G /\ g336_fin_graph G /\ ~del k /\
    g337_step TG P pl NACp k (G,tG) (H,tH) ==>
    CARD (g337_pm TG P pl NACp k H tH) < CARD (g337_pm TG P pl NACp k G tG)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_graph H` by metis_tac[fagt_3_37_aux_17] >>
  `FINITE (g337_pm TG P pl NACp k G tG)` by
    (irule fagt_3_37_aux_9 >> asm_rewrite_tac[] >>
     qpat_x_assum `fagt_3_36_u1 _ _ _ _ _ _ _` mp_tac >>
     simp[fagt_3_36_u1_def, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  fs[g337_step_def] >>
  rename1 `((L,tL),(Kc,tK),(R,tR),l,r) IN P` >>
  drule_all fagt_3_37_aux_13 >>
  qpat_assum `pl _ = k` (fn th => rewrite_tac[th]) >>
  qabbrev_tac `p0 = ((L,tL),(Kc,tK),(R,tR),l,r)` >>
  asm_rewrite_tac[] >> strip_tac >>
  drule_all fagt_3_37_aux_14 >> strip_tac >>
  qspecl_then [`TG`,`L`,`tL`,`Kc`,`tK`,`R`,`tR`,`l`,`r`,`G`,`tG`,`m`,`D`,`tD`,`kk`,`f`,`H`,`tH`,`n`,`g`,
               `\t. cl (G336Node t)`,`\t. cl (G336Edge t)`,`k`] mp_tac fagt_3_37_aux_6 >>
  BETA_TAC >> (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `wf_graph L /\ wf_graph R` by metis_tac[is_tprod_def] >>
  `is_gmor L G m` by metis_tac[fagt_2_4_inj_def] >>
  `!p m'. (p,m') IN g337_pm TG P pl NACp k H tH ==>
          ?m0. (p,m0) IN g337_pm TG P pl NACp k G tG /\
               gmor_comp (FST (FST p)) h m0 = m'` by
    (rpt strip_tac >> irule fagt_3_37_aux_16 >> asm_rewrite_tac[] >> metis_tac[]) >>
  qabbrev_tac `pmG = g337_pm TG P pl NACp k G tG` >>
  qabbrev_tac `pmH = g337_pm TG P pl NACp k H tH` >>
  qabbrev_tac `phi = \y. (FST y, @m0. (FST y,m0) IN pmG /\
                               gmor_comp (FST (FST (FST y))) h m0 = SND y)` >>
  `!q m'. (q,m') IN pmH ==>
          phi (q,m') IN pmG /\ FST (phi (q,m')) = q /\
          gmor_comp (FST (FST q)) h (SND (phi (q,m'))) = m'` by
    (rpt gen_tac >> strip_tac >> simp[Abbr `phi`] >>
     SELECT_ELIM_TAC >> rewrite_tac[] >> metis_tac[]) >>
  `(p0,m) IN pmG` by
    (simp[Abbr `pmG`, g337_pm_def, Abbr `p0`, g337_msat_def] >> metis_tac[]) >>
  `~g337_msat TG (NACp p0) L tL H tH (gmor_comp L h m)` by
    (irule fagt_3_37_aux_12 >> asm_rewrite_tac[] >>
     (conj_tac >- (qexists_tac `G` >> first_assum ACCEPT_TAC)) >>
     qexistsl_tac [`Kc`,`N`,`R`,`l`,`n`,`n'`,`r`,`tN`,`tR`,`x`] >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `!y. y IN pmH ==> phi y <> (p0,m)` by
    (Cases >> rpt strip_tac >>
     rename1 `(q,m') IN pmH` >>
     `FST (phi (q,m')) = q /\ gmor_comp (FST (FST q)) h (SND (phi (q,m'))) = m'`
       by metis_tac[] >>
     qpat_x_assum `~g337_msat _ _ _ _ _ _ _` mp_tac >>
     qpat_x_assum `(q,m') IN pmH` mp_tac >>
     rpt (qpat_x_assum `!q m'. _` kall_tac) >>
     gvs[] >>
     simp[Abbr `pmH`, g337_pm_def, Abbr `p0`]) >>
  `!y1 y2. y1 IN pmH /\ y2 IN pmH /\ phi y1 = phi y2 ==> y1 = y2` by
    (Cases >> Cases >> strip_tac >>
     res_tac >> rpt (qpat_x_assum `!q m'. _` kall_tac) >>
     rpt (qpat_x_assum `!y. _` kall_tac) >>
     gvs[]) >>
  irule fagt_3_37_aux_15 >> asm_rewrite_tac[] >>
  qexistsl_tac [`phi`,`(p0,m)`] >> asm_rewrite_tac[] >>
  Cases >> strip_tac >> res_tac >> asm_rewrite_tac[]
QED

(* aux for 3.37: a measure per layer that drops at every step from a well-formed finite graph rules out infinite layered sequences *)
Theorem fagt_3_37_aux_19:
  !TG P pl NACp k0 (G0 : ('v,'e) graph # ('v,'vt,'e,'et) gmor) Iv mu.
    Iv G0 /\
    (!k G H. Iv G /\ g337_step TG P pl NACp k G H ==> Iv H /\ mu k H < mu k G) ==>
    ~?seq lay. g337_inf_seq TG P pl NACp k0 G0 seq lay
Proof
  rpt strip_tac >>
  fs[g337_inf_seq_def] >>
  `!i. Iv (seq i)` by (Induct >> metis_tac[]) >>
  `!i. lay i <= k0` by (Cases >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `WF ($< LEX $<)` by simp[pairTheory.WF_LEX, prim_recTheory.WF_LESS] >>
  fs[relationTheory.WF_DEF] >>
  first_x_assum (qspec_then `\x. ?i. x = (k0 - lay i, mu (lay i) (seq i))` mp_tac) >>
  simp[PULL_EXISTS] >>
  gen_tac >> Cases_on `?i. min = (k0 - lay i, mu (lay i) (seq i))` >> gvs[] >>
  disj2_tac >> qexists_tac `SUC i` >> simp[pairTheory.LEX_DEF] >>
  `lay i <= lay (SUC i) /\ lay (SUC i) <= k0 /\ lay i <= k0 /\
   g337_step TG P pl NACp (lay i) (seq i) (seq (SUC i))` by metis_tac[] >>
  Cases_on `lay i = lay (SUC i)`
  >- (`mu (lay i) (seq (SUC i)) < mu (lay i) (seq i)` by metis_tac[] >>
      metis_tac[]) >>
  disj1_tac >> decide_tac
QED

(* Thm 3.37 p63 l26 | deps: Def 3.36-u1, Def 3.4, Def 3.47, Def 12.15, Thm 12.26 | proof: own *)
Theorem fagt_3_37:
  !TG P (S : ('v,'e) graph) tS pl k0 NACp cl dl del.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    fagt_3_36_u1 (TG,P,S,tS) pl k0 NACp cl dl del ==>
    ~?seq lay. g337_inf_seq TG P pl NACp k0 (S,tS) seq lay
Proof
  rpt gen_tac >> strip_tac >>
  irule fagt_3_37_aux_19 >>
  qexistsl_tac [`\G. wf_graph (FST G) /\ g336_fin_graph (FST G)`,
                `\k G. if del k then g337_mu dl k G
                       else CARD (g337_pm TG P pl NACp k (FST G) (SND G))`] >>
  BETA_TAC >> conj_tac
  >- fs[fagt_3_36_u1_def, is_typed_graph_grammar_def]
  >> simp[pairTheory.FORALL_PROD] >> rpt gen_tac >> strip_tac >>
  rename1 `g337_step TG P pl NACp k (G,tG) (H,tH)` >>
  drule_all fagt_3_37_aux_17 >> strip_tac >> asm_rewrite_tac[] >>
  Cases_on `del k` >> asm_rewrite_tac[] >- res_tac >>
  irule fagt_3_37_aux_18 >> asm_rewrite_tac[] >> metis_tac[]
QED
