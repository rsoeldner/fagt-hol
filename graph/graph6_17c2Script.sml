Theory graph6_17c2

Ancestors graph6_17c1 agraph11_17 agraph11_11 hlr6_1 graph3_18 graph2_3 graph2_2 graph2_1 pred_set

(* aux for 6.17-c2: nodes {b,d} = {1,3} with edge set E (E = {} for B, E = {4} for C) *)
Definition g617_bd_def:
  g617_bd (E : num set) =
    <| V := {1n; 3n}; E := E;
       s := (\e. if e = 3 then 2 else if e = 4 then 1 else 0);
       t := (\e. if e = 3 then 0 else if e = 4 then 3 else 1) |>
End

(* aux for 6.17-c2: (B,K,C,D') is a pushout of the inclusions in Graphs *)
Theorem fagt_6_17_c2_aux_po_d:
  gpo (g617_bd {}) (g617_graph {1}) (g617_bd {4})
      (g617_incl (g617_bd {})) (g617_incl (g617_bd {}))
      (g617_graph {1;4})
      (g617_incl (g617_bd {4})) (g617_incl (g617_graph {1}))
Proof
  rw[gpo_def, fagt_2_4_def, fagt_2_1_def, g617_graph_def, g617_bd_def, g617_incl_def] >>
  TRY (rw[] >> NO_TAC) >>
  irule fagt_2_25_c2_aux_spo >>
  rw[g617_graph_def, g617_bd_def, g617_incl_def] >> rw[] >> fs[] >> metis_tac[]
QED

(* aux for 6.17-c2: (B,H,C,H') is a pushout of the inclusions in Graphs *)
Theorem fagt_6_17_c2_aux_po_k:
  gpo (g617_bd {}) (g617_graph {1;3}) (g617_bd {4})
      (g617_incl (g617_bd {})) (g617_incl (g617_bd {}))
      (g617_graph {1;3;4})
      (g617_incl (g617_bd {4})) (g617_incl (g617_graph {1;3}))
Proof
  rw[gpo_def, fagt_2_4_def, fagt_2_1_def, g617_graph_def, g617_bd_def, g617_incl_def] >>
  TRY (rw[] >> NO_TAC) >>
  irule fagt_2_25_c2_aux_spo >>
  rw[g617_graph_def, g617_bd_def, g617_incl_def] >> rw[] >> fs[] >> metis_tac[]
QED

(* aux for 6.17-c2: elementary facts of a pushout over d along an injective morphism *)
Theorem fagt_6_17_c2_aux_1:
  !EK D E m v n.
    4 NOTIN EK /\
    is_pushout Graphs (D, g617_graph EK, E, g617_graph (4 INSERT EK))
      (m,v) (n, g617_incl (g617_graph EK)) /\
    gmor_inj D (g617_graph EK) m ==>
    wf_graph D /\ wf_graph E /\ is_gmor D (g617_graph EK) m /\ is_gmor D E v /\
    is_gmor E (g617_graph (4 INSERT EK)) n /\
    (!a. a IN D.V ==> n.fV (v.fV a) = m.fV a) /\
    (!a. a IN D.E ==> n.fE (v.fE a) = m.fE a) /\
    (!a1 a2. a1 IN D.V /\ a2 IN D.V /\ m.fV a1 = m.fV a2 ==> a1 = a2) /\
    (!a1 a2. a1 IN D.E /\ a2 IN D.E /\ m.fE a1 = m.fE a2 ==> a1 = a2) /\
    (!c1 c2. c1 IN E.V /\ c2 IN E.V /\ n.fV c1 = n.fV c2 ==> c1 = c2) /\
    (!c1 c2. c1 IN E.E /\ c2 IN E.E /\ n.fE c1 = n.fE c2 ==> c1 = c2) /\
    (!c. c IN E.V ==> ?a. a IN D.V /\ m.fV a = n.fV c /\ v.fV a = c) /\
    (!c. c IN E.E /\ n.fE c <> 4 ==>
         ?a. a IN D.E /\ m.fE a = n.fE c /\ v.fE a = c) /\
    (?x. x IN E.E /\ n.fE x = 4)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`D`,`g617_graph EK`,`E`,`g617_graph (4 INSERT EK)`,`m`,`v`,`n`,
               `g617_incl (g617_graph EK)`] mp_tac fagt_3_18_aux_gpo >>
  impl_tac >- simp[] >> strip_tac >>
  `wf_graph D /\ wf_graph (g617_graph EK) /\ wf_graph E /\
   wf_graph (g617_graph (4 INSERT EK)) /\ is_gmor D E v /\
   is_gmor E (g617_graph (4 INSERT EK)) n /\
   is_gmor (g617_graph EK) (g617_graph (4 INSERT EK)) (g617_incl (g617_graph EK)) /\
   gmor_comp D n v = gmor_comp D (g617_incl (g617_graph EK)) m` by
    fs[fagt_2_16_def, Graphs_def] >>
  qspecl_then [`D`,`g617_graph EK`,`E`,`g617_graph (4 INSERT EK)`,`m`,`v`,`n`,
               `g617_incl (g617_graph EK)`,`D0`,`f0`,`m0`,`d`]
    mp_tac fagt_3_18_aux_transfer >>
  impl_tac >- asm_rewrite_tac[] >>
  rewrite_tac[step_facts_def] >> strip_tac >>
  `is_gmor D (g617_graph EK) m /\
   (!a1 a2. a1 IN D.V /\ a2 IN D.V /\ m.fV a1 = m.fV a2 ==> a1 = a2) /\
   (!a1 a2. a1 IN D.E /\ a2 IN D.E /\ m.fE a1 = m.fE a2 ==> a1 = a2)` by
    (qpat_x_assum `gmor_inj _ _ _` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def] >> strip_tac >> asm_rewrite_tac[]) >>
  `(!b. b IN (g617_graph EK).V ==> (g617_incl (g617_graph EK)).fV b = b) /\
   (!b. b IN (g617_graph EK).E ==> (g617_incl (g617_graph EK)).fE b = b)` by
    (rpt (pop_assum kall_tac) >> simp[g617_incl_def]) >>
  `(!a. a IN D.V ==> m.fV a IN (g617_graph EK).V) /\
   (!a. a IN D.E ==> m.fE a IN (g617_graph EK).E) /\
   (!c. c IN E.V ==> n.fV c IN (g617_graph EK).V) /\
   (!c. c IN E.E ==> n.fE c IN 4 INSERT EK)` by
    (qpat_x_assum `is_gmor D (g617_graph EK) m` mp_tac >>
     qpat_x_assum `is_gmor E _ n` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[fagt_2_4_def, g617_graph_def]) >>
  `(!a. a IN D.V ==> n.fV (v.fV a) = m.fV a) /\
   (!a. a IN D.E ==> n.fE (v.fE a) = m.fE a)` by
    (qpat_x_assum `gmor_comp D n v = _` mp_tac >>
     qpat_x_assum `!b. b IN (g617_graph EK).V ==> _` mp_tac >>
     qpat_x_assum `!b. b IN (g617_graph EK).E ==> _` mp_tac >>
     qpat_x_assum `!a. a IN D.V ==> m.fV a IN _` mp_tac >>
     qpat_x_assum `!a. a IN D.E ==> m.fE a IN _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[gmor_comp_def, restrict_def, FUN_EQ_THM] >> metis_tac[]) >>
  `(g617_graph EK).E = EK /\ (g617_graph (4 INSERT EK)).E = 4 INSERT EK` by
    (rpt (pop_assum kall_tac) >> simp[g617_graph_def]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac[]
  >- (rpt strip_tac >>
      `n.fE c IN EK` by metis_tac[IN_INSERT] >> metis_tac[])
  >- (qpat_x_assum `!z. z IN (g617_graph (4 INSERT EK)).E ==> _`
        (qspec_then `4` mp_tac) >>
      asm_rewrite_tac[IN_INSERT] >> metis_tac[])
QED
