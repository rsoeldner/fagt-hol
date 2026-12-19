Theory graph3_41c12

Ancestors graph2_1 graph2_2 graph3_4 graph3_40c1 graph3_41c11

(* Claim 3.41-c12 p66 l1 | deps: Def 3.39, Claim 3.40-c1 | proof: own *)
Theorem fagt_3_41_c12:
  !TG k (G : (num,num) graph) tG.
    wf_graph TG /\ (!t. t IN TG.V ==> ?i. k i = t) /\
    wf_graph G /\ is_typed_graph TG G tG ==>
    (tcon_sat TG G tG
       (tcon_disj (\i. if k i IN TG.V then tcon_pc node_graph (node_type (k i))
                       else tcon_neg tcon_true)) <=>
     ?v. v IN G.V)
Proof
  rpt strip_tac >> simp[tcon_sat_def] >> eq_tac >> rpt strip_tac
  >- (pop_assum mp_tac >> rw[tcon_sat_def, fagt_3_41_c11_aux_1] >> metis_tac[])
  >- (`tG.fV v IN TG.V` by fs[fagt_2_6_def, fagt_2_4_def] >>
      `?i. k i = tG.fV v` by metis_tac[] >>
      qexists_tac `i` >> simp[tcon_sat_def, fagt_3_41_c11_aux_1] >> metis_tac[])
QED
