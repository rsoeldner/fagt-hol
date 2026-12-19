Theory graph3_41c5

Ancestors graph2_1 graph2_2 graph3_4 graph3_40c1 graph3_41c3

(* Claim 3.41-c5 p66 l1 | deps: Def 3.39, Claim 3.41-c3 | proof: own *)
Theorem fagt_3_41_c5:
  !G : (num,num) graph. wf_graph G ==>
    (gcon_sat G (gcon_neg (gcon_pc loop_graph)) <=>
     ~?e. e IN G.E /\ G.s e = G.t e)
Proof
  rpt strip_tac >>
  `gcon_sat G (gcon_pc loop_graph) <=> ?e. e IN G.E /\ G.s e = G.t e` by
    metis_tac[fagt_3_41_c3] >>
  simp[fagt_3_39_def] >> fs[]
QED
