Theory graph3_41c3

Ancestors graph2_1 graph2_2 graph3_4 graph3_40c1

(* aux for 3.41-c3: the graph with one node and one loop *)
Definition loop_graph_def:
  loop_graph = <| V := {0n}; E := {0n}; s := (\e. 0n); t := (\e. 0n) |>
End

(* Claim 3.41-c3 p66 l1 | deps: Def 3.39, Claim 3.40-c1 | proof: own *)
Theorem fagt_3_41_c3:
  !G : (num,num) graph. wf_graph G ==>
    (gcon_sat G (gcon_pc loop_graph) <=> ?e. e IN G.E /\ G.s e = G.t e)
Proof
  rpt strip_tac >>
  `wf_graph loop_graph` by
    rw[fagt_2_1_def, loop_graph_def] >>
  simp[CONJUNCT1 fagt_3_40_c1] >>
  eq_tac
  >- (rw[fagt_2_4_inj_def, fagt_2_4_def, loop_graph_def] >>
      qexists_tac `q.fE 0` >> fs[fagt_2_1_def, fagt_2_4_def] >> metis_tac[])
  >- (rw[] >>
      qexists_tac `<| fV := (\v. if v = 0 then G.s e else ARB);
                      fE := (\x. if x = 0 then e else ARB) |>` >>
      fs[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, loop_graph_def] >> rw[])
QED
