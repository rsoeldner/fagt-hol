Theory graph3_31

Ancestors catA_1b catA_1 graph3_30u2 graph3_30u1 graph3_31u1 graph3_2 graph2_2 graph2_1 pred_set

(* aux for 3.31: a graph with an edge but no nodes is not well formed *)
Definition g331_bad_def:
  g331_bad = <| V := {} ; E := UNIV ; s := (\e. ARB) ; t := (\e. ARB) |>
End

(* aux for 3.31: Def 3.30-u2 as merged is unsatisfiable, since G = H1 = H2 = bad graph is terminating but not isomorphic to itself in Graphs *)
Theorem fagt_3_31_aux_1:
  !P. ~globally_deterministic P
Proof
  gen_tac >> simp[fagt_3_30_u2_def] >>
  qexists_tac `g331_bad` >> qexists_tac `g331_bad` >> qexists_tac `g331_bad` >>
  conj_tac
  >- (simp[gt_terminating_def, gt_star_def] >>
      rpt strip_tac >> qpat_x_assum `applicable _ _ _ _ _ _ _` mp_tac >>
      REWRITE_TAC [fagt_3_7_def, fagt_A_17_def] >>
      simp[Graphs_def, fagt_2_1_def, g331_bad_def])
  >- (simp[fagt_A_9_def, Graphs_def, fagt_2_1_def, g331_bad_def])
QED

(* aux for 3.31: a direct step from G makes some production applicable to G *)
Theorem fagt_3_31_aux_direct:
  !P (G : ('v,'e) graph) H.
    gt_direct P G H ==>
    ?L K R l r m. (L,K,R,l,r) IN P /\ applicable L K R l r G m
Proof
  rw[gt_direct_def, fagt_3_2_def, fagt_3_7_def] >> metis_tac[]
QED

(* aux for 3.31: =>* only reaches well-formed graphs from a well-formed one *)
Theorem fagt_3_31_aux_wf:
  !P (G : ('v,'e) graph) H. gt_star P G H /\ wf_graph G ==> wf_graph H
Proof
  REWRITE_TAC [gt_star_def, GSYM AND_IMP_INTRO] >> gen_tac >>
  ho_match_mp_tac relationTheory.RTC_INDUCT >> rw[] >>
  first_x_assum irule
  >- (fs[gt_direct_def, fagt_3_2_def] >>
      qpat_x_assum `is_pushout _ (_,R,_,_) _ _` mp_tac >>
      REWRITE_TAC [fagt_A_17_def] >> simp[Graphs_def]) >>
  fs[fagt_A_9_def, Graphs_def]
QED
