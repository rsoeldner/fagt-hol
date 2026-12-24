Theory graph6_17c2

Ancestors graph6_17c1 graph2_3 graph2_2 graph2_1 pred_set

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
