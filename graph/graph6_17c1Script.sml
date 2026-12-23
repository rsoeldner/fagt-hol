Theory graph6_17c1

Ancestors graph2_3 graph2_2 graph2_1 pred_set

(* aux for 6.17-c1: nodes a,b,c,d = 0..3; edges e1:a->b, e2:a->b, e3:c->a, e4:b->d *)
Definition g617_graph_def:
  g617_graph (E : num set) =
    <| V := {0n; 1n; 2n; 3n}; E := E;
       s := (\e. if e = 3 then 2 else if e = 4 then 1 else 0);
       t := (\e. if e = 3 then 0 else if e = 4 then 3 else 1) |>
End

(* aux for 6.17-c1: the inclusion of one graph into another *)
Definition g617_incl_def:
  g617_incl (A : (num,num) graph) =
    <| fV := (\v. if v IN A.V then v else ARB);
       fE := (\e. if e IN A.E then e else ARB) |>
End

(* Claim 6.17-c1 p138 l48 | deps: Thm 6.16, Ex 6.8, Ex 6.11, Ex 6.13, Def 6.7 | proof: own *)
Theorem fagt_6_17_c1:
  gpo (g617_graph {1}) (g617_graph {1;2}) (g617_graph {1;4})
      (g617_incl (g617_graph {1})) (g617_incl (g617_graph {1}))
      (g617_graph {1;2;4})
      (g617_incl (g617_graph {1;4})) (g617_incl (g617_graph {1;2})) /\
  gpo (g617_graph {1}) (g617_graph {1;3}) (g617_graph {1;4})
      (g617_incl (g617_graph {1})) (g617_incl (g617_graph {1}))
      (g617_graph {1;3;4})
      (g617_incl (g617_graph {1;4})) (g617_incl (g617_graph {1;3})) /\
  INJ (g617_incl (g617_graph {1})).fV {0;1;2;3} {0;1;2;3} /\
  INJ (g617_incl (g617_graph {1})).fE {1} {1;4} /\
  INJ (g617_incl (g617_graph {1;3})).fV {0;1;2;3} {0;1;2;3} /\
  INJ (g617_incl (g617_graph {1;3})).fE {1;3} {1;3;4}
Proof
  rpt conj_tac >>
  TRY (rw[INJ_DEF, g617_incl_def, g617_graph_def] >> NO_TAC) >>
  rw[gpo_def, fagt_2_4_def, fagt_2_1_def, g617_graph_def, g617_incl_def] >>
  TRY (rw[] >> NO_TAC) >>
  irule fagt_2_25_c2_aux_spo >>
  rw[g617_graph_def, g617_incl_def] >> rw[] >> fs[] >> metis_tac[]
QED
