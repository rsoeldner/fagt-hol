Theory hlr6_27c3

Ancestors hlr6_26 hlr6_21c1 hlr6_9 hlr5_11c1 hlr5_7c1 hlr5_4 hlr5_2 hlr5_1 hlr6_20 hlr4_26c2 hlr4_13 hlr4_4 hlr4_1 catA_1b catA_1 graph2_1 graph2_2 graph2_3 graph3_1 graph3_2 pred_set list

(* aux for 6.27-c3: morphisms into the empty graph *)
Theorem e627_empty_gmor:
  !X h. is_gmor X e511_K3 h ==>
    X.V = {} /\ X.E = {} /\ h = e57_incl e511_K3
Proof
  rpt strip_tac >>
  fs[fagt_2_4_def, e511_K3_def, e57_incl_def, gmor_component_equality,
     FUN_EQ_THM, pred_setTheory.EXTENSION, pred_setTheory.NOT_IN_EMPTY,
     pred_setTheory.IN_APP]
QED

Theorem e627_empty_pb:
  is_pullback Graphs (e511_K3,e511_K3,e511_K3,e511_L3)
    (e57_incl e511_K3,e57_incl e511_K3)
    (e57_incl e511_K3,e57_incl e511_K3)
Proof
  rw[fagt_A_22_def, Graphs_def] >>
  fs[gmor_comp_def, restrict_def, e57_incl_def, e511_K3_def, e511_L3_def,
     gmor_component_equality, FUN_EQ_THM, fagt_2_1_def, fagt_2_4_def,
     pred_setTheory.EXTENSION, pred_setTheory.NOT_IN_EMPTY,
     pred_setTheory.IN_APP] >>
  rw[EXISTS_UNIQUE_THM]
  >- (qexists_tac `e57_incl e511_K3` >>
      simp[e57_incl_def, e511_K3_def]) >>
  fs[gmor_component_equality, FUN_EQ_THM, e57_incl_def, e511_K3_def]
QED

Theorem e627_dspan_empty:
  derived_span Graphs e57_M [] e511_K3 e511_K3 e511_K3
    (e57_incl e511_K3) (e57_incl e511_K3)
Proof
  `derived_span Graphs e57_M [] e511_K3 e511_K3 e511_K3
     (Graphs.id e511_K3) (Graphs.id e511_K3)` by
    (irule (CONJUNCT1 fagt_6_9_rules) >>
     simp[Graphs_def, fagt_2_1_def, e511_K3_def]) >>
  `Graphs.id e511_K3 = e57_incl e511_K3` by
    simp[Graphs_def, gmor_id_def, restrict_def, e57_incl_def,
         e511_K3_def, FUN_EQ_THM, gmor_component_equality] >>
  metis_tac[]
QED

(* Claim 6.27-c3 p146 l14 | deps: Def 6.26, Ex 6.21, Claim 6.21-c1 | proof: book *)
Theorem fagt_6_27_c3:
  critical_pair
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_L3
    (e57_incl e511_L3) e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    (e57_incl e511_L3) e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_K3 (e57_incl e511_K3) (e57_incl e511_K3) /\
  ?K' N3 N4 v3 w3 v4 w4 N z1 z2 z3 z4.
    K' IN Graphs.obj /\
    derived_span Graphs e57_M [] e511_K3 N3 K' v3 w3 /\
    derived_span Graphs e57_M [] e511_K3 N4 K' v4 w4 /\
    is_pullback Graphs (N,e511_K3,e511_K3,e511_L3)
      (e57_incl e511_K3,e57_incl e511_K3) (z1,z2) /\
    z3 IN Graphs.hom N N3 /\ z4 IN Graphs.hom N N4 /\
    Graphs.comp N e511_K3 e511_K3 (e57_incl e511_K3) z1 =
      Graphs.comp N N3 e511_K3 v3 z3 /\
    Graphs.comp N e511_K3 e511_K3 (e57_incl e511_K3) z2 =
      Graphs.comp N N4 e511_K3 v4 z4 /\
    Graphs.comp N N3 K' w3 z3 =
      Graphs.comp N N4 K' w4 z4
Proof
  rw[e6_cp3] >>
  qexistsl_tac [`e511_K3`,`e511_K3`,`e511_K3`,
    `e57_incl e511_K3`,`e57_incl e511_K3`,
    `e57_incl e511_K3`,`e57_incl e511_K3`,
    `e511_K3`,`e57_incl e511_K3`,`e57_incl e511_K3`,
    `e57_incl e511_K3`,`e57_incl e511_K3`] >>
  simp[e627_empty_pb, e627_dspan_empty, Graphs_def, fagt_2_1_def,
       fagt_2_4_def, gmor_comp_def, restrict_def, e57_incl_def,
       e511_K3_def, FUN_EQ_THM, gmor_component_equality]
QED
