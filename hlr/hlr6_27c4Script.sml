Theory hlr6_27c4

Ancestors hlr6_26 hlr6_21c1 hlr6_9 hlr5_11c1 hlr5_7c1 hlr5_4 hlr5_2 hlr5_1 hlr6_20 hlr4_26c2 hlr4_13 hlr4_4 hlr4_1 catA_1b catA_1 graph2_1 graph2_2 graph2_3 graph3_1 graph3_2 pred_set list

(* aux for 6.27-c4: the inclusion acts as identity from below *)
Theorem e627_comp_id_left_k4:
  !X h.
    wf_graph X /\ is_gmor X e57_K4 h ==>
    gmor_comp X (e57_incl e57_K4) h = h
Proof
  rpt strip_tac >>
  qpat_x_assum `is_gmor X e57_K4 h`
    (strip_assume_tac o REWRITE_RULE [fagt_2_4_def]) >>
  rw[gmor_component_equality, FUN_EQ_THM] >>
  rpt conj_tac >-
    (rpt strip_tac >> Cases_on `x IN X.V` >>
     fs[gmor_comp_def, restrict_def, e57_incl_def, e57_K4_def]) >-
    (rpt strip_tac >> Cases_on `x IN X.E` >>
     fs[gmor_comp_def, restrict_def, e57_incl_def, e57_K4_def])
QED

(* aux for 6.27-c4: cancellation of the inclusion *)
Theorem e627_cancel_incl:
  !X h k.
    wf_graph X /\ is_gmor X e57_K4 h /\ is_gmor X e57_K4 k /\
    gmor_comp X (e57_incl e57_K4) k = gmor_comp X (e57_incl e57_K4) h ==>
    h = k
Proof
  rpt strip_tac >>
  `gmor_comp X (e57_incl e57_K4) k = k` by
    metis_tac[e627_comp_id_left_k4] >>
  `gmor_comp X (e57_incl e57_K4) h = h` by
    metis_tac[e627_comp_id_left_k4] >>
  metis_tac[]
QED

(* aux for 6.27-c4: pullback of the inclusion with itself *)
Theorem e627_pb_k4:
  is_pullback Graphs (e57_K4,e57_K4,e57_K4,e57_L4)
    (e57_incl e57_K4,e57_incl e57_K4)
    (e57_incl e57_K4,e57_incl e57_K4)
Proof
  rw[fagt_A_22_def, Graphs_def] >>
  `wf_graph e57_K4 /\ wf_graph e57_L4` by
    simp[fagt_2_1_def, e57_K4_def, e57_L4_def] >>
  `is_gmor e57_K4 e57_K4 (e57_incl e57_K4) /\
   is_gmor e57_K4 e57_L4 (e57_incl e57_K4)` by
    simp[fagt_2_4_def, e57_K4_def, e57_L4_def, e57_incl_def] >>
  fs[] >>
  rpt strip_tac >>
  `h = k` by metis_tac[e627_cancel_incl] >>
  rw[EXISTS_UNIQUE_THM]
  >- (qexists_tac `h` >> simp[e627_comp_id_left_k4] >> metis_tac[]) >>
  rpt strip_tac >> fs[] >>
  `gmor_comp X (e57_incl e57_K4) x = x` by
    metis_tac[e627_comp_id_left_k4] >>
  `gmor_comp X (e57_incl e57_K4) x' = x'` by
    metis_tac[e627_comp_id_left_k4] >>
  metis_tac[]
QED

Theorem e627_dspan_k4:
  derived_span Graphs e57_M [] e57_K4 e57_K4 e57_K4
    (e57_incl e57_K4) (e57_incl e57_K4)
Proof
  `derived_span Graphs e57_M [] e57_K4 e57_K4 e57_K4
     (Graphs.id e57_K4) (Graphs.id e57_K4)` by
    (irule (CONJUNCT1 fagt_6_9_rules) >>
     simp[Graphs_def, fagt_2_1_def, e57_K4_def]) >>
  `Graphs.id e57_K4 = e57_incl e57_K4` by
    simp[Graphs_def, gmor_id_def, restrict_def, e57_incl_def,
         e57_K4_def, FUN_EQ_THM, gmor_component_equality] >>
  metis_tac[]
QED

(* Claim 6.27-c4 p146 l17 | deps: Def 6.26, Ex 6.21, Claim 6.21-c1 | proof: book *)
Theorem fagt_6_27_c4:
  critical_pair
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4) /\
  ?K' N3 N4 v3 w3 v4 w4 N z1 z2 z3 z4.
    K' IN Graphs.obj /\
    derived_span Graphs e57_M [] e57_K4 N3 K' v3 w3 /\
    derived_span Graphs e57_M [] e57_K4 N4 K' v4 w4 /\
    is_pullback Graphs (N,e57_K4,e57_K4,e57_L4)
      (e57_incl e57_K4,e57_incl e57_K4) (z1,z2) /\
    z3 IN Graphs.hom N N3 /\ z4 IN Graphs.hom N N4 /\
    Graphs.comp N e57_K4 e57_K4 (e57_incl e57_K4) z1 =
      Graphs.comp N N3 e57_K4 v3 z3 /\
    Graphs.comp N e57_K4 e57_K4 (e57_incl e57_K4) z2 =
      Graphs.comp N N4 e57_K4 v4 z4 /\
    Graphs.comp N N3 K' w3 z3 =
      Graphs.comp N N4 K' w4 z4
Proof
  rw[e6_cp4] >>
  qexistsl_tac [`e57_K4`,`e57_K4`,`e57_K4`,
    `e57_incl e57_K4`,`e57_incl e57_K4`,
    `e57_incl e57_K4`,`e57_incl e57_K4`,
    `e57_K4`,`e57_incl e57_K4`,`e57_incl e57_K4`,
    `e57_incl e57_K4`,`e57_incl e57_K4`] >>
  simp[e627_pb_k4, e627_dspan_k4, Graphs_def, fagt_2_1_def,
       fagt_2_4_def, gmor_comp_def, restrict_def, e57_incl_def,
       e57_K4_def, FUN_EQ_THM, gmor_component_equality]
QED
