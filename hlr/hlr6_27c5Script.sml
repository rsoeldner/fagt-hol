Theory hlr6_27c5

Ancestors hlr6_26 hlr6_21c1 hlr6_9 hlr5_7c1 hlr5_11c1 hlr5_4 hlr5_2 hlr5_1 hlr6_20 hlr4_26c2 hlr4_13 hlr4_4 hlr4_1 catA_1b catA_1 graph2_1 graph2_2 graph2_2b graph2_3 graph3_1 graph3_2 pred_set list

(* aux for 6.27-c5: addEdge steps from the two one-edge graphs to K *)
Definition e627_addE_p1_def:
  e627_addE_p1 =
    ((e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2),
     (e57_K4,e57_K4,e57_L4),
     (e57_incl e57_L2,e57_incl e57_L2,e6_k4_to_e1,
      e57_incl e57_K4,e57_incl e57_K4))
End

Definition e627_addE_p2_def:
  e627_addE_p2 =
    ((e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2),
     (e6_e1,e6_e1,e57_L4),
     (e57_incl e57_L2,e57_incl e57_L2,e57_incl e57_R2,
      e57_incl e6_e1,e57_incl e6_e1))
End

(* aux for 6.27-c5: pushouts of the addEdge steps *)
Theorem e627_po_addE_p1_1:
  is_pushout Graphs (e57_L2,e57_L2,e57_K4,e57_K4)
    (e57_incl e57_L2,e57_incl e57_L2)
    (e57_incl e57_K4,e57_incl e57_L2)
Proof
  irule e6_po_e57_id_left >>
  simp[fagt_2_1_def, fagt_2_4_def, e57_L2_def, e57_K4_def, e57_incl_def]
QED

Theorem e627_po_addE_p1_2:
  is_pushout Graphs (e57_L2,e57_R2,e57_K4,e57_L4)
    (e57_incl e57_L2,e57_incl e57_L2)
    (e57_incl e57_K4,e6_k4_to_e1)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
       e57_R2_def, e57_K4_def, e57_L4_def, e6_k4_to_e1_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e57_R2_def, e57_K4_def, e57_L4_def, e6_k4_to_e1_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e57_R2_def, e57_K4_def, e57_L4_def, e6_k4_to_e1_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e57_R2_def, e57_K4_def, e57_L4_def, e6_k4_to_e1_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
           e57_R2_def, e57_K4_def, e57_L4_def, e6_k4_to_e1_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
           e57_R2_def, e57_K4_def, e57_L4_def, e6_k4_to_e1_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

Theorem e627_po_addE_p2_1:
  is_pushout Graphs (e57_L2,e57_L2,e6_e1,e6_e1)
    (e57_incl e57_L2,e57_incl e57_L2)
    (e57_incl e6_e1,e57_incl e57_L2)
Proof
  irule e6_po_e57_id_left >>
  simp[fagt_2_1_def, fagt_2_4_def, e57_L2_def, e6_e1_def, e57_incl_def]
QED

Theorem e627_po_addE_p2_2:
  is_pushout Graphs (e57_L2,e57_R2,e6_e1,e57_L4)
    (e57_incl e57_L2,e57_incl e57_L2)
    (e57_incl e6_e1,e57_incl e57_R2)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
       e57_R2_def, e6_e1_def, e57_L4_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e57_R2_def, e6_e1_def, e57_L4_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e57_R2_def, e6_e1_def, e57_L4_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e57_R2_def, e6_e1_def, e57_L4_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
           e57_R2_def, e6_e1_def, e57_L4_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
           e57_R2_def, e6_e1_def, e57_L4_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.27-c5: direct transformations in the joining steps *)
Theorem e627_dt_addE_p1:
  is_direct_trans Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e57_K4,e57_K4,e57_L4)
    (e57_incl e57_L2,e57_incl e57_L2,e6_k4_to_e1,
     e57_incl e57_K4,e57_incl e57_K4)
Proof
  rw[fagt_5_2_def, e627_po_addE_p1_1, e627_po_addE_p1_2,
     fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
       e57_R2_def, e57_K4_def, e57_L4_def, e6_k4_to_e1_def, e57_incl_def] >>
  TRY (qexistsl_tac [`e57_L2`,`e57_L2`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
            e57_R2_def, e57_K4_def, e57_L4_def, e6_k4_to_e1_def, e57_incl_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_L2`,`e57_R2`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
            e57_R2_def, e57_K4_def, e57_L4_def, e6_k4_to_e1_def, e57_incl_def] >> NO_TAC)
QED

Theorem e627_dt_addE_p2:
  is_direct_trans Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e6_e1,e6_e1,e57_L4)
    (e57_incl e57_L2,e57_incl e57_L2,e57_incl e57_R2,
     e57_incl e6_e1,e57_incl e6_e1)
Proof
  rw[fagt_5_2_def, e627_po_addE_p2_1, e627_po_addE_p2_2,
     fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
       e57_R2_def, e6_e1_def, e57_L4_def, e57_incl_def] >>
  TRY (qexistsl_tac [`e57_L2`,`e57_L2`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
            e57_R2_def, e6_e1_def, e57_L4_def, e57_incl_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_L2`,`e57_R2`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
            e57_R2_def, e6_e1_def, e57_L4_def, e57_incl_def] >> NO_TAC)
QED

Theorem e627_dspan_addE_p1:
  derived_span Graphs e57_M [e627_addE_p1]
    e57_K4 e57_K4 e57_L4 (e57_incl e57_K4) (e57_incl e57_K4)
Proof
  rw[e627_addE_p1_def] >>
  irule (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >>
  simp[e627_dt_addE_p1]
QED

Theorem e627_dspan_addE_p2:
  derived_span Graphs e57_M [e627_addE_p2]
    e6_e1 e6_e1 e57_L4 (e57_incl e6_e1) (e57_incl e6_e1)
Proof
  rw[e627_addE_p2_def] >>
  irule (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >>
  simp[e627_dt_addE_p2]
QED

(* aux for 6.27-c5: pullback of the two edge inclusions *)
Theorem e627_pb_c5:
  is_pullback Graphs (e57_L2,e57_K4,e6_e1,e57_L4)
    (e57_incl e6_e1,e57_incl e57_K4)
    (e57_incl e57_L2,e57_incl e57_L2)
Proof
  `subgraph e57_K4 e57_L4 /\ subgraph e6_e1 e57_L4` by
    (rw[subgraph_def, fagt_2_1_def, e57_K4_def, e57_L4_def, e6_e1_def,
        pred_setTheory.SUBSET_DEF] >>
     rpt strip_tac >> fs[]) >>
  qspecl_then [`e57_K4`,`e6_e1`,`e57_L4`] mp_tac
    fagt_2_24_c1_graphs_inter >>
  impl_tac >- fs[] >>
  strip_tac >>
  `graph_inter e57_K4 e6_e1 = e57_L2` by
    (rw[graph_inter_def, e57_K4_def, e6_e1_def, e57_L2_def, restrict_def,
        FUN_EQ_THM, pred_setTheory.EXTENSION] >>
     rpt strip_tac >> fs[]) >>
  `e57_incl e57_L2 = graph_incl e57_L2 e57_K4 /\
   e57_incl e57_L2 = graph_incl e57_L2 e6_e1 /\
   e57_incl e57_K4 = graph_incl e57_K4 e57_L4 /\
   e57_incl e6_e1 = graph_incl e6_e1 e57_L4` by
    simp[graph_incl_def, e57_incl_def, gmor_id_def, restrict_def,
         e57_L2_def, e57_K4_def, e6_e1_def, e57_L4_def, FUN_EQ_THM,
         gmor_component_equality] >>
  metis_tac[]
QED

(* Claim 6.27-c5 p146 l21 | deps: Def 6.26, Ex 6.21, Ex 5.5, Claim 6.21-c1 | proof: book *)
Theorem fagt_6_27_c5:
  critical_pair
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e6_swap e6_e1 e6_k4_to_e1 (e57_incl e6_e1) e6_e1
    e6_k4_to_e1 (e57_incl e6_e1) /\
  ?K' N3 N4 v3 w3 v4 w4 N z1 z2 z3 z4.
    K' IN Graphs.obj /\
    derived_span Graphs e57_M [e627_addE_p1] e57_K4 N3 K' v3 w3 /\
    derived_span Graphs e57_M [e627_addE_p2] e6_e1 N4 K' v4 w4 /\
    is_pullback Graphs (N,e57_K4,e6_e1,e57_L4)
      (e57_incl e6_e1,e57_incl e57_K4) (z1,z2) /\
    z3 IN Graphs.hom N N3 /\ z4 IN Graphs.hom N N4 /\
    Graphs.comp N e57_K4 e57_K4 (e57_incl e57_K4) z1 =
      Graphs.comp N N3 e57_K4 v3 z3 /\
    Graphs.comp N e6_e1 e6_e1 (e57_incl e6_e1) z2 =
      Graphs.comp N N4 e6_e1 v4 z4 /\
    Graphs.comp N N3 K' w3 z3 =
      Graphs.comp N N4 K' w4 z4
Proof
  rw[e6_cp5] >>
  qexistsl_tac [`e57_L4`,`e57_K4`,`e6_e1`,
    `e57_incl e57_K4`,`e57_incl e57_K4`,
    `e57_incl e6_e1`,`e57_incl e6_e1`,
    `e57_L2`,`e57_incl e57_L2`,`e57_incl e57_L2`,
    `e57_incl e57_L2`,`e57_incl e57_L2`] >>
  simp[e627_dspan_addE_p1, e627_dspan_addE_p2, e627_pb_c5,
       Graphs_def, fagt_2_1_def, fagt_2_4_def, gmor_comp_def, restrict_def,
       e57_incl_def, e57_L2_def, e57_K4_def, e6_e1_def, e57_L4_def,
       FUN_EQ_THM, gmor_component_equality]
QED
