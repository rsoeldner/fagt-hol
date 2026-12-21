Theory hlr6_27c2

Ancestors hlr6_26 hlr6_21c1 hlr6_9 hlr5_13c1 hlr5_13c2 hlr5_11c1 hlr5_11c2 hlr5_7c1 hlr5_5c1 hlr5_4 hlr5_2 hlr5_1 hlr6_20 hlr4_26c2 hlr4_13 hlr4_4 hlr4_1 catA_1b catA_1 graph2_1 graph2_2 graph2_3 graph3_1 graph3_2 pred_set list

(* aux for 6.27-c2: addVertex then addEdge steps *)
Definition e627_addV_i_def:
  e627_addV_i =
    ((e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3),
     (e6_s1,e6_s1,e57_L2),
     (e57_incl e511_K3,e57_incl e511_K3,e57_incl e511_L3,
      e57_incl e6_s1,e57_incl e6_s1))
End

Definition e627_addV_ii_def:
  e627_addV_ii =
    ((e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3),
     (e511_L3,e511_L3,e57_L2),
     (e57_incl e511_K3,e57_incl e511_K3,e6_pt1,
      e57_incl e511_L3,e57_incl e511_L3))
End

Definition e627_addE_def:
  e627_addE =
    ((e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2),
     (e57_L2,e57_L2,e57_R2),
     (e57_incl e57_L2,e57_incl e57_L2,e57_incl e57_R2,
      e57_incl e57_L2,e57_incl e57_L2))
End

(* aux for 6.27-c2: pushouts of the addVertex steps *)
Theorem e627_po_addV_i_1:
  is_pushout Graphs (e511_K3,e511_K3,e6_s1,e6_s1)
    (e57_incl e511_K3,e57_incl e511_K3)
    (e57_incl e6_s1,e57_incl e511_K3)
Proof
  irule e6_po_e57_id_left >>
  simp[fagt_2_1_def, fagt_2_4_def, e511_K3_def, e6_s1_def, e57_incl_def]
QED

Theorem e627_po_addV_ii_1:
  is_pushout Graphs (e511_K3,e511_K3,e511_L3,e511_L3)
    (e57_incl e511_K3,e57_incl e511_K3)
    (e57_incl e511_L3,e57_incl e511_K3)
Proof
  irule e6_po_e57_id_left >>
  simp[fagt_2_1_def, fagt_2_4_def, e511_K3_def, e511_L3_def, e57_incl_def]
QED

(* aux for 6.27-c2: direct transformations in the joining sequences *)
Theorem e627_dt_addV_i:
  is_direct_trans Graphs e57_M
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e6_s1,e6_s1,e57_L2)
    (e57_incl e511_K3,e57_incl e511_K3,e57_incl e511_L3,
     e57_incl e6_s1,e57_incl e6_s1)
Proof
  rw[fagt_5_2_def, e627_po_addV_i_1, e6_po_del0, fagt_5_1_def,
     Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_K3_def,
       e511_L3_def, e6_s1_def, e57_L2_def, e57_incl_def] >>
  TRY (qexistsl_tac [`e511_K3`,`e511_L3`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_K3_def,
            e511_L3_def, e6_s1_def, e57_L2_def, e57_incl_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e511_K3`,`e511_K3`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_K3_def,
            e511_L3_def, e6_s1_def, e57_L2_def, e57_incl_def] >> NO_TAC)
QED

Theorem e627_dt_addV_ii:
  is_direct_trans Graphs e57_M
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e511_L3,e511_L3,e57_L2)
    (e57_incl e511_K3,e57_incl e511_K3,e6_pt1,
     e57_incl e511_L3,e57_incl e511_L3)
Proof
  rw[fagt_5_2_def, e627_po_addV_ii_1, e6_po_del1, fagt_5_1_def,
     Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_K3_def,
       e511_L3_def, e6_pt1_def, e57_L2_def, e57_incl_def] >>
  TRY (qexistsl_tac [`e511_K3`,`e511_L3`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_K3_def,
            e511_L3_def, e6_pt1_def, e57_L2_def, e57_incl_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e511_K3`,`e511_K3`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_K3_def,
            e511_L3_def, e6_pt1_def, e57_L2_def, e57_incl_def] >> NO_TAC)
QED

Theorem e627_dt_addE:
  is_direct_trans Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e57_L2,e57_L2,e57_R2)
    (e57_incl e57_L2,e57_incl e57_L2,e57_incl e57_R2,
     e57_incl e57_L2,e57_incl e57_L2)
Proof
  rw[fagt_5_2_def, e6_po_p2_1, e6_po_p2_2, fagt_5_1_def,
     Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
       e57_R2_def, e57_incl_def] >>
  TRY (qexistsl_tac [`e57_L2`,`e57_L2`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
            e57_R2_def, e57_incl_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_L2`,`e57_R2`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
            e57_R2_def, e57_incl_def] >> NO_TAC)
QED

(* aux for 6.27-c2: pullback squares for the finite diagrams *)
Theorem e627_pb_i:
  is_pullback Graphs (e6_s1,e57_L2,e6_s1,e57_L2)
    (e57_incl e6_s1,e57_incl e57_L2)
    (e57_incl e6_s1,e57_incl e6_s1)
Proof
  `is_pullback Graphs (e6_s1,e57_L2,e6_s1,e57_L2)
     (e57_incl e6_s1, Graphs.id e57_L2) (e57_incl e6_s1, Graphs.id e6_s1)` by
    (qspecl_then [`Graphs`,`e6_s1`,`e57_L2`,`e57_incl e6_s1`] mp_tac
       fagt_4_26_c2 >>
     impl_tac >- simp[Graphs_def, fagt_2_12_c2, fagt_2_1_def,
                       fagt_2_4_def, e6_s1_def, e57_L2_def, e57_incl_def] >>
     simp[]) >>
  `Graphs.id e57_L2 = e57_incl e57_L2 /\
   Graphs.id e6_s1 = e57_incl e6_s1` by
    simp[Graphs_def, gmor_id_def, restrict_def, e57_incl_def,
         e6_s1_def, e57_L2_def, FUN_EQ_THM, gmor_component_equality] >>
  metis_tac[]
QED

Theorem e627_pb_ii:
  is_pullback Graphs (e511_L3,e57_L2,e511_L3,e57_L2)
    (e57_incl e511_L3,e57_incl e57_L2)
    (e57_incl e511_L3,e57_incl e511_L3)
Proof
  `is_pullback Graphs (e511_L3,e57_L2,e511_L3,e57_L2)
     (e57_incl e511_L3, Graphs.id e57_L2)
     (e57_incl e511_L3, Graphs.id e511_L3)` by
    (qspecl_then [`Graphs`,`e511_L3`,`e57_L2`,`e57_incl e511_L3`] mp_tac
       fagt_4_26_c2 >>
     impl_tac >- simp[Graphs_def, fagt_2_12_c2, fagt_2_1_def,
                       fagt_2_4_def, e511_L3_def, e57_L2_def, e57_incl_def] >>
     simp[]) >>
  `Graphs.id e57_L2 = e57_incl e57_L2 /\
   Graphs.id e511_L3 = e57_incl e511_L3` by
    simp[Graphs_def, gmor_id_def, restrict_def, e57_incl_def,
         e511_L3_def, e57_L2_def, FUN_EQ_THM, gmor_component_equality] >>
  metis_tac[]
QED

(* aux for 6.27-c2: derived spans and component equalities *)
Theorem e627_dspan_id:
  derived_span Graphs e57_M [] e57_R2 e57_R2 e57_R2
    (e57_incl e57_R2) (e57_incl e57_R2)
Proof
  `derived_span Graphs e57_M [] e57_R2 e57_R2 e57_R2
     (Graphs.id e57_R2) (Graphs.id e57_R2)` by
    (irule (CONJUNCT1 fagt_6_9_rules) >>
     simp[Graphs_def, fagt_2_1_def, e57_R2_def]) >>
  `Graphs.id e57_R2 = e57_incl e57_R2` by
    simp[Graphs_def, gmor_id_def, restrict_def, e57_incl_def,
         e57_R2_def, FUN_EQ_THM, gmor_component_equality] >>
  metis_tac[]
QED

Theorem e627_comp_v4_i:
  Graphs.comp e6_s1 e6_s1 e6_s1 (e57_incl e6_s1) (e57_incl e6_s1) =
  e57_incl e6_s1
Proof
  simp[Graphs_def, gmor_comp_def, restrict_def, e57_incl_def,
       e6_s1_def, FUN_EQ_THM, gmor_component_equality]
QED

Theorem e627_comp_w4_i:
  Graphs.comp e6_s1 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e6_s1) =
  e57_incl e6_s1
Proof
  simp[Graphs_def, gmor_comp_def, restrict_def, e57_incl_def,
       e6_s1_def, e57_L2_def, e57_R2_def, FUN_EQ_THM,
       gmor_component_equality]
QED

Theorem e627_comp_v4_ii:
  Graphs.comp e511_L3 e511_L3 e511_L3 (e57_incl e511_L3) (e57_incl e511_L3) =
  e57_incl e511_L3
Proof
  simp[Graphs_def, gmor_comp_def, restrict_def, e57_incl_def,
       e511_L3_def, FUN_EQ_THM, gmor_component_equality]
QED

Theorem e627_comp_w4_ii:
  Graphs.comp e511_L3 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e511_L3) =
  e57_incl e511_L3
Proof
  simp[Graphs_def, gmor_comp_def, restrict_def, e57_incl_def,
       e511_L3_def, e57_L2_def, e57_R2_def, FUN_EQ_THM,
       gmor_component_equality]
QED

Theorem e627_dspan_t2_i:
  derived_span Graphs e57_M [e627_addV_i;e627_addE]
    e6_s1 e6_s1 e57_R2 (e57_incl e6_s1) (e57_incl e6_s1)
Proof
  `derived_span Graphs e57_M [e627_addV_i] e6_s1 e6_s1 e57_L2
     (e57_incl e6_s1) (e57_incl e6_s1)` by
    (rw[e627_addV_i_def] >>
     irule (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >>
     simp[e627_dt_addV_i]) >>
  qspecl_then [`Graphs`,`e57_M`,`[e627_addV_i]`,
     `e6_s1`,`e6_s1`,`e57_L2`,`e57_incl e6_s1`,`e57_incl e6_s1`,
     `(e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)`,
     `e57_L2`,`e57_R2`,
     `e57_incl e57_L2`,`e57_incl e57_L2`,`e57_incl e57_R2`,
     `e57_incl e57_L2`,`e57_incl e57_L2`,
     `e6_s1`,`e57_incl e6_s1`,`e57_incl e6_s1`] mp_tac
    (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >>
  impl_tac >- (rpt conj_tac >> fs[e627_dt_addE, e627_pb_i]) >>
  simp[e627_addE_def, e627_comp_v4_i, e627_comp_w4_i]
QED

Theorem e627_dspan_t2_ii:
  derived_span Graphs e57_M [e627_addV_ii;e627_addE]
    e511_L3 e511_L3 e57_R2 (e57_incl e511_L3) (e57_incl e511_L3)
Proof
  `derived_span Graphs e57_M [e627_addV_ii] e511_L3 e511_L3 e57_L2
     (e57_incl e511_L3) (e57_incl e511_L3)` by
    (rw[e627_addV_ii_def] >>
     irule (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >>
     simp[e627_dt_addV_ii]) >>
  qspecl_then [`Graphs`,`e57_M`,`[e627_addV_ii]`,
     `e511_L3`,`e511_L3`,`e57_L2`,`e57_incl e511_L3`,`e57_incl e511_L3`,
     `(e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)`,
     `e57_L2`,`e57_R2`,
     `e57_incl e57_L2`,`e57_incl e57_L2`,`e57_incl e57_R2`,
     `e57_incl e57_L2`,`e57_incl e57_L2`,
     `e511_L3`,`e57_incl e511_L3`,`e57_incl e511_L3`] mp_tac
    (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >>
  impl_tac >- (rpt conj_tac >> fs[e627_dt_addE, e627_pb_ii]) >>
  simp[e627_addE_def, e627_comp_v4_ii, e627_comp_w4_ii]
QED

(* Claim 6.27-c2 p145 l47 | deps: Def 6.26, Ex 6.21, Ex 5.5, Claim 6.21-c1 | proof: book *)
Theorem fagt_6_27_c2:
  is_pullback Graphs (e6_s1,e57_L2,e6_s1,e57_L2)
    (e57_incl e6_s1,e57_incl e57_L2)
    (e57_incl e6_s1,e57_incl e6_s1) /\
  derived_span Graphs e57_M [] e57_R2 e57_R2 e57_R2
    (e57_incl e57_R2) (e57_incl e57_R2) /\
  derived_span Graphs e57_M [e627_addV_i;e627_addE]
    e6_s1 e6_s1 e57_R2 (e57_incl e6_s1) (e57_incl e6_s1) /\
  e57_incl e6_s1 IN Graphs.hom e6_s1 e57_R2 /\
  e57_incl e6_s1 IN Graphs.hom e6_s1 e6_s1 /\
  Graphs.comp e6_s1 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e6_s1) =
    Graphs.comp e6_s1 e57_R2 e57_R2 (e57_incl e57_R2) (e57_incl e6_s1) /\
  Graphs.comp e6_s1 e6_s1 e6_s1 (e57_incl e6_s1) (e57_incl e6_s1) =
    Graphs.comp e6_s1 e6_s1 e6_s1 (e57_incl e6_s1) (e57_incl e6_s1) /\
  Graphs.comp e6_s1 e57_R2 e57_R2 (e57_incl e57_R2) (e57_incl e6_s1) =
    Graphs.comp e6_s1 e6_s1 e57_R2 (e57_incl e6_s1) (e57_incl e6_s1) /\
  is_pullback Graphs (e511_L3,e57_L2,e511_L3,e57_L2)
    (e57_incl e511_L3,e57_incl e57_L2)
    (e57_incl e511_L3,e57_incl e511_L3) /\
  derived_span Graphs e57_M [e627_addV_ii;e627_addE]
    e511_L3 e511_L3 e57_R2 (e57_incl e511_L3) (e57_incl e511_L3) /\
  e57_incl e511_L3 IN Graphs.hom e511_L3 e57_R2 /\
  e57_incl e511_L3 IN Graphs.hom e511_L3 e511_L3 /\
  Graphs.comp e511_L3 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e511_L3) =
    Graphs.comp e511_L3 e57_R2 e57_R2 (e57_incl e57_R2) (e57_incl e511_L3) /\
  Graphs.comp e511_L3 e511_L3 e511_L3 (e57_incl e511_L3) (e57_incl e511_L3) =
    Graphs.comp e511_L3 e511_L3 e511_L3 (e57_incl e511_L3) (e57_incl e511_L3) /\
  Graphs.comp e511_L3 e57_R2 e57_R2 (e57_incl e57_R2) (e57_incl e511_L3) =
    Graphs.comp e511_L3 e511_L3 e57_R2 (e57_incl e511_L3) (e57_incl e511_L3)
Proof
  rw[e627_pb_i, e627_dspan_id, e627_dspan_t2_i, e627_pb_ii, e627_dspan_t2_ii] >>
  TRY (simp[Graphs_def, fagt_2_4_def, fagt_2_1_def, e57_incl_def,
            e6_s1_def, e511_L3_def, e57_R2_def] >> NO_TAC) >>
  simp[Graphs_def, gmor_comp_def, restrict_def, e57_incl_def,
       e6_s1_def, e511_L3_def, e57_L2_def, e57_R2_def, FUN_EQ_THM,
       gmor_component_equality]
QED
