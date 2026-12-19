Theory hlr5_11c3

Ancestors hlr5_11c1 hlr5_5c1 hlr5_7c1 hlr5_9 hlr5_6 hlr5_2 hlr5_1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.11-c3: addVertex, empty <- empty -> single node, at G' = e511_D *)
Theorem e513_dt:
  is_direct_trans Graphs e57_M (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e511_D,e511_D,e57_S) (e57_incl e511_K3,e57_incl e511_K3,e511_m3,e57_incl e511_D,e57_incl e511_D)
Proof
  rw[fagt_5_2_def, e511_po1, e511_po2, fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >>
  TRY (qexistsl_tac [`e511_K3`,`e511_K3`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e511_K3`,`e511_L3`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >> NO_TAC)
QED

(* Claim 5.11-c3 p110 l24 | deps: Def 5.9, Ex 5.5, Def 5.2 | proof: own *)
Theorem fagt_5_11_c3:
  is_sequential_independent Graphs e57_M
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e511_D,e511_D,e57_S) (e57_incl e511_K3,e57_incl e511_K3,e511_m3,e57_incl e511_D,e57_incl e511_D)
    (e57_S,e57_G) (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S)
Proof
  simp[fagt_5_9_def, e513_dt, e55_dt1] >>
  qexistsl_tac [`e511_m3`,`e57_m2`] >>
  simp[Graphs_def, gmor_comp_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def,
       e57_incl_def, e57_m2_def, e511_L3_def, e511_D_def, e511_m3_def, restrict_def,
       FUN_EQ_THM] >>
  rw[] >> rw[FUN_EQ_THM] >> rw[] >> fs[]
QED
