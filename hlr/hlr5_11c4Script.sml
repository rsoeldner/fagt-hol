Theory hlr5_11c4

Ancestors hlr5_11c2 hlr5_11c1 hlr5_5c1 hlr5_7c1 hlr5_9 hlr5_10u1 hlr5_6 hlr5_2 hlr5_1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.11-c4: addVertex at G'' = S minus c, creating c *)
Theorem e514_dt:
  is_direct_trans Graphs e57_M (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e512_D,e512_D,e57_S) (e57_incl e511_K3,e57_incl e511_K3,e512_m3,e57_incl e512_D,e57_incl e512_D)
Proof
  rw[fagt_5_2_def, e512_po1, e512_po2, fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_incl_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >>
  TRY (qexistsl_tac [`e511_K3`,`e511_K3`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_incl_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e511_K3`,`e511_L3`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_incl_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >> NO_TAC)
QED

(* Claim 5.11-c4 p111 l3 | deps: Def 5.9, Ex 5.5, Def 5.2 | proof: own *)
Theorem fagt_5_11_c4:
  is_sequential_dependent Graphs e57_M
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e512_D,e512_D,e57_S) (e57_incl e511_K3,e57_incl e511_K3,e512_m3,e57_incl e512_D,e57_incl e512_D)
    (e57_S,e57_G) (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S)
Proof
  simp[fagt_5_10_u1_def, e514_dt, e55_dt1, fagt_5_9_def] >>
  rpt strip_tac >>
  CCONTR_TAC >> fs[] >>
  `j.fV 0 IN e512_D.V` by
    (qpat_x_assum `j IN _` mp_tac >>
     simp[Graphs_def, fagt_2_4_def, fagt_2_1_def] >> strip_tac >>
     first_x_assum (qspec_then `0n` mp_tac) >> simp[e57_L2_def]) >>
  qpat_x_assum `Graphs.comp _ _ _ _ j = _` mp_tac >>
  simp[Graphs_def, gmor_comp_def, e57_incl_def, e57_m2_def, e57_L2_def, restrict_def,
       gmor_component_equality, FUN_EQ_THM] >>
  qexists_tac `0n` >> fs[e512_D_def] >> strip_tac >> fs[]
QED
