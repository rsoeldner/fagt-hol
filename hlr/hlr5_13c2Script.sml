Theory hlr5_13c2

Ancestors hlr5_13c1 hlr5_11c3 hlr5_11c1 hlr5_5c1 hlr5_9 hlr5_2 hlr5_1 hlr5_7c1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.13-c2 *)
Theorem e513_dt_addVX:
  is_direct_trans Graphs e57_M
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e513_X,e513_X,e57_G)
    (e57_incl e511_K3,e57_incl e511_K3,e511_m3,
     e57_incl e513_X,e57_incl e513_X)
Proof
  rw[fagt_5_2_def, e513_del_po2, e513_del_po1, fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def,
       e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def,
       e513_X_def, e511_m3_def] >>
  TRY (qexistsl_tac [`e511_K3`,`e511_L3`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e511_K3`,`e511_K3`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def] >> NO_TAC)
QED

(* aux for 5.13-c2 *)
Theorem e513_par:
  is_parallel_independent Graphs e57_M
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e511_D,e511_D,e57_S)
    (e57_incl e511_K3,e57_incl e511_K3,e511_m3,
     e57_incl e511_D,e57_incl e511_D)
    (e511_D,e513_X)
    (e57_m2,e57_m2,e55_n2,e57_incl e511_D,e57_incl e511_D)
Proof
  simp[fagt_5_9_par_def, e513_dt, e513_dt_addGpX] >>
  qexistsl_tac [`e57_incl e511_K3`,`e57_m2`] >>
  simp[Graphs_def, gmor_comp_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def,
       e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def,
       e511_L3_def, e511_K3_def, e511_m3_def, e55_n2_def, restrict_def, FUN_EQ_THM] >>
  rw[] >> rw[FUN_EQ_THM] >> rw[] >> fs[]
QED

(* Claim 5.13-c2 p114 l17 | deps: Thm 5.12, Ex 5.11, Def 5.9, Ex 5.5 | proof: own *)
Theorem fagt_5_13_c2:
  is_direct_trans Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e511_D,e511_D,e513_X)
    (e57_m2,e57_m2,e55_n2,e57_incl e511_D,e57_incl e511_D) /\
  is_direct_trans Graphs e57_M
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e513_X,e513_X,e57_G)
    (e57_incl e511_K3,e57_incl e511_K3,e511_m3,
     e57_incl e513_X,e57_incl e513_X) /\
  is_parallel_independent Graphs e57_M
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e511_D,e511_D,e57_S)
    (e57_incl e511_K3,e57_incl e511_K3,e511_m3,
     e57_incl e511_D,e57_incl e511_D)
    (e511_D,e513_X)
    (e57_m2,e57_m2,e55_n2,e57_incl e511_D,e57_incl e511_D)
Proof
  simp[e513_dt_addGpX, e513_dt_addVX, e513_par]
QED
