Theory hlr5_13c1

Ancestors hlr5_11c1 hlr5_5c1 hlr5_9 hlr5_2 hlr5_1 hlr5_7c1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.13-c1: X = S minus d plus edge c -> a *)
Definition e513_X_def:
  e513_X = <| V := {0n;1n;2n}; E := {0n;1n;2n};
              s := (\e. if e = 2n then 2n else 0n);
              t := (\e. if e = 2n then 0n else 1n) |>
End

(* aux for 5.13-c1 *)
Theorem e513_del_po1:
  is_pushout Graphs (e511_K3,e511_L3,e513_X,e57_G)
    (e57_incl e511_K3,e57_incl e511_K3)
    (e57_incl e513_X,e511_m3)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def,
       e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.13-c1 *)
Theorem e513_del_po2:
  is_pushout Graphs (e511_K3,e511_K3,e513_X,e513_X)
    (e57_incl e511_K3,e57_incl e511_K3)
    (e57_incl e513_X,e57_incl e511_K3)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def,
       e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_G_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.13-c1 *)
Theorem e513_add_po1:
  is_pushout Graphs (e57_L2,e57_L2,e511_D,e511_D)
    (e57_incl e57_L2,e57_m2) (e57_incl e511_D,e57_m2)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def,
       e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def,
       e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.13-c1 *)
Theorem e513_add_po2:
  is_pushout Graphs (e57_L2,e57_R2,e511_D,e513_X)
    (e57_incl e57_L2,e57_m2) (e57_incl e511_D,e55_n2)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def,
       e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def,
       e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.13-c1 *)
Theorem e513_dt_delGX:
  is_direct_trans Graphs e57_M
    (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_G,e513_X,e513_X)
    (e511_m3,e57_incl e511_K3,e57_incl e511_K3,
     e57_incl e513_X,e57_incl e513_X)
Proof
  rw[fagt_5_2_def, e513_del_po1, e513_del_po2, fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def,
       e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def,
       e513_X_def, e511_m3_def] >>
  TRY (qexistsl_tac [`e511_K3`,`e511_L3`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e511_K3`,`e511_K3`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e513_X_def, e511_m3_def] >> NO_TAC)
QED

(* aux for 5.13-c1 *)
Theorem e513_dt_addGpX:
  is_direct_trans Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e511_D,e511_D,e513_X)
    (e57_m2,e57_m2,e55_n2,e57_incl e511_D,e57_incl e511_D)
Proof
  rw[fagt_5_2_def, e513_add_po1, e513_add_po2, fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def,
       e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def,
       e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
  TRY (qexistsl_tac [`e57_L2`,`e57_L2`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_L2`,`e57_R2`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e513_X_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >> NO_TAC) >>
  metis_tac[e513_add_po1, e513_add_po2, Graphs_def]
QED

(* aux for 5.13-c1 *)
Theorem e513_seq1:
  is_sequential_independent Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_S,e57_S,e57_G)
    (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S)
    (e513_X,e513_X)
    (e511_m3,e57_incl e511_K3,e57_incl e511_K3,
     e57_incl e513_X,e57_incl e513_X)
Proof
  simp[fagt_5_9_def, e55_dt1, e513_dt_delGX] >>
  qexistsl_tac [`e55_n2`,`e511_m3`] >>
  simp[Graphs_def, gmor_comp_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def,
       e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def,
       e513_X_def, e511_m3_def, e55_n2_def, restrict_def, FUN_EQ_THM] >>
  rw[] >> rw[FUN_EQ_THM] >> rw[] >> fs[]
QED

(* aux for 5.13-c1 *)
Theorem e513_seq2:
  is_sequential_independent Graphs e57_M
    (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e57_S,e511_D,e511_D)
    (e511_m3,e57_incl e511_K3,e57_incl e511_K3,
     e57_incl e511_D,e57_incl e511_D)
    (e511_D,e513_X)
    (e57_m2,e57_m2,e55_n2,e57_incl e511_D,e57_incl e511_D)
Proof
  simp[fagt_5_9_def, e511_dt, e513_dt_addGpX] >>
  qexistsl_tac [`e57_incl e511_K3`,`e57_m2`] >>
  simp[Graphs_def, gmor_comp_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def,
       e57_L2_def, e57_R2_def, e511_D_def, e513_X_def, e57_incl_def, e57_m2_def,
       e511_L3_def, e511_K3_def, e511_m3_def, e55_n2_def, restrict_def, FUN_EQ_THM] >>
  rw[] >> rw[FUN_EQ_THM] >> rw[] >> fs[]
QED

(* Claim 5.13-c1 p114 l1 | deps: Thm 5.12, Ex 5.11, Def 5.9, Ex 5.5 | proof: own *)
Theorem fagt_5_13_c1:
  is_direct_trans Graphs e57_M
    (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_G,e513_X,e513_X)
    (e511_m3,e57_incl e511_K3,e57_incl e511_K3,
     e57_incl e513_X,e57_incl e513_X) /\
  is_direct_trans Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e511_D,e511_D,e513_X)
    (e57_m2,e57_m2,e55_n2,e57_incl e511_D,e57_incl e511_D) /\
  is_sequential_independent Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_S,e57_S,e57_G)
    (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S)
    (e513_X,e513_X)
    (e511_m3,e57_incl e511_K3,e57_incl e511_K3,
     e57_incl e513_X,e57_incl e513_X) /\
  is_sequential_independent Graphs e57_M
    (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e57_S,e511_D,e511_D)
    (e511_m3,e57_incl e511_K3,e57_incl e511_K3,
     e57_incl e511_D,e57_incl e511_D)
    (e511_D,e513_X)
    (e57_m2,e57_m2,e55_n2,e57_incl e511_D,e57_incl e511_D)
Proof
  simp[e513_dt_delGX, e513_dt_addGpX, e513_seq1, e513_seq2]
QED
