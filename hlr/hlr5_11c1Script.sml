Theory hlr5_11c1

Ancestors hlr5_5c1 hlr5_7c1 hlr5_9 hlr5_6 hlr5_2 hlr5_1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.11-c1: deleteVertex, L3 = node z, K3 = R3 = empty; z |-> d = 3 *)
Definition e511_L3_def:
  e511_L3 = <| V := {0n}; E := {}; s := (\e. ARB); t := (\e. ARB) |>
End

Definition e511_K3_def:
  e511_K3 = <| V := {}; E := {}; s := (\e. ARB); t := (\e. ARB) |>
End

Definition e511_D_def:
  e511_D = <| V := {0n;1;2}; E := {0n;1}; s := (\e. 0n); t := (\e. 1n) |>
End

Definition e511_m3_def:
  e511_m3 = <| fV := (\v. if v = 0n then 3n else ARB); fE := (\e. ARB) |>
End

(* aux for 5.11-c1 *)
Theorem e511_po1:
  is_pushout Graphs (e511_K3,e511_L3,e511_D,e57_S) (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e511_D,e511_m3)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.11-c1 *)
Theorem e511_po2:
  is_pushout Graphs (e511_K3,e511_K3,e511_D,e511_D) (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e511_D,e57_incl e511_K3)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.11-c1 *)
Theorem e511_dt:
  is_direct_trans Graphs e57_M (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_S,e511_D,e511_D) (e511_m3,e57_incl e511_K3,e57_incl e511_K3,e57_incl e511_D,e57_incl e511_D)
Proof
  rw[fagt_5_2_def, e511_po1, e511_po2, fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >>
  TRY (qexistsl_tac [`e511_K3`,`e511_L3`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_incl_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e511_K3`,`e511_K3`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_incl_def, e511_L3_def, e511_K3_def, e511_D_def, e511_m3_def] >> NO_TAC)
QED

(* Claim 5.11-c1 p110 l1 | deps: Def 5.9, Ex 5.5, Def 5.2 | proof: own *)
Theorem fagt_5_11_c1:
  is_parallel_independent Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_S,e57_S,e57_G) (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S)
    (e511_D,e511_D)
    (e511_m3,e57_incl e511_K3,e57_incl e511_K3,e57_incl e511_D,e57_incl e511_D)
Proof
  simp[fagt_5_9_par_def, e55_dt1, e511_dt] >>
  qexistsl_tac [`e57_m2`,`e511_m3`] >>
  simp[Graphs_def, gmor_comp_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def,
       e57_incl_def, e57_m2_def, e511_L3_def, e511_D_def, e511_m3_def, restrict_def,
       FUN_EQ_THM] >>
  rw[] >> rw[FUN_EQ_THM] >> rw[] >> fs[]
QED
