Theory hlr6_8c1

Ancestors hlr5_5c1 hlr6_7 hlr5_7c1 hlr5_6 hlr5_2 hlr5_1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 6.8-c1: extra edge x4 : b -> d (id 3) added to S, G, D4 *)
Definition e68_S_def:
  e68_S = <| V := {0n;1;2;3}; E := {0n;1;3};
             s := (\e. if e = 3 then 1n else 0n); t := (\e. if e = 3 then 3n else 1n) |>
End

Definition e68_G_def:
  e68_G = <| V := {0n;1;2;3}; E := {0n;1;2;3};
             s := (\e. if e = 2 then 2n else if e = 3 then 1n else 0n);
             t := (\e. if e = 2 then 0n else if e = 3 then 3n else 1n) |>
End

Definition e68_D_def:
  e68_D = <| V := {0n;1;2;3}; E := {0n;2;3};
             s := (\e. if e = 2 then 2n else if e = 3 then 1n else 0n);
             t := (\e. if e = 2 then 0n else if e = 3 then 3n else 1n) |>
End

(* aux for 6.8-c1: the composite maps of the lower row *)
Definition e68_mk_def:
  e68_mk = Graphs.comp e57_L2 e57_S e68_S (e57_incl e57_S) e57_m2
End

Definition e68_n1_def:
  e68_n1 = Graphs.comp e57_R2 e57_G e68_G (e57_incl e57_G) e55_n2
End

Definition e68_j2_def:
  e68_j2 = Graphs.comp e57_K4 e57_D4 e68_D (e57_incl e57_D4) (e57_incl e57_K4)
End

Definition e68_m4_def:
  e68_m4 = Graphs.comp e57_L4 e57_G e68_G (e57_incl e57_G) e57_m4
End

(* aux for 6.8-c1 *)
Theorem e68_po1:
  is_pushout Graphs (e57_L2,e57_L2,e68_S,e68_S) (e57_incl e57_L2,e68_mk) (e57_incl e68_S,e68_mk)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
  rw[gpo_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.8-c1 *)
Theorem e68_po2:
  is_pushout Graphs (e57_L2,e57_R2,e68_S,e68_G) (e57_incl e57_L2,e68_mk) (e57_incl e68_S,e68_n1)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
  rw[gpo_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.8-c1 *)
Theorem e68_po3:
  is_pushout Graphs (e57_S,e57_S,e68_S,e68_S) (e57_incl e57_S,e57_incl e57_S) (e57_incl e68_S,e57_incl e57_S)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
  rw[gpo_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.8-c1 *)
Theorem e68_po4:
  is_pushout Graphs (e57_S,e57_G,e68_S,e68_G) (e57_incl e57_S,e57_incl e57_S) (e57_incl e68_S,e57_incl e57_G)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
  rw[gpo_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.8-c1 *)
Theorem e68_po5:
  is_pushout Graphs (e57_K4,e57_L4,e68_D,e68_G) (e57_incl e57_K4,e68_j2) (e57_incl e68_D,e68_m4)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
  rw[gpo_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.8-c1 *)
Theorem e68_po6:
  is_pushout Graphs (e57_K4,e57_K4,e68_D,e68_D) (e57_incl e57_K4,e68_j2) (e57_incl e68_D,e68_j2)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
  rw[gpo_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.8-c1 *)
Theorem e68_po7:
  is_pushout Graphs (e57_D4,e57_G,e68_D,e68_G) (e57_incl e57_D4,e57_incl e57_D4) (e57_incl e68_D,e57_incl e57_G)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
  rw[gpo_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.8-c1 *)
Theorem e68_po8:
  is_pushout Graphs (e57_D4,e57_D4,e68_D,e68_D) (e57_incl e57_D4,e57_incl e57_D4) (e57_incl e68_D,e57_incl e57_D4)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
  rw[gpo_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >- rw[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def]
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >-  (irule fagt_2_25_c2_aux_spo >>
      simp[e68_mk_def, e68_n1_def, e68_j2_def, e68_m4_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, Graphs_def, gmor_comp_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.8-c1: the primed first direct transformation, S' => G' *)
Theorem e68_dt1:
  is_direct_trans Graphs e57_M (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e68_S,e68_S,e68_G) (e68_mk,e68_mk,e68_n1,e57_incl e68_S,e57_incl e68_S)
Proof
  rw[fagt_5_2_def, e68_po1, e68_po2, fagt_5_1_def, Graphs_def, e57_M_def,
     e68_mk_def, e68_n1_def, gmor_comp_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, restrict_def] >>
  TRY (qexistsl_tac [`e57_L2`,`e57_L2`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def, e55_n2_def, e68_S_def, e68_G_def, restrict_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_L2`,`e57_R2`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def, e55_n2_def, e68_S_def, e68_G_def, restrict_def] >> NO_TAC) >>
  metis_tac[e68_po1, e68_po2, Graphs_def]
QED

(* aux for 6.8-c1: the primed second direct transformation, G' => D' *)
Theorem e68_dt2:
  is_direct_trans Graphs e57_M (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)
    (e68_G,e68_D,e68_D) (e68_m4,e68_j2,e68_j2,e57_incl e68_D,e57_incl e68_D)
Proof
  rw[fagt_5_2_def, e68_po5, e68_po6, fagt_5_1_def, Graphs_def, e57_M_def,
     e68_m4_def, e68_j2_def, gmor_comp_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, restrict_def] >>
  TRY (qexistsl_tac [`e57_K4`,`e57_L4`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, restrict_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_K4`,`e57_K4`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, restrict_def] >> NO_TAC) >>
  metis_tac[e68_po5, e68_po6, Graphs_def]
QED

(* aux for 6.8-c1: the inclusion D4 -> D' is a morphism of Graphs *)
Theorem e68_incl_D:
  e57_incl e57_D4 IN Graphs.hom e57_D4 e68_D /\ e68_D IN Graphs.obj
Proof
  simp[Graphs_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, restrict_def]
QED

(* Claim 6.8-c1 p130 l50 | deps: Def 6.7, Ex 5.5, Def 5.2 | proof: own *)
Theorem fagt_6_8_c1:
  is_direct_trans Graphs e57_M (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e57_S,e57_S,e57_G) (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S) /\
  is_direct_trans Graphs e57_M (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)
    (e57_G,e57_D4,e57_D4) (e57_m4,e57_incl e57_K4,e57_incl e57_K4,e57_incl e57_D4,e57_incl e57_D4) /\
  is_direct_trans Graphs e57_M (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e68_S,e68_S,e68_G) (e68_mk,e68_mk,e68_n1,e57_incl e68_S,e57_incl e68_S) /\
  is_direct_trans Graphs e57_M (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)
    (e68_G,e68_D,e68_D) (e68_m4,e68_j2,e68_j2,e57_incl e68_D,e57_incl e68_D) /\
  is_transformation Graphs e57_M e68_S e68_D /\
  is_extension_diagram Graphs e57_M
    [(e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2);
     (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)]
    e57_S e68_S (e57_incl e57_S) e57_D4 e68_D (e57_incl e57_D4)
Proof
  rpt conj_tac
  >- (mp_tac fagt_5_5_c1 >> simp[])
  >- (mp_tac fagt_5_5_c1 >> simp[])
  >- ACCEPT_TAC e68_dt1
  >- ACCEPT_TAC e68_dt2
  >- (`e68_D IN Graphs.obj` by (assume_tac e68_dt2 >> fs[fagt_5_2_def]) >>
      `is_transformation Graphs e57_M e68_D e68_D` by
        (irule (CONJUNCT1 (SPEC_ALL is_transformation_rules)) >>
         simp[fagt_5_2_iso_def] >>
         `is_category Graphs` by simp[fagt_2_12_c2] >>
         pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
         `Graphs.id e68_D IN Graphs.hom e68_D e68_D` by
           metis_tac[fagt_2_12_c2, fagt_2_10_def] >>
         `Graphs.comp e68_D e68_D e68_D (Graphs.id e68_D) (Graphs.id e68_D) = Graphs.id e68_D` by
           metis_tac[fagt_2_12_c2, fagt_2_10_def] >>
         metis_tac[]) >>
      `is_transformation Graphs e57_M e68_G e68_D` by
        (irule (CONJUNCT2 (SPEC_ALL is_transformation_rules)) >> metis_tac[e68_dt2]) >>
      irule (CONJUNCT2 (SPEC_ALL is_transformation_rules)) >> metis_tac[e68_dt1])
  >- (      `e57_incl e68_D IN Graphs.hom e68_D e68_D` by simp[Graphs_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def, e68_S_def, e68_G_def, e68_D_def, restrict_def] >>
      `e57_incl e57_D4 IN Graphs.hom e57_D4 e68_D /\ e57_incl e68_D IN Graphs.hom e68_D e68_D /\
       e57_incl e57_S IN Graphs.hom e57_S e68_S /\ e57_incl e57_G IN Graphs.hom e57_G e68_G /\
       e68_D IN Graphs.obj /\ e57_D4 IN Graphs.obj` by
        (assume_tac e68_incl_D >> fs[] >>
         simp[Graphs_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e68_S_def, e68_G_def, e68_D_def, e57_incl_def]) >>
      `is_extension_diagram Graphs e57_M [] e57_D4 e68_D (e57_incl e57_D4) e57_D4 e68_D (e57_incl e57_D4)` by
        (irule (CONJUNCT1 fagt_6_7_rules) >> simp[]) >>
      `is_extension_diagram Graphs e57_M
         [(e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)]
         e57_G e68_G (e57_incl e57_G) e57_D4 e68_D (e57_incl e57_D4)` by
        (irule (CONJUNCT2 (CONJUNCT2 fagt_6_7_rules)) >>
         conj_tac >- first_assum ACCEPT_TAC >>
         qexistsl_tac [`e57_D4`,`e68_D`,`e57_D4`,`e68_D`,`e57_incl e57_D4`,`e57_incl e57_D4`,
                       `e57_incl e68_D`,`e57_incl e57_D4`,`e57_incl e68_D`,`e57_incl e57_K4`,
                       `e57_incl e57_D4`,`e57_m4`,`e57_incl e57_K4`] >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         TRY (ACCEPT_TAC e68_po7) >> TRY (ACCEPT_TAC e68_po8) >>
         TRY (mp_tac fagt_5_5_c1 >> simp[] >> NO_TAC) >>
         TRY (mp_tac (REWRITE_RULE [e68_m4_def, e68_j2_def] e68_dt2) >> simp[] >> NO_TAC) >>
         NO_TAC) >>
      irule (CONJUNCT2 (CONJUNCT2 fagt_6_7_rules)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`e57_S`,`e68_S`,`e57_G`,`e68_G`,`e57_incl e57_S`,`e57_incl e57_S`,
                    `e57_incl e68_S`,`e57_incl e57_S`,`e57_incl e68_S`,`e57_m2`,
                    `e57_incl e57_G`,`e57_m2`,`e55_n2`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (ACCEPT_TAC e68_po3) >> TRY (ACCEPT_TAC e68_po4) >>
      TRY (mp_tac fagt_5_5_c1 >> simp[] >> NO_TAC) >>
      TRY (mp_tac (REWRITE_RULE [e68_mk_def, e68_n1_def] e68_dt1) >> simp[] >> NO_TAC) >>
      NO_TAC)
QED
