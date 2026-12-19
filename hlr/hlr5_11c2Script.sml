Theory hlr5_11c2

Ancestors hlr5_11c1 hlr5_5c1 hlr5_7c1 hlr5_9 hlr5_10u1 hlr5_6 hlr5_2 hlr5_1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.11-c2: D'' = S minus c (node 2); m'' : z |-> c *)
Definition e512_D_def:
  e512_D = <| V := {0n;1;3}; E := {0n;1}; s := (\e. 0n); t := (\e. 1n) |>
End

Definition e512_m3_def:
  e512_m3 = <| fV := (\v. if v = 0n then 2n else ARB); fE := (\e. ARB) |>
End

(* aux for 5.11-c2 *)
Theorem e512_po1:
  is_pushout Graphs (e511_K3,e511_L3,e512_D,e57_S) (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e512_D,e512_m3)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.11-c2 *)
Theorem e512_po2:
  is_pushout Graphs (e511_K3,e511_K3,e512_D,e512_D) (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e512_D,e57_incl e511_K3)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.11-c2 *)
Theorem e512_dt:
  is_direct_trans Graphs e57_M (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_S,e512_D,e512_D) (e512_m3,e57_incl e511_K3,e57_incl e511_K3,e57_incl e512_D,e57_incl e512_D)
Proof
  rw[fagt_5_2_def, e512_po1, e512_po2, fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >>
  TRY (qexistsl_tac [`e511_K3`,`e511_L3`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e511_K3`,`e511_K3`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def, e511_L3_def, e511_K3_def, e512_D_def, e512_m3_def] >> NO_TAC)
QED

(* Claim 5.11-c2 p110 l6 | deps: Def 5.9, Ex 5.5, Def 5.2 | proof: own *)
Theorem fagt_5_11_c2:
  is_parallel_dependent Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_S,e57_S,e57_G) (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S)
    (e512_D,e512_D)
    (e512_m3,e57_incl e511_K3,e57_incl e511_K3,e57_incl e512_D,e57_incl e512_D)
Proof
  simp[fagt_5_10_u1_par_def, e55_dt1, e512_dt, fagt_5_9_par_def] >>
  rpt strip_tac >>
  CCONTR_TAC >> fs[] >>
  `i.fV 0 IN e512_D.V` by
    (qpat_x_assum `i IN _` mp_tac >>
     simp[Graphs_def, fagt_2_4_def, fagt_2_1_def] >> strip_tac >>
     first_x_assum (qspec_then `0n` mp_tac) >> simp[e57_L2_def]) >>
  qpat_x_assum `Graphs.comp _ _ _ _ i = _` mp_tac >>
  simp[Graphs_def, gmor_comp_def, e57_incl_def, e57_m2_def, e57_L2_def, restrict_def,
       gmor_component_equality, FUN_EQ_THM] >>
  qexists_tac `0n` >> fs[e512_D_def] >> strip_tac >> fs[]
QED
