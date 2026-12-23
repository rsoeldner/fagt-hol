Theory hlr6_23c1

Ancestors hlr6_22 hlr6_21c1 hlr6_7 hlr6_4 hlr5_11c1 hlr5_11c2 hlr5_5c1 hlr5_10u1 hlr5_9 hlr5_2 hlr5_1 hlr4_13 hlr4_4 hlr4_1 hlr5_7c1 hlr6_20 graph3_32u1 catA_1 graph2_1 graph2_2 graph2_3 graph3_1 graph3_2 pred_set

(* aux for 6.23-c1: K0 = {c,a}; c = 2, a = 0 *)
Definition e623_K0_def:
  e623_K0 = <| V := {0n;2n}; E := {}; s := (\e. ARB); t := (\e. ARB)|>
End

(* aux for 6.23-c1: P1 = K0 + {c -> a}, edge 2 *)
Definition e623_P1_def:
  e623_P1 = <| V := {0n;2n}; E := {2n}; s := (\e. 2n); t := (\e. 0n)|>
End

(* aux for 6.23-c1: top pushouts *)
Theorem e623_po_p2_left:
  is_pushout Graphs (e57_L2,e57_L2,e623_K0,e623_K0)
    (e57_incl e57_L2,e57_m2) (e57_incl e623_K0,e57_m2)
Proof
  irule e6_po_e57_id_left >>
  simp[fagt_2_1_def, fagt_2_4_def, e57_L2_def, e623_K0_def,
       e57_m2_def, e57_incl_def]
QED

Theorem e623_po_p2_right:
  is_pushout Graphs (e57_L2,e57_R2,e623_K0,e623_P1)
    (e57_incl e57_L2,e57_m2) (e57_incl e623_K0,e55_n2)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
       e57_R2_def, e623_K0_def, e623_P1_def, e55_n2_def,
       e57_incl_def, e57_m2_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e57_R2_def, e623_K0_def, e623_P1_def, e55_n2_def,
        e57_incl_def, e57_m2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e57_R2_def, e623_K0_def, e623_P1_def, e55_n2_def,
        e57_incl_def, e57_m2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e57_R2_def, e623_K0_def, e623_P1_def, e55_n2_def,
        e57_incl_def, e57_m2_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
           e57_R2_def, e623_K0_def, e623_P1_def, e55_n2_def,
           e57_incl_def, e57_m2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
           e57_R2_def, e623_K0_def, e623_P1_def, e55_n2_def,
           e57_incl_def, e57_m2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

Theorem e623_po_p3_left:
  is_pushout Graphs (e511_K3,e511_L3,e511_L3,e623_K0)
    (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e511_L3,e512_m3)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
       e511_K3_def, e623_K0_def, e512_m3_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
        e511_K3_def, e623_K0_def, e512_m3_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
        e511_K3_def, e623_K0_def, e512_m3_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
        e511_K3_def, e623_K0_def, e512_m3_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
           e511_K3_def, e623_K0_def, e512_m3_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
           e511_K3_def, e623_K0_def, e512_m3_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

Theorem e623_po_p3_right:
  is_pushout Graphs (e511_K3,e511_K3,e511_L3,e511_L3)
    (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e511_L3,e57_incl e511_K3)
Proof
  irule e6_po_p3_del1_2
QED

(* aux for 6.23-c1: extension squares *)
Theorem e623_po_ext_p2_left:
  is_pushout Graphs (e623_K0,e623_K0,e57_S,e57_S)
    (e57_incl e623_K0,e57_incl e623_K0)
    (e57_incl e57_S,e57_incl e623_K0)
Proof
  irule e6_po_e57_id_left >>
  simp[fagt_2_1_def, fagt_2_4_def, e623_K0_def, e57_S_def, e57_incl_def]
QED

Theorem e623_po_ext_p2_right:
  is_pushout Graphs (e623_K0,e623_P1,e57_S,e57_G)
    (e57_incl e623_K0,e57_incl e623_K0)
    (e57_incl e57_S,e57_incl e623_P1)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e623_K0_def,
       e623_P1_def, e57_S_def, e57_G_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e623_K0_def,
        e623_P1_def, e57_S_def, e57_G_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e623_K0_def,
        e623_P1_def, e57_S_def, e57_G_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e623_K0_def,
        e623_P1_def, e57_S_def, e57_G_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e623_K0_def,
           e623_P1_def, e57_S_def, e57_G_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e623_K0_def,
           e623_P1_def, e57_S_def, e57_G_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

Theorem e623_po_ext_p3_left:
  is_pushout Graphs (e511_L3,e623_K0,e512_D,e57_S)
    (e57_incl e511_L3,e57_incl e511_L3)
    (e57_incl e512_D,e57_incl e623_K0)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
       e623_K0_def, e512_D_def, e57_S_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
        e623_K0_def, e512_D_def, e57_S_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
        e623_K0_def, e512_D_def, e57_S_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
        e623_K0_def, e512_D_def, e57_S_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
           e623_K0_def, e512_D_def, e57_S_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
           e623_K0_def, e512_D_def, e57_S_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

Theorem e623_po_ext_p3_right:
  is_pushout Graphs (e511_L3,e511_L3,e512_D,e512_D)
    (e57_incl e511_L3,e57_incl e511_L3)
    (e57_incl e512_D,e57_incl e511_L3)
Proof
  irule e6_po_e57_id_left >>
  simp[fagt_2_1_def, fagt_2_4_def, e511_L3_def, e512_D_def, e57_incl_def]
QED

(* aux for 6.23-c1: compositions of the inclusion m0 *)
Theorem e623_comp_o1:
  Graphs.comp e57_L2 e623_K0 e57_S (e57_incl e623_K0) e57_m2 = e57_m2
Proof
  simp[Graphs_def, gmor_comp_def, restrict_def, e57_incl_def, e57_m2_def,
       e57_L2_def, e623_K0_def, e57_S_def, gmor_component_equality, FUN_EQ_THM]
QED

Theorem e623_comp_o2:
  Graphs.comp e511_L3 e623_K0 e57_S (e57_incl e623_K0) e512_m3 = e512_m3
Proof
  simp[Graphs_def, gmor_comp_def, restrict_def, e57_incl_def, e512_m3_def,
       e511_L3_def, e623_K0_def, e57_S_def, gmor_component_equality, FUN_EQ_THM]
QED

Theorem e623_comp_n1:
  Graphs.comp e57_R2 e623_P1 e57_G (e57_incl e623_P1) e55_n2 = e55_n2
Proof
  simp[Graphs_def, gmor_comp_def, restrict_def, e57_incl_def, e55_n2_def,
       e57_R2_def, e623_P1_def, e57_G_def, gmor_component_equality, FUN_EQ_THM]
QED

(* aux for 6.23-c1: top direct transformations *)
Theorem e623_dt_p2:
  is_direct_trans Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e623_K0,e623_K0,e623_P1)
    (e57_m2,e57_m2,e55_n2,e57_incl e623_K0,e57_incl e623_K0)
Proof
  rw[fagt_5_2_def, e623_po_p2_left, e623_po_p2_right, fagt_5_1_def,
     Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
       e57_R2_def, e623_K0_def, e623_P1_def, e57_incl_def, e57_m2_def,
       e55_n2_def] >>
  TRY (qexistsl_tac [`e57_L2`,`e57_L2`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
            e57_R2_def, e623_K0_def, e623_P1_def, e57_incl_def, e57_m2_def, e55_n2_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_L2`,`e57_R2`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
            e57_R2_def, e623_K0_def, e623_P1_def, e57_incl_def, e57_m2_def, e55_n2_def] >> NO_TAC)
QED

Theorem e623_dt_p3:
  is_direct_trans Graphs e57_M
    (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e623_K0,e511_L3,e511_L3)
    (e512_m3,e57_incl e511_K3,e57_incl e511_K3,
     e57_incl e511_L3,e57_incl e511_L3)
Proof
  rw[fagt_5_2_def, e623_po_p3_left, e623_po_p3_right, fagt_5_1_def,
     Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
       e511_K3_def, e623_K0_def, e512_m3_def, e57_incl_def] >>
  TRY (qexistsl_tac [`e511_K3`,`e511_L3`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
            e511_K3_def, e623_K0_def, e512_m3_def, e57_incl_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e511_K3`,`e511_K3`] >>
       simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def,
            e511_K3_def, e623_K0_def, e512_m3_def, e57_incl_def] >> NO_TAC)
QED

(* aux for 6.23-c1: top DPO steps *)
Theorem e623_dpo_p2:
  dpo_step e57_L2 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e57_L2)
    e623_K0 e57_m2 e623_K0 e57_m2 (e57_incl e623_K0)
    e623_P1 e55_n2 (e57_incl e623_K0)
Proof
  rw[fagt_3_2_def, e623_po_p2_left, e623_po_p2_right, fagt_3_1_def,
     fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, Graphs_def,
     e57_L2_def, e57_R2_def, e623_K0_def, e623_P1_def, e57_incl_def,
     e57_m2_def, e55_n2_def]
QED

Theorem e623_dpo_p3:
  dpo_step e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e623_K0 e512_m3 e511_L3 (e57_incl e511_K3) (e57_incl e511_L3)
    e511_L3 (e57_incl e511_K3) (e57_incl e511_L3)
Proof
  rw[fagt_3_2_def, e623_po_p3_left, e623_po_p3_right, fagt_3_1_def,
     fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, Graphs_def,
     e511_L3_def, e511_K3_def, e623_K0_def, e512_m3_def, e57_incl_def]
QED

(* aux for 6.23-c1: jointly epic match pair on K0 *)
Theorem e623_jointly_epi:
  jointly_epi Graphs e57_L2 e511_L3 e623_K0 e57_m2 e512_m3
Proof
  rw[fagt_A_16_def, Graphs_def, e57_L2_def, e511_L3_def, e623_K0_def,
     e57_m2_def, e512_m3_def, fagt_2_1_def, fagt_2_4_def] >>
  rpt strip_tac >>
  `g.fV 0n = h.fV 0n` by
    (qpat_x_assum
      `gmor_comp <|V := {0n;1}; E := {}; s := (\e. ARB); t := (\e. ARB)|> g
         <|fV := (\v. if v = 0n then 2n else if v = 1n then 0n else ARB);
            fE := (\e. ARB)|> =
       gmor_comp <|V := {0n;1}; E := {}; s := (\e. ARB); t := (\e. ARB)|> h
         <|fV := (\v. if v = 0n then 2n else if v = 1n then 0n else ARB);
            fE := (\e. ARB)|>`
      (fn th =>
         assume_tac (SIMP_RULE (srw_ss()) []
           (AP_THM (CONJUNCT1 (REWRITE_RULE [gmor_component_equality,
              gmor_comp_def, restrict_def] th)) ``1n``))) >>
     fs[]) >>
  `g.fV 2n = h.fV 2n` by
    (qpat_x_assum
      `gmor_comp <|V := {0n}; E := {}; s := (\e. ARB); t := (\e. ARB)|> g
         <|fV := (\v. if v = 0n then 2n else ARB); fE := (\e. ARB)|> =
       gmor_comp <|V := {0n}; E := {}; s := (\e. ARB); t := (\e. ARB)|> h
         <|fV := (\v. if v = 0n then 2n else ARB); fE := (\e. ARB)|>`
      (fn th =>
         assume_tac (SIMP_RULE (srw_ss()) []
           (AP_THM (CONJUNCT1 (REWRITE_RULE [gmor_component_equality,
              gmor_comp_def, restrict_def] th)) ``0n``))) >>
     fs[]) >>
  rw[gmor_component_equality, FUN_EQ_THM] >>
  rpt strip_tac >>
  Cases_on `x = 0n` >> Cases_on `x = 2n` >> fs[]
QED

(* aux for 6.23-c1: top critical pair *)
Theorem e623_cp:
  critical_pair
    e57_L2 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e57_L2)
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e623_K0
    e57_m2 e623_K0 e57_m2 (e57_incl e623_K0) e623_P1 e55_n2 (e57_incl e623_K0)
    e512_m3 e511_L3 (e57_incl e511_K3) (e57_incl e511_L3)
    e511_L3 (e57_incl e511_K3) (e57_incl e511_L3)
Proof
  rw[fagt_3_32_u1_def, fagt_3_15_def, e623_dpo_p2, e623_dpo_p3,
     e623_jointly_epi, fagt_2_4_def, fagt_2_1_def,
     e57_L2_def, e57_R2_def, e511_L3_def, e511_K3_def, e623_K0_def,
     e623_P1_def, e57_m2_def, e512_m3_def, e55_n2_def, e57_incl_def] >>
  `2n IN {2n;0n} INTER {2n}` by simp[] >>
  metis_tac[pred_setTheory.MEMBER_NOT_EMPTY]
QED

(* aux for 6.23-c1: hom membership of the inclusions *)
Theorem e623_hom_m0:
  e57_incl e623_K0 IN Graphs.hom e623_K0 e57_S
Proof
  rw[Graphs_def, fagt_2_4_def, fagt_2_1_def, e623_K0_def, e57_S_def,
     e57_incl_def]
QED

Theorem e623_hom_p1:
  e57_incl e623_P1 IN Graphs.hom e623_P1 e57_G
Proof
  rw[Graphs_def, fagt_2_4_def, fagt_2_1_def, e623_P1_def, e57_G_def,
     e57_incl_def]
QED

Theorem e623_hom_p2:
  e57_incl e511_L3 IN Graphs.hom e511_L3 e512_D
Proof
  rw[Graphs_def, fagt_2_4_def, fagt_2_1_def, e511_L3_def, e512_D_def,
     e57_incl_def]
QED

Theorem e623_comp_empty:
  Graphs.comp e511_K3 e511_L3 e512_D (e57_incl e511_L3)
    (e57_incl e511_K3) = e57_incl e511_K3
Proof
  simp[Graphs_def, gmor_comp_def, restrict_def, e57_incl_def,
       e511_K3_def, e511_L3_def, e512_D_def, gmor_component_equality,
       FUN_EQ_THM]
QED

(* aux for 6.23-c1: extension diagrams *)
Theorem e623_ext_p2:
  is_extension_diagram Graphs e57_M
    [(e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)]
    e623_K0 e57_S (e57_incl e623_K0) e623_P1 e57_G (e57_incl e623_P1)
Proof
  `is_extension_diagram Graphs e57_M [] e623_P1 e57_G (e57_incl e623_P1)
     e623_P1 e57_G (e57_incl e623_P1)` by
    (qspecl_then [`Graphs`,`e57_M`,`e623_P1`,`e57_G`,`e57_incl e623_P1`]
       mp_tac (CONJUNCT1 fagt_6_7_rules) >>
     impl_tac >- fs[Graphs_def, fagt_2_1_def, fagt_2_4_def,
                    e623_P1_def, e57_G_def, e57_incl_def] >>
     simp[]) >>
  qspecl_then [`Graphs`,`e57_M`,
     `e57_L2`,`e57_L2`,`e57_R2`,`e57_incl e57_L2`,`e57_incl e57_L2`,`[]`,
     `e623_K0`,`e623_K0`,`e623_P1`,
     `e57_S`,`e57_S`,`e57_G`,
     `e57_incl e623_K0`,`e57_incl e623_P1`,`e57_incl e623_K0`,
     `e57_m2`,`e57_m2`,`e55_n2`,`e57_incl e623_K0`,`e57_incl e623_K0`,
     `e57_incl e57_S`,`e57_incl e57_S`,
     `e623_P1`,`e57_G`,`e57_incl e623_P1`] mp_tac
    (CONJUNCT2 (CONJUNCT2 fagt_6_7_rules)) >>
  impl_tac >- (rpt conj_tac >>
    fs[e623_dt_p2, e55_dt1, e623_po_ext_p2_left, e623_po_ext_p2_right,
       e623_comp_o1, e623_comp_n1, e623_hom_m0, e623_hom_p1]) >>
  simp[]
QED

Theorem e623_ext_p3:
  is_extension_diagram Graphs e57_M
    [(e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)]
    e623_K0 e57_S (e57_incl e623_K0) e511_L3 e512_D (e57_incl e511_L3)
Proof
  `is_extension_diagram Graphs e57_M [] e511_L3 e512_D (e57_incl e511_L3)
     e511_L3 e512_D (e57_incl e511_L3)` by
    (qspecl_then [`Graphs`,`e57_M`,`e511_L3`,`e512_D`,`e57_incl e511_L3`]
       mp_tac (CONJUNCT1 fagt_6_7_rules) >>
     impl_tac >- fs[Graphs_def, fagt_2_1_def, fagt_2_4_def,
                    e511_L3_def, e512_D_def, e57_incl_def] >>
     simp[]) >>
  qspecl_then [`Graphs`,`e57_M`,
     `e511_L3`,`e511_K3`,`e511_K3`,`e57_incl e511_K3`,`e57_incl e511_K3`,`[]`,
     `e623_K0`,`e511_L3`,`e511_L3`,
     `e57_S`,`e512_D`,`e512_D`,
     `e57_incl e623_K0`,`e57_incl e511_L3`,`e57_incl e511_L3`,
     `e512_m3`,`e57_incl e511_K3`,`e57_incl e511_K3`,
     `e57_incl e511_L3`,`e57_incl e511_L3`,
     `e57_incl e512_D`,`e57_incl e512_D`,
     `e511_L3`,`e512_D`,`e57_incl e511_L3`] mp_tac
    (CONJUNCT2 (CONJUNCT2 fagt_6_7_rules)) >>
  impl_tac >- (rpt conj_tac >>
    fs[e623_dt_p3, e512_dt, e623_po_ext_p3_left, e623_po_ext_p3_right,
       e623_comp_o2, e623_comp_empty, e623_hom_m0, e623_hom_p2]) >>
  simp[]
QED

(* Claim 6.23-c1 p144 l5 | deps: Lemma 6.22, Ex 5.11, Ex 6.21, Thm 6.18, Def 6.7, Claim 6.21-c1 | proof: own *)
Theorem fagt_6_23_c1:
  gmor_inj e623_K0 e57_S (e57_incl e623_K0) /\
  Graphs.comp e57_L2 e623_K0 e57_S (e57_incl e623_K0) e57_m2 = e57_m2 /\
  Graphs.comp e511_L3 e623_K0 e57_S (e57_incl e623_K0) e512_m3 = e512_m3 /\
  is_direct_trans Graphs e57_M
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e57_S,e57_S,e57_G)
    (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S) /\
  is_direct_trans Graphs e57_M
    (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_S,e512_D,e512_D)
    (e512_m3,e57_incl e511_K3,e57_incl e511_K3,e57_incl e512_D,e57_incl e512_D) /\
  critical_pair
    e57_L2 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e57_L2)
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e623_K0
    e57_m2 e623_K0 e57_m2 (e57_incl e623_K0) e623_P1 e55_n2 (e57_incl e623_K0)
    e512_m3 e511_L3 (e57_incl e511_K3) (e57_incl e511_L3)
    e511_L3 (e57_incl e511_K3) (e57_incl e511_L3) /\
  is_pushout Graphs (e623_K0,e623_P1,e57_S,e57_G)
    (e57_incl e623_K0,e57_incl e623_K0)
    (e57_incl e57_S,e57_incl e623_P1) /\
  is_pushout Graphs (e623_K0,e623_K0,e57_S,e57_S)
    (e57_incl e623_K0,e57_incl e623_K0)
    (e57_incl e57_S,e57_incl e623_K0) /\
  is_pushout Graphs (e511_L3,e623_K0,e512_D,e57_S)
    (e57_incl e511_L3,e57_incl e511_L3)
    (e57_incl e512_D,e57_incl e623_K0) /\
  is_pushout Graphs (e511_L3,e511_L3,e512_D,e512_D)
    (e57_incl e511_L3,e57_incl e511_L3)
    (e57_incl e512_D,e57_incl e511_L3) /\
  is_extension_diagram Graphs e57_M
    [(e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)]
    e623_K0 e57_S (e57_incl e623_K0) e623_P1 e57_G (e57_incl e623_P1) /\
  is_extension_diagram Graphs e57_M
    [(e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3)]
    e623_K0 e57_S (e57_incl e623_K0) e511_L3 e512_D (e57_incl e511_L3)
Proof
  rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e623_K0_def, e57_S_def,
     e57_incl_def, e623_comp_o1, e623_comp_o2, e55_dt1, e512_dt, e623_cp,
     e623_po_ext_p2_right, e623_po_ext_p2_left, e623_po_ext_p3_left,
     e623_po_ext_p3_right, e623_ext_p2, e623_ext_p3]
QED
