Theory hlr5_22c1

Ancestors hlr5_21 hlr5_20 hlr5_11c4 hlr5_11c2 hlr5_11c1 hlr5_5c1 hlr5_7c1 hlr5_2 hlr5_1 graph2_3 graph2_2b graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.22-c1: the graph {y}, y = 1; it is C_1, L and K *)
Definition e522_Y_def:
  e522_Y : (num,num) graph = <| V := {1n}; E := {}; s := (\e. ARB); t := (\e. ARB) |>
End

(* aux for 5.22-c1: e_1 : R_1 -> E, z = 0 |-> x = 0; E is L_2 with x = 0, y = 1 *)
Definition e522_e1_def:
  e522_e1 = <| fV := (\v. if v = 0n then 0n else ARB); fE := (\e : num. (ARB : num)) |>
End

(* aux for 5.22-c1: the match y |-> a = 0 *)
Definition e522_m_def:
  e522_m = <| fV := (\v. if v = 1n then 0n else ARB); fE := (\e : num. (ARB : num)) |>
End

(* aux for 5.22-c1: the class E' of jointly surjective pairs of graph morphisms *)
Definition e522_E'_def:
  e522_E' =
    {(e1,e2) | ?(A1 : (num,num) graph) A2 X.
                 is_gmor A1 X e1 /\ is_gmor A2 X e2 /\
                 X.V = IMAGE e1.fV A1.V UNION IMAGE e2.fV A2.V /\
                 X.E = IMAGE e1.fE A1.E UNION IMAGE e2.fE A2.E}
End

val e522_ds = [fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def,
  e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def, e55_n2_def, e511_L3_def,
  e511_K3_def, e512_D_def, e512_m3_def, e522_Y_def, e522_e1_def, e522_m_def];

val e522_po_tac =
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >> simp e522_ds >> rw[gpo_def] >>
  TRY (rw e522_ds >> NO_TAC) >>
  irule fagt_2_25_c2_aux_spo >> simp e522_ds >>
  rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
  TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC);

(* aux for 5.22-c1: R_1 and C_1 glued over K_1 give E *)
Theorem e522_po1:
  is_pushout Graphs (e511_K3,e511_L3,e522_Y,e57_L2)
    (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e522_Y,e522_e1)
Proof
  e522_po_tac
QED

(* aux for 5.22-c1: L_2 and C_2 = E glued over K_2 give E *)
Theorem e522_po2:
  is_pushout Graphs (e57_L2,e57_L2,e57_L2,e57_L2)
    (e57_incl e57_L2,e57_incl e57_L2) (e57_incl e57_L2,e57_incl e57_L2)
Proof
  e522_po_tac
QED

(* aux for 5.22-c1: L = L_1 +_{K_1} C_1 *)
Theorem e522_po3:
  is_pushout Graphs (e511_K3,e511_K3,e522_Y,e522_Y)
    (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e522_Y,e57_incl e511_K3)
Proof
  e522_po_tac
QED

(* aux for 5.22-c1: R = R_2 +_{K_2} C_2 *)
Theorem e522_po4:
  is_pushout Graphs (e57_L2,e57_R2,e57_L2,e57_R2)
    (e57_incl e57_L2,e57_incl e57_L2) (e57_incl e57_L2,e57_incl e57_R2)
Proof
  e522_po_tac
QED

(* aux for 5.22-c1: H_1 = S is E +_{C_1} D_1 *)
Theorem e522_po5:
  is_pushout Graphs (e522_Y,e57_L2,e512_D,e57_S)
    (e57_incl e522_Y,e522_m) (e57_incl e512_D,e57_m2)
Proof
  e522_po_tac
QED

(* aux for 5.22-c1: H_1 = S is E +_{C_2} D_2 *)
Theorem e522_po6:
  is_pushout Graphs (e57_L2,e57_L2,e57_S,e57_S)
    (e57_incl e57_L2,e57_m2) (e57_incl e57_S,e57_m2)
Proof
  e522_po_tac
QED

(* aux for 5.22-c1: left square of G'' => G *)
Theorem e522_po7:
  is_pushout Graphs (e522_Y,e522_Y,e512_D,e512_D)
    (e57_incl e522_Y,e522_m) (e57_incl e512_D,e522_m)
Proof
  e522_po_tac
QED

(* aux for 5.22-c1: right square of G'' => G *)
Theorem e522_po8:
  is_pushout Graphs (e522_Y,e57_R2,e512_D,e57_G)
    (e57_incl e522_Y,e522_m) (e57_incl e512_D,e55_n2)
Proof
  e522_po_tac
QED

(* aux for 5.22-c1: K = {y} is the pullback of C_1 -> E <- C_2 *)
Theorem e522_pb:
  is_pullback Graphs (e522_Y,e522_Y,e57_L2,e57_L2)
    (e57_incl e57_L2,e57_incl e522_Y) (e57_incl e522_Y,e57_incl e522_Y)
Proof
  `!(A : (num,num) graph) (B : (num,num) graph). graph_incl A B = e57_incl A` by
    rw[graph_incl_def, gmor_id_def, restrict_def, e57_incl_def,
       gmor_component_equality, FUN_EQ_THM] >>
  `graph_inter e522_Y e57_L2 = e522_Y` by
    rw[graph_inter_def, e522_Y_def, e57_L2_def, EXTENSION, FUN_EQ_THM, restrict_def,
       graph_component_equality] >>
  `subgraph e522_Y e57_L2 /\ subgraph e57_L2 e57_L2` by
    rw[subgraph_def, e522_Y_def, e57_L2_def, fagt_2_1_def, SUBSET_DEF] >>
  qspecl_then [`e522_Y`,`e57_L2`,`e57_L2`] mp_tac fagt_2_24_c1_graphs_inter >>
  asm_rewrite_tac[] >> disch_then match_mp_tac >>
  rw[subgraph_def, e57_L2_def, fagt_2_1_def, SUBSET_DEF]
QED

(* Claim 5.22-c1 p119 l12 | deps: Def 5.20, Def 5.21, Claim 5.11-c4, Thm 5.23 | proof: own *)
Theorem fagt_5_22_c1:
  is_E_related Graphs e57_M e522_E'
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    e57_L2 e522_e1 (e57_incl e57_L2)
    (e512_D,e512_D,e57_S)
    (e57_incl e511_K3,e57_incl e511_K3,e512_m3,e57_incl e512_D,e57_incl e512_D)
    (e57_S,e57_G)
    (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S) /\
  is_E_concurrent_production Graphs e57_M e522_E'
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    e57_L2 e522_e1 (e57_incl e57_L2)
    (e522_Y,e522_Y,e57_R2,e57_incl e522_Y,e57_incl e522_Y) /\
  is_direct_trans Graphs e57_M
    (e522_Y,e522_Y,e57_R2,e57_incl e522_Y,e57_incl e522_Y)
    (e512_D,e512_D,e57_G)
    (e522_m,e522_m,e55_n2,e57_incl e512_D,e57_incl e512_D) /\
  e522_Y.V = {1} /\ e522_Y.E = {} /\
  e57_R2.V = {0; 1} /\ e57_R2.E = {0} /\ e57_R2.s 0 = 0 /\ e57_R2.t 0 = 1 /\
  e522_m.fV 1 = 0 /\ e55_n2.fV 0 = 2 /\ e55_n2.fV 1 = 0
Proof
  `is_production Graphs e57_M e522_Y e522_Y e57_R2 (e57_incl e522_Y) (e57_incl e522_Y)` by
    (rw[fagt_5_1_def, Graphs_def, e57_M_def] >> rw e522_ds >>
     TRY (qexistsl_tac [`e522_Y`,`e522_Y`] >> rw e522_ds >> NO_TAC) >>
     qexistsl_tac [`e522_Y`,`e57_R2`] >> rw e522_ds) >>
  `is_direct_trans Graphs e57_M
     (e522_Y,e522_Y,e57_R2,e57_incl e522_Y,e57_incl e522_Y)
     (e512_D,e512_D,e57_G)
     (e522_m,e522_m,e55_n2,e57_incl e512_D,e57_incl e512_D)` by
    (asm_rewrite_tac[fagt_5_2_def, e522_po7, e522_po8] >> rw[Graphs_def] >> rw e522_ds) >>
  `is_E_dependency Graphs e57_M e522_E'
     (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
     (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
     e57_L2 e522_e1 (e57_incl e57_L2)` by
    (rw[fagt_5_20_def]
     >- metis_tac[e514_dt, fagt_5_2_def]
     >- metis_tac[e55_dt1, fagt_5_2_def]
     >- rw([Graphs_def] @ e522_ds)
     >- rw([Graphs_def] @ e522_ds)
     >- rw([Graphs_def] @ e522_ds)
     >- (rw[e522_E'_def] >> qexistsl_tac [`e511_L3`,`e57_L2`,`e57_L2`] >>
         rw([EXTENSION] @ e522_ds) >> metis_tac[])
     >- (qexistsl_tac [`e522_Y`,`e57_incl e511_K3`,`e57_incl e522_Y`] >>
         rw([e522_po1, Graphs_def] @ e522_ds))
     >- (qexistsl_tac [`e57_L2`,`e57_incl e57_L2`,`e57_incl e57_L2`] >>
         rw([e522_po2, Graphs_def] @ e522_ds))) >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (rw[fagt_5_21_related_def, e514_dt, e55_dt1] >>
      qexistsl_tac [`e522_Y`,`e57_L2`,`e57_incl e511_K3`,`e57_incl e57_L2`,
                    `e57_incl e522_Y`,`e57_incl e57_L2`,`e522_m`,`e57_m2`,`e57_m2`] >>
      rw[e522_po1, e522_po2, e522_po5, e522_po6] >>
      rw([Graphs_def, gmor_comp_def, gmor_component_equality, FUN_EQ_THM,
          restrict_def] @ e522_ds) >> rw[])
  >- (rw[fagt_5_21_def] >>
      qexistsl_tac [`e522_Y`,`e57_L2`,`e57_incl e511_K3`,`e57_incl e57_L2`,
                    `e57_incl e522_Y`,`e57_incl e57_L2`,`e57_incl e522_Y`,
                    `e57_incl e522_Y`,`e57_incl e522_Y`,`e57_incl e57_L2`,
                    `e57_incl e511_K3`,`e57_incl e57_R2`] >>
      rw[e522_po1, e522_po2, e522_po3, e522_po4, e522_pb] >>
      rw([Graphs_def, gmor_comp_def, gmor_component_equality, FUN_EQ_THM,
          restrict_def] @ e522_ds) >> rw[])
  >> rw e522_ds
QED
