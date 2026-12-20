Theory hlr5_30c1

Ancestors hlr5_21 hlr5_20 hlr5_2 hlr5_1 hlr5_11c1 hlr5_11c2 hlr5_11c4 hlr5_5c1 hlr5_7c1 graph2_1 graph2_2 graph2_2b graph2_3 hlr4_26c1 catA_1 catA_1b pred_set

(* aux for 5.30-c1: E = ({q,p}, empty), q |-> a = 0, p |-> c = 2 *)
Definition e530_E_def:
  e530_E : (num,num) graph =
    <| V := {0n;2}; E := ({} : num set); s := (\e. ARB); t := (\e. ARB) |>
End

Definition e530_h_def:
  e530_h = graph_incl e530_E e57_S
End

Definition e530_C1_def:
  e530_C1 : (num,num) graph =
    <| V := {0n}; E := ({} : num set); s := (\e. ARB); t := (\e. ARB) |>
End

Definition e530_e1_def:
  e530_e1 = <| fV := (\v. if v = 0n then 2n else ARB);
                fE := (\e : num. (ARB : num)) |>
End

Definition e530_e2_def:
  e530_e2 = <| fV := (\v. if v = 0n then 2n else if v = 1 then 0n else ARB);
                fE := (\e : num. (ARB : num)) |>
End

Definition e530_E'_def:
  e530_E' = {(e530_e1,e530_e2)}
End

(* aux for 5.30-c1 *)
Theorem e530_pushout_trans:
  !A B Cc D f g f' g'.
    is_pushout Graphs (A,B,Cc,D) (f,g) (f',g') ==>
    is_pushout Graphs (A,Cc,B,D) (g,f) (g',f')
Proof
  rpt strip_tac >>
  `is_category Graphs` by simp[fagt_2_12_c2] >>
  `is_pushout Graphs (A,B,Cc,D) (f,g) (f',g') <=>
   is_pushout Graphs (A,Cc,B,D) (g,f) (g',f')`
    by metis_tac[fagt_4_26_c1] >>
  metis_tac[]
QED

(* aux for 5.30-c1 *)
Theorem e530_sub_D1S:
  subgraph e512_D e57_S
Proof
  rw[subgraph_def, fagt_2_1_def, e512_D_def, e57_S_def, SUBSET_DEF]
QED

(* aux for 5.30-c1 *)
Theorem e530_sub_ES:
  subgraph e530_E e57_S
Proof
  rw[subgraph_def, fagt_2_1_def, e530_E_def, e57_S_def, SUBSET_DEF]
QED

(* aux for 5.30-c1 *)
Theorem e530_sub_SS:
  subgraph e57_S e57_S
Proof
  rw[subgraph_def, fagt_2_1_def, e57_S_def, SUBSET_DEF]
QED

(* aux for 5.30-c1 *)
Theorem e530_sub_D1_ES:
  subgraph e512_D e57_S /\ subgraph e530_E e57_S
Proof
  conj_tac >> metis_tac[e530_sub_D1S, e530_sub_ES]
QED

(* aux for 5.30-c1 *)
Theorem e530_sub_S_ES:
  subgraph e57_S e57_S /\ subgraph e530_E e57_S
Proof
  conj_tac >> metis_tac[e530_sub_SS, e530_sub_ES]
QED

(* aux for 5.30-c1 *)
Theorem e530_incl_D1_eq:
  graph_incl e512_D e57_S = e57_incl e512_D
Proof
  rw[graph_incl_def, e57_incl_def, gmor_id_def, restrict_def]
QED

(* aux for 5.30-c1 *)
Theorem e530_incl_S_eq:
  graph_incl e57_S e57_S = e57_incl e57_S
Proof
  rw[graph_incl_def, e57_incl_def, gmor_id_def, restrict_def]
QED

(* aux for 5.30-c1 *)
Theorem e530_incl_D1_eq_rev:
  e57_incl e512_D = graph_incl e512_D e57_S
Proof
  rw[graph_incl_def, e57_incl_def, gmor_id_def, restrict_def]
QED

(* aux for 5.30-c1 *)
Theorem e530_incl_S_eq_rev:
  e57_incl e57_S = graph_incl e57_S e57_S
Proof
  rw[graph_incl_def, e57_incl_def, gmor_id_def, restrict_def]
QED

(* aux for 5.30-c1 *)
Theorem e530_inter_SE:
  graph_inter e57_S e530_E = e530_E
Proof
  rw[graph_inter_def, e57_S_def, e530_E_def, pred_setTheory.EXTENSION,
     restrict_def]
QED

(* aux for 5.30-c1 *)
Theorem e530_inter_DE:
  graph_inter e512_D e530_E = e530_C1
Proof
  rw[graph_inter_def, e512_D_def, e530_E_def, e530_C1_def,
     pred_setTheory.EXTENSION, restrict_def]
QED

(* aux for 5.30-c1 *)
Theorem e530_h_inj:
  gmor_inj e530_E e57_S e530_h
Proof
  rw[fagt_2_4_inj_def, fagt_2_4_def, e530_h_def, graph_incl_def,
     gmor_id_def, restrict_def, e530_E_def, e57_S_def]
QED

(* aux for 5.30-c1 *)
Theorem e530_g1_inj:
  gmor_inj e512_D e57_S (e57_incl e512_D)
Proof
  rw[fagt_2_4_inj_def, fagt_2_4_def, e57_incl_def, e512_D_def, e57_S_def]
QED

(* aux for 5.30-c1 *)
Theorem e530_idS_inj:
  gmor_inj e57_S e57_S (e57_incl e57_S)
Proof
  rw[fagt_2_4_inj_def, fagt_2_4_def, e57_incl_def, e57_S_def]
QED

(* aux for 5.30-c1 *)
Theorem e530_c1_inj:
  gmor_inj e530_C1 e512_D (graph_incl e530_C1 e512_D)
Proof
  rw[fagt_2_4_inj_def, fagt_2_4_def, e530_C1_def,
     e512_D_def, graph_incl_def, gmor_id_def, restrict_def]
QED

(* aux for 5.30-c1 *)
Theorem e530_pb1_mid:
  is_pullback Graphs (graph_inter e512_D e530_E,e512_D,e530_E,e57_S)
    (graph_incl e530_E e57_S, graph_incl e512_D e57_S)
    (graph_incl (graph_inter e512_D e530_E) e512_D,
     graph_incl (graph_inter e512_D e530_E) e530_E)
Proof
  metis_tac[fagt_2_24_c1_graphs_inter, e530_sub_D1_ES]
QED

(* aux for 5.30-c1 *)
Theorem e530_pb1:
  is_pullback Graphs (e530_C1,e512_D,e530_E,e57_S)
    (e530_h,e57_incl e512_D)
    (graph_incl e530_C1 e512_D, graph_incl e530_C1 e530_E)
Proof
  rw[e530_h_def, e530_incl_D1_eq_rev] >>
  metis_tac[e530_pb1_mid, e530_inter_DE]
QED

(* aux for 5.30-c1 *)
Theorem e530_pb2_mid:
  is_pullback Graphs (graph_inter e57_S e530_E,e57_S,e530_E,e57_S)
    (graph_incl e530_E e57_S, graph_incl e57_S e57_S)
    (graph_incl (graph_inter e57_S e530_E) e57_S,
     graph_incl (graph_inter e57_S e530_E) e530_E)
Proof
  metis_tac[fagt_2_24_c1_graphs_inter, e530_sub_S_ES]
QED

(* aux for 5.30-c1 *)
Theorem e530_pb2:
  is_pullback Graphs (e530_E,e57_S,e530_E,e57_S)
    (e530_h,e57_incl e57_S)
    (e530_h, graph_incl e530_E e530_E)
Proof
  rw[e530_h_def, e530_incl_S_eq_rev] >>
  metis_tac[e530_pb2_mid, e530_inter_SE]
QED

(* aux for 5.30-c1: first square is a pullback and a pushout *)
Theorem e530_po1:
  is_pushout Graphs (e530_C1,e530_E,e512_D,e57_S)
    (graph_incl e530_C1 e530_E, graph_incl e530_C1 e512_D)
    (e57_incl e512_D, e530_h)
Proof
  `is_pushout Graphs (e530_C1,e512_D,e530_E,e57_S)
      (graph_incl e530_C1 e512_D, graph_incl e530_C1 e530_E)
      (e530_h, e57_incl e512_D)` by
    (qspecl_then [`e530_C1`,`e512_D`,`e530_E`,`e57_S`,
                  `e530_h`,`e57_incl e512_D`,
                  `graph_incl e530_C1 e512_D`,`graph_incl e530_C1 e530_E`]
       mp_tac fagt_2_25_c2_graphs >>
     impl_tac
     >- (rpt conj_tac
         >- metis_tac[e530_pb1]
         >- metis_tac[e530_h_inj]
         >- metis_tac[e530_c1_inj]
         >- (rw[pred_setTheory.EXTENSION, pred_setTheory.IN_IMAGE,
                e530_h_def, graph_incl_def, gmor_id_def, restrict_def,
                e57_incl_def, e530_E_def, e512_D_def, e57_S_def] >>
             metis_tac[])
         >- (rw[pred_setTheory.EXTENSION, pred_setTheory.IN_IMAGE,
                e530_h_def, graph_incl_def, gmor_id_def, restrict_def,
                e57_incl_def, e530_E_def, e512_D_def, e57_S_def] >>
             metis_tac[])
         >- (rpt strip_tac >>
             `b1 = b2` by metis_tac[e530_g1_inj, fagt_2_4_inj_def] >>
             fs[])
         >- (rpt strip_tac >>
             `e1 = e2` by metis_tac[e530_g1_inj, fagt_2_4_inj_def] >>
             fs[])) >>
     simp[]) >>
  metis_tac[e530_pushout_trans]
QED

(* aux for 5.30-c1: second square is a pullback and a pushout *)
Theorem e530_po2:
  is_pushout Graphs (e530_E,e530_E,e57_S,e57_S)
    (graph_incl e530_E e530_E, e530_h)
    (e57_incl e57_S, e530_h)
Proof
  `is_pushout Graphs (e530_E,e57_S,e530_E,e57_S)
      (e530_h, graph_incl e530_E e530_E)
      (e530_h, e57_incl e57_S)` by
    (qspecl_then [`e530_E`,`e57_S`,`e530_E`,`e57_S`,
                  `e530_h`,`e57_incl e57_S`,
                  `e530_h`,`graph_incl e530_E e530_E`]
       mp_tac fagt_2_25_c2_graphs >>
     impl_tac
     >- (rpt conj_tac
         >- metis_tac[e530_pb2]
         >- metis_tac[e530_h_inj]
         >- metis_tac[e530_h_inj]
         >- (rw[pred_setTheory.EXTENSION, pred_setTheory.IN_IMAGE,
                e530_h_def, graph_incl_def, gmor_id_def, restrict_def,
                e57_incl_def, e530_E_def, e57_S_def] >> metis_tac[])
         >- (rw[pred_setTheory.EXTENSION, pred_setTheory.IN_IMAGE,
                e530_h_def, graph_incl_def, gmor_id_def, restrict_def,
                e57_incl_def, e530_E_def, e57_S_def] >> metis_tac[])
         >- (rpt strip_tac >>
             `b1 = b2` by metis_tac[e530_idS_inj, fagt_2_4_inj_def] >>
             fs[])
         >- (rpt strip_tac >>
             `e1 = e2` by metis_tac[e530_idS_inj, fagt_2_4_inj_def] >>
             fs[])) >>
     simp[]) >>
  metis_tac[e530_pushout_trans]
QED

(* aux for 5.30-c1: first E-dependency pushout *)
Theorem e530_dep_po1:
  is_pushout Graphs (e511_K3,e511_L3,e530_C1,e530_E)
    (e57_incl e511_K3,e57_incl e511_K3)
    (graph_incl e530_C1 e530_E, e530_e1)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
       e512_D_def, e511_L3_def, e511_K3_def, e530_C1_def, e530_E_def,
       e530_e1_def, graph_inter_def, graph_incl_def, gmor_id_def,
       restrict_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
        e512_D_def, e511_L3_def, e511_K3_def, e530_C1_def, e530_E_def,
        e530_e1_def, graph_inter_def, graph_incl_def, gmor_id_def,
        restrict_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
        e512_D_def, e511_L3_def, e511_K3_def, e530_C1_def, e530_E_def,
        e530_e1_def, graph_inter_def, graph_incl_def, gmor_id_def,
        restrict_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
        e512_D_def, e511_L3_def, e511_K3_def, e530_C1_def, e530_E_def,
        e530_e1_def, graph_inter_def, graph_incl_def, gmor_id_def,
        restrict_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
           e512_D_def, e511_L3_def, e511_K3_def, e530_C1_def, e530_E_def,
           e530_e1_def, graph_inter_def, graph_incl_def, gmor_id_def,
           restrict_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
           e512_D_def, e511_L3_def, e511_K3_def, e530_C1_def, e530_E_def,
           e530_e1_def, graph_inter_def, graph_incl_def, gmor_id_def,
           restrict_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.30-c1: second E-dependency pushout *)
Theorem e530_dep_po2:
  is_pushout Graphs (e57_L2,e57_L2,e530_E,e530_E)
    (e57_incl e57_L2, e530_e2)
    (graph_incl e530_E e530_E, e530_e2)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
       e57_L2_def, e530_E_def, e530_e2_def, graph_incl_def, gmor_id_def,
       restrict_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
        e57_L2_def, e530_E_def, e530_e2_def, graph_incl_def, gmor_id_def,
        restrict_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
        e57_L2_def, e530_E_def, e530_e2_def, graph_incl_def, gmor_id_def,
        restrict_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
        e57_L2_def, e530_E_def, e530_e2_def, graph_incl_def, gmor_id_def,
        restrict_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
           e57_L2_def, e530_E_def, e530_e2_def, graph_incl_def, gmor_id_def,
           restrict_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def,
           e57_L2_def, e530_E_def, e530_e2_def, graph_incl_def, gmor_id_def,
           restrict_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.30-c1: E-dependency witness *)
Theorem e530_edep:
  is_E_dependency Graphs e57_M e530_E'
    (e511_K3, e511_K3, e511_L3, e57_incl e511_K3, e57_incl e511_K3)
    (e57_L2, e57_L2, e57_R2, e57_incl e57_L2, e57_incl e57_L2)
    e530_E e530_e1 e530_e2
Proof
  rw[fagt_5_20_def] >>
  rpt conj_tac
  >- metis_tac[e514_dt, fagt_5_2_def]
  >- metis_tac[e55_dt1, fagt_5_2_def]
  >- rw[Graphs_def, fagt_2_1_def, e530_E_def]
  >- rw[Graphs_def, fagt_2_4_def, e511_L3_def, e530_E_def, e530_e1_def]
  >- rw[Graphs_def, fagt_2_4_def, e57_L2_def, e530_E_def, e530_e2_def]
  >- rw[e530_E'_def]
  >- (qexistsl_tac [`e530_C1`,`e57_incl e511_K3`,
                    `graph_incl e530_C1 e530_E`] >>
      rpt conj_tac
      >- rw[Graphs_def, fagt_2_1_def, e530_C1_def]
      >- rw[Graphs_def, fagt_2_4_def, e511_K3_def, e530_C1_def, e57_incl_def]
      >- rw[Graphs_def, fagt_2_4_def, e530_C1_def, e530_E_def,
           graph_incl_def, gmor_id_def, restrict_def] >>
      metis_tac[e530_dep_po1])
  >- (qexistsl_tac [`e530_E`,`e530_e2`,`graph_incl e530_E e530_E`] >>
      rpt conj_tac
      >- rw[Graphs_def, fagt_2_1_def, e530_E_def]
      >- rw[Graphs_def, fagt_2_4_def, e57_L2_def, e530_E_def, e530_e2_def]
      >- rw[Graphs_def, fagt_2_4_def, e530_E_def, graph_incl_def,
           gmor_id_def, restrict_def] >>
      metis_tac[e530_dep_po2])
QED

(* Claim 5.30-c1 p126 l1 | deps: Ex 5.22, Def 5.25, Def 5.20, Def 5.21, Def 5.1, Def 5.2, Def 5.11, Def 5.12 | proof: book *)
Theorem fagt_5_30_c1:
  is_pullback Graphs (e530_C1, e512_D, e530_E, e57_S)
    (e530_h, e57_incl e512_D)
    (graph_incl e530_C1 e512_D, graph_incl e530_C1 e530_E) /\
  is_pullback Graphs (e530_E, e57_S, e530_E, e57_S)
    (e530_h, e57_incl e57_S)
    (e530_h, graph_incl e530_E e530_E) /\
  is_pushout Graphs (e530_C1, e530_E, e512_D, e57_S)
    (graph_incl e530_C1 e530_E, graph_incl e530_C1 e512_D)
    (e57_incl e512_D, e530_h) /\
  is_pushout Graphs (e530_E, e530_E, e57_S, e57_S)
    (graph_incl e530_E e530_E, e530_h)
    (e57_incl e57_S, e530_h) /\
  is_E_related Graphs e57_M e530_E'
    (e511_K3, e511_K3, e511_L3, e57_incl e511_K3, e57_incl e511_K3)
    (e57_L2, e57_L2, e57_R2, e57_incl e57_L2, e57_incl e57_L2)
    e530_E e530_e1 e530_e2
    (e512_D, e512_D, e57_S)
    (e57_incl e511_K3, e57_incl e511_K3, e512_m3, e57_incl e512_D, e57_incl e512_D)
    (e57_S, e57_G)
    (e57_m2, e57_m2, e55_n2, e57_incl e57_S, e57_incl e57_S)
Proof
  rpt conj_tac
  >- metis_tac[e530_pb1]
  >- metis_tac[e530_pb2]
  >- metis_tac[e530_po1]
  >- metis_tac[e530_po2]
  >- (rw[fagt_5_21_related_def, e530_edep, e514_dt, e55_dt1] >>
      qexistsl_tac [`e530_C1`,`e530_E`,`e57_incl e511_K3`,`e530_e2`,
                    `graph_incl e530_C1 e530_E`,`graph_incl e530_E e530_E`,
                    `graph_incl e530_C1 e512_D`,`e530_h`,`e530_h`] >>
      rpt conj_tac
      >- rw[Graphs_def, fagt_2_1_def, e530_C1_def]
      >- rw[Graphs_def, fagt_2_1_def, e530_E_def]
      >- rw[Graphs_def, fagt_2_4_def, e511_K3_def, e530_C1_def, e57_incl_def]
      >- rw[Graphs_def, fagt_2_4_def, e530_C1_def, e530_E_def,
           graph_incl_def, gmor_id_def, restrict_def]
      >- rw[Graphs_def, fagt_2_4_def, e57_L2_def, e530_E_def, e530_e2_def]
      >- rw[Graphs_def, fagt_2_4_def, e530_E_def, graph_incl_def,
           gmor_id_def, restrict_def]
      >- metis_tac[e530_dep_po1]
      >- metis_tac[e530_dep_po2]
      >- rw[Graphs_def, fagt_2_4_def, e530_E_def, e57_S_def, e530_h_def,
           graph_incl_def, gmor_id_def, restrict_def]
      >- (rw[Graphs_def, gmor_comp_def, gmor_component_equality, FUN_EQ_THM,
            restrict_def, e530_h_def, e530_e1_def, e512_m3_def,
            e511_L3_def, e530_E_def, e57_S_def, graph_incl_def,
            gmor_id_def])
      >- (rw[Graphs_def, gmor_comp_def, gmor_component_equality, FUN_EQ_THM,
            restrict_def, e530_h_def, e530_e2_def, e57_m2_def,
            e57_L2_def, e530_E_def, e57_S_def, graph_incl_def,
            gmor_id_def])
      >- rw[Graphs_def, fagt_2_4_def, e530_C1_def, e512_D_def,
           graph_incl_def, gmor_id_def, restrict_def]
      >- rw[Graphs_def, fagt_2_4_def, e530_E_def, e57_S_def, e530_h_def,
           graph_incl_def, gmor_id_def, restrict_def]
      >- (rw[Graphs_def, gmor_comp_def, gmor_component_equality, FUN_EQ_THM,
            restrict_def, e530_C1_def, e512_D_def, e511_K3_def,
            e57_incl_def, graph_incl_def, gmor_id_def] >>
          metis_tac[])
      >- (rw[Graphs_def, gmor_comp_def, gmor_component_equality, FUN_EQ_THM,
            restrict_def, e530_h_def, e530_e2_def, e57_m2_def,
            e57_L2_def, e530_E_def, e57_S_def, graph_incl_def,
            gmor_id_def])
      >- metis_tac[e530_po1]
      >- metis_tac[e530_po2])
QED
