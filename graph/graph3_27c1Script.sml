Theory graph3_27c1

Ancestors graph3_25c1 graph3_25u1 graph3_33u1 graph3_17c3 graph3_33t graph3_33 graph2_2b graph3_6c4 graph3_6c3 graph3_8c1 graph3_6u1 hlr5_21 hlr5_20 hlr5_2 hlr5_1 hlr4_18 agraph11_11 graph3_2 graph3_1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 3.27-c1: a subgraph's typing, restricted from the ambient one *)
Definition c327_ty_def:
  c327_ty (G : ('v,'e) graph) (t : ('v,'vt,'e,'et) gmor) =
    (<| fV := restrict G.V t.fV ; fE := restrict G.E t.fE |>
       : ('v,'vt,'e,'et) gmor)
End

(* aux for 3.27-c1: E, the overlap of setFlag's comatch and setTurn1's match in G1 *)
Definition c327_E_def:
  c327_E = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 2n; 3n; 4n; 5n; 6n; 7n};
              s := sf_H.s; t := sf_H.t |>
End

(* aux for 3.27-c1: C1, the pushout complement of E over setFlag's right side *)
Definition c327_C1_def:
  c327_C1 = <| V := {0n; 1n; 2n; 3n}; E := {0n; 4n; 5n};
               s := sf_H.s; t := sf_H.t |>
End

(* aux for 3.27-c1: C2, the pushout complement of E over setTurn1's left side *)
Definition c327_C2_def:
  c327_C2 = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 2n; 5n; 6n; 7n};
               s := sf_H.s; t := sf_H.t |>
End

(* aux for 3.27-c1: K, the pullback of C1 and C2 over E *)
Definition c327_K_def:
  c327_K = graph_inter c327_C1 c327_C2
End

(* aux for 3.27-c1: L, the pushout of C1 and setFlag's left side; S without edge 1 *)
Definition c327_L_def:
  c327_L = <| V := {0n; 1n; 2n; 3n}; E := {0n; 2n; 3n; 4n; 5n};
              s := sf_S.s; t := sf_S.t |>
End

(* aux for 3.27-c1: R, the pushout of C2 and setTurn1's right side; G2 without edge 1 *)
Definition c327_R_def:
  c327_R = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 2n; 3n; 4n; 5n; 6n; 7n};
              s := t1_H.s; t := t1_H.t |>
End

(* aux for 3.27-c1: the context graph of the step S => G2 *)
Definition c327_D_def:
  c327_D = <| V := {0n; 1n; 2n; 3n}; E := {0n; 1n; 5n};
              s := sf_S.s; t := sf_S.t |>
End

(* aux for 3.27-c1: the typings *)
Definition c327_tE_def:
  c327_tE = c327_ty c327_E sf_tH
End

Definition c327_tC1_def:
  c327_tC1 = c327_ty c327_C1 sf_tH
End

Definition c327_tC2_def:
  c327_tC2 = c327_ty c327_C2 sf_tH
End

Definition c327_tK_def:
  c327_tK = gmor_restrict c327_K c327_tC1
End

Definition c327_tL_def:
  c327_tL = c327_ty c327_L sf_tS
End

Definition c327_tR_def:
  c327_tR = c327_ty c327_R t1_tH
End

Definition c327_tD_def:
  c327_tD = c327_ty c327_D sf_tS
End

(* aux for 3.27-c1: a Graphs pushout of typed morphisms into a typed D is one in GraphsTG *)
Theorem c327_tpo:
  !(TG : ('a,'b) graph) (A : ('a,'b) graph) B C f g D f' g' tA tB tC tD.
    wf_graph TG /\ wf_graph A /\ wf_graph B /\ wf_graph C /\
    gpo A B C f g D f' g' /\
    is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG A tA C tC g /\
    is_typed_gmor TG C tC D tD f' /\ is_typed_gmor TG B tB D tD g' ==>
    is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f,g) (f',g')
Proof
  rpt strip_tac >>
  `gmed B C D f' g' tC tB = tD` suffices_by
    (disch_then (SUBST1_TAC o SYM) >> irule fagt_3_8_c1_aux_TPO >>
     fs[fagt_2_6_mor_def]) >>
  irule fagt_3_6_c4_aux_medgen >>
  fs[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def] >>
  qexistsl_tac [`A`,`f`,`g`] >> simp[gcompat_def]
QED

(* aux for 3.27-c1: K computed *)
Theorem c327_K_alt:
  c327_K = <| V := {0n; 1n; 2n; 3n}; E := {0n; 5n};
              s := restrict {0n; 5n} sf_H.s; t := restrict {0n; 5n} sf_H.t |>
Proof
  `{0n; 1n; 2n; 3n} INTER {0n; 1n; 2n; 3n; 4n} = {0n; 1n; 2n; 3n} /\
   {0n; 4n; 5n} INTER {0n; 2n; 5n; 6n; 7n} = {0n; 5n}`
    by simp[EXTENSION] >>
  asm_simp_tac std_ss [c327_K_def, graph_inter_def, c327_C1_def, c327_C2_def] >>
  simp[]
QED

val c327_defs = [c327_E_def, c327_C1_def, c327_C2_def, c327_K_alt,
  c327_L_def, c327_R_def, c327_D_def, gmor_id_def, restrict_def,
  sf_H_def, sf_S_def, t1_H_def, sf_D_def, t1_D_def, sf_R_def, sf_K_def, sf_L_def,
  sf_r_def, sf_l_def, sf_k_def, sf_n_def, sf_g_def, st1_K_def, st1_L_def, st1_R_def,
  st1_l_def, st1_r_def, t1_k_def, t1_m_def, t1_n_def, t1_f_def, sf_m_def,
  sf_f_def, t1_g_def];

fun c327_tac ths =
  PURE_REWRITE_TAC ths >>
  SIMP_TAC (srw_ss()) [IN_INSERT, NOT_IN_EMPTY, IN_INTER, EXISTS_UNIQUE_THM,
    LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM, DISJ_IMP_THM,
    FORALL_AND_THM] >>
  rpt strip_tac >> rw[] >> fs[];

(* aux for 3.27-c1: E = C1 +_{K1} R1 along setFlag's right side *)
Theorem c327_gpo1:
  gpo sf_K sf_R c327_C1 sf_r sf_k c327_E (gmor_id c327_C1) sf_n
Proof
  rw[gpo_def] >- c327_tac (fagt_2_1_def :: c327_defs)
  >- c327_tac (fagt_2_4_def :: c327_defs) >- c327_tac (fagt_2_4_def :: c327_defs) >>
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac >> c327_tac c327_defs
QED

(* aux for 3.27-c1: E = C2 +_{K2} L2 along setTurn1's left side *)
Theorem c327_gpo2:
  gpo st1_K st1_L c327_C2 st1_l t1_k c327_E (gmor_id c327_C2) t1_m
Proof
  rw[gpo_def] >- c327_tac (fagt_2_1_def :: c327_defs)
  >- c327_tac (fagt_2_4_def :: c327_defs) >- c327_tac (fagt_2_4_def :: c327_defs) >>
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac >> c327_tac c327_defs
QED

(* aux for 3.27-c1: L = C1 +_{K1} L1 *)
Theorem c327_gpo3:
  gpo sf_K sf_L c327_C1 sf_l sf_k c327_L (gmor_id c327_C1) sf_m
Proof
  rw[gpo_def] >- c327_tac (fagt_2_1_def :: c327_defs)
  >- c327_tac (fagt_2_4_def :: c327_defs) >- c327_tac (fagt_2_4_def :: c327_defs) >>
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac >> c327_tac c327_defs
QED

(* aux for 3.27-c1: R = C2 +_{K2} R2 *)
Theorem c327_gpo4:
  gpo st1_K st1_R c327_C2 st1_r t1_k c327_R (gmor_id c327_C2) t1_n
Proof
  rw[gpo_def] >- c327_tac (fagt_2_1_def :: c327_defs)
  >- c327_tac (fagt_2_4_def :: c327_defs) >- c327_tac (fagt_2_4_def :: c327_defs) >>
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac >> c327_tac c327_defs
QED

(* aux for 3.27-c1: G1 = E +_{C1} D1 *)
Theorem c327_gpo5:
  gpo c327_C1 c327_E sf_D (gmor_id c327_C1) (gmor_id c327_C1) sf_H sf_g (gmor_id c327_E)
Proof
  rw[gpo_def] >- c327_tac (fagt_2_1_def :: c327_defs)
  >- c327_tac (fagt_2_4_def :: c327_defs) >- c327_tac (fagt_2_4_def :: c327_defs) >>
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac >> c327_tac c327_defs
QED

(* aux for 3.27-c1: G1 = E +_{C2} D2 *)
Theorem c327_gpo6:
  gpo c327_C2 c327_E t1_D (gmor_id c327_C2) (gmor_id c327_C2) sf_H t1_f (gmor_id c327_E)
Proof
  rw[gpo_def] >- c327_tac (fagt_2_1_def :: c327_defs)
  >- c327_tac (fagt_2_4_def :: c327_defs) >- c327_tac (fagt_2_4_def :: c327_defs) >>
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac >> c327_tac c327_defs
QED

(* aux for 3.27-c1: S = L +_K D *)
Theorem c327_gpo7:
  gpo c327_K c327_L c327_D (gmor_id c327_K) (gmor_id c327_K) sf_S (gmor_id c327_D) (gmor_id c327_L)
Proof
  rw[gpo_def] >- c327_tac (fagt_2_1_def :: c327_defs)
  >- c327_tac (fagt_2_4_def :: c327_defs) >- c327_tac (fagt_2_4_def :: c327_defs) >>
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac >> c327_tac c327_defs
QED

(* aux for 3.27-c1: G2 = R +_K D *)
Theorem c327_gpo8:
  gpo c327_K c327_R c327_D (gmor_id c327_K) (gmor_id c327_K) t1_H (gmor_id c327_D) (gmor_id c327_R)
Proof
  rw[gpo_def] >- c327_tac (fagt_2_1_def :: c327_defs)
  >- c327_tac (fagt_2_4_def :: c327_defs) >- c327_tac (fagt_2_4_def :: c327_defs) >>
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac >> c327_tac c327_defs
QED

val c327_tdefs = [fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def,
  c327_ty_def, c327_tE_def, c327_tC1_def, c327_tC2_def, c327_tK_def, c327_tL_def,
  c327_tR_def, c327_tD_def, gmor_restrict_def, sf_tH_def, sf_tS_def, t1_tH_def, sf_tD_def, t1_tD_def,
  sf_tK_def, sf_tL_def, sf_tR_def, st1_tK_def, st1_tL_def, st1_tR_def] @ c327_defs;

(* aux for 3.27-c1: the typed graphs *)
Theorem c327_tgraphs:
  is_typed_graph ME_TG c327_E c327_tE /\ is_typed_graph ME_TG c327_C1 c327_tC1 /\
  is_typed_graph ME_TG c327_C2 c327_tC2 /\ is_typed_graph ME_TG c327_K c327_tK /\
  is_typed_graph ME_TG c327_L c327_tL /\ is_typed_graph ME_TG c327_R c327_tR /\
  is_typed_graph ME_TG c327_D c327_tD /\
  wf_graph c327_E /\ wf_graph c327_C1 /\ wf_graph c327_C2 /\ wf_graph c327_K /\
  wf_graph c327_L /\ wf_graph c327_R /\ wf_graph c327_D
Proof
  rpt conj_tac >> c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_n1:
  is_typed_gmor ME_TG sf_R sf_tR c327_E c327_tE sf_n
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_m2:
  is_typed_gmor ME_TG st1_L st1_tL c327_E c327_tE t1_m
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_s1:
  is_typed_gmor ME_TG sf_K sf_tK c327_C1 c327_tC1 sf_k
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_ef1:
  is_typed_gmor ME_TG c327_C1 c327_tC1 c327_E c327_tE (gmor_id c327_C1)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_s2:
  is_typed_gmor ME_TG st1_K st1_tK c327_C2 c327_tC2 t1_k
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_ef2:
  is_typed_gmor ME_TG c327_C2 c327_tC2 c327_E c327_tE (gmor_id c327_C2)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_lC:
  is_typed_gmor ME_TG c327_C1 c327_tC1 c327_L c327_tL (gmor_id c327_C1)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_q1:
  is_typed_gmor ME_TG sf_L sf_tL c327_L c327_tL sf_m
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_rC:
  is_typed_gmor ME_TG c327_C2 c327_tC2 c327_R c327_tR (gmor_id c327_C2)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_q2:
  is_typed_gmor ME_TG st1_R st1_tR c327_R c327_tR t1_n
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_k1:
  is_typed_gmor ME_TG c327_K c327_tK c327_C1 c327_tC1 (gmor_id c327_K)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_k2:
  is_typed_gmor ME_TG c327_K c327_tK c327_C2 c327_tC2 (gmor_id c327_K)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_l:
  is_typed_gmor ME_TG c327_K c327_tK c327_L c327_tL (gmor_id c327_K)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_r:
  is_typed_gmor ME_TG c327_K c327_tK c327_R c327_tR (gmor_id c327_K)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_h:
  is_typed_gmor ME_TG c327_E c327_tE sf_H sf_tH (gmor_id c327_E)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_c1:
  is_typed_gmor ME_TG c327_C1 c327_tC1 sf_D sf_tD (gmor_id c327_C1)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_c2:
  is_typed_gmor ME_TG c327_C2 c327_tC2 t1_D t1_tD (gmor_id c327_C2)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_m:
  is_typed_gmor ME_TG c327_L c327_tL sf_S sf_tS (gmor_id c327_L)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_k:
  is_typed_gmor ME_TG c327_K c327_tK c327_D c327_tD (gmor_id c327_K)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_n:
  is_typed_gmor ME_TG c327_R c327_tR t1_H t1_tH (gmor_id c327_R)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_f:
  is_typed_gmor ME_TG c327_D c327_tD sf_S sf_tS (gmor_id c327_D)
Proof
  c327_tac c327_tdefs
QED

(* aux for 3.27-c1 *)
Theorem c327_t_g:
  is_typed_gmor ME_TG c327_D c327_tD t1_H t1_tH (gmor_id c327_D)
Proof
  c327_tac c327_tdefs
QED

val c327_sf = REWRITE_RULE [is_tprod_def] fagt_3_6_u1_aux_setFlag_tprod;
val c327_st1 = REWRITE_RULE [is_tprod_def] fagt_3_6_u1_aux_setTurn1_tprod;

val c327_facts = [c327_tgraphs, c327_t_n1, c327_t_m2, c327_t_s1, c327_t_ef1, c327_t_s2,
  c327_t_ef2, c327_t_lC, c327_t_q1, c327_t_rC, c327_t_q2, c327_t_k1, c327_t_k2,
  c327_t_l, c327_t_r, c327_t_h, c327_t_c1, c327_t_c2, c327_t_m, c327_t_k, c327_t_n,
  c327_t_f, c327_t_g, c327_sf, c327_st1, fagt_3_6_c3_aux_tmorsL, fagt_3_6_c3_aux_tmors,
  fagt_3_6_c4_aux_T1, fagt_3_6_c4_aux_T2, fagt_3_6_c4_aux_T3, fagt_3_6_c3_aux_wf,
  fagt_3_8_c1_aux_G, fagt_3_6_c4_aux_wf];

(* aux for 3.27-c1 *)
Theorem c327_tpo1:
  is_pushout (GraphsTG ME_TG) ((sf_K,sf_tK),(sf_R,sf_tR),(c327_C1,c327_tC1),(c327_E,c327_tE)) (sf_r,sf_k) (gmor_id c327_C1,sf_n)
Proof
  irule c327_tpo >> simp(c327_gpo1 :: c327_facts)
QED

(* aux for 3.27-c1 *)
Theorem c327_tpo2:
  is_pushout (GraphsTG ME_TG) ((st1_K,st1_tK),(st1_L,st1_tL),(c327_C2,c327_tC2),(c327_E,c327_tE)) (st1_l,t1_k) (gmor_id c327_C2,t1_m)
Proof
  irule c327_tpo >> simp(c327_gpo2 :: c327_facts)
QED

(* aux for 3.27-c1 *)
Theorem c327_tpo3:
  is_pushout (GraphsTG ME_TG) ((sf_K,sf_tK),(sf_L,sf_tL),(c327_C1,c327_tC1),(c327_L,c327_tL)) (sf_l,sf_k) (gmor_id c327_C1,sf_m)
Proof
  irule c327_tpo >> simp(c327_gpo3 :: c327_facts)
QED

(* aux for 3.27-c1 *)
Theorem c327_tpo4:
  is_pushout (GraphsTG ME_TG) ((st1_K,st1_tK),(st1_R,st1_tR),(c327_C2,c327_tC2),(c327_R,c327_tR)) (st1_r,t1_k) (gmor_id c327_C2,t1_n)
Proof
  irule c327_tpo >> simp(c327_gpo4 :: c327_facts)
QED

(* aux for 3.27-c1 *)
Theorem c327_tpo5:
  is_pushout (GraphsTG ME_TG) ((c327_C1,c327_tC1),(c327_E,c327_tE),(sf_D,sf_tD),(sf_H,sf_tH)) (gmor_id c327_C1,gmor_id c327_C1) (sf_g,gmor_id c327_E)
Proof
  irule c327_tpo >> simp(c327_gpo5 :: c327_facts)
QED

(* aux for 3.27-c1 *)
Theorem c327_tpo6:
  is_pushout (GraphsTG ME_TG) ((c327_C2,c327_tC2),(c327_E,c327_tE),(t1_D,t1_tD),(sf_H,sf_tH)) (gmor_id c327_C2,gmor_id c327_C2) (t1_f,gmor_id c327_E)
Proof
  irule c327_tpo >> simp(c327_gpo6 :: c327_facts)
QED

(* aux for 3.27-c1 *)
Theorem c327_tpo7:
  is_pushout (GraphsTG ME_TG) ((c327_K,c327_tK),(c327_L,c327_tL),(c327_D,c327_tD),(sf_S,sf_tS)) (gmor_id c327_K,gmor_id c327_K) (gmor_id c327_D,gmor_id c327_L)
Proof
  irule c327_tpo >> simp(c327_gpo7 :: c327_facts)
QED

(* aux for 3.27-c1 *)
Theorem c327_tpo8:
  is_pushout (GraphsTG ME_TG) ((c327_K,c327_tK),(c327_R,c327_tR),(c327_D,c327_tD),(t1_H,t1_tH)) (gmor_id c327_K,gmor_id c327_K) (gmor_id c327_D,gmor_id c327_R)
Proof
  irule c327_tpo >> simp(c327_gpo8 :: c327_facts)
QED

(* aux for 3.27-c1: K is the pullback of C1 and C2 over E *)
Theorem c327_tpb:
  is_pullback (GraphsTG ME_TG)
    ((c327_K,c327_tK),(c327_C1,c327_tC1),(c327_C2,c327_tC2),(c327_E,c327_tE))
    (gmor_id c327_C2,gmor_id c327_C1) (gmor_id c327_K,gmor_id c327_K)
Proof
  mp_tac (ISPECL [``ME_TG``,``c327_C1``,``c327_tC1``,``c327_C2``,``c327_tC2``,
                  ``c327_E``,``c327_tE``] fagt_2_24_c1_graphs_tg_inter) >>
  REWRITE_TAC [graph_incl_def, GSYM c327_K_def, GSYM c327_tK_def] >>
  disch_then irule >> simp c327_facts
QED

(* aux for 3.27-c1: identities are injective *)
Theorem c327_id_inj:
  !(A : ('v,'e) graph) B. is_gmor A B (gmor_id A) ==> gmor_inj A B (gmor_id A)
Proof
  rw[fagt_2_4_inj_def, gmor_id_def, restrict_def] >> rfs[]
QED

(* aux for 3.27-c1: hom sets and composition of GraphsTG *)
Theorem c327_cat:
  (!TG A B f. f IN (GraphsTG TG).hom A B <=>
     is_typed_gmor TG (FST A) (SND A) (FST B) (SND B) f) /\
  (!TG A. A IN (GraphsTG TG).obj <=>
     wf_graph (FST A) /\ is_typed_graph TG (FST A) (SND A)) /\
  (!TG P Q R g f. (GraphsTG TG).comp P Q R g f = gmor_comp (FST P) g f)
Proof
  simp[GraphsTG_def]
QED

fun c327_ctac ths =
  PURE_REWRITE_TAC ([gmor_comp_def, gmor_component_equality, FUN_EQ_THM] @ ths) >>
  SIMP_TAC (srw_ss()) [IN_INSERT, NOT_IN_EMPTY, restrict_def] >> rw[] >> fs[];

(* aux for 3.27-c1: the composites, computed *)
Theorem c327_comps:
  gmor_comp sf_R (gmor_id c327_E) sf_n = sf_n /\
  gmor_comp st1_L (gmor_id c327_E) t1_m = t1_m /\
  gmor_comp sf_K (gmor_id c327_C1) sf_k = sf_k /\
  gmor_comp st1_K (gmor_id c327_C2) t1_k = t1_k /\
  gmor_comp c327_K (gmor_id c327_C1) (gmor_id c327_K) = gmor_id c327_K /\
  gmor_comp c327_K (gmor_id c327_C2) (gmor_id c327_K) = gmor_id c327_K
Proof
  rpt conj_tac >> c327_ctac c327_defs
QED

(* aux for 3.27-c1: E is jointly covered by the comatch and the match *)
Theorem c327_js:
  gjs sf_R st1_L c327_E sf_n t1_m
Proof
  PURE_REWRITE_TAC [gjs_def, c327_E_def, sf_R_def, st1_L_def, sf_n_def, t1_m_def] >>
  SIMP_TAC (srw_ss()) [IMAGE_INSERT, IMAGE_EMPTY, IN_INSERT, NOT_IN_EMPTY] >>
  simp[EXTENSION] >> rw[] >> EQ_TAC >> rw[] >> rw[]
QED

(* aux for 3.27-c1: E is an E-dependency of setFlag and setTurn1 *)
Theorem c327_dep:
  is_E_dependency (tag_cat (GraphsTG ME_TG)) (trgtg_M ME_TG) tgcrit_E
    ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),
     c325_tm (sf_K,sf_tK) sf_l (sf_L,sf_tL),c325_tm (sf_K,sf_tK) sf_r (sf_R,sf_tR))
    ((st1_L,st1_tL),(st1_K,st1_tK),(st1_R,st1_tR),
     c325_tm (st1_K,st1_tK) st1_l (st1_L,st1_tL),c325_tm (st1_K,st1_tK) st1_r (st1_R,st1_tR))
    (c327_E,c327_tE) (c325_tm (sf_R,sf_tR) sf_n (c327_E,c327_tE))
    (c325_tm (st1_L,st1_tL) t1_m (c327_E,c327_tE))
Proof
  assume_tac (MATCH_MP c325_step fagt_3_6_c3) >>
  assume_tac (MATCH_MP c325_step fagt_3_6_c4) >>
  fs[fagt_5_2_def] >>
  PURE_REWRITE_TAC[fagt_5_20_def] >> ASM_REWRITE_TAC[] >>
  conj_tac >- (simp[c325_tm_def, fagt_11_11_aux_1, c327_cat] >> simp c327_facts) >>
  conj_tac >- (simp[c325_tm_def, fagt_11_11_aux_1, c327_cat] >> simp c327_facts) >>
  conj_tac >- (simp[c325_tm_def, fagt_11_11_aux_1, c327_cat] >> simp c327_facts) >>
  conj_tac >- (PURE_REWRITE_TAC [c325_tm_def, tgcrit_E_def] >>
               SIMP_TAC (srw_ss()) [tgjs_def, c327_js]) >>
  conj_tac
  >- (qexistsl_tac [`(c327_C1,c327_tC1)`,`c325_tm (sf_K,sf_tK) sf_k (c327_C1,c327_tC1)`,`c325_tm (c327_C1,c327_tC1) (gmor_id c327_C1) (c327_E,c327_tE)`] >>
      simp[c325_tm_def, fagt_11_11_aux_1, fagt_11_11_aux_6, c327_cat, c327_tpo1] >>
      simp c327_facts)
  >> qexistsl_tac [`(c327_C2,c327_tC2)`,`c325_tm (st1_K,st1_tK) t1_k (c327_C2,c327_tC2)`,`c325_tm (c327_C2,c327_tC2) (gmor_id c327_C2) (c327_E,c327_tE)`] >>
  simp[c325_tm_def, fagt_11_11_aux_1, fagt_11_11_aux_6, c327_cat, c327_tpo2] >>
  simp c327_facts
QED

(* aux for 3.27-c1: the two steps are E-related *)
Theorem c327_related:
  tg_E_related ME_TG
    ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),
     c325_tm (sf_K,sf_tK) sf_l (sf_L,sf_tL),c325_tm (sf_K,sf_tK) sf_r (sf_R,sf_tR))
    ((st1_L,st1_tL),(st1_K,st1_tK),(st1_R,st1_tR),
     c325_tm (st1_K,st1_tK) st1_l (st1_L,st1_tL),c325_tm (st1_K,st1_tK) st1_r (st1_R,st1_tR))
    (c327_E,c327_tE) (c325_tm (sf_R,sf_tR) sf_n (c327_E,c327_tE))
    (c325_tm (st1_L,st1_tL) t1_m (c327_E,c327_tE))
    ((sf_S,sf_tS),(sf_D,sf_tD),(sf_H,sf_tH))
    (c325_tm (sf_L,sf_tL) sf_m (sf_S,sf_tS),c325_tm (sf_K,sf_tK) sf_k (sf_D,sf_tD),
     c325_tm (sf_R,sf_tR) sf_n (sf_H,sf_tH),c325_tm (sf_D,sf_tD) sf_f (sf_S,sf_tS),
     c325_tm (sf_D,sf_tD) sf_g (sf_H,sf_tH))
    ((t1_D,t1_tD),(t1_H,t1_tH))
    (c325_tm (st1_L,st1_tL) t1_m (sf_H,sf_tH),c325_tm (st1_K,st1_tK) t1_k (t1_D,t1_tD),
     c325_tm (st1_R,st1_tR) t1_n (t1_H,t1_tH),c325_tm (t1_D,t1_tD) t1_f (sf_H,sf_tH),
     c325_tm (t1_D,t1_tD) t1_g (t1_H,t1_tH))
Proof
  PURE_REWRITE_TAC[fagt_3_25_u1_trelated_def, fagt_5_21_related_def] >>
  conj_tac >- ACCEPT_TAC c327_dep >>
  conj_tac >- ACCEPT_TAC (MATCH_MP c325_step fagt_3_6_c3) >>
  conj_tac >- ACCEPT_TAC (MATCH_MP c325_step fagt_3_6_c4) >>
  qexistsl_tac [`(c327_C1,c327_tC1)`,`(c327_C2,c327_tC2)`,`c325_tm (sf_K,sf_tK) sf_k (c327_C1,c327_tC1)`,`c325_tm (st1_K,st1_tK) t1_k (c327_C2,c327_tC2)`,
    `c325_tm (c327_C1,c327_tC1) (gmor_id c327_C1) (c327_E,c327_tE)`,`c325_tm (c327_C2,c327_tC2) (gmor_id c327_C2) (c327_E,c327_tE)`,
    `c325_tm (c327_C1,c327_tC1) (gmor_id c327_C1) (sf_D,sf_tD)`,`c325_tm (c327_C2,c327_tC2) (gmor_id c327_C2) (t1_D,t1_tD)`,
    `c325_tm (c327_E,c327_tE) (gmor_id c327_E) (sf_H,sf_tH)`] >>
  simp[c325_tm_def, fagt_11_11_aux_1, fagt_11_11_aux_6, c327_cat, c327_comps,
       c327_tpo1, c327_tpo2, c327_tpo5, c327_tpo6] >>
  simp c327_facts
QED

(* aux for 3.27-c1: the E-concurrent production *)
Theorem c327_conc:
  tg_E_concurrent_production ME_TG
    ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),
     c325_tm (sf_K,sf_tK) sf_l (sf_L,sf_tL),c325_tm (sf_K,sf_tK) sf_r (sf_R,sf_tR))
    ((st1_L,st1_tL),(st1_K,st1_tK),(st1_R,st1_tR),
     c325_tm (st1_K,st1_tK) st1_l (st1_L,st1_tL),c325_tm (st1_K,st1_tK) st1_r (st1_R,st1_tR))
    (c327_E,c327_tE) (c325_tm (sf_R,sf_tR) sf_n (c327_E,c327_tE))
    (c325_tm (st1_L,st1_tL) t1_m (c327_E,c327_tE))
    ((c327_L,c327_tL),(c327_K,c327_tK),(c327_R,c327_tR),
     c325_tm (c327_K,c327_tK) (gmor_id c327_K) (c327_L,c327_tL),
     c325_tm (c327_K,c327_tK) (gmor_id c327_K) (c327_R,c327_tR))
Proof
  PURE_REWRITE_TAC[fagt_3_25_u1_typed_def, fagt_5_21_def] >>
  conj_tac >- ACCEPT_TAC c327_dep >>
  qexistsl_tac [`(c327_C1,c327_tC1)`,`(c327_C2,c327_tC2)`,`c325_tm (sf_K,sf_tK) sf_k (c327_C1,c327_tC1)`,`c325_tm (st1_K,st1_tK) t1_k (c327_C2,c327_tC2)`,
    `c325_tm (c327_C1,c327_tC1) (gmor_id c327_C1) (c327_E,c327_tE)`,`c325_tm (c327_C2,c327_tC2) (gmor_id c327_C2) (c327_E,c327_tE)`,
    `c325_tm (c327_K,c327_tK) (gmor_id c327_K) (c327_C1,c327_tC1)`,`c325_tm (c327_K,c327_tK) (gmor_id c327_K) (c327_C2,c327_tC2)`,
    `c325_tm (c327_C1,c327_tC1) (gmor_id c327_C1) (c327_L,c327_tL)`,`c325_tm (c327_C2,c327_tC2) (gmor_id c327_C2) (c327_R,c327_tR)`,
    `c325_tm (sf_L,sf_tL) sf_m (c327_L,c327_tL)`,`c325_tm (st1_R,st1_tR) t1_n (c327_R,c327_tR)`] >>
  simp[c325_tm_def, fagt_11_11_aux_1, fagt_11_11_aux_6, fagt_11_11_aux_7, c327_cat,
       c327_comps, c327_tpo1, c327_tpo2, c327_tpo3, c327_tpo4, c327_tpb,
       fagt_5_1_def, trgtg_M_def] >>
  simp c327_facts >> rpt conj_tac >> irule c327_id_inj >>
  assume_tac c327_t_l >> assume_tac c327_t_r >> fs[fagt_2_6_mor_def]
QED

(* aux for 3.27-c1: the step S => G2 *)
Theorem c327_tstep:
  tdpo_step ME_TG c327_L c327_tL c327_K c327_tK c327_R c327_tR (gmor_id c327_K) (gmor_id c327_K)
    sf_S sf_tS (gmor_id c327_L) c327_D c327_tD (gmor_id c327_K) (gmor_id c327_D)
    t1_H t1_tH (gmor_id c327_R) (gmor_id c327_D)
Proof
  rw[tdpo_step_def, is_tprod_def, c327_cat, c327_tpo7, c327_tpo8] >>
  simp c327_facts >> irule c327_id_inj >>
  assume_tac c327_t_l >> assume_tac c327_t_r >> fs[fagt_2_6_mor_def]
QED

(* over tag_cat C (ENCODING difference 10) *)
(* Claim 3.27-c1 p55 l24 | deps: Ex 3.6, Ex 3.17, Thm 3.26, Constr 3.25-u1, Constr 3.6-u1 | proof: own *)
Theorem fagt_3_27_c1:
  tsequential_dependent ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS sf_m sf_D sf_tD sf_k sf_f sf_H sf_tH sf_n sf_g
    st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r t1_m t1_D t1_tD t1_k t1_f t1_H t1_tH t1_n t1_g /\
  tg_E_related ME_TG
    ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),
     c325_tm (sf_K,sf_tK) sf_l (sf_L,sf_tL),c325_tm (sf_K,sf_tK) sf_r (sf_R,sf_tR))
    ((st1_L,st1_tL),(st1_K,st1_tK),(st1_R,st1_tR),
     c325_tm (st1_K,st1_tK) st1_l (st1_L,st1_tL),c325_tm (st1_K,st1_tK) st1_r (st1_R,st1_tR))
    (c327_E,c327_tE) (c325_tm (sf_R,sf_tR) sf_n (c327_E,c327_tE))
    (c325_tm (st1_L,st1_tL) t1_m (c327_E,c327_tE))
    ((sf_S,sf_tS),(sf_D,sf_tD),(sf_H,sf_tH))
    (c325_tm (sf_L,sf_tL) sf_m (sf_S,sf_tS),c325_tm (sf_K,sf_tK) sf_k (sf_D,sf_tD),
     c325_tm (sf_R,sf_tR) sf_n (sf_H,sf_tH),c325_tm (sf_D,sf_tD) sf_f (sf_S,sf_tS),
     c325_tm (sf_D,sf_tD) sf_g (sf_H,sf_tH))
    ((t1_D,t1_tD),(t1_H,t1_tH))
    (c325_tm (st1_L,st1_tL) t1_m (sf_H,sf_tH),c325_tm (st1_K,st1_tK) t1_k (t1_D,t1_tD),
     c325_tm (st1_R,st1_tR) t1_n (t1_H,t1_tH),c325_tm (t1_D,t1_tD) t1_f (sf_H,sf_tH),
     c325_tm (t1_D,t1_tD) t1_g (t1_H,t1_tH)) /\
  tg_E_concurrent_production ME_TG
    ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),
     c325_tm (sf_K,sf_tK) sf_l (sf_L,sf_tL),c325_tm (sf_K,sf_tK) sf_r (sf_R,sf_tR))
    ((st1_L,st1_tL),(st1_K,st1_tK),(st1_R,st1_tR),
     c325_tm (st1_K,st1_tK) st1_l (st1_L,st1_tL),c325_tm (st1_K,st1_tK) st1_r (st1_R,st1_tR))
    (c327_E,c327_tE) (c325_tm (sf_R,sf_tR) sf_n (c327_E,c327_tE))
    (c325_tm (st1_L,st1_tL) t1_m (c327_E,c327_tE))
    ((c327_L,c327_tL),(c327_K,c327_tK),(c327_R,c327_tR),
     c325_tm (c327_K,c327_tK) (gmor_id c327_K) (c327_L,c327_tL),
     c325_tm (c327_K,c327_tK) (gmor_id c327_K) (c327_R,c327_tR)) /\
  is_direct_trans (tag_cat (GraphsTG ME_TG)) (trgtg_M ME_TG)
    ((c327_L,c327_tL),(c327_K,c327_tK),(c327_R,c327_tR),
     c325_tm (c327_K,c327_tK) (gmor_id c327_K) (c327_L,c327_tL),
     c325_tm (c327_K,c327_tK) (gmor_id c327_K) (c327_R,c327_tR))
    ((sf_S,sf_tS),(c327_D,c327_tD),(t1_H,t1_tH))
    (c325_tm (c327_L,c327_tL) (gmor_id c327_L) (sf_S,sf_tS),
     c325_tm (c327_K,c327_tK) (gmor_id c327_K) (c327_D,c327_tD),
     c325_tm (c327_R,c327_tR) (gmor_id c327_R) (t1_H,t1_tH),
     c325_tm (c327_D,c327_tD) (gmor_id c327_D) (sf_S,sf_tS),
     c325_tm (c327_D,c327_tD) (gmor_id c327_D) (t1_H,t1_tH))
Proof
  rpt conj_tac
  >- ACCEPT_TAC fagt_3_17_c3
  >- ACCEPT_TAC c327_related
  >- ACCEPT_TAC c327_conc
  >> ACCEPT_TAC (MATCH_MP c325_step c327_tstep)
QED
