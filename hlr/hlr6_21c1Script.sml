Theory hlr6_21c1

Ancestors catA_1 graph2_1 graph2_2 graph2_3 graph3_1 graph3_2 hlr4_26c2 hlr5_11c1 hlr5_7c1 graph3_32u1

(* aux for 6.21-c1: ExAHS critical pairs *)
Definition e6_s1_def:
  e6_s1 = <| V := {1n}; E := {}; s := (\e. ARB); t := (\e. ARB)|>
End

Definition e6_e1_def:
  e6_e1 = <| V := {0n; 1n}; E := {1n}; s := (\e. 0n); t := (\e. 1n)|>
End

Definition e6_pt1_def:
  e6_pt1 = <| fV := (\v. if v = 0n then 1n else ARB); fE := (\e. ARB)|>
End

Definition e6_k4_to_e1_def:
  e6_k4_to_e1 =
    <| fV := (\v. if v IN {0n;1} then v else ARB);
       fE := (\e. if e = 0n then 1n else ARB)|>
End

Definition e6_swap_def:
  e6_swap =
    <| fV := (\v. if v IN {0n;1} then v else ARB);
       fE := (\e. if e = 0n then 1n else if e = 1n then 0n else ARB)|>
End

(* aux for 6.21-c1: pushout of an identity and a map *)
Theorem e6_po_id_left:
  !(C : ('o,'m) cat) A Cc g.
    is_category C /\ A IN C.obj /\ Cc IN C.obj /\ g IN C.hom A Cc ==>
    is_pushout C (A,A,Cc,Cc) (C.id A,g) (C.id Cc,g)
Proof
  rpt strip_tac >>
  `C.id A IN C.hom A A` by fs[fagt_2_10_def] >>
  `C.id Cc IN C.hom Cc Cc` by fs[fagt_2_10_def] >>
  `C.comp A A Cc g (C.id A) = g` by fs[fagt_2_10_def] >>
  `C.comp A Cc Cc (C.id Cc) g = g` by fs[fagt_2_10_def] >>
  `!X x. X IN C.obj /\ x IN C.hom Cc X ==>
     C.comp Cc Cc X x (C.id Cc) = x` by fs[fagt_2_10_def] >>
  `!X x. X IN C.obj /\ x IN C.hom A X ==>
     C.comp A A X x (C.id A) = x` by fs[fagt_2_10_def] >>
  rw[fagt_2_16_def] >>
  rpt strip_tac >>
  rw[EXISTS_UNIQUE_THM] >>
  TRY (qexists_tac `k` >> simp[] >> NO_TAC) >>
  metis_tac[]
QED

(* aux for 6.21-c1: pushout along an identity *)
Theorem e6_po_e57incl:
  !A B f.
    wf_graph A /\ wf_graph B /\ is_gmor A B f ==>
    is_pushout Graphs (A,B,A,B) (f, e57_incl A) (f, e57_incl B)
Proof
  rpt strip_tac >>
  `is_pushout Graphs (A,B,A,B) (f, gmor_id A) (f, gmor_id B)` by
    (qspecl_then [`Graphs`,`A`,`B`,`f`] mp_tac fagt_4_26_c2 >>
     impl_tac >- simp[Graphs_def, fagt_2_12_c2] >>
     rpt strip_tac >> fs[Graphs_def]) >>
  `e57_incl A = gmor_id A /\ e57_incl B = gmor_id B` by
    simp[e57_incl_def, gmor_id_def, restrict_def, FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 6.21-c1: complement pushout deleting the first node *)
Theorem e6_po_del0:
  is_pushout Graphs (e511_K3,e511_L3,e6_s1,e57_L2)
    (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e6_s1,e57_incl e511_L3)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
       e511_L3_def, e511_K3_def, e6_s1_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e511_L3_def, e511_K3_def, e6_s1_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e511_L3_def, e511_K3_def, e6_s1_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e511_L3_def, e511_K3_def, e6_s1_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
           e511_L3_def, e511_K3_def, e6_s1_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
           e511_L3_def, e511_K3_def, e6_s1_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.21-c1: complement pushout deleting the second node *)
Theorem e6_po_del1:
  is_pushout Graphs (e511_K3,e511_L3,e511_L3,e57_L2)
    (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e511_L3,e6_pt1)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
       e511_L3_def, e511_K3_def, e6_pt1_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e511_L3_def, e511_K3_def, e6_pt1_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e511_L3_def, e511_K3_def, e6_pt1_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
        e511_L3_def, e511_K3_def, e6_pt1_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
           e511_L3_def, e511_K3_def, e6_pt1_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def,
           e511_L3_def, e511_K3_def, e6_pt1_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.21-c1: swap complement pushout deleting the other edge *)
Theorem e6_po_p4swap:
  is_pushout Graphs (e57_K4,e57_L4,e6_e1,e57_L4)
    (e57_incl e57_K4,e6_k4_to_e1) (e57_incl e6_e1,e6_swap)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L4_def,
       e57_K4_def, e6_e1_def, e6_k4_to_e1_def, e6_swap_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L4_def,
        e57_K4_def, e6_e1_def, e6_k4_to_e1_def, e6_swap_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L4_def,
        e57_K4_def, e6_e1_def, e6_k4_to_e1_def, e6_swap_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L4_def,
        e57_K4_def, e6_e1_def, e6_k4_to_e1_def, e6_swap_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L4_def,
           e57_K4_def, e6_e1_def, e6_k4_to_e1_def, e6_swap_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L4_def,
           e57_K4_def, e6_e1_def, e6_k4_to_e1_def, e6_swap_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.21-c1: remaining pushouts of the five pairs *)
Theorem e6_po_p2_1:
  is_pushout Graphs (e57_L2,e57_L2,e57_L2,e57_L2)
    (e57_incl e57_L2,e57_incl e57_L2) (e57_incl e57_L2,e57_incl e57_L2)
Proof
  irule e6_po_e57incl >>
  simp[fagt_2_4_def, fagt_2_1_def, e57_L2_def, e57_incl_def]
QED

Theorem e6_po_p2_2:
  is_pushout Graphs (e57_L2,e57_R2,e57_L2,e57_R2)
    (e57_incl e57_L2,e57_incl e57_L2) (e57_incl e57_L2,e57_incl e57_R2)
Proof
  irule e6_po_e57incl >>
  simp[fagt_2_4_def, fagt_2_1_def, e57_L2_def, e57_R2_def, e57_incl_def]
QED

Theorem e6_po_p3_1:
  is_pushout Graphs (e511_K3,e511_L3,e511_K3,e511_L3)
    (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e511_K3,e57_incl e511_L3)
Proof
  irule e6_po_e57incl >>
  simp[fagt_2_4_def, fagt_2_1_def, e511_K3_def, e511_L3_def, e57_incl_def]
QED

Theorem e6_po_p3_2:
  is_pushout Graphs (e511_K3,e511_K3,e511_K3,e511_K3)
    (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e511_K3,e57_incl e511_K3)
Proof
  irule e6_po_e57incl >>
  simp[fagt_2_4_def, fagt_2_1_def, e511_K3_def, e57_incl_def]
QED

Theorem e6_po_p4_1:
  is_pushout Graphs (e57_K4,e57_L4,e57_K4,e57_L4)
    (e57_incl e57_K4,e57_incl e57_K4) (e57_incl e57_K4,e57_incl e57_L4)
Proof
  irule e6_po_e57incl >>
  simp[fagt_2_4_def, fagt_2_1_def, e57_K4_def, e57_L4_def, e57_incl_def]
QED

Theorem e6_po_p4_2:
  is_pushout Graphs (e57_K4,e57_K4,e57_K4,e57_K4)
    (e57_incl e57_K4,e57_incl e57_K4) (e57_incl e57_K4,e57_incl e57_K4)
Proof
  irule e6_po_e57incl >>
  simp[fagt_2_4_def, fagt_2_1_def, e57_K4_def, e57_incl_def]
QED

Theorem e6_po_e57_id_left:
  !A Cc g.
    wf_graph A /\ wf_graph Cc /\ is_gmor A Cc g ==>
    is_pushout Graphs (A,A,Cc,Cc) (e57_incl A,g) (e57_incl Cc,g)
Proof
  rpt strip_tac >>
  `is_pushout Graphs (A,A,Cc,Cc) (Graphs.id A,g) (Graphs.id Cc,g)` by
    (irule e6_po_id_left >>
     simp[Graphs_def, fagt_2_12_c2]) >>
  `Graphs.id A = gmor_id A /\ Graphs.id Cc = gmor_id Cc` by
    simp[Graphs_def] >>
  `e57_incl A = gmor_id A /\ e57_incl Cc = gmor_id Cc` by
    simp[e57_incl_def, gmor_id_def, restrict_def, FUN_EQ_THM] >>
  metis_tac[]
QED

Theorem e6_po_p3_del0_2:
  is_pushout Graphs (e511_K3,e511_K3,e6_s1,e6_s1)
    (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e6_s1,e57_incl e511_K3)
Proof
  irule e6_po_e57_id_left >>
  simp[fagt_2_1_def, fagt_2_4_def, e511_K3_def, e6_s1_def, e57_incl_def]
QED

Theorem e6_po_p3_del1_2:
  is_pushout Graphs (e511_K3,e511_K3,e511_L3,e511_L3)
    (e57_incl e511_K3,e57_incl e511_K3) (e57_incl e511_L3,e57_incl e511_K3)
Proof
  irule e6_po_e57_id_left >>
  simp[fagt_2_1_def, fagt_2_4_def, e511_K3_def, e511_L3_def, e57_incl_def]
QED

Theorem e6_po_p4swap_2:
  is_pushout Graphs (e57_K4,e57_K4,e6_e1,e6_e1)
    (e57_incl e57_K4,e6_k4_to_e1) (e57_incl e6_e1,e6_k4_to_e1)
Proof
  irule e6_po_e57_id_left >>
  simp[fagt_2_1_def, fagt_2_4_def, e57_K4_def, e6_e1_def,
       e6_k4_to_e1_def, e57_incl_def]
QED

(* aux for 6.21-c1: dpo steps of the five pairs *)
Theorem e6_dpo_p2:
  dpo_step e57_L2 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e57_L2)
    e57_L2 (e57_incl e57_L2) e57_L2 (e57_incl e57_L2)
    (e57_incl e57_L2) e57_R2 (e57_incl e57_R2) (e57_incl e57_L2)
Proof
  rw[fagt_3_2_def, e6_po_p2_1, e6_po_p2_2, fagt_3_1_def,
     fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, Graphs_def,
     e57_L2_def, e57_R2_def, e57_incl_def]
QED

Theorem e6_dpo_p3_del0:
  dpo_step e511_L3 e511_K3 e511_K3
    (e57_incl e511_K3) (e57_incl e511_K3)
    e57_L2 (e57_incl e511_L3) e6_s1 (e57_incl e511_K3)
    (e57_incl e6_s1) e6_s1 (e57_incl e511_K3) (e57_incl e6_s1)
Proof
  rw[fagt_3_2_def, e6_po_del0, e6_po_p3_del0_2, fagt_3_1_def,
     fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, Graphs_def,
     e57_L2_def, e511_L3_def, e511_K3_def, e6_s1_def, e57_incl_def]
QED

Theorem e6_dpo_p3_del1:
  dpo_step e511_L3 e511_K3 e511_K3
    (e57_incl e511_K3) (e57_incl e511_K3)
    e57_L2 e6_pt1 e511_L3 (e57_incl e511_K3)
    (e57_incl e511_L3) e511_L3 (e57_incl e511_K3) (e57_incl e511_L3)
Proof
  rw[fagt_3_2_def, e6_po_del1, e6_po_p3_del1_2, fagt_3_1_def,
     fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, Graphs_def,
     e57_L2_def, e511_L3_def, e511_K3_def, e6_pt1_def, e57_incl_def]
QED

Theorem e6_dpo_p3_single:
  dpo_step e511_L3 e511_K3 e511_K3
    (e57_incl e511_K3) (e57_incl e511_K3)
    e511_L3 (e57_incl e511_L3) e511_K3 (e57_incl e511_K3)
    (e57_incl e511_K3) e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
Proof
  rw[fagt_3_2_def, e6_po_p3_1, e6_po_p3_2, fagt_3_1_def,
     fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, Graphs_def,
     e511_L3_def, e511_K3_def, e57_incl_def]
QED

Theorem e6_dpo_p4_id:
  dpo_step e57_L4 e57_K4 e57_K4
    (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4 (e57_incl e57_L4) e57_K4 (e57_incl e57_K4)
    (e57_incl e57_K4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
Proof
  rw[fagt_3_2_def, e6_po_p4_1, e6_po_p4_2, fagt_3_1_def,
     fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, Graphs_def,
     e57_L4_def, e57_K4_def, e57_incl_def]
QED

Theorem e6_dpo_p4_swap:
  dpo_step e57_L4 e57_K4 e57_K4
    (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4 e6_swap e6_e1 e6_k4_to_e1
    (e57_incl e6_e1) e6_e1 e6_k4_to_e1 (e57_incl e6_e1)
Proof
  rw[fagt_3_2_def, e6_po_p4swap, e6_po_p4swap_2, fagt_3_1_def,
     fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, Graphs_def,
     e57_L4_def, e57_K4_def, e6_e1_def, e6_k4_to_e1_def, e6_swap_def,
     e57_incl_def]
QED

(* aux for 6.21-c1: right identity in a category *)
Theorem e6_cat_id_comp:
  !(C : ('o,'m) cat) A B f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    C.comp A A B f (C.id A) = f
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  fs[]
QED

(* aux for 6.21-c1: jointly epic when the first map is an identity *)
Theorem e6_jointly_epi_id_cat:
  !(C : ('o,'m) cat) A B e2.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ e2 IN C.hom B A ==>
    jointly_epi C A B A (C.id A) e2
Proof
  rpt strip_tac >>
  `C.id A IN C.hom A A` by
    (qpat_x_assum `is_category C`
       (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >> fs[]) >>
  rw[fagt_A_16_def] >>
  rpt strip_tac >>
  `C.comp A A Cc g (C.id A) = g` by metis_tac[e6_cat_id_comp] >>
  `C.comp A A Cc h (C.id A) = h` by metis_tac[e6_cat_id_comp] >>
  fs[]
QED

(* aux for 6.21-c1: jointly epic because the first map is the identity *)
Theorem e6_jointly_epi_id:
  !A B o2.
    wf_graph A /\ wf_graph B /\ is_gmor B A o2 ==>
    jointly_epi Graphs A B A (e57_incl A) o2
Proof
  rpt strip_tac >>
  `e57_incl A = Graphs.id A` by
    simp[Graphs_def, e57_incl_def, gmor_id_def, restrict_def, FUN_EQ_THM] >>
  `jointly_epi Graphs A B A (Graphs.id A) o2` by
    (irule e6_jointly_epi_id_cat >> simp[Graphs_def, fagt_2_12_c2]) >>
  metis_tac[]
QED

(* aux for 6.21-c1: pair (i) *)
Theorem e6_cp1:
  critical_pair
    e57_L2 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e57_L2)
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e57_L2
    (e57_incl e57_L2) e57_L2 (e57_incl e57_L2) (e57_incl e57_L2)
    e57_R2 (e57_incl e57_R2) (e57_incl e57_L2)
    (e57_incl e511_L3) e6_s1 (e57_incl e511_K3) (e57_incl e6_s1)
    e6_s1 (e57_incl e511_K3) (e57_incl e6_s1)
Proof
  rw[fagt_3_32_u1_def, fagt_3_15_def, e6_dpo_p2, e6_dpo_p3_del0,
     e6_jointly_epi_id, fagt_2_4_def, fagt_2_1_def,
     e57_L2_def, e57_R2_def, e511_L3_def, e511_K3_def, e6_s1_def,
     e57_incl_def] >>
  `0n IN {0n;1} INTER {0n}` by simp[] >>
  metis_tac[pred_setTheory.MEMBER_NOT_EMPTY]
QED

(* aux for 6.21-c1: pair (ii) *)
Theorem e6_cp2:
  critical_pair
    e57_L2 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e57_L2)
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e57_L2
    (e57_incl e57_L2) e57_L2 (e57_incl e57_L2) (e57_incl e57_L2)
    e57_R2 (e57_incl e57_R2) (e57_incl e57_L2)
    e6_pt1 e511_L3 (e57_incl e511_K3) (e57_incl e511_L3)
    e511_L3 (e57_incl e511_K3) (e57_incl e511_L3)
Proof
  rw[fagt_3_32_u1_def, fagt_3_15_def, e6_dpo_p2, e6_dpo_p3_del1,
     e6_jointly_epi_id, fagt_2_4_def, fagt_2_1_def,
     e57_L2_def, e57_R2_def, e511_L3_def, e511_K3_def, e6_pt1_def,
     e57_incl_def] >>
  `1n IN {0n;1} INTER {1n}` by simp[] >>
  metis_tac[pred_setTheory.MEMBER_NOT_EMPTY]
QED

(* aux for 6.21-c1: pair (iii) *)
Theorem e6_cp3:
  critical_pair
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_L3
    (e57_incl e511_L3) e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    (e57_incl e511_L3) e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
Proof
  rw[fagt_3_32_u1_def, fagt_3_15_def, e6_dpo_p3_single,
     e6_jointly_epi_id, fagt_2_4_def, fagt_2_1_def,
     e511_L3_def, e511_K3_def, e57_incl_def] >>
  `0n IN {0n} INTER {0n}` by simp[] >>
  metis_tac[pred_setTheory.MEMBER_NOT_EMPTY]
QED

(* aux for 6.21-c1: pair (iv) *)
Theorem e6_cp4:
  critical_pair
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
Proof
  rw[fagt_3_32_u1_def, fagt_3_15_def, e6_dpo_p4_id,
     e6_jointly_epi_id, fagt_2_4_def, fagt_2_1_def,
     e57_L4_def, e57_K4_def, e57_incl_def] >>
  `1n IN {0n;1} INTER {0n;1}` by simp[] >>
  fs[pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

(* aux for 6.21-c1: pair (v) *)
Theorem e6_cp5:
  critical_pair
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e6_swap e6_e1 e6_k4_to_e1 (e57_incl e6_e1) e6_e1
    e6_k4_to_e1 (e57_incl e6_e1)
Proof
  rw[fagt_3_32_u1_def, fagt_3_15_def, e6_dpo_p4_id, e6_dpo_p4_swap,
     e6_jointly_epi_id, fagt_2_4_def, fagt_2_1_def,
     e57_L4_def, e57_K4_def, e6_e1_def, e6_k4_to_e1_def, e6_swap_def,
     e57_incl_def] >>
  `0n IN {0n;1} INTER {0n;1}` by simp[] >>
  fs[pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

(* Claim 6.21-c1 p141 l9 | deps: Def 6.20, Ex 5.5, Def 5.25, Def 5.9 | proof: own *)
Theorem fagt_6_21_c1:
  critical_pair
    e57_L2 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e57_L2)
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e57_L2
    (e57_incl e57_L2) e57_L2 (e57_incl e57_L2) (e57_incl e57_L2)
    e57_R2 (e57_incl e57_R2) (e57_incl e57_L2)
    (e57_incl e511_L3) e6_s1 (e57_incl e511_K3) (e57_incl e6_s1)
    e6_s1 (e57_incl e511_K3) (e57_incl e6_s1) /\
  critical_pair
    e57_L2 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e57_L2)
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e57_L2
    (e57_incl e57_L2) e57_L2 (e57_incl e57_L2) (e57_incl e57_L2)
    e57_R2 (e57_incl e57_R2) (e57_incl e57_L2)
    e6_pt1 e511_L3 (e57_incl e511_K3) (e57_incl e511_L3)
    e511_L3 (e57_incl e511_K3) (e57_incl e511_L3) /\
  critical_pair
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_L3
    (e57_incl e511_L3) e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    (e57_incl e511_L3) e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_K3 (e57_incl e511_K3) (e57_incl e511_K3) /\
  critical_pair
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4) /\
  critical_pair
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e6_swap e6_e1 e6_k4_to_e1 (e57_incl e6_e1) e6_e1
    e6_k4_to_e1 (e57_incl e6_e1)
Proof
  rw[e6_cp1, e6_cp2, e6_cp3, e6_cp4, e6_cp5]
QED

