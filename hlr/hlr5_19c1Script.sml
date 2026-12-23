Theory hlr5_19c1

Ancestors graph2_3 hlr5_7c1 hlr5_16 hlr5_18 hlr5_17c1 hlr5_17c2 hlr5_11c3 hlr5_11c1 hlr5_7c1 hlr5_2 hlr5_1 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.19-c1: match x->c=2, y->a=0, new node z->3 *)
Definition c519_n_def:
  c519_n = <| fV := (\v. if v = 0n then 2n else if v = 1 then 0n else if v = 2 then 3n else ARB);
              fE := (\e. if e = 0n then 2n else ARB) |>
End

(* aux for 5.19-c1: pushout of D <- L2 -> R is G *)
Theorem c519_po:
  is_pushout Graphs (c517_L2,c517_R,e511_D,e57_G) (c517_incl c517_L2,e57_m2) (e57_incl e511_D,c519_n)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def]
  >- (irule fagt_2_25_c2_aux_spo >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> gvs[] >> rw[] >> gvs[] >>
      TRY (gvs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> gvs[] >> rw[] >> gvs[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >> simp[] >> rpt conj_tac >> rpt strip_tac >> gvs[])
QED

(* aux for 5.19-c1: pushout of D <- L2 -> L2 (identity) is D *)
Theorem c519_po1:
  is_pushout Graphs (c517_L2,c517_L2,e511_D,e511_D) (gmor_id c517_L2,e57_m2) (e57_incl e511_D,e57_m2)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def]
  >- (irule fagt_2_25_c2_aux_spo >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def] >>
      rpt conj_tac >> rpt strip_tac >> gvs[] >> rw[] >> gvs[] >>
      TRY (gvs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> gvs[] >> rw[] >> gvs[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >> simp[] >> rpt conj_tac >> rpt strip_tac >> gvs[])
QED

(* Claim 5.19-c1 p117 l18 | deps: Thm 5.18, Ex 5.11, Ex 5.17, Def 5.16 | proof: own *)
Theorem fagt_5_19_c1:
  is_parallel_direct_trans Graphs c517_M
    (gempty, gempty, c517_R1, gempty_mor, gempty_mor)
    (c517_L2, c517_L2, c517_R2, gmor_id c517_L2, c517_incl c517_L2)
    (c517_L2, c517_L2, c517_R, gmor_id c517_L2, c517_incl c517_L2)
    (c517_incl gempty, c517_incl c517_L2) (c517_incl gempty, c517_incl c517_L2)
    (c517_incl c517_R1, c517_incl c517_R2)
    e511_D e511_D e57_G
    (e57_m2, e57_m2, c519_n, e57_incl e511_D, e57_incl e511_D)
Proof
  rw[fagt_5_16_trans_def, fagt_5_17_c1, fagt_5_2_def, c519_po1, c519_po, fagt_5_1_def, Graphs_def, c517_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_R1_def, c517_R2_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def] >>
  TRY (qexistsl_tac [`c517_L2`,`c517_L2`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_R1_def, c517_R2_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`c517_L2`,`c517_R`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e511_D_def, e57_L2_def, c517_L2_def, c517_R_def, c517_R1_def, c517_R2_def, c517_incl_def, e57_incl_def, e57_m2_def, c519_n_def, gmor_id_def, restrict_def] >> NO_TAC) >>
  metis_tac[c519_po, Graphs_def]
QED
