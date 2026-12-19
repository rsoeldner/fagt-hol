Theory hlr5_5c1

Ancestors hlr5_7c1 hlr5_4 hlr5_6 hlr5_2 hlr5_1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.5-c1: n : R2 -> G, 1 |-> c, 2 |-> a, new edge |-> e3 *)
Definition e55_n2_def:
  e55_n2 = <| fV := (\v. if v = 0n then 2n else if v = 1 then 0n else ARB);
              fE := (\e. if e = 0n then 2n else ARB) |>
End

(* aux for 5.5-c1 *)
Theorem e55_po1:
  is_pushout Graphs (e57_L2,e57_L2,e57_S,e57_S) (e57_incl e57_L2,e57_m2) (e57_incl e57_S,e57_m2)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.5-c1 *)
Theorem e55_po2:
  is_pushout Graphs (e57_L2,e57_R2,e57_S,e57_G) (e57_incl e57_L2,e57_m2) (e57_incl e57_S,e55_n2)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.5-c1 *)
Theorem e55_po3:
  is_pushout Graphs (e57_K4,e57_L4,e57_D4,e57_G) (e57_incl e57_K4,e57_incl e57_K4) (e57_incl e57_D4,e57_m4)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.5-c1 *)
Theorem e55_po4:
  is_pushout Graphs (e57_K4,e57_K4,e57_D4,e57_D4) (e57_incl e57_K4,e57_incl e57_K4) (e57_incl e57_D4,e57_incl e57_K4)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 5.5-c1 *)
Theorem e55_dt1:
  is_direct_trans Graphs e57_M (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e57_S,e57_S,e57_G) (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S)
Proof
  rw[fagt_5_2_def, e55_po1, e55_po2, fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
  TRY (qexistsl_tac [`e57_L2`,`e57_L2`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_L2`,`e57_R2`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >> NO_TAC) >>
  metis_tac[e55_po1, e55_po2, Graphs_def]
QED

(* aux for 5.5-c1 *)
Theorem e55_dt2:
  is_direct_trans Graphs e57_M (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)
    (e57_G,e57_D4,e57_D4) (e57_m4,e57_incl e57_K4,e57_incl e57_K4,e57_incl e57_D4,e57_incl e57_D4)
Proof
  rw[fagt_5_2_def, e55_po3, e55_po4, fagt_5_1_def, Graphs_def, e57_M_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >>
  TRY (qexistsl_tac [`e57_K4`,`e57_L4`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_K4`,`e57_K4`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m2_def, e57_m4_def, e55_n2_def] >> NO_TAC) >>
  metis_tac[e55_po3, e55_po4, Graphs_def]
QED

(* Claim 5.5-c1 p104 l13 | deps: Def 5.1, Def 5.2, Def 5.4, Ex 5.5 | proof: own *)
Theorem fagt_5_5_c1:
  is_direct_trans Graphs e57_M (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    (e57_S,e57_S,e57_G) (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S) /\
  is_direct_trans Graphs e57_M (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)
    (e57_G,e57_D4,e57_D4) (e57_m4,e57_incl e57_K4,e57_incl e57_K4,e57_incl e57_D4,e57_incl e57_D4) /\
  is_transformation Graphs e57_M e57_S e57_D4
Proof
  simp[e55_dt1, e55_dt2] >>
  `e57_D4 IN Graphs.obj` by
    (assume_tac e55_dt2 >> fs[fagt_5_2_def]) >>
  `is_transformation Graphs e57_M e57_D4 e57_D4` by
    (irule (CONJUNCT1 (SPEC_ALL is_transformation_rules)) >>
     simp[fagt_5_2_iso_def] >>
     `is_category Graphs` by simp[fagt_2_12_c2] >>
     pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
     `Graphs.id e57_D4 IN Graphs.hom e57_D4 e57_D4` by
       metis_tac[fagt_2_12_c2, fagt_2_10_def] >>
     `Graphs.comp e57_D4 e57_D4 e57_D4 (Graphs.id e57_D4) (Graphs.id e57_D4) = Graphs.id e57_D4` by
       metis_tac[fagt_2_12_c2, fagt_2_10_def] >>
     metis_tac[]) >>
  `is_transformation Graphs e57_M e57_G e57_D4` by
    (irule (CONJUNCT2 (SPEC_ALL is_transformation_rules)) >>
     metis_tac[e55_dt2]) >>
  irule (CONJUNCT2 (SPEC_ALL is_transformation_rules)) >>
  metis_tac[e55_dt1]
QED
