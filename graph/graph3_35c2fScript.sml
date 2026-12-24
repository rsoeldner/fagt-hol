Theory graph3_35c2f

Ancestors graph3_35c2d graph3_35c2c graph3_35c2b graph3_35c2a graph3_6c5 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: B = S with p2 flagged, C = S with both processes flagged, and the typings of the states over C *)
Definition c2_B_def:
  c2_B = <| V := {0n; 1n; 2n; 3n; 5n}; E := {0n; 1n; 2n; 3n; 4n; 5n; 8n; 9n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 2 else if e = 5 then 2 else if e = 8 then 1 else if e = 9 then 5 else ARB;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 0 else if e = 5 then 3 else if e = 8 then 5 else if e = 9 then 3 else ARB |>
End
Definition c2_tB_def:
  c2_tB = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 5 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 6 else if e = 5 then 7 else if e = 8 then 4 else if e = 9 then 5 else ARB |>
End
Definition c2_C_def:
  c2_C = <| V := {0n; 1n; 2n; 3n; 4n; 5n}; E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n; 8n; 9n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 2 else if e = 5 then 2 else if e = 6 then 0 else if e = 7 then 4 else if e = 8 then 1 else if e = 9 then 5 else ARB;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 0 else if e = 5 then 3 else if e = 6 then 4 else if e = 7 then 3 else if e = 8 then 5 else if e = 9 then 3 else ARB |>
End
Definition c2_tC_def:
  c2_tC = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 3 else if v = 5 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else if e = 7 then 5 else if e = 8 then 4 else if e = 9 then 5 else ARB |>
End
Definition c2_tC5_def:
  c2_tC5 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 3 else if v = 5 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 9 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else if e = 7 then 5 else if e = 8 then 4 else if e = 9 then 5 else ARB |>
End
Definition c2_tC7_def:
  c2_tC7 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 4 else if v = 5 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 8 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 10 else if e = 7 then 11 else if e = 8 then 4 else if e = 9 then 5 else ARB |>
End

(* aux for 3.35-c2: context, match and comatch of the setFlag step from (sf_S,sf_tS) to (c2_B,c2_tB) *)
Definition c2_D5_def:
  c2_D5 = <| V := {0n; 1n; 2n; 3n}; E := {0n; 1n; 4n; 5n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 2 else if e = 5 then 2 else ARB;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 0 else if e = 5 then 3 else ARB |>
End
Definition c2_tD5_def:
  c2_tD5 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 6 else if e = 5 then 7 else ARB |>
End
Definition c2_k5_def:
  c2_k5 = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB;
    fE := \e. ARB |>
End
Definition c2_f5_def:
  c2_f5 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 4 else if e = 5 then 5 else ARB |>
End
Definition c2_g5_def:
  c2_g5 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 4 else if e = 5 then 5 else ARB |>
End
Definition c2_m5_def:
  c2_m5 = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else ARB |>
End
Definition c2_n5_def:
  c2_n5 = <| fV := \v. if v = 0 then 1 else if v = 1 then 5 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else if e = 2 then 8 else if e = 3 then 9 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_LV:
  spo sf_K.V sf_L.V c2_D5.V sf_l.fV c2_k5.fV sf_S.V c2_f5.fV c2_m5.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[sf_S_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m5_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D5_def, c2_f5_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_LE:
  spo sf_K.E sf_L.E c2_D5.E sf_l.fE c2_k5.fE sf_S.E c2_f5.fE c2_m5.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[sf_S_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m5_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D5_def, c2_f5_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_RV:
  spo sf_K.V sf_R.V c2_D5.V sf_r.fV c2_k5.fV c2_B.V c2_g5.fV c2_n5.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_B_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n5_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D5_def, c2_g5_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_RE:
  spo sf_K.E sf_R.E c2_D5.E sf_r.fE c2_k5.fE c2_B.E c2_g5.fE c2_n5.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_S_def, c2_D5_def, c2_B_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_B_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n5_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D5_def, c2_g5_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_wf:
  wf_graph sf_S /\ wf_graph c2_D5 /\ wf_graph c2_B
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_G:
  is_gmor sf_K sf_L sf_l /\ is_gmor sf_L sf_S c2_m5 /\ is_gmor c2_D5 sf_S c2_f5 /\
  is_gmor sf_K sf_R sf_r /\ is_gmor sf_R c2_B c2_n5 /\ is_gmor c2_D5 c2_B c2_g5 /\
  is_gmor sf_K c2_D5 c2_k5
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_T1:
  is_typed_graph ME_TG sf_S sf_tS /\ is_typed_graph ME_TG c2_D5 c2_tD5 /\
  is_typed_graph ME_TG c2_B c2_tB
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_T2_0:
  is_typed_gmor ME_TG sf_K sf_tK c2_D5 c2_tD5 c2_k5
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_T2_1:
  is_typed_gmor ME_TG sf_L sf_tL sf_S sf_tS c2_m5
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_T2_2:
  is_typed_gmor ME_TG c2_D5 c2_tD5 sf_S sf_tS c2_f5
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_T3_0:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_T3_1:
  is_typed_gmor ME_TG sf_R sf_tR c2_B c2_tB c2_n5
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_T3_2:
  is_typed_gmor ME_TG c2_D5 c2_tD5 c2_B c2_tB c2_g5
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_T2:
  is_typed_gmor ME_TG sf_K sf_tK c2_D5 c2_tD5 c2_k5 /\
  is_typed_gmor ME_TG sf_L sf_tL sf_S sf_tS c2_m5 /\
  is_typed_gmor ME_TG c2_D5 c2_tD5 sf_S sf_tS c2_f5
Proof
  metis_tac[fagt_3_35_c2_aux_s5_T2_0, fagt_3_35_c2_aux_s5_T2_1, fagt_3_35_c2_aux_s5_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_T3:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\
  is_typed_gmor ME_TG sf_R sf_tR c2_B c2_tB c2_n5 /\
  is_typed_gmor ME_TG c2_D5 c2_tD5 c2_B c2_tB c2_g5
Proof
  metis_tac[fagt_3_35_c2_aux_s5_T3_0, fagt_3_35_c2_aux_s5_T3_1, fagt_3_35_c2_aux_s5_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_gpoL:
  gpo sf_K sf_L c2_D5 sf_l c2_k5 sf_S c2_f5 c2_m5
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s5_LV, fagt_3_35_c2_aux_s5_LE, fagt_3_35_c2_aux_s5_wf, fagt_3_35_c2_aux_s5_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_gpoR:
  gpo sf_K sf_R c2_D5 sf_r c2_k5 c2_B c2_g5 c2_n5
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s5_RV, fagt_3_35_c2_aux_s5_RE, fagt_3_35_c2_aux_s5_wf, fagt_3_35_c2_aux_s5_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_medL:
  gmed sf_L c2_D5 sf_S c2_f5 c2_m5 c2_tD5 sf_tL = sf_tS
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_l`, `c2_k5`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s5_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_medR:
  gmed sf_R c2_D5 c2_B c2_g5 c2_n5 c2_tD5 sf_tR = c2_tB
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_r`, `c2_k5`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s5_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D5_def, c2_B_def, c2_k5_def, c2_f5_def, c2_g5_def, c2_m5_def, c2_n5_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD5_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s5_tp:
  wf_graph (sf_K : (num,num) graph) /\ wf_graph (sf_L : (num,num) graph) /\ wf_graph (sf_R : (num,num) graph) /\
  is_typed_gmor ME_TG (sf_K : (num,num) graph) (sf_tK : (num,num,num,num) gmor) (sf_L : (num,num) graph) sf_tL sf_l /\
  is_typed_gmor ME_TG (sf_K : (num,num) graph) (sf_tK : (num,num,num,num) gmor) (sf_R : (num,num) graph) sf_tR sf_r /\
  is_gmor (sf_K : (num,num) graph) (sf_L : (num,num) graph) sf_l /\ is_gmor (sf_K : (num,num) graph) (sf_R : (num,num) graph) sf_r
Proof
  mp_tac fagt_3_6_u1_aux_setFlag_tprod >>
  REWRITE_TAC[is_tprod_def, fagt_2_6_mor_def] >>
  strip_tac >> rpt conj_tac >> FIRST [metis_tac[], (simp[] >> NO_TAC), (gvs[] >> NO_TAC)]
QED

(* aux for 3.35-c2: one step of the cycle *)
Theorem fagt_3_35_c2_aux_s5_step:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
            sf_S sf_tS c2_m5 c2_D5 c2_tD5 c2_k5 c2_f5 c2_B c2_tB c2_n5 c2_g5
Proof
  assume_tac fagt_3_35_c2_aux_s5_T1 >> assume_tac fagt_3_35_c2_aux_s5_T2 >>
  assume_tac fagt_3_35_c2_aux_s5_T3 >> assume_tac fagt_3_35_c2_aux_s5_G >>
  assume_tac fagt_3_35_c2_aux_s5_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s5_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s5_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s5_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s5_T2, fagt_3_35_c2_aux_s5_G, fagt_3_35_c2_aux_s5_tp, fagt_3_35_c2_aux_s5_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s5_T2, fagt_3_35_c2_aux_s5_T3, fagt_3_35_c2_aux_s5_G, fagt_3_35_c2_aux_s5_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s5_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s5_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s5_T2, fagt_3_35_c2_aux_s5_G, fagt_3_35_c2_aux_s5_tp, fagt_3_35_c2_aux_s5_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s5_T2, fagt_3_35_c2_aux_s5_T3, fagt_3_35_c2_aux_s5_G, fagt_3_35_c2_aux_s5_tp, fagt_2_6_mor_def])]))
QED

(* aux for 3.35-c2: context, match and comatch of the setFlag step from (c2_A,c2_tA) to (c2_C,c2_tC) *)
Definition c2_D6_def:
  c2_D6 = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 1n; 4n; 5n; 6n; 7n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 2 else if e = 5 then 2 else if e = 6 then 0 else if e = 7 then 4 else ARB;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 0 else if e = 5 then 3 else if e = 6 then 4 else if e = 7 then 3 else ARB |>
End
Definition c2_tD6_def:
  c2_tD6 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else if e = 7 then 5 else ARB |>
End
Definition c2_k6_def:
  c2_k6 = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB;
    fE := \e. ARB |>
End
Definition c2_f6_def:
  c2_f6 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 4 else if e = 5 then 5 else if e = 6 then 6 else if e = 7 then 7 else ARB |>
End
Definition c2_g6_def:
  c2_g6 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 4 else if e = 5 then 5 else if e = 6 then 6 else if e = 7 then 7 else ARB |>
End
Definition c2_m6_def:
  c2_m6 = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else ARB |>
End
Definition c2_n6_def:
  c2_n6 = <| fV := \v. if v = 0 then 1 else if v = 1 then 5 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else if e = 2 then 8 else if e = 3 then 9 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_LV:
  spo sf_K.V sf_L.V c2_D6.V sf_l.fV c2_k6.fV c2_A.V c2_f6.fV c2_m6.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m6_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D6_def, c2_f6_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_LE:
  spo sf_K.E sf_L.E c2_D6.E sf_l.fE c2_k6.fE c2_A.E c2_f6.fE c2_m6.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m6_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D6_def, c2_f6_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_RV:
  spo sf_K.V sf_R.V c2_D6.V sf_r.fV c2_k6.fV c2_C.V c2_g6.fV c2_n6.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n6_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D6_def, c2_g6_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_RE:
  spo sf_K.E sf_R.E c2_D6.E sf_r.fE c2_k6.fE c2_C.E c2_g6.fE c2_n6.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D6_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n6_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D6_def, c2_g6_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_wf:
  wf_graph c2_A /\ wf_graph c2_D6 /\ wf_graph c2_C
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_G:
  is_gmor sf_K sf_L sf_l /\ is_gmor sf_L c2_A c2_m6 /\ is_gmor c2_D6 c2_A c2_f6 /\
  is_gmor sf_K sf_R sf_r /\ is_gmor sf_R c2_C c2_n6 /\ is_gmor c2_D6 c2_C c2_g6 /\
  is_gmor sf_K c2_D6 c2_k6
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_T1:
  is_typed_graph ME_TG c2_A c2_tA /\ is_typed_graph ME_TG c2_D6 c2_tD6 /\
  is_typed_graph ME_TG c2_C c2_tC
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_T2_0:
  is_typed_gmor ME_TG sf_K sf_tK c2_D6 c2_tD6 c2_k6
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_T2_1:
  is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tA c2_m6
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_T2_2:
  is_typed_gmor ME_TG c2_D6 c2_tD6 c2_A c2_tA c2_f6
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_T3_0:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_T3_1:
  is_typed_gmor ME_TG sf_R sf_tR c2_C c2_tC c2_n6
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_T3_2:
  is_typed_gmor ME_TG c2_D6 c2_tD6 c2_C c2_tC c2_g6
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_T2:
  is_typed_gmor ME_TG sf_K sf_tK c2_D6 c2_tD6 c2_k6 /\
  is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tA c2_m6 /\
  is_typed_gmor ME_TG c2_D6 c2_tD6 c2_A c2_tA c2_f6
Proof
  metis_tac[fagt_3_35_c2_aux_s6_T2_0, fagt_3_35_c2_aux_s6_T2_1, fagt_3_35_c2_aux_s6_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_T3:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\
  is_typed_gmor ME_TG sf_R sf_tR c2_C c2_tC c2_n6 /\
  is_typed_gmor ME_TG c2_D6 c2_tD6 c2_C c2_tC c2_g6
Proof
  metis_tac[fagt_3_35_c2_aux_s6_T3_0, fagt_3_35_c2_aux_s6_T3_1, fagt_3_35_c2_aux_s6_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_gpoL:
  gpo sf_K sf_L c2_D6 sf_l c2_k6 c2_A c2_f6 c2_m6
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s6_LV, fagt_3_35_c2_aux_s6_LE, fagt_3_35_c2_aux_s6_wf, fagt_3_35_c2_aux_s6_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_gpoR:
  gpo sf_K sf_R c2_D6 sf_r c2_k6 c2_C c2_g6 c2_n6
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s6_RV, fagt_3_35_c2_aux_s6_RE, fagt_3_35_c2_aux_s6_wf, fagt_3_35_c2_aux_s6_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_medL:
  gmed sf_L c2_D6 c2_A c2_f6 c2_m6 c2_tD6 sf_tL = c2_tA
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_l`, `c2_k6`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s6_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_medR:
  gmed sf_R c2_D6 c2_C c2_g6 c2_n6 c2_tD6 sf_tR = c2_tC
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_r`, `c2_k6`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s6_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D6_def, c2_C_def, c2_k6_def, c2_f6_def, c2_g6_def, c2_m6_def, c2_n6_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tA_def, c2_tD6_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s6_tp:
  wf_graph (sf_K : (num,num) graph) /\ wf_graph (sf_L : (num,num) graph) /\ wf_graph (sf_R : (num,num) graph) /\
  is_typed_gmor ME_TG (sf_K : (num,num) graph) (sf_tK : (num,num,num,num) gmor) (sf_L : (num,num) graph) sf_tL sf_l /\
  is_typed_gmor ME_TG (sf_K : (num,num) graph) (sf_tK : (num,num,num,num) gmor) (sf_R : (num,num) graph) sf_tR sf_r /\
  is_gmor (sf_K : (num,num) graph) (sf_L : (num,num) graph) sf_l /\ is_gmor (sf_K : (num,num) graph) (sf_R : (num,num) graph) sf_r
Proof
  mp_tac fagt_3_6_u1_aux_setFlag_tprod >>
  REWRITE_TAC[is_tprod_def, fagt_2_6_mor_def] >>
  strip_tac >> rpt conj_tac >> FIRST [metis_tac[], (simp[] >> NO_TAC), (gvs[] >> NO_TAC)]
QED

(* aux for 3.35-c2: one step of the cycle *)
Theorem fagt_3_35_c2_aux_s6_step:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
            c2_A c2_tA c2_m6 c2_D6 c2_tD6 c2_k6 c2_f6 c2_C c2_tC c2_n6 c2_g6
Proof
  assume_tac fagt_3_35_c2_aux_s6_T1 >> assume_tac fagt_3_35_c2_aux_s6_T2 >>
  assume_tac fagt_3_35_c2_aux_s6_T3 >> assume_tac fagt_3_35_c2_aux_s6_G >>
  assume_tac fagt_3_35_c2_aux_s6_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s6_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s6_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s6_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s6_T2, fagt_3_35_c2_aux_s6_G, fagt_3_35_c2_aux_s6_tp, fagt_3_35_c2_aux_s6_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s6_T2, fagt_3_35_c2_aux_s6_T3, fagt_3_35_c2_aux_s6_G, fagt_3_35_c2_aux_s6_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s6_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s6_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s6_T2, fagt_3_35_c2_aux_s6_G, fagt_3_35_c2_aux_s6_tp, fagt_3_35_c2_aux_s6_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s6_T2, fagt_3_35_c2_aux_s6_T3, fagt_3_35_c2_aux_s6_G, fagt_3_35_c2_aux_s6_tp, fagt_2_6_mor_def])]))
QED

(* aux for 3.35-c2: context, match and comatch of the setFlag step from (c2_B,c2_tB) to (c2_C,c2_tC) *)
Definition c2_D7_def:
  c2_D7 = <| V := {0n; 1n; 2n; 3n; 5n}; E := {2n; 3n; 4n; 5n; 8n; 9n};
    s := \e. if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 2 else if e = 5 then 2 else if e = 8 then 1 else if e = 9 then 5 else ARB;
    t := \e. if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 0 else if e = 5 then 3 else if e = 8 then 5 else if e = 9 then 3 else ARB |>
End
Definition c2_tD7_def:
  c2_tD7 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 5 then 3 else ARB;
    fE := \e. if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 6 else if e = 5 then 7 else if e = 8 then 4 else if e = 9 then 5 else ARB |>
End
Definition c2_k7_def:
  c2_k7 = <| fV := \v. if v = 0 then 0 else if v = 1 then 3 else ARB;
    fE := \e. ARB |>
End
Definition c2_f7_def:
  c2_f7 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 5 then 5 else ARB;
    fE := \e. if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else if e = 8 then 8 else if e = 9 then 9 else ARB |>
End
Definition c2_g7_def:
  c2_g7 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 5 then 5 else ARB;
    fE := \e. if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else if e = 8 then 8 else if e = 9 then 9 else ARB |>
End
Definition c2_m7_def:
  c2_m7 = <| fV := \v. if v = 0 then 0 else if v = 1 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End
Definition c2_n7_def:
  c2_n7 = <| fV := \v. if v = 0 then 0 else if v = 1 then 4 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 6 else if e = 3 then 7 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_LV:
  spo sf_K.V sf_L.V c2_D7.V sf_l.fV c2_k7.fV c2_B.V c2_f7.fV c2_m7.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_B_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m7_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D7_def, c2_f7_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_LE:
  spo sf_K.E sf_L.E c2_D7.E sf_l.fE c2_k7.fE c2_B.E c2_f7.fE c2_m7.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_B_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m7_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D7_def, c2_f7_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_RV:
  spo sf_K.V sf_R.V c2_D7.V sf_r.fV c2_k7.fV c2_C.V c2_g7.fV c2_n7.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n7_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D7_def, c2_g7_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_RE:
  spo sf_K.E sf_R.E c2_D7.E sf_r.fE c2_k7.fE c2_C.E c2_g7.fE c2_n7.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_B_def, c2_D7_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n7_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D7_def, c2_g7_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_wf:
  wf_graph c2_B /\ wf_graph c2_D7 /\ wf_graph c2_C
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_G:
  is_gmor sf_K sf_L sf_l /\ is_gmor sf_L c2_B c2_m7 /\ is_gmor c2_D7 c2_B c2_f7 /\
  is_gmor sf_K sf_R sf_r /\ is_gmor sf_R c2_C c2_n7 /\ is_gmor c2_D7 c2_C c2_g7 /\
  is_gmor sf_K c2_D7 c2_k7
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_T1:
  is_typed_graph ME_TG c2_B c2_tB /\ is_typed_graph ME_TG c2_D7 c2_tD7 /\
  is_typed_graph ME_TG c2_C c2_tC
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_T2_0:
  is_typed_gmor ME_TG sf_K sf_tK c2_D7 c2_tD7 c2_k7
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_T2_1:
  is_typed_gmor ME_TG sf_L sf_tL c2_B c2_tB c2_m7
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_T2_2:
  is_typed_gmor ME_TG c2_D7 c2_tD7 c2_B c2_tB c2_f7
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_T3_0:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_T3_1:
  is_typed_gmor ME_TG sf_R sf_tR c2_C c2_tC c2_n7
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_T3_2:
  is_typed_gmor ME_TG c2_D7 c2_tD7 c2_C c2_tC c2_g7
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_T2:
  is_typed_gmor ME_TG sf_K sf_tK c2_D7 c2_tD7 c2_k7 /\
  is_typed_gmor ME_TG sf_L sf_tL c2_B c2_tB c2_m7 /\
  is_typed_gmor ME_TG c2_D7 c2_tD7 c2_B c2_tB c2_f7
Proof
  metis_tac[fagt_3_35_c2_aux_s7_T2_0, fagt_3_35_c2_aux_s7_T2_1, fagt_3_35_c2_aux_s7_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_T3:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\
  is_typed_gmor ME_TG sf_R sf_tR c2_C c2_tC c2_n7 /\
  is_typed_gmor ME_TG c2_D7 c2_tD7 c2_C c2_tC c2_g7
Proof
  metis_tac[fagt_3_35_c2_aux_s7_T3_0, fagt_3_35_c2_aux_s7_T3_1, fagt_3_35_c2_aux_s7_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_gpoL:
  gpo sf_K sf_L c2_D7 sf_l c2_k7 c2_B c2_f7 c2_m7
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s7_LV, fagt_3_35_c2_aux_s7_LE, fagt_3_35_c2_aux_s7_wf, fagt_3_35_c2_aux_s7_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_gpoR:
  gpo sf_K sf_R c2_D7 sf_r c2_k7 c2_C c2_g7 c2_n7
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s7_RV, fagt_3_35_c2_aux_s7_RE, fagt_3_35_c2_aux_s7_wf, fagt_3_35_c2_aux_s7_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_medL:
  gmed sf_L c2_D7 c2_B c2_f7 c2_m7 c2_tD7 sf_tL = c2_tB
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_l`, `c2_k7`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s7_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_medR:
  gmed sf_R c2_D7 c2_C c2_g7 c2_n7 c2_tD7 sf_tR = c2_tC
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_r`, `c2_k7`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s7_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_B_def, c2_D7_def, c2_C_def, c2_k7_def, c2_f7_def, c2_g7_def, c2_m7_def, c2_n7_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tB_def, c2_tD7_def, c2_tC_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s7_tp:
  wf_graph (sf_K : (num,num) graph) /\ wf_graph (sf_L : (num,num) graph) /\ wf_graph (sf_R : (num,num) graph) /\
  is_typed_gmor ME_TG (sf_K : (num,num) graph) (sf_tK : (num,num,num,num) gmor) (sf_L : (num,num) graph) sf_tL sf_l /\
  is_typed_gmor ME_TG (sf_K : (num,num) graph) (sf_tK : (num,num,num,num) gmor) (sf_R : (num,num) graph) sf_tR sf_r /\
  is_gmor (sf_K : (num,num) graph) (sf_L : (num,num) graph) sf_l /\ is_gmor (sf_K : (num,num) graph) (sf_R : (num,num) graph) sf_r
Proof
  mp_tac fagt_3_6_u1_aux_setFlag_tprod >>
  REWRITE_TAC[is_tprod_def, fagt_2_6_mor_def] >>
  strip_tac >> rpt conj_tac >> FIRST [metis_tac[], (simp[] >> NO_TAC), (gvs[] >> NO_TAC)]
QED

(* aux for 3.35-c2: one step of the cycle *)
Theorem fagt_3_35_c2_aux_s7_step:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
            c2_B c2_tB c2_m7 c2_D7 c2_tD7 c2_k7 c2_f7 c2_C c2_tC c2_n7 c2_g7
Proof
  assume_tac fagt_3_35_c2_aux_s7_T1 >> assume_tac fagt_3_35_c2_aux_s7_T2 >>
  assume_tac fagt_3_35_c2_aux_s7_T3 >> assume_tac fagt_3_35_c2_aux_s7_G >>
  assume_tac fagt_3_35_c2_aux_s7_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s7_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s7_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s7_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s7_T2, fagt_3_35_c2_aux_s7_G, fagt_3_35_c2_aux_s7_tp, fagt_3_35_c2_aux_s7_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s7_T2, fagt_3_35_c2_aux_s7_T3, fagt_3_35_c2_aux_s7_G, fagt_3_35_c2_aux_s7_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s7_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s7_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s7_T2, fagt_3_35_c2_aux_s7_G, fagt_3_35_c2_aux_s7_tp, fagt_3_35_c2_aux_s7_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s7_T2, fagt_3_35_c2_aux_s7_T3, fagt_3_35_c2_aux_s7_G, fagt_3_35_c2_aux_s7_tp, fagt_2_6_mor_def])]))
QED

