Theory graph3_35c2g

Ancestors graph3_35c2f graph3_35c2d graph3_35c2c graph3_35c2b graph3_35c2a graph3_6c5 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: context, match and comatch of the setTurn1 step from (c2_B,c2_tB) to (c2_A,c2_tE) *)
Definition c2_D8_def:
  c2_D8 = <| V := {0n; 1n; 2n; 3n; 5n}; E := {0n; 1n; 2n; 5n; 8n; 9n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 5 then 2 else if e = 8 then 1 else if e = 9 then 5 else ARB;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 5 then 3 else if e = 8 then 5 else if e = 9 then 3 else ARB |>
End
Definition c2_tD8_def:
  c2_tD8 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 5 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else if e = 5 then 7 else if e = 8 then 4 else if e = 9 then 5 else ARB |>
End
Definition c2_k8_def:
  c2_k8 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 3 then 5 else ARB |>
End
Definition c2_f8_def:
  c2_f8 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 5 then 5 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else if e = 5 then 5 else if e = 8 then 8 else if e = 9 then 9 else ARB |>
End
Definition c2_g8_def:
  c2_g8 = <| fV := \v. if v = 0 then 1 else if v = 1 then 0 else if v = 2 then 2 else if v = 3 then 3 else if v = 5 then 4 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else if e = 2 then 0 else if e = 5 then 5 else if e = 8 then 6 else if e = 9 then 7 else ARB |>
End
Definition c2_m8_def:
  c2_m8 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 3 else if e = 2 then 4 else if e = 3 then 5 else ARB |>
End
Definition c2_n8_def:
  c2_n8 = <| fV := \v. if v = 0 then 1 else if v = 1 then 0 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 1 else if e = 2 then 4 else if e = 3 then 5 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_LV:
  spo st1_K.V st1_L.V c2_D8.V st1_l.fV c2_k8.fV c2_B.V c2_f8.fV c2_m8.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_B_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st1_L_def, c2_m8_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D8_def, c2_f8_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_LE:
  spo st1_K.E st1_L.E c2_D8.E st1_l.fE c2_k8.fE c2_B.E c2_f8.fE c2_m8.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_B_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st1_L_def, c2_m8_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D8_def, c2_f8_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_RV:
  spo st1_K.V st1_R.V c2_D8.V st1_r.fV c2_k8.fV c2_A.V c2_g8.fV c2_n8.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st1_R_def, c2_n8_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D8_def, c2_g8_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_RE:
  spo st1_K.E st1_R.E c2_D8.E st1_r.fE c2_k8.fE c2_A.E c2_g8.fE c2_n8.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, st1_R_def, c2_B_def, c2_D8_def, c2_A_def] >> gvs[st1_K_def, st1_l_def, st1_r_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st1_R_def, c2_n8_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D8_def, c2_g8_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_wf:
  wf_graph c2_B /\ wf_graph c2_D8 /\ wf_graph c2_A
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_G:
  is_gmor st1_K st1_L st1_l /\ is_gmor st1_L c2_B c2_m8 /\ is_gmor c2_D8 c2_B c2_f8 /\
  is_gmor st1_K st1_R st1_r /\ is_gmor st1_R c2_A c2_n8 /\ is_gmor c2_D8 c2_A c2_g8 /\
  is_gmor st1_K c2_D8 c2_k8
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_T1:
  is_typed_graph ME_TG c2_B c2_tB /\ is_typed_graph ME_TG c2_D8 c2_tD8 /\
  is_typed_graph ME_TG c2_A c2_tE
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_T2_0:
  is_typed_gmor ME_TG st1_K st1_tK c2_D8 c2_tD8 c2_k8
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_T2_1:
  is_typed_gmor ME_TG st1_L st1_tL c2_B c2_tB c2_m8
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_T2_2:
  is_typed_gmor ME_TG c2_D8 c2_tD8 c2_B c2_tB c2_f8
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_T3_0:
  is_typed_gmor ME_TG st1_K st1_tK st1_R st1_tR st1_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_T3_1:
  is_typed_gmor ME_TG st1_R st1_tR c2_A c2_tE c2_n8
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_T3_2:
  is_typed_gmor ME_TG c2_D8 c2_tD8 c2_A c2_tE c2_g8
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_T2:
  is_typed_gmor ME_TG st1_K st1_tK c2_D8 c2_tD8 c2_k8 /\
  is_typed_gmor ME_TG st1_L st1_tL c2_B c2_tB c2_m8 /\
  is_typed_gmor ME_TG c2_D8 c2_tD8 c2_B c2_tB c2_f8
Proof
  metis_tac[fagt_3_35_c2_aux_s8_T2_0, fagt_3_35_c2_aux_s8_T2_1, fagt_3_35_c2_aux_s8_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_T3:
  is_typed_gmor ME_TG st1_K st1_tK st1_R st1_tR st1_r /\
  is_typed_gmor ME_TG st1_R st1_tR c2_A c2_tE c2_n8 /\
  is_typed_gmor ME_TG c2_D8 c2_tD8 c2_A c2_tE c2_g8
Proof
  metis_tac[fagt_3_35_c2_aux_s8_T3_0, fagt_3_35_c2_aux_s8_T3_1, fagt_3_35_c2_aux_s8_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_gpoL:
  gpo st1_K st1_L c2_D8 st1_l c2_k8 c2_B c2_f8 c2_m8
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s8_LV, fagt_3_35_c2_aux_s8_LE, fagt_3_35_c2_aux_s8_wf, fagt_3_35_c2_aux_s8_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_gpoR:
  gpo st1_K st1_R c2_D8 st1_r c2_k8 c2_A c2_g8 c2_n8
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s8_RV, fagt_3_35_c2_aux_s8_RE, fagt_3_35_c2_aux_s8_wf, fagt_3_35_c2_aux_s8_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_medL:
  gmed st1_L c2_D8 c2_B c2_f8 c2_m8 c2_tD8 st1_tL = c2_tB
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`st1_K`, `st1_l`, `c2_k8`] >> conj_tac >-
    (gvs[gcompat_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s8_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_medR:
  gmed st1_R c2_D8 c2_A c2_g8 c2_n8 c2_tD8 st1_tR = c2_tE
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`st1_K`, `st1_r`, `c2_k8`] >> conj_tac >-
    (gvs[gcompat_def, st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s8_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[st1_K_def, st1_L_def, st1_R_def, st1_l_def, st1_r_def, c2_B_def, c2_D8_def, c2_A_def, c2_k8_def, c2_f8_def, c2_g8_def, c2_m8_def, c2_n8_def, st1_tK_def, st1_tL_def, st1_tR_def, c2_tB_def, c2_tD8_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s8_tp:
  wf_graph (st1_K : (num,num) graph) /\ wf_graph (st1_L : (num,num) graph) /\ wf_graph (st1_R : (num,num) graph) /\
  is_typed_gmor ME_TG (st1_K : (num,num) graph) (st1_tK : (num,num,num,num) gmor) (st1_L : (num,num) graph) st1_tL st1_l /\
  is_typed_gmor ME_TG (st1_K : (num,num) graph) (st1_tK : (num,num,num,num) gmor) (st1_R : (num,num) graph) st1_tR st1_r /\
  is_gmor (st1_K : (num,num) graph) (st1_L : (num,num) graph) st1_l /\ is_gmor (st1_K : (num,num) graph) (st1_R : (num,num) graph) st1_r
Proof
  mp_tac fagt_3_6_u1_aux_setTurn1_tprod >>
  REWRITE_TAC[is_tprod_def, fagt_2_6_mor_def] >>
  strip_tac >> rpt conj_tac >> FIRST [metis_tac[], (simp[] >> NO_TAC), (gvs[] >> NO_TAC)]
QED

(* aux for 3.35-c2: one step of the cycle *)
Theorem fagt_3_35_c2_aux_s8_step:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
            c2_B c2_tB c2_m8 c2_D8 c2_tD8 c2_k8 c2_f8 c2_A c2_tE c2_n8 c2_g8
Proof
  assume_tac fagt_3_35_c2_aux_s8_T1 >> assume_tac fagt_3_35_c2_aux_s8_T2 >>
  assume_tac fagt_3_35_c2_aux_s8_T3 >> assume_tac fagt_3_35_c2_aux_s8_G >>
  assume_tac fagt_3_35_c2_aux_s8_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setTurn1_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s8_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s8_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s8_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s8_T2, fagt_3_35_c2_aux_s8_G, fagt_3_35_c2_aux_s8_tp, fagt_3_35_c2_aux_s8_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s8_T2, fagt_3_35_c2_aux_s8_T3, fagt_3_35_c2_aux_s8_G, fagt_3_35_c2_aux_s8_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s8_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s8_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s8_T2, fagt_3_35_c2_aux_s8_G, fagt_3_35_c2_aux_s8_tp, fagt_3_35_c2_aux_s8_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s8_T2, fagt_3_35_c2_aux_s8_T3, fagt_3_35_c2_aux_s8_G, fagt_3_35_c2_aux_s8_tp, fagt_2_6_mor_def])]))
QED

(* aux for 3.35-c2: context, match and comatch of the setTurn2 step from (c2_C,c2_tC) to (c2_C,c2_tC5) *)
Definition c2_D9_def:
  c2_D9 = <| V := {0n; 1n; 2n; 3n; 4n; 5n}; E := {0n; 2n; 3n; 4n; 5n; 6n; 7n; 8n; 9n};
    s := \e. if e = 0 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 2 else if e = 5 then 2 else if e = 6 then 0 else if e = 7 then 4 else if e = 8 then 1 else if e = 9 then 5 else ARB;
    t := \e. if e = 0 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 0 else if e = 5 then 3 else if e = 6 then 4 else if e = 7 then 3 else if e = 8 then 5 else if e = 9 then 3 else ARB |>
End
Definition c2_tD9_def:
  c2_tD9 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 3 else if v = 5 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else if e = 7 then 5 else if e = 8 then 4 else if e = 9 then 5 else ARB |>
End
Definition c2_k9_def:
  c2_k9 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else ARB;
    fE := \e. if e = 1 then 4 else if e = 2 then 5 else ARB |>
End
Definition c2_f9_def:
  c2_f9 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 4 then 4 else if v = 5 then 5 else ARB;
    fE := \e. if e = 0 then 0 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else if e = 6 then 6 else if e = 7 then 7 else if e = 8 then 8 else if e = 9 then 9 else ARB |>
End
Definition c2_g9_def:
  c2_g9 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 4 then 4 else if v = 5 then 5 else ARB;
    fE := \e. if e = 0 then 0 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else if e = 6 then 6 else if e = 7 then 7 else if e = 8 then 8 else if e = 9 then 9 else ARB |>
End
Definition c2_m9_def:
  c2_m9 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 1 else if e = 1 then 4 else if e = 2 then 5 else ARB |>
End
Definition c2_n9_def:
  c2_n9 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 1 else if e = 1 then 4 else if e = 2 then 5 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_LV:
  spo st2_K.V st2_L.V c2_D9.V st2_l.fV c2_k9.fV c2_C.V c2_f9.fV c2_m9.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st2_L_def, c2_m9_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D9_def, c2_f9_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_LE:
  spo st2_K.E st2_L.E c2_D9.E st2_l.fE c2_k9.fE c2_C.E c2_f9.fE c2_m9.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st2_L_def, c2_m9_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D9_def, c2_f9_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_RV:
  spo st2_K.V st2_R.V c2_D9.V st2_r.fV c2_k9.fV c2_C.V c2_g9.fV c2_n9.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st2_R_def, c2_n9_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D9_def, c2_g9_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_RE:
  spo st2_K.E st2_R.E c2_D9.E st2_r.fE c2_k9.fE c2_C.E c2_g9.fE c2_n9.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_C_def, c2_D9_def, c2_C_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st2_R_def, c2_n9_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D9_def, c2_g9_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_wf:
  wf_graph c2_C /\ wf_graph c2_D9 /\ wf_graph c2_C
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_G:
  is_gmor st2_K st2_L st2_l /\ is_gmor st2_L c2_C c2_m9 /\ is_gmor c2_D9 c2_C c2_f9 /\
  is_gmor st2_K st2_R st2_r /\ is_gmor st2_R c2_C c2_n9 /\ is_gmor c2_D9 c2_C c2_g9 /\
  is_gmor st2_K c2_D9 c2_k9
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_T1:
  is_typed_graph ME_TG c2_C c2_tC /\ is_typed_graph ME_TG c2_D9 c2_tD9 /\
  is_typed_graph ME_TG c2_C c2_tC5
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_T2_0:
  is_typed_gmor ME_TG st2_K st2_tK c2_D9 c2_tD9 c2_k9
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_T2_1:
  is_typed_gmor ME_TG st2_L st2_tL c2_C c2_tC c2_m9
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_T2_2:
  is_typed_gmor ME_TG c2_D9 c2_tD9 c2_C c2_tC c2_f9
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_T3_0:
  is_typed_gmor ME_TG st2_K st2_tK st2_R st2_tR st2_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_T3_1:
  is_typed_gmor ME_TG st2_R st2_tR c2_C c2_tC5 c2_n9
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_T3_2:
  is_typed_gmor ME_TG c2_D9 c2_tD9 c2_C c2_tC5 c2_g9
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_T2:
  is_typed_gmor ME_TG st2_K st2_tK c2_D9 c2_tD9 c2_k9 /\
  is_typed_gmor ME_TG st2_L st2_tL c2_C c2_tC c2_m9 /\
  is_typed_gmor ME_TG c2_D9 c2_tD9 c2_C c2_tC c2_f9
Proof
  metis_tac[fagt_3_35_c2_aux_s9_T2_0, fagt_3_35_c2_aux_s9_T2_1, fagt_3_35_c2_aux_s9_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_T3:
  is_typed_gmor ME_TG st2_K st2_tK st2_R st2_tR st2_r /\
  is_typed_gmor ME_TG st2_R st2_tR c2_C c2_tC5 c2_n9 /\
  is_typed_gmor ME_TG c2_D9 c2_tD9 c2_C c2_tC5 c2_g9
Proof
  metis_tac[fagt_3_35_c2_aux_s9_T3_0, fagt_3_35_c2_aux_s9_T3_1, fagt_3_35_c2_aux_s9_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_gpoL:
  gpo st2_K st2_L c2_D9 st2_l c2_k9 c2_C c2_f9 c2_m9
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s9_LV, fagt_3_35_c2_aux_s9_LE, fagt_3_35_c2_aux_s9_wf, fagt_3_35_c2_aux_s9_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_gpoR:
  gpo st2_K st2_R c2_D9 st2_r c2_k9 c2_C c2_g9 c2_n9
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s9_RV, fagt_3_35_c2_aux_s9_RE, fagt_3_35_c2_aux_s9_wf, fagt_3_35_c2_aux_s9_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_medL:
  gmed st2_L c2_D9 c2_C c2_f9 c2_m9 c2_tD9 st2_tL = c2_tC
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`st2_K`, `st2_l`, `c2_k9`] >> conj_tac >-
    (gvs[gcompat_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s9_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_medR:
  gmed st2_R c2_D9 c2_C c2_g9 c2_n9 c2_tD9 st2_tR = c2_tC5
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`st2_K`, `st2_r`, `c2_k9`] >> conj_tac >-
    (gvs[gcompat_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s9_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_C_def, c2_D9_def, c2_C_def, c2_k9_def, c2_f9_def, c2_g9_def, c2_m9_def, c2_n9_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tC_def, c2_tD9_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s9_tp:
  wf_graph (st2_K : (num,num) graph) /\ wf_graph (st2_L : (num,num) graph) /\ wf_graph (st2_R : (num,num) graph) /\
  is_typed_gmor ME_TG (st2_K : (num,num) graph) (st2_tK : (num,num,num,num) gmor) (st2_L : (num,num) graph) st2_tL st2_l /\
  is_typed_gmor ME_TG (st2_K : (num,num) graph) (st2_tK : (num,num,num,num) gmor) (st2_R : (num,num) graph) st2_tR st2_r /\
  is_gmor (st2_K : (num,num) graph) (st2_L : (num,num) graph) st2_l /\ is_gmor (st2_K : (num,num) graph) (st2_R : (num,num) graph) st2_r
Proof
  mp_tac fagt_3_6_u1_aux_setTurn2_tprod >>
  REWRITE_TAC[is_tprod_def, fagt_2_6_mor_def] >>
  strip_tac >> rpt conj_tac >> FIRST [metis_tac[], (simp[] >> NO_TAC), (gvs[] >> NO_TAC)]
QED

(* aux for 3.35-c2: one step of the cycle *)
Theorem fagt_3_35_c2_aux_s9_step:
  tdpo_step ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r
            c2_C c2_tC c2_m9 c2_D9 c2_tD9 c2_k9 c2_f9 c2_C c2_tC5 c2_n9 c2_g9
Proof
  assume_tac fagt_3_35_c2_aux_s9_T1 >> assume_tac fagt_3_35_c2_aux_s9_T2 >>
  assume_tac fagt_3_35_c2_aux_s9_T3 >> assume_tac fagt_3_35_c2_aux_s9_G >>
  assume_tac fagt_3_35_c2_aux_s9_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setTurn2_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s9_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s9_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s9_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s9_T2, fagt_3_35_c2_aux_s9_G, fagt_3_35_c2_aux_s9_tp, fagt_3_35_c2_aux_s9_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s9_T2, fagt_3_35_c2_aux_s9_T3, fagt_3_35_c2_aux_s9_G, fagt_3_35_c2_aux_s9_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s9_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s9_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s9_T2, fagt_3_35_c2_aux_s9_G, fagt_3_35_c2_aux_s9_tp, fagt_3_35_c2_aux_s9_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s9_T2, fagt_3_35_c2_aux_s9_T3, fagt_3_35_c2_aux_s9_G, fagt_3_35_c2_aux_s9_tp, fagt_2_6_mor_def])]))
QED

(* aux for 3.35-c2: context, match and comatch of the setFlag step from (c2_A,c2_tE) to (c2_C,c2_tC5) *)
Definition c2_D10_def:
  c2_D10 = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 1n; 4n; 5n; 6n; 7n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 2 else if e = 5 then 2 else if e = 6 then 0 else if e = 7 then 4 else ARB;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 0 else if e = 5 then 3 else if e = 6 then 4 else if e = 7 then 3 else ARB |>
End
Definition c2_tD10_def:
  c2_tD10 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 9 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else if e = 7 then 5 else ARB |>
End
Definition c2_k10_def:
  c2_k10 = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB;
    fE := \e. ARB |>
End
Definition c2_f10_def:
  c2_f10 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 4 else if e = 5 then 5 else if e = 6 then 6 else if e = 7 then 7 else ARB |>
End
Definition c2_g10_def:
  c2_g10 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 4 else if e = 5 then 5 else if e = 6 then 6 else if e = 7 then 7 else ARB |>
End
Definition c2_m10_def:
  c2_m10 = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else ARB |>
End
Definition c2_n10_def:
  c2_n10 = <| fV := \v. if v = 0 then 1 else if v = 1 then 5 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else if e = 2 then 8 else if e = 3 then 9 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_LV:
  spo sf_K.V sf_L.V c2_D10.V sf_l.fV c2_k10.fV c2_A.V c2_f10.fV c2_m10.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m10_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D10_def, c2_f10_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_LE:
  spo sf_K.E sf_L.E c2_D10.E sf_l.fE c2_k10.fE c2_A.E c2_f10.fE c2_m10.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m10_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D10_def, c2_f10_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_RV:
  spo sf_K.V sf_R.V c2_D10.V sf_r.fV c2_k10.fV c2_C.V c2_g10.fV c2_n10.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n10_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D10_def, c2_g10_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_RE:
  spo sf_K.E sf_R.E c2_D10.E sf_r.fE c2_k10.fE c2_C.E c2_g10.fE c2_n10.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D10_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n10_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D10_def, c2_g10_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_wf:
  wf_graph c2_A /\ wf_graph c2_D10 /\ wf_graph c2_C
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_G:
  is_gmor sf_K sf_L sf_l /\ is_gmor sf_L c2_A c2_m10 /\ is_gmor c2_D10 c2_A c2_f10 /\
  is_gmor sf_K sf_R sf_r /\ is_gmor sf_R c2_C c2_n10 /\ is_gmor c2_D10 c2_C c2_g10 /\
  is_gmor sf_K c2_D10 c2_k10
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_T1:
  is_typed_graph ME_TG c2_A c2_tE /\ is_typed_graph ME_TG c2_D10 c2_tD10 /\
  is_typed_graph ME_TG c2_C c2_tC5
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_T2_0:
  is_typed_gmor ME_TG sf_K sf_tK c2_D10 c2_tD10 c2_k10
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_T2_1:
  is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tE c2_m10
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_T2_2:
  is_typed_gmor ME_TG c2_D10 c2_tD10 c2_A c2_tE c2_f10
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_T3_0:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_T3_1:
  is_typed_gmor ME_TG sf_R sf_tR c2_C c2_tC5 c2_n10
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_T3_2:
  is_typed_gmor ME_TG c2_D10 c2_tD10 c2_C c2_tC5 c2_g10
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_T2:
  is_typed_gmor ME_TG sf_K sf_tK c2_D10 c2_tD10 c2_k10 /\
  is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tE c2_m10 /\
  is_typed_gmor ME_TG c2_D10 c2_tD10 c2_A c2_tE c2_f10
Proof
  metis_tac[fagt_3_35_c2_aux_s10_T2_0, fagt_3_35_c2_aux_s10_T2_1, fagt_3_35_c2_aux_s10_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_T3:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\
  is_typed_gmor ME_TG sf_R sf_tR c2_C c2_tC5 c2_n10 /\
  is_typed_gmor ME_TG c2_D10 c2_tD10 c2_C c2_tC5 c2_g10
Proof
  metis_tac[fagt_3_35_c2_aux_s10_T3_0, fagt_3_35_c2_aux_s10_T3_1, fagt_3_35_c2_aux_s10_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_gpoL:
  gpo sf_K sf_L c2_D10 sf_l c2_k10 c2_A c2_f10 c2_m10
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s10_LV, fagt_3_35_c2_aux_s10_LE, fagt_3_35_c2_aux_s10_wf, fagt_3_35_c2_aux_s10_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_gpoR:
  gpo sf_K sf_R c2_D10 sf_r c2_k10 c2_C c2_g10 c2_n10
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s10_RV, fagt_3_35_c2_aux_s10_RE, fagt_3_35_c2_aux_s10_wf, fagt_3_35_c2_aux_s10_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_medL:
  gmed sf_L c2_D10 c2_A c2_f10 c2_m10 c2_tD10 sf_tL = c2_tE
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_l`, `c2_k10`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s10_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_medR:
  gmed sf_R c2_D10 c2_C c2_g10 c2_n10 c2_tD10 sf_tR = c2_tC5
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_r`, `c2_k10`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s10_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D10_def, c2_C_def, c2_k10_def, c2_f10_def, c2_g10_def, c2_m10_def, c2_n10_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tE_def, c2_tD10_def, c2_tC5_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s10_tp:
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
Theorem fagt_3_35_c2_aux_s10_step:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
            c2_A c2_tE c2_m10 c2_D10 c2_tD10 c2_k10 c2_f10 c2_C c2_tC5 c2_n10 c2_g10
Proof
  assume_tac fagt_3_35_c2_aux_s10_T1 >> assume_tac fagt_3_35_c2_aux_s10_T2 >>
  assume_tac fagt_3_35_c2_aux_s10_T3 >> assume_tac fagt_3_35_c2_aux_s10_G >>
  assume_tac fagt_3_35_c2_aux_s10_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s10_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s10_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s10_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s10_T2, fagt_3_35_c2_aux_s10_G, fagt_3_35_c2_aux_s10_tp, fagt_3_35_c2_aux_s10_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s10_T2, fagt_3_35_c2_aux_s10_T3, fagt_3_35_c2_aux_s10_G, fagt_3_35_c2_aux_s10_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s10_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s10_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s10_T2, fagt_3_35_c2_aux_s10_G, fagt_3_35_c2_aux_s10_tp, fagt_3_35_c2_aux_s10_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s10_T2, fagt_3_35_c2_aux_s10_T3, fagt_3_35_c2_aux_s10_G, fagt_3_35_c2_aux_s10_tp, fagt_2_6_mor_def])]))
QED

