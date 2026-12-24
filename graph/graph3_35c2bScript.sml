Theory graph3_35c2b

Ancestors graph3_35c2a graph3_6c5 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: typing of E = A with the setTurn loop of p1 retyped *)
Definition c2_tE_def:
  c2_tE = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 9 else if e = 2 then 0 else if e = 3 then 1 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else if e = 7 then 5 else ARB |>
End
(* aux for 3.35-c2: context, match and comatch of A =setTurn2=> E *)
Definition c2_D2_def:
  c2_D2 = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 2n; 3n; 4n; 5n; 6n; 7n};
    s := \e. if e = 0 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 2 else if e = 5 then 2 else if e = 6 then 0 else if e = 7 then 4 else ARB;
    t := \e. if e = 0 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 0 else if e = 5 then 3 else if e = 6 then 4 else if e = 7 then 3 else ARB |>
End
Definition c2_tD2_def:
  c2_tD2 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 2 then 0 else if e = 3 then 1 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else if e = 7 then 5 else ARB |>
End
Definition c2_k2_def:
  c2_k2 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else ARB;
    fE := \e. if e = 1 then 4 else if e = 2 then 5 else ARB |>
End
Definition c2_f2_def:
  c2_f2 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 0 then 0 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else if e = 6 then 6 else if e = 7 then 7 else ARB |>
End
Definition c2_g2_def:
  c2_g2 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 0 then 0 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else if e = 6 then 6 else if e = 7 then 7 else ARB |>
End
Definition c2_m2_def:
  c2_m2 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 1 else if e = 1 then 4 else if e = 2 then 5 else ARB |>
End
Definition c2_n2_def:
  c2_n2 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 1 else if e = 1 then 4 else if e = 2 then 5 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_LV:
  spo st2_K.V st2_L.V c2_D2.V st2_l.fV c2_k2.fV c2_A.V c2_f2.fV c2_m2.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st2_L_def, c2_m2_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D2_def, c2_f2_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_LE:
  spo st2_K.E st2_L.E c2_D2.E st2_l.fE c2_k2.fE c2_A.E c2_f2.fE c2_m2.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st2_L_def, c2_m2_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D2_def, c2_f2_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_RV:
  spo st2_K.V st2_R.V c2_D2.V st2_r.fV c2_k2.fV c2_A.V c2_g2.fV c2_n2.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st2_R_def, c2_n2_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D2_def, c2_g2_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_RE:
  spo st2_K.E st2_R.E c2_D2.E st2_r.fE c2_k2.fE c2_A.E c2_g2.fE c2_n2.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[st2_K_def, st2_L_def, st2_R_def, c2_A_def, c2_D2_def, c2_A_def] >> gvs[st2_K_def, st2_l_def, st2_r_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[st2_R_def, c2_n2_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D2_def, c2_g2_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_wf:
  wf_graph c2_A /\ wf_graph c2_D2 /\ wf_graph c2_A
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_G:
  is_gmor st2_K st2_L st2_l /\ is_gmor st2_L c2_A c2_m2 /\ is_gmor c2_D2 c2_A c2_f2 /\
  is_gmor st2_K st2_R st2_r /\ is_gmor st2_R c2_A c2_n2 /\ is_gmor c2_D2 c2_A c2_g2 /\
  is_gmor st2_K c2_D2 c2_k2
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_T1:
  is_typed_graph ME_TG c2_A c2_tA /\ is_typed_graph ME_TG c2_D2 c2_tD2 /\
  is_typed_graph ME_TG c2_A c2_tE
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_T2_0:
  is_typed_gmor ME_TG st2_K st2_tK c2_D2 c2_tD2 c2_k2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_T2_1:
  is_typed_gmor ME_TG st2_L st2_tL c2_A c2_tA c2_m2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_T2_2:
  is_typed_gmor ME_TG c2_D2 c2_tD2 c2_A c2_tA c2_f2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_T3_0:
  is_typed_gmor ME_TG st2_K st2_tK st2_R st2_tR st2_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_T3_1:
  is_typed_gmor ME_TG st2_R st2_tR c2_A c2_tE c2_n2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_T3_2:
  is_typed_gmor ME_TG c2_D2 c2_tD2 c2_A c2_tE c2_g2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_T2:
  is_typed_gmor ME_TG st2_K st2_tK c2_D2 c2_tD2 c2_k2 /\
  is_typed_gmor ME_TG st2_L st2_tL c2_A c2_tA c2_m2 /\
  is_typed_gmor ME_TG c2_D2 c2_tD2 c2_A c2_tA c2_f2
Proof
  metis_tac[fagt_3_35_c2_aux_s2_T2_0, fagt_3_35_c2_aux_s2_T2_1, fagt_3_35_c2_aux_s2_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_T3:
  is_typed_gmor ME_TG st2_K st2_tK st2_R st2_tR st2_r /\
  is_typed_gmor ME_TG st2_R st2_tR c2_A c2_tE c2_n2 /\
  is_typed_gmor ME_TG c2_D2 c2_tD2 c2_A c2_tE c2_g2
Proof
  metis_tac[fagt_3_35_c2_aux_s2_T3_0, fagt_3_35_c2_aux_s2_T3_1, fagt_3_35_c2_aux_s2_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_gpoL:
  gpo st2_K st2_L c2_D2 st2_l c2_k2 c2_A c2_f2 c2_m2
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s2_LV, fagt_3_35_c2_aux_s2_LE, fagt_3_35_c2_aux_s2_wf, fagt_3_35_c2_aux_s2_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_gpoR:
  gpo st2_K st2_R c2_D2 st2_r c2_k2 c2_A c2_g2 c2_n2
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s2_RV, fagt_3_35_c2_aux_s2_RE, fagt_3_35_c2_aux_s2_wf, fagt_3_35_c2_aux_s2_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_medL:
  gmed st2_L c2_D2 c2_A c2_f2 c2_m2 c2_tD2 st2_tL = c2_tA
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`st2_K`, `st2_l`, `c2_k2`] >> conj_tac >-
    (gvs[gcompat_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s2_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_medR:
  gmed st2_R c2_D2 c2_A c2_g2 c2_n2 c2_tD2 st2_tR = c2_tE
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`st2_K`, `st2_r`, `c2_k2`] >> conj_tac >-
    (gvs[gcompat_def, st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s2_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[st2_K_def, st2_L_def, st2_R_def, st2_l_def, st2_r_def, c2_A_def, c2_D2_def, c2_A_def, c2_k2_def, c2_f2_def, c2_g2_def, c2_m2_def, c2_n2_def, st2_tK_def, st2_tL_def, st2_tR_def, c2_tA_def, c2_tD2_def, c2_tE_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s2_tp:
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
Theorem fagt_3_35_c2_aux_s2_step:
  tdpo_step ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r
            c2_A c2_tA c2_m2 c2_D2 c2_tD2 c2_k2 c2_f2 c2_A c2_tE c2_n2 c2_g2
Proof
  assume_tac fagt_3_35_c2_aux_s2_T1 >> assume_tac fagt_3_35_c2_aux_s2_T2 >>
  assume_tac fagt_3_35_c2_aux_s2_T3 >> assume_tac fagt_3_35_c2_aux_s2_G >>
  assume_tac fagt_3_35_c2_aux_s2_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setTurn2_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s2_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s2_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s2_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s2_T2, fagt_3_35_c2_aux_s2_G, fagt_3_35_c2_aux_s2_tp, fagt_3_35_c2_aux_s2_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s2_T2, fagt_3_35_c2_aux_s2_T3, fagt_3_35_c2_aux_s2_G, fagt_3_35_c2_aux_s2_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s2_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s2_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s2_T2, fagt_3_35_c2_aux_s2_G, fagt_3_35_c2_aux_s2_tp, fagt_3_35_c2_aux_s2_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s2_T2, fagt_3_35_c2_aux_s2_T3, fagt_3_35_c2_aux_s2_G, fagt_3_35_c2_aux_s2_tp, fagt_2_6_mor_def])]))
QED
