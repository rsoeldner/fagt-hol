Theory graph3_35c2d

Ancestors graph3_35c2c graph3_35c2b graph3_35c2a graph3_6c5 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: match and comatch of G =exit=> S; the context is that of step 1 *)
Definition c2_k4_def:
  c2_k4 = <| fV := \v. if v = 0 then 0 else if v = 2 then 3 else ARB;
    fE := \e. ARB |>
End
Definition c2_m4_def:
  c2_m4 = <| fV := \v. if v = 0 then 0 else if v = 2 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 2 then 0 else if e = 8 then 1 else if e = 10 then 6 else if e = 11 then 7 else ARB |>
End
Definition c2_n4_def:
  c2_n4 = <| fV := \v. if v = 0 then 0 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_LV:
  spo ex_K.V ex_L.V c2_D1.V ex_l.fV c2_k4.fV c2_A.V c2_f1.fV c2_m4.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_L_def, c2_m4_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D1_def, c2_f1_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_LE:
  spo ex_K.E ex_L.E c2_D1.E ex_l.fE c2_k4.fE c2_A.E c2_f1.fE c2_m4.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_L_def, c2_m4_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D1_def, c2_f1_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_RV:
  spo ex_K.V ex_R.V c2_D1.V ex_r.fV c2_k4.fV sf_S.V c2_g1.fV c2_n4.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[sf_S_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_R_def, c2_n4_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D1_def, c2_g1_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_RE:
  spo ex_K.E ex_R.E c2_D1.E ex_r.fE c2_k4.fE sf_S.E c2_g1.fE c2_n4.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_A_def, c2_D1_def, sf_S_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[sf_S_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_R_def, c2_n4_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D1_def, c2_g1_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_wf:
  wf_graph c2_A /\ wf_graph c2_D1 /\ wf_graph sf_S
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_G:
  is_gmor ex_K ex_L ex_l /\ is_gmor ex_L c2_A c2_m4 /\ is_gmor c2_D1 c2_A c2_f1 /\
  is_gmor ex_K ex_R ex_r /\ is_gmor ex_R sf_S c2_n4 /\ is_gmor c2_D1 sf_S c2_g1 /\
  is_gmor ex_K c2_D1 c2_k4
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_T1:
  is_typed_graph ME_TG c2_A c2_tG /\ is_typed_graph ME_TG c2_D1 c2_tD1 /\
  is_typed_graph ME_TG sf_S sf_tS
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_T2_0:
  is_typed_gmor ME_TG ex_K ex_tK c2_D1 c2_tD1 c2_k4
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_T2_1:
  is_typed_gmor ME_TG ex_L ex_tL c2_A c2_tG c2_m4
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_T2_2:
  is_typed_gmor ME_TG c2_D1 c2_tD1 c2_A c2_tG c2_f1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_T3_0:
  is_typed_gmor ME_TG ex_K ex_tK ex_R ex_tR ex_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_T3_1:
  is_typed_gmor ME_TG ex_R ex_tR sf_S sf_tS c2_n4
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_T3_2:
  is_typed_gmor ME_TG c2_D1 c2_tD1 sf_S sf_tS c2_g1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_T2:
  is_typed_gmor ME_TG ex_K ex_tK c2_D1 c2_tD1 c2_k4 /\
  is_typed_gmor ME_TG ex_L ex_tL c2_A c2_tG c2_m4 /\
  is_typed_gmor ME_TG c2_D1 c2_tD1 c2_A c2_tG c2_f1
Proof
  metis_tac[fagt_3_35_c2_aux_s4_T2_0, fagt_3_35_c2_aux_s4_T2_1, fagt_3_35_c2_aux_s4_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_T3:
  is_typed_gmor ME_TG ex_K ex_tK ex_R ex_tR ex_r /\
  is_typed_gmor ME_TG ex_R ex_tR sf_S sf_tS c2_n4 /\
  is_typed_gmor ME_TG c2_D1 c2_tD1 sf_S sf_tS c2_g1
Proof
  metis_tac[fagt_3_35_c2_aux_s4_T3_0, fagt_3_35_c2_aux_s4_T3_1, fagt_3_35_c2_aux_s4_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_gpoL:
  gpo ex_K ex_L c2_D1 ex_l c2_k4 c2_A c2_f1 c2_m4
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s4_LV, fagt_3_35_c2_aux_s4_LE, fagt_3_35_c2_aux_s4_wf, fagt_3_35_c2_aux_s4_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_gpoR:
  gpo ex_K ex_R c2_D1 ex_r c2_k4 sf_S c2_g1 c2_n4
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s4_RV, fagt_3_35_c2_aux_s4_RE, fagt_3_35_c2_aux_s4_wf, fagt_3_35_c2_aux_s4_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_medL:
  gmed ex_L c2_D1 c2_A c2_f1 c2_m4 c2_tD1 ex_tL = c2_tG
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`ex_K`, `ex_l`, `c2_k4`] >> conj_tac >-
    (gvs[gcompat_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s4_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_medR:
  gmed ex_R c2_D1 sf_S c2_g1 c2_n4 c2_tD1 ex_tR = sf_tS
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`ex_K`, `ex_r`, `c2_k4`] >> conj_tac >-
    (gvs[gcompat_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s4_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_A_def, c2_D1_def, sf_S_def, c2_k4_def, c2_f1_def, c2_g1_def, c2_m4_def, c2_n4_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tG_def, c2_tD1_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s4_tp:
  wf_graph (ex_K : (num,num) graph) /\ wf_graph (ex_L : (num,num) graph) /\ wf_graph (ex_R : (num,num) graph) /\
  is_typed_gmor ME_TG (ex_K : (num,num) graph) (ex_tK : (num,num,num,num) gmor) (ex_L : (num,num) graph) ex_tL ex_l /\
  is_typed_gmor ME_TG (ex_K : (num,num) graph) (ex_tK : (num,num,num,num) gmor) (ex_R : (num,num) graph) ex_tR ex_r /\
  is_gmor (ex_K : (num,num) graph) (ex_L : (num,num) graph) ex_l /\ is_gmor (ex_K : (num,num) graph) (ex_R : (num,num) graph) ex_r
Proof
  mp_tac fagt_3_6_u1_aux_exit_tprod >>
  REWRITE_TAC[is_tprod_def, fagt_2_6_mor_def] >>
  strip_tac >> rpt conj_tac >> FIRST [metis_tac[], (simp[] >> NO_TAC), (gvs[] >> NO_TAC)]
QED

(* aux for 3.35-c2: one step of the cycle *)
Theorem fagt_3_35_c2_aux_s4_step:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r
            c2_A c2_tG c2_m4 c2_D1 c2_tD1 c2_k4 c2_f1 sf_S sf_tS c2_n4 c2_g1
Proof
  assume_tac fagt_3_35_c2_aux_s4_T1 >> assume_tac fagt_3_35_c2_aux_s4_T2 >>
  assume_tac fagt_3_35_c2_aux_s4_T3 >> assume_tac fagt_3_35_c2_aux_s4_G >>
  assume_tac fagt_3_35_c2_aux_s4_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_exit_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s4_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s4_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s4_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s4_T2, fagt_3_35_c2_aux_s4_G, fagt_3_35_c2_aux_s4_tp, fagt_3_35_c2_aux_s4_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s4_T2, fagt_3_35_c2_aux_s4_T3, fagt_3_35_c2_aux_s4_G, fagt_3_35_c2_aux_s4_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s4_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s4_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s4_T2, fagt_3_35_c2_aux_s4_G, fagt_3_35_c2_aux_s4_tp, fagt_3_35_c2_aux_s4_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s4_T2, fagt_3_35_c2_aux_s4_T3, fagt_3_35_c2_aux_s4_G, fagt_3_35_c2_aux_s4_tp, fagt_2_6_mor_def])]))
QED
