Theory graph3_35c2h

Ancestors graph3_35c2f graph3_35c2d graph3_35c2c graph3_35c2b graph3_35c2a graph3_6c5 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: context, match and comatch of the enter step from (c2_C,c2_tC5) to (c2_C,c2_tC7) *)
Definition c2_D11_def:
  c2_D11 = <| V := {0n; 1n; 2n; 3n; 5n}; E := {0n; 2n; 3n; 4n; 5n; 8n; 9n};
    s := \e. if e = 0 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 2 else if e = 5 then 2 else if e = 8 then 1 else if e = 9 then 5 else ARB;
    t := \e. if e = 0 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 0 else if e = 5 then 3 else if e = 8 then 5 else if e = 9 then 3 else ARB |>
End
Definition c2_tD11_def:
  c2_tD11 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 5 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 6 else if e = 5 then 7 else if e = 8 then 4 else if e = 9 then 5 else ARB |>
End
Definition c2_k11_def:
  c2_k11 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else ARB;
    fE := \e. if e = 6 then 4 else if e = 7 then 5 else ARB |>
End
Definition c2_f11_def:
  c2_f11 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 5 then 5 else ARB;
    fE := \e. if e = 0 then 0 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else if e = 8 then 8 else if e = 9 then 9 else ARB |>
End
Definition c2_g11_def:
  c2_g11 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 5 then 5 else ARB;
    fE := \e. if e = 0 then 0 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else if e = 8 then 8 else if e = 9 then 9 else ARB |>
End
Definition c2_m11_def:
  c2_m11 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else if v = 3 then 4 else ARB;
    fE := \e. if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else if e = 7 then 5 else if e = 9 then 1 else ARB |>
End
Definition c2_n11_def:
  c2_n11 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 6 then 4 else if e = 7 then 5 else if e = 8 then 1 else if e = 10 then 6 else if e = 11 then 7 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_LV:
  spo en_K.V en_L.V c2_D11.V en_l.fV c2_k11.fV c2_C.V c2_f11.fV c2_m11.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[en_L_def, c2_m11_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D11_def, c2_f11_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_LE:
  spo en_K.E en_L.E c2_D11.E en_l.fE c2_k11.fE c2_C.E c2_f11.fE c2_m11.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[en_L_def, c2_m11_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D11_def, c2_f11_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_RV:
  spo en_K.V en_R.V c2_D11.V en_r.fV c2_k11.fV c2_C.V c2_g11.fV c2_n11.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[en_R_def, c2_n11_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D11_def, c2_g11_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_RE:
  spo en_K.E en_R.E c2_D11.E en_r.fE c2_k11.fE c2_C.E c2_g11.fE c2_n11.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_C_def, c2_D11_def, c2_C_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[en_R_def, c2_n11_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D11_def, c2_g11_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_wf:
  wf_graph c2_C /\ wf_graph c2_D11 /\ wf_graph c2_C
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_G:
  is_gmor en_K en_L en_l /\ is_gmor en_L c2_C c2_m11 /\ is_gmor c2_D11 c2_C c2_f11 /\
  is_gmor en_K en_R en_r /\ is_gmor en_R c2_C c2_n11 /\ is_gmor c2_D11 c2_C c2_g11 /\
  is_gmor en_K c2_D11 c2_k11
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_T1:
  is_typed_graph ME_TG c2_C c2_tC5 /\ is_typed_graph ME_TG c2_D11 c2_tD11 /\
  is_typed_graph ME_TG c2_C c2_tC7
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_T2_0:
  is_typed_gmor ME_TG en_K en_tK c2_D11 c2_tD11 c2_k11
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_T2_1:
  is_typed_gmor ME_TG en_L en_tL c2_C c2_tC5 c2_m11
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_T2_2:
  is_typed_gmor ME_TG c2_D11 c2_tD11 c2_C c2_tC5 c2_f11
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_T3_0:
  is_typed_gmor ME_TG en_K en_tK en_R en_tR en_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_T3_1:
  is_typed_gmor ME_TG en_R en_tR c2_C c2_tC7 c2_n11
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_T3_2:
  is_typed_gmor ME_TG c2_D11 c2_tD11 c2_C c2_tC7 c2_g11
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_T2:
  is_typed_gmor ME_TG en_K en_tK c2_D11 c2_tD11 c2_k11 /\
  is_typed_gmor ME_TG en_L en_tL c2_C c2_tC5 c2_m11 /\
  is_typed_gmor ME_TG c2_D11 c2_tD11 c2_C c2_tC5 c2_f11
Proof
  metis_tac[fagt_3_35_c2_aux_s11_T2_0, fagt_3_35_c2_aux_s11_T2_1, fagt_3_35_c2_aux_s11_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_T3:
  is_typed_gmor ME_TG en_K en_tK en_R en_tR en_r /\
  is_typed_gmor ME_TG en_R en_tR c2_C c2_tC7 c2_n11 /\
  is_typed_gmor ME_TG c2_D11 c2_tD11 c2_C c2_tC7 c2_g11
Proof
  metis_tac[fagt_3_35_c2_aux_s11_T3_0, fagt_3_35_c2_aux_s11_T3_1, fagt_3_35_c2_aux_s11_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_gpoL:
  gpo en_K en_L c2_D11 en_l c2_k11 c2_C c2_f11 c2_m11
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s11_LV, fagt_3_35_c2_aux_s11_LE, fagt_3_35_c2_aux_s11_wf, fagt_3_35_c2_aux_s11_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_gpoR:
  gpo en_K en_R c2_D11 en_r c2_k11 c2_C c2_g11 c2_n11
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s11_RV, fagt_3_35_c2_aux_s11_RE, fagt_3_35_c2_aux_s11_wf, fagt_3_35_c2_aux_s11_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_medL:
  gmed en_L c2_D11 c2_C c2_f11 c2_m11 c2_tD11 en_tL = c2_tC5
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`en_K`, `en_l`, `c2_k11`] >> conj_tac >-
    (gvs[gcompat_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s11_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_medR:
  gmed en_R c2_D11 c2_C c2_g11 c2_n11 c2_tD11 en_tR = c2_tC7
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`en_K`, `en_r`, `c2_k11`] >> conj_tac >-
    (gvs[gcompat_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s11_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_C_def, c2_D11_def, c2_C_def, c2_k11_def, c2_f11_def, c2_g11_def, c2_m11_def, c2_n11_def, en_tK_def, en_tL_def, en_tR_def, c2_tC5_def, c2_tD11_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s11_tp:
  wf_graph (en_K : (num,num) graph) /\ wf_graph (en_L : (num,num) graph) /\ wf_graph (en_R : (num,num) graph) /\
  is_typed_gmor ME_TG (en_K : (num,num) graph) (en_tK : (num,num,num,num) gmor) (en_L : (num,num) graph) en_tL en_l /\
  is_typed_gmor ME_TG (en_K : (num,num) graph) (en_tK : (num,num,num,num) gmor) (en_R : (num,num) graph) en_tR en_r /\
  is_gmor (en_K : (num,num) graph) (en_L : (num,num) graph) en_l /\ is_gmor (en_K : (num,num) graph) (en_R : (num,num) graph) en_r
Proof
  mp_tac fagt_3_6_u1_aux_enter_tprod >>
  REWRITE_TAC[is_tprod_def, fagt_2_6_mor_def] >>
  strip_tac >> rpt conj_tac >> FIRST [metis_tac[], (simp[] >> NO_TAC), (gvs[] >> NO_TAC)]
QED

(* aux for 3.35-c2: one step of the cycle *)
Theorem fagt_3_35_c2_aux_s11_step:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r
            c2_C c2_tC5 c2_m11 c2_D11 c2_tD11 c2_k11 c2_f11 c2_C c2_tC7 c2_n11 c2_g11
Proof
  assume_tac fagt_3_35_c2_aux_s11_T1 >> assume_tac fagt_3_35_c2_aux_s11_T2 >>
  assume_tac fagt_3_35_c2_aux_s11_T3 >> assume_tac fagt_3_35_c2_aux_s11_G >>
  assume_tac fagt_3_35_c2_aux_s11_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_enter_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s11_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s11_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s11_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s11_T2, fagt_3_35_c2_aux_s11_G, fagt_3_35_c2_aux_s11_tp, fagt_3_35_c2_aux_s11_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s11_T2, fagt_3_35_c2_aux_s11_T3, fagt_3_35_c2_aux_s11_G, fagt_3_35_c2_aux_s11_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s11_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s11_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s11_T2, fagt_3_35_c2_aux_s11_G, fagt_3_35_c2_aux_s11_tp, fagt_3_35_c2_aux_s11_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s11_T2, fagt_3_35_c2_aux_s11_T3, fagt_3_35_c2_aux_s11_G, fagt_3_35_c2_aux_s11_tp, fagt_2_6_mor_def])]))
QED

(* aux for 3.35-c2: context, match and comatch of the setFlag step from (c2_A,c2_tG) to (c2_C,c2_tC7) *)
Definition c2_D12_def:
  c2_D12 = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 1n; 4n; 5n; 6n; 7n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 2 else if e = 5 then 2 else if e = 6 then 0 else if e = 7 then 4 else ARB;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 0 else if e = 5 then 3 else if e = 6 then 4 else if e = 7 then 3 else ARB |>
End
Definition c2_tD12_def:
  c2_tD12 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 4 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 8 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 10 else if e = 7 then 11 else ARB |>
End
Definition c2_k12_def:
  c2_k12 = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB;
    fE := \e. ARB |>
End
Definition c2_f12_def:
  c2_f12 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 4 else if e = 5 then 5 else if e = 6 then 6 else if e = 7 then 7 else ARB |>
End
Definition c2_g12_def:
  c2_g12 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 4 else if e = 5 then 5 else if e = 6 then 6 else if e = 7 then 7 else ARB |>
End
Definition c2_m12_def:
  c2_m12 = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else ARB |>
End
Definition c2_n12_def:
  c2_n12 = <| fV := \v. if v = 0 then 1 else if v = 1 then 5 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else if e = 2 then 8 else if e = 3 then 9 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_LV:
  spo sf_K.V sf_L.V c2_D12.V sf_l.fV c2_k12.fV c2_A.V c2_f12.fV c2_m12.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m12_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D12_def, c2_f12_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_LE:
  spo sf_K.E sf_L.E c2_D12.E sf_l.fE c2_k12.fE c2_A.E c2_f12.fE c2_m12.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m12_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D12_def, c2_f12_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_RV:
  spo sf_K.V sf_R.V c2_D12.V sf_r.fV c2_k12.fV c2_C.V c2_g12.fV c2_n12.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n12_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D12_def, c2_g12_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_RE:
  spo sf_K.E sf_R.E c2_D12.E sf_r.fE c2_k12.fE c2_C.E c2_g12.fE c2_n12.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_A_def, c2_D12_def, c2_C_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n12_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D12_def, c2_g12_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_wf:
  wf_graph c2_A /\ wf_graph c2_D12 /\ wf_graph c2_C
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_G:
  is_gmor sf_K sf_L sf_l /\ is_gmor sf_L c2_A c2_m12 /\ is_gmor c2_D12 c2_A c2_f12 /\
  is_gmor sf_K sf_R sf_r /\ is_gmor sf_R c2_C c2_n12 /\ is_gmor c2_D12 c2_C c2_g12 /\
  is_gmor sf_K c2_D12 c2_k12
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_T1:
  is_typed_graph ME_TG c2_A c2_tG /\ is_typed_graph ME_TG c2_D12 c2_tD12 /\
  is_typed_graph ME_TG c2_C c2_tC7
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_T2_0:
  is_typed_gmor ME_TG sf_K sf_tK c2_D12 c2_tD12 c2_k12
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_T2_1:
  is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tG c2_m12
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_T2_2:
  is_typed_gmor ME_TG c2_D12 c2_tD12 c2_A c2_tG c2_f12
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_T3_0:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_T3_1:
  is_typed_gmor ME_TG sf_R sf_tR c2_C c2_tC7 c2_n12
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_T3_2:
  is_typed_gmor ME_TG c2_D12 c2_tD12 c2_C c2_tC7 c2_g12
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_T2:
  is_typed_gmor ME_TG sf_K sf_tK c2_D12 c2_tD12 c2_k12 /\
  is_typed_gmor ME_TG sf_L sf_tL c2_A c2_tG c2_m12 /\
  is_typed_gmor ME_TG c2_D12 c2_tD12 c2_A c2_tG c2_f12
Proof
  metis_tac[fagt_3_35_c2_aux_s12_T2_0, fagt_3_35_c2_aux_s12_T2_1, fagt_3_35_c2_aux_s12_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_T3:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\
  is_typed_gmor ME_TG sf_R sf_tR c2_C c2_tC7 c2_n12 /\
  is_typed_gmor ME_TG c2_D12 c2_tD12 c2_C c2_tC7 c2_g12
Proof
  metis_tac[fagt_3_35_c2_aux_s12_T3_0, fagt_3_35_c2_aux_s12_T3_1, fagt_3_35_c2_aux_s12_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_gpoL:
  gpo sf_K sf_L c2_D12 sf_l c2_k12 c2_A c2_f12 c2_m12
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s12_LV, fagt_3_35_c2_aux_s12_LE, fagt_3_35_c2_aux_s12_wf, fagt_3_35_c2_aux_s12_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_gpoR:
  gpo sf_K sf_R c2_D12 sf_r c2_k12 c2_C c2_g12 c2_n12
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s12_RV, fagt_3_35_c2_aux_s12_RE, fagt_3_35_c2_aux_s12_wf, fagt_3_35_c2_aux_s12_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_medL:
  gmed sf_L c2_D12 c2_A c2_f12 c2_m12 c2_tD12 sf_tL = c2_tG
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_l`, `c2_k12`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s12_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_medR:
  gmed sf_R c2_D12 c2_C c2_g12 c2_n12 c2_tD12 sf_tR = c2_tC7
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_r`, `c2_k12`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s12_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_A_def, c2_D12_def, c2_C_def, c2_k12_def, c2_f12_def, c2_g12_def, c2_m12_def, c2_n12_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tG_def, c2_tD12_def, c2_tC7_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s12_tp:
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
Theorem fagt_3_35_c2_aux_s12_step:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
            c2_A c2_tG c2_m12 c2_D12 c2_tD12 c2_k12 c2_f12 c2_C c2_tC7 c2_n12 c2_g12
Proof
  assume_tac fagt_3_35_c2_aux_s12_T1 >> assume_tac fagt_3_35_c2_aux_s12_T2 >>
  assume_tac fagt_3_35_c2_aux_s12_T3 >> assume_tac fagt_3_35_c2_aux_s12_G >>
  assume_tac fagt_3_35_c2_aux_s12_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s12_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s12_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s12_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s12_T2, fagt_3_35_c2_aux_s12_G, fagt_3_35_c2_aux_s12_tp, fagt_3_35_c2_aux_s12_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s12_T2, fagt_3_35_c2_aux_s12_T3, fagt_3_35_c2_aux_s12_G, fagt_3_35_c2_aux_s12_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s12_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s12_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s12_T2, fagt_3_35_c2_aux_s12_G, fagt_3_35_c2_aux_s12_tp, fagt_3_35_c2_aux_s12_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s12_T2, fagt_3_35_c2_aux_s12_T3, fagt_3_35_c2_aux_s12_G, fagt_3_35_c2_aux_s12_tp, fagt_2_6_mor_def])]))
QED

(* aux for 3.35-c2: context, match and comatch of the exit step from (c2_C,c2_tC7) to (c2_B,c2_tB) *)
Definition c2_D13_def:
  c2_D13 = <| V := {0n; 1n; 2n; 3n; 5n}; E := {2n; 3n; 4n; 5n; 8n; 9n};
    s := \e. if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 2 else if e = 5 then 2 else if e = 8 then 1 else if e = 9 then 5 else ARB;
    t := \e. if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 0 else if e = 5 then 3 else if e = 8 then 5 else if e = 9 then 3 else ARB |>
End
Definition c2_tD13_def:
  c2_tD13 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 5 then 3 else ARB;
    fE := \e. if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 6 else if e = 5 then 7 else if e = 8 then 4 else if e = 9 then 5 else ARB |>
End
Definition c2_k13_def:
  c2_k13 = <| fV := \v. if v = 0 then 0 else if v = 2 then 3 else ARB;
    fE := \e. ARB |>
End
Definition c2_f13_def:
  c2_f13 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 5 then 5 else ARB;
    fE := \e. if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else if e = 8 then 8 else if e = 9 then 9 else ARB |>
End
Definition c2_g13_def:
  c2_g13 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else if v = 5 then 5 else ARB;
    fE := \e. if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else if e = 8 then 8 else if e = 9 then 9 else ARB |>
End
Definition c2_m13_def:
  c2_m13 = <| fV := \v. if v = 0 then 0 else if v = 2 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 2 then 0 else if e = 8 then 1 else if e = 10 then 6 else if e = 11 then 7 else ARB |>
End
Definition c2_n13_def:
  c2_n13 = <| fV := \v. if v = 0 then 0 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_LV:
  spo ex_K.V ex_L.V c2_D13.V ex_l.fV c2_k13.fV c2_C.V c2_f13.fV c2_m13.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_L_def, c2_m13_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D13_def, c2_f13_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_LE:
  spo ex_K.E ex_L.E c2_D13.E ex_l.fE c2_k13.fE c2_C.E c2_f13.fE c2_m13.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_C_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_L_def, c2_m13_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D13_def, c2_f13_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_RV:
  spo ex_K.V ex_R.V c2_D13.V ex_r.fV c2_k13.fV c2_B.V c2_g13.fV c2_n13.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_B_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_R_def, c2_n13_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D13_def, c2_g13_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_RE:
  spo ex_K.E ex_R.E c2_D13.E ex_r.fE c2_k13.fE c2_B.E c2_g13.fE c2_n13.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, ex_R_def, c2_C_def, c2_D13_def, c2_B_def] >> gvs[ex_K_def, ex_l_def, ex_r_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_B_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_R_def, c2_n13_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D13_def, c2_g13_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_wf:
  wf_graph c2_C /\ wf_graph c2_D13 /\ wf_graph c2_B
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_G:
  is_gmor ex_K ex_L ex_l /\ is_gmor ex_L c2_C c2_m13 /\ is_gmor c2_D13 c2_C c2_f13 /\
  is_gmor ex_K ex_R ex_r /\ is_gmor ex_R c2_B c2_n13 /\ is_gmor c2_D13 c2_B c2_g13 /\
  is_gmor ex_K c2_D13 c2_k13
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_T1:
  is_typed_graph ME_TG c2_C c2_tC7 /\ is_typed_graph ME_TG c2_D13 c2_tD13 /\
  is_typed_graph ME_TG c2_B c2_tB
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_T2_0:
  is_typed_gmor ME_TG ex_K ex_tK c2_D13 c2_tD13 c2_k13
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_T2_1:
  is_typed_gmor ME_TG ex_L ex_tL c2_C c2_tC7 c2_m13
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_T2_2:
  is_typed_gmor ME_TG c2_D13 c2_tD13 c2_C c2_tC7 c2_f13
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_T3_0:
  is_typed_gmor ME_TG ex_K ex_tK ex_R ex_tR ex_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_T3_1:
  is_typed_gmor ME_TG ex_R ex_tR c2_B c2_tB c2_n13
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_T3_2:
  is_typed_gmor ME_TG c2_D13 c2_tD13 c2_B c2_tB c2_g13
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_T2:
  is_typed_gmor ME_TG ex_K ex_tK c2_D13 c2_tD13 c2_k13 /\
  is_typed_gmor ME_TG ex_L ex_tL c2_C c2_tC7 c2_m13 /\
  is_typed_gmor ME_TG c2_D13 c2_tD13 c2_C c2_tC7 c2_f13
Proof
  metis_tac[fagt_3_35_c2_aux_s13_T2_0, fagt_3_35_c2_aux_s13_T2_1, fagt_3_35_c2_aux_s13_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_T3:
  is_typed_gmor ME_TG ex_K ex_tK ex_R ex_tR ex_r /\
  is_typed_gmor ME_TG ex_R ex_tR c2_B c2_tB c2_n13 /\
  is_typed_gmor ME_TG c2_D13 c2_tD13 c2_B c2_tB c2_g13
Proof
  metis_tac[fagt_3_35_c2_aux_s13_T3_0, fagt_3_35_c2_aux_s13_T3_1, fagt_3_35_c2_aux_s13_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_gpoL:
  gpo ex_K ex_L c2_D13 ex_l c2_k13 c2_C c2_f13 c2_m13
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s13_LV, fagt_3_35_c2_aux_s13_LE, fagt_3_35_c2_aux_s13_wf, fagt_3_35_c2_aux_s13_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_gpoR:
  gpo ex_K ex_R c2_D13 ex_r c2_k13 c2_B c2_g13 c2_n13
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s13_RV, fagt_3_35_c2_aux_s13_RE, fagt_3_35_c2_aux_s13_wf, fagt_3_35_c2_aux_s13_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_medL:
  gmed ex_L c2_D13 c2_C c2_f13 c2_m13 c2_tD13 ex_tL = c2_tC7
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`ex_K`, `ex_l`, `c2_k13`] >> conj_tac >-
    (gvs[gcompat_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s13_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_medR:
  gmed ex_R c2_D13 c2_B c2_g13 c2_n13 c2_tD13 ex_tR = c2_tB
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`ex_K`, `ex_r`, `c2_k13`] >> conj_tac >-
    (gvs[gcompat_def, ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s13_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[ex_K_def, ex_L_def, ex_R_def, ex_l_def, ex_r_def, c2_C_def, c2_D13_def, c2_B_def, c2_k13_def, c2_f13_def, c2_g13_def, c2_m13_def, c2_n13_def, ex_tK_def, ex_tL_def, ex_tR_def, c2_tC7_def, c2_tD13_def, c2_tB_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s13_tp:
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
Theorem fagt_3_35_c2_aux_s13_step:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r
            c2_C c2_tC7 c2_m13 c2_D13 c2_tD13 c2_k13 c2_f13 c2_B c2_tB c2_n13 c2_g13
Proof
  assume_tac fagt_3_35_c2_aux_s13_T1 >> assume_tac fagt_3_35_c2_aux_s13_T2 >>
  assume_tac fagt_3_35_c2_aux_s13_T3 >> assume_tac fagt_3_35_c2_aux_s13_G >>
  assume_tac fagt_3_35_c2_aux_s13_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_exit_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s13_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s13_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s13_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s13_T2, fagt_3_35_c2_aux_s13_G, fagt_3_35_c2_aux_s13_tp, fagt_3_35_c2_aux_s13_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s13_T2, fagt_3_35_c2_aux_s13_T3, fagt_3_35_c2_aux_s13_G, fagt_3_35_c2_aux_s13_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s13_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s13_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s13_T2, fagt_3_35_c2_aux_s13_G, fagt_3_35_c2_aux_s13_tp, fagt_3_35_c2_aux_s13_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s13_T2, fagt_3_35_c2_aux_s13_T3, fagt_3_35_c2_aux_s13_G, fagt_3_35_c2_aux_s13_tp, fagt_2_6_mor_def])]))
QED

