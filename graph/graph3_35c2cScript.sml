Theory graph3_35c2c

Ancestors graph3_35c2b graph3_35c2a graph3_6c5 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: typing of G = E with p1 in its critical section *)
Definition c2_tG_def:
  c2_tG = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 4 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 8 else if e = 2 then 0 else if e = 3 then 1 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 10 else if e = 7 then 11 else ARB |>
End
(* aux for 3.35-c2: context, match and comatch of E =enter=> G *)
Definition c2_D3_def:
  c2_D3 = <| V := {0n; 1n; 2n; 3n}; E := {0n; 2n; 3n; 4n; 5n};
    s := \e. if e = 0 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 2 else if e = 5 then 2 else ARB;
    t := \e. if e = 0 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 0 else if e = 5 then 3 else ARB |>
End
Definition c2_tD3_def:
  c2_tD3 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else ARB;
    fE := \e. if e = 0 then 2 else if e = 2 then 0 else if e = 3 then 1 else if e = 4 then 6 else if e = 5 then 7 else ARB |>
End
Definition c2_k3_def:
  c2_k3 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else ARB;
    fE := \e. if e = 6 then 4 else if e = 7 then 5 else ARB |>
End
Definition c2_f3_def:
  c2_f3 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else ARB |>
End
Definition c2_g3_def:
  c2_g3 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else ARB |>
End
Definition c2_m3_def:
  c2_m3 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else if v = 3 then 4 else ARB;
    fE := \e. if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else if e = 7 then 5 else if e = 9 then 1 else ARB |>
End
Definition c2_n3_def:
  c2_n3 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else if v = 4 then 4 else ARB;
    fE := \e. if e = 6 then 4 else if e = 7 then 5 else if e = 8 then 1 else if e = 10 then 6 else if e = 11 then 7 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_LV:
  spo en_K.V en_L.V c2_D3.V en_l.fV c2_k3.fV c2_A.V c2_f3.fV c2_m3.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[en_L_def, c2_m3_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D3_def, c2_f3_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_LE:
  spo en_K.E en_L.E c2_D3.E en_l.fE c2_k3.fE c2_A.E c2_f3.fE c2_m3.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[en_L_def, c2_m3_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D3_def, c2_f3_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_RV:
  spo en_K.V en_R.V c2_D3.V en_r.fV c2_k3.fV c2_A.V c2_g3.fV c2_n3.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[en_R_def, c2_n3_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D3_def, c2_g3_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_RE:
  spo en_K.E en_R.E c2_D3.E en_r.fE c2_k3.fE c2_A.E c2_g3.fE c2_n3.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, en_R_def, c2_A_def, c2_D3_def, c2_A_def] >> gvs[en_K_def, en_l_def, en_r_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[en_R_def, c2_n3_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D3_def, c2_g3_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_wf:
  wf_graph c2_A /\ wf_graph c2_D3 /\ wf_graph c2_A
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_G:
  is_gmor en_K en_L en_l /\ is_gmor en_L c2_A c2_m3 /\ is_gmor c2_D3 c2_A c2_f3 /\
  is_gmor en_K en_R en_r /\ is_gmor en_R c2_A c2_n3 /\ is_gmor c2_D3 c2_A c2_g3 /\
  is_gmor en_K c2_D3 c2_k3
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_T1:
  is_typed_graph ME_TG c2_A c2_tE /\ is_typed_graph ME_TG c2_D3 c2_tD3 /\
  is_typed_graph ME_TG c2_A c2_tG
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_T2_0:
  is_typed_gmor ME_TG en_K en_tK c2_D3 c2_tD3 c2_k3
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_T2_1:
  is_typed_gmor ME_TG en_L en_tL c2_A c2_tE c2_m3
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_T2_2:
  is_typed_gmor ME_TG c2_D3 c2_tD3 c2_A c2_tE c2_f3
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_T3_0:
  is_typed_gmor ME_TG en_K en_tK en_R en_tR en_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_T3_1:
  is_typed_gmor ME_TG en_R en_tR c2_A c2_tG c2_n3
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_T3_2:
  is_typed_gmor ME_TG c2_D3 c2_tD3 c2_A c2_tG c2_g3
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_T2:
  is_typed_gmor ME_TG en_K en_tK c2_D3 c2_tD3 c2_k3 /\
  is_typed_gmor ME_TG en_L en_tL c2_A c2_tE c2_m3 /\
  is_typed_gmor ME_TG c2_D3 c2_tD3 c2_A c2_tE c2_f3
Proof
  metis_tac[fagt_3_35_c2_aux_s3_T2_0, fagt_3_35_c2_aux_s3_T2_1, fagt_3_35_c2_aux_s3_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_T3:
  is_typed_gmor ME_TG en_K en_tK en_R en_tR en_r /\
  is_typed_gmor ME_TG en_R en_tR c2_A c2_tG c2_n3 /\
  is_typed_gmor ME_TG c2_D3 c2_tD3 c2_A c2_tG c2_g3
Proof
  metis_tac[fagt_3_35_c2_aux_s3_T3_0, fagt_3_35_c2_aux_s3_T3_1, fagt_3_35_c2_aux_s3_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_gpoL:
  gpo en_K en_L c2_D3 en_l c2_k3 c2_A c2_f3 c2_m3
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s3_LV, fagt_3_35_c2_aux_s3_LE, fagt_3_35_c2_aux_s3_wf, fagt_3_35_c2_aux_s3_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_gpoR:
  gpo en_K en_R c2_D3 en_r c2_k3 c2_A c2_g3 c2_n3
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s3_RV, fagt_3_35_c2_aux_s3_RE, fagt_3_35_c2_aux_s3_wf, fagt_3_35_c2_aux_s3_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_medL:
  gmed en_L c2_D3 c2_A c2_f3 c2_m3 c2_tD3 en_tL = c2_tE
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`en_K`, `en_l`, `c2_k3`] >> conj_tac >-
    (gvs[gcompat_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s3_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_medR:
  gmed en_R c2_D3 c2_A c2_g3 c2_n3 c2_tD3 en_tR = c2_tG
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`en_K`, `en_r`, `c2_k3`] >> conj_tac >-
    (gvs[gcompat_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s3_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, c2_A_def, c2_D3_def, c2_A_def, c2_k3_def, c2_f3_def, c2_g3_def, c2_m3_def, c2_n3_def, en_tK_def, en_tL_def, en_tR_def, c2_tE_def, c2_tD3_def, c2_tG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s3_tp:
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
Theorem fagt_3_35_c2_aux_s3_step:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r
            c2_A c2_tE c2_m3 c2_D3 c2_tD3 c2_k3 c2_f3 c2_A c2_tG c2_n3 c2_g3
Proof
  assume_tac fagt_3_35_c2_aux_s3_T1 >> assume_tac fagt_3_35_c2_aux_s3_T2 >>
  assume_tac fagt_3_35_c2_aux_s3_T3 >> assume_tac fagt_3_35_c2_aux_s3_G >>
  assume_tac fagt_3_35_c2_aux_s3_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_enter_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s3_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s3_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s3_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s3_T2, fagt_3_35_c2_aux_s3_G, fagt_3_35_c2_aux_s3_tp, fagt_3_35_c2_aux_s3_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s3_T2, fagt_3_35_c2_aux_s3_T3, fagt_3_35_c2_aux_s3_G, fagt_3_35_c2_aux_s3_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s3_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s3_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s3_T2, fagt_3_35_c2_aux_s3_G, fagt_3_35_c2_aux_s3_tp, fagt_3_35_c2_aux_s3_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s3_T2, fagt_3_35_c2_aux_s3_T3, fagt_3_35_c2_aux_s3_G, fagt_3_35_c2_aux_s3_tp, fagt_2_6_mor_def])]))
QED
