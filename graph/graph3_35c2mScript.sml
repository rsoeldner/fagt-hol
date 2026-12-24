Theory graph3_35c2m

Ancestors graph3_35c2a graph3_6c5 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: X = one idle process, two resources, a turn at the first; H1, H2 = X with the flag at the first, second resource *)
Definition c2_X_def:
  c2_X = <| V := {0n; 1n; 2n; 3n}; E := {0n; 1n; 2n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 3 else ARB;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else ARB |>
End
Definition c2_tX_def:
  c2_tX = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 2 else if v = 3 then 1 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 7 else ARB |>
End
Definition c2_H1_def:
  c2_H1 = <| V := {0n; 1n; 2n; 3n; 4n}; E := {2n; 3n; 4n; 5n; 6n};
    s := \e. if e = 2 then 3 else if e = 3 then 0 else if e = 4 then 0 else if e = 5 then 0 else if e = 6 then 4 else ARB;
    t := \e. if e = 2 then 1 else if e = 3 then 0 else if e = 4 then 0 else if e = 5 then 4 else if e = 6 then 1 else ARB |>
End
Definition c2_tH1_def:
  c2_tH1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 2 else if v = 3 then 1 else if v = 4 then 3 else ARB;
    fE := \e. if e = 2 then 7 else if e = 3 then 2 else if e = 4 then 3 else if e = 5 then 4 else if e = 6 then 5 else ARB |>
End
Definition c2_H2_def:
  c2_H2 = <| V := {0n; 1n; 2n; 3n; 4n}; E := {2n; 3n; 4n; 5n; 6n};
    s := \e. if e = 2 then 3 else if e = 3 then 0 else if e = 4 then 0 else if e = 5 then 0 else if e = 6 then 4 else ARB;
    t := \e. if e = 2 then 1 else if e = 3 then 0 else if e = 4 then 0 else if e = 5 then 4 else if e = 6 then 2 else ARB |>
End
Definition c2_tH2_def:
  c2_tH2 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 2 else if v = 3 then 1 else if v = 4 then 3 else ARB;
    fE := \e. if e = 2 then 7 else if e = 3 then 2 else if e = 4 then 3 else if e = 5 then 4 else if e = 6 then 5 else ARB |>
End

(* aux for 3.35-c2: context, match and comatch of the setFlag step from (c2_X,c2_tX) to (c2_H1,c2_tH1) *)
Definition c2_D14_def:
  c2_D14 = <| V := {0n; 1n; 2n; 3n}; E := {2n};
    s := \e. if e = 2 then 3 else ARB;
    t := \e. if e = 2 then 1 else ARB |>
End
Definition c2_tD14_def:
  c2_tD14 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 2 else if v = 3 then 1 else ARB;
    fE := \e. if e = 2 then 7 else ARB |>
End
Definition c2_k14_def:
  c2_k14 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else ARB;
    fE := \e. ARB |>
End
Definition c2_f14_def:
  c2_f14 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 2 then 2 else ARB |>
End
Definition c2_g14_def:
  c2_g14 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 2 then 2 else ARB |>
End
Definition c2_m14_def:
  c2_m14 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End
Definition c2_n14_def:
  c2_n14 = <| fV := \v. if v = 0 then 0 else if v = 1 then 4 else if v = 2 then 1 else ARB;
    fE := \e. if e = 0 then 3 else if e = 1 then 4 else if e = 2 then 5 else if e = 3 then 6 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_LV:
  spo sf_K.V sf_L.V c2_D14.V sf_l.fV c2_k14.fV c2_X.V c2_f14.fV c2_m14.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_X_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m14_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D14_def, c2_f14_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_LE:
  spo sf_K.E sf_L.E c2_D14.E sf_l.fE c2_k14.fE c2_X.E c2_f14.fE c2_m14.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_X_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m14_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D14_def, c2_f14_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_RV:
  spo sf_K.V sf_R.V c2_D14.V sf_r.fV c2_k14.fV c2_H1.V c2_g14.fV c2_n14.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_H1_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n14_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D14_def, c2_g14_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_RE:
  spo sf_K.E sf_R.E c2_D14.E sf_r.fE c2_k14.fE c2_H1.E c2_g14.fE c2_n14.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D14_def, c2_H1_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_H1_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n14_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D14_def, c2_g14_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_wf:
  wf_graph c2_X /\ wf_graph c2_D14 /\ wf_graph c2_H1
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_G:
  is_gmor sf_K sf_L sf_l /\ is_gmor sf_L c2_X c2_m14 /\ is_gmor c2_D14 c2_X c2_f14 /\
  is_gmor sf_K sf_R sf_r /\ is_gmor sf_R c2_H1 c2_n14 /\ is_gmor c2_D14 c2_H1 c2_g14 /\
  is_gmor sf_K c2_D14 c2_k14
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_T1:
  is_typed_graph ME_TG c2_X c2_tX /\ is_typed_graph ME_TG c2_D14 c2_tD14 /\
  is_typed_graph ME_TG c2_H1 c2_tH1
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_T2_0:
  is_typed_gmor ME_TG sf_K sf_tK c2_D14 c2_tD14 c2_k14
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_T2_1:
  is_typed_gmor ME_TG sf_L sf_tL c2_X c2_tX c2_m14
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_T2_2:
  is_typed_gmor ME_TG c2_D14 c2_tD14 c2_X c2_tX c2_f14
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_T3_0:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_T3_1:
  is_typed_gmor ME_TG sf_R sf_tR c2_H1 c2_tH1 c2_n14
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_T3_2:
  is_typed_gmor ME_TG c2_D14 c2_tD14 c2_H1 c2_tH1 c2_g14
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_T2:
  is_typed_gmor ME_TG sf_K sf_tK c2_D14 c2_tD14 c2_k14 /\
  is_typed_gmor ME_TG sf_L sf_tL c2_X c2_tX c2_m14 /\
  is_typed_gmor ME_TG c2_D14 c2_tD14 c2_X c2_tX c2_f14
Proof
  metis_tac[fagt_3_35_c2_aux_s14_T2_0, fagt_3_35_c2_aux_s14_T2_1, fagt_3_35_c2_aux_s14_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_T3:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\
  is_typed_gmor ME_TG sf_R sf_tR c2_H1 c2_tH1 c2_n14 /\
  is_typed_gmor ME_TG c2_D14 c2_tD14 c2_H1 c2_tH1 c2_g14
Proof
  metis_tac[fagt_3_35_c2_aux_s14_T3_0, fagt_3_35_c2_aux_s14_T3_1, fagt_3_35_c2_aux_s14_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_gpoL:
  gpo sf_K sf_L c2_D14 sf_l c2_k14 c2_X c2_f14 c2_m14
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s14_LV, fagt_3_35_c2_aux_s14_LE, fagt_3_35_c2_aux_s14_wf, fagt_3_35_c2_aux_s14_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_gpoR:
  gpo sf_K sf_R c2_D14 sf_r c2_k14 c2_H1 c2_g14 c2_n14
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s14_RV, fagt_3_35_c2_aux_s14_RE, fagt_3_35_c2_aux_s14_wf, fagt_3_35_c2_aux_s14_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_medL:
  gmed sf_L c2_D14 c2_X c2_f14 c2_m14 c2_tD14 sf_tL = c2_tX
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_l`, `c2_k14`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s14_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_medR:
  gmed sf_R c2_D14 c2_H1 c2_g14 c2_n14 c2_tD14 sf_tR = c2_tH1
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_r`, `c2_k14`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s14_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D14_def, c2_H1_def, c2_k14_def, c2_f14_def, c2_g14_def, c2_m14_def, c2_n14_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD14_def, c2_tH1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s14_tp:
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
Theorem fagt_3_35_c2_aux_s14_step:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
            c2_X c2_tX c2_m14 c2_D14 c2_tD14 c2_k14 c2_f14 c2_H1 c2_tH1 c2_n14 c2_g14
Proof
  assume_tac fagt_3_35_c2_aux_s14_T1 >> assume_tac fagt_3_35_c2_aux_s14_T2 >>
  assume_tac fagt_3_35_c2_aux_s14_T3 >> assume_tac fagt_3_35_c2_aux_s14_G >>
  assume_tac fagt_3_35_c2_aux_s14_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s14_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s14_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s14_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s14_T2, fagt_3_35_c2_aux_s14_G, fagt_3_35_c2_aux_s14_tp, fagt_3_35_c2_aux_s14_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s14_T2, fagt_3_35_c2_aux_s14_T3, fagt_3_35_c2_aux_s14_G, fagt_3_35_c2_aux_s14_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s14_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s14_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s14_T2, fagt_3_35_c2_aux_s14_G, fagt_3_35_c2_aux_s14_tp, fagt_3_35_c2_aux_s14_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s14_T2, fagt_3_35_c2_aux_s14_T3, fagt_3_35_c2_aux_s14_G, fagt_3_35_c2_aux_s14_tp, fagt_2_6_mor_def])]))
QED

(* aux for 3.35-c2: context, match and comatch of the setFlag step from (c2_X,c2_tX) to (c2_H2,c2_tH2) *)
Definition c2_D15_def:
  c2_D15 = <| V := {0n; 1n; 2n; 3n}; E := {2n};
    s := \e. if e = 2 then 3 else ARB;
    t := \e. if e = 2 then 1 else ARB |>
End
Definition c2_tD15_def:
  c2_tD15 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 2 else if v = 3 then 1 else ARB;
    fE := \e. if e = 2 then 7 else ARB |>
End
Definition c2_k15_def:
  c2_k15 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else ARB;
    fE := \e. ARB |>
End
Definition c2_f15_def:
  c2_f15 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 2 then 2 else ARB |>
End
Definition c2_g15_def:
  c2_g15 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 2 then 2 else ARB |>
End
Definition c2_m15_def:
  c2_m15 = <| fV := \v. if v = 0 then 0 else if v = 1 then 2 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End
Definition c2_n15_def:
  c2_n15 = <| fV := \v. if v = 0 then 0 else if v = 1 then 4 else if v = 2 then 2 else ARB;
    fE := \e. if e = 0 then 3 else if e = 1 then 4 else if e = 2 then 5 else if e = 3 then 6 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_LV:
  spo sf_K.V sf_L.V c2_D15.V sf_l.fV c2_k15.fV c2_X.V c2_f15.fV c2_m15.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_X_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m15_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D15_def, c2_f15_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_LE:
  spo sf_K.E sf_L.E c2_D15.E sf_l.fE c2_k15.fE c2_X.E c2_f15.fE c2_m15.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_X_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m15_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D15_def, c2_f15_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_RV:
  spo sf_K.V sf_R.V c2_D15.V sf_r.fV c2_k15.fV c2_H2.V c2_g15.fV c2_n15.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_H2_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n15_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D15_def, c2_g15_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_RE:
  spo sf_K.E sf_R.E c2_D15.E sf_r.fE c2_k15.fE c2_H2.E c2_g15.fE c2_n15.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, c2_X_def, c2_D15_def, c2_H2_def] >> gvs[sf_K_def, sf_l_def, sf_r_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >> rw[] >> fs[] >> rw[] >> TRY (CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac >- (FIRST (map (fn n => qexists_tac n >> EVAL_TAC >> NO_TAC) (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i))))) >> rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt (pop_assum mp_tac) >> EVAL_TAC))
  >- (rpt strip_tac >> fs[c2_H2_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n15_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D15_def, c2_g15_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_wf:
  wf_graph c2_X /\ wf_graph c2_D15 /\ wf_graph c2_H2
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_G:
  is_gmor sf_K sf_L sf_l /\ is_gmor sf_L c2_X c2_m15 /\ is_gmor c2_D15 c2_X c2_f15 /\
  is_gmor sf_K sf_R sf_r /\ is_gmor sf_R c2_H2 c2_n15 /\ is_gmor c2_D15 c2_H2 c2_g15 /\
  is_gmor sf_K c2_D15 c2_k15
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_T1:
  is_typed_graph ME_TG c2_X c2_tX /\ is_typed_graph ME_TG c2_D15 c2_tD15 /\
  is_typed_graph ME_TG c2_H2 c2_tH2
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_T2_0:
  is_typed_gmor ME_TG sf_K sf_tK c2_D15 c2_tD15 c2_k15
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_T2_1:
  is_typed_gmor ME_TG sf_L sf_tL c2_X c2_tX c2_m15
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_T2_2:
  is_typed_gmor ME_TG c2_D15 c2_tD15 c2_X c2_tX c2_f15
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_T3_0:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_T3_1:
  is_typed_gmor ME_TG sf_R sf_tR c2_H2 c2_tH2 c2_n15
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_T3_2:
  is_typed_gmor ME_TG c2_D15 c2_tD15 c2_H2 c2_tH2 c2_g15
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_T2:
  is_typed_gmor ME_TG sf_K sf_tK c2_D15 c2_tD15 c2_k15 /\
  is_typed_gmor ME_TG sf_L sf_tL c2_X c2_tX c2_m15 /\
  is_typed_gmor ME_TG c2_D15 c2_tD15 c2_X c2_tX c2_f15
Proof
  metis_tac[fagt_3_35_c2_aux_s15_T2_0, fagt_3_35_c2_aux_s15_T2_1, fagt_3_35_c2_aux_s15_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_T3:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\
  is_typed_gmor ME_TG sf_R sf_tR c2_H2 c2_tH2 c2_n15 /\
  is_typed_gmor ME_TG c2_D15 c2_tD15 c2_H2 c2_tH2 c2_g15
Proof
  metis_tac[fagt_3_35_c2_aux_s15_T3_0, fagt_3_35_c2_aux_s15_T3_1, fagt_3_35_c2_aux_s15_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_gpoL:
  gpo sf_K sf_L c2_D15 sf_l c2_k15 c2_X c2_f15 c2_m15
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s15_LV, fagt_3_35_c2_aux_s15_LE, fagt_3_35_c2_aux_s15_wf, fagt_3_35_c2_aux_s15_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_gpoR:
  gpo sf_K sf_R c2_D15 sf_r c2_k15 c2_H2 c2_g15 c2_n15
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s15_RV, fagt_3_35_c2_aux_s15_RE, fagt_3_35_c2_aux_s15_wf, fagt_3_35_c2_aux_s15_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_medL:
  gmed sf_L c2_D15 c2_X c2_f15 c2_m15 c2_tD15 sf_tL = c2_tX
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_l`, `c2_k15`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s15_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_medR:
  gmed sf_R c2_D15 c2_H2 c2_g15 c2_n15 c2_tD15 sf_tR = c2_tH2
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_r`, `c2_k15`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s15_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, c2_X_def, c2_D15_def, c2_H2_def, c2_k15_def, c2_f15_def, c2_g15_def, c2_m15_def, c2_n15_def, sf_tK_def, sf_tL_def, sf_tR_def, c2_tX_def, c2_tD15_def, c2_tH2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s15_tp:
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
Theorem fagt_3_35_c2_aux_s15_step:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
            c2_X c2_tX c2_m15 c2_D15 c2_tD15 c2_k15 c2_f15 c2_H2 c2_tH2 c2_n15 c2_g15
Proof
  assume_tac fagt_3_35_c2_aux_s15_T1 >> assume_tac fagt_3_35_c2_aux_s15_T2 >>
  assume_tac fagt_3_35_c2_aux_s15_T3 >> assume_tac fagt_3_35_c2_aux_s15_G >>
  assume_tac fagt_3_35_c2_aux_s15_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s15_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s15_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s15_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s15_T2, fagt_3_35_c2_aux_s15_G, fagt_3_35_c2_aux_s15_tp, fagt_3_35_c2_aux_s15_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s15_T2, fagt_3_35_c2_aux_s15_T3, fagt_3_35_c2_aux_s15_G, fagt_3_35_c2_aux_s15_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s15_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s15_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s15_T2, fagt_3_35_c2_aux_s15_G, fagt_3_35_c2_aux_s15_tp, fagt_3_35_c2_aux_s15_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s15_T2, fagt_3_35_c2_aux_s15_T3, fagt_3_35_c2_aux_s15_G, fagt_3_35_c2_aux_s15_tp, fagt_2_6_mor_def])]))
QED

