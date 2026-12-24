Theory graph3_35c2a

Ancestors graph3_6c5 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c2: graph A of the cycle = S with process p1 (node 0) flagged *)
Definition c2_A_def:
  c2_A = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 2 else if e = 5 then 2 else if e = 6 then 0 else if e = 7 then 4 else ARB;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 0 else if e = 5 then 3 else if e = 6 then 4 else if e = 7 then 3 else ARB |>
End
Definition c2_tA_def:
  c2_tA = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else if v = 4 then 3 else ARB;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else if e = 2 then 0 else if e = 3 then 1 else if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else if e = 7 then 5 else ARB |>
End
(* aux for 3.35-c2: context, match and comatch of S =setFlag=> A at p1 *)
Definition c2_D1_def:
  c2_D1 = <| V := {0n; 1n; 2n; 3n}; E := {2n; 3n; 4n; 5n};
    s := \e. if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 2 else if e = 5 then 2 else ARB;
    t := \e. if e = 2 then 1 else if e = 3 then 1 else if e = 4 then 0 else if e = 5 then 3 else ARB |>
End
Definition c2_tD1_def:
  c2_tD1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else ARB;
    fE := \e. if e = 2 then 0 else if e = 3 then 1 else if e = 4 then 6 else if e = 5 then 7 else ARB |>
End
Definition c2_k1_def:
  c2_k1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 3 else ARB;
    fE := \e. ARB |>
End
Definition c2_f1_def:
  c2_f1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else ARB |>
End
Definition c2_g1_def:
  c2_g1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 3 else ARB;
    fE := \e. if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else if e = 5 then 5 else ARB |>
End
Definition c2_m1_def:
  c2_m1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End
Definition c2_n1_def:
  c2_n1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 4 else if v = 2 then 3 else ARB;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 6 else if e = 3 then 7 else ARB |>
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_LV:
  spo sf_K.V sf_L.V c2_D1.V sf_l.fV c2_k1.fV sf_S.V c2_f1.fV c2_m1.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[sf_S_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m1_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D1_def, c2_f1_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_LE:
  spo sf_K.E sf_L.E c2_D1.E sf_l.fE c2_k1.fE sf_S.E c2_f1.fE c2_m1.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[sf_S_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, c2_m1_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D1_def, c2_f1_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_RV:
  spo sf_K.V sf_R.V c2_D1.V sf_r.fV c2_k1.fV c2_A.V c2_g1.fV c2_n1.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n1_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D1_def, c2_g1_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_RE:
  spo sf_K.E sf_R.E c2_D1.E sf_r.fE c2_k1.fE c2_A.E c2_g1.fE c2_n1.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[c2_A_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, c2_n1_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[c2_D1_def, c2_g1_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_wf:
  wf_graph sf_S /\ wf_graph c2_D1 /\ wf_graph c2_A
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_G:
  is_gmor sf_K sf_L sf_l /\ is_gmor sf_L sf_S c2_m1 /\ is_gmor c2_D1 sf_S c2_f1 /\
  is_gmor sf_K sf_R sf_r /\ is_gmor sf_R c2_A c2_n1 /\ is_gmor c2_D1 c2_A c2_g1 /\
  is_gmor sf_K c2_D1 c2_k1
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_T1:
  is_typed_graph ME_TG sf_S sf_tS /\ is_typed_graph ME_TG c2_D1 c2_tD1 /\
  is_typed_graph ME_TG c2_A c2_tA
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_T2_0:
  is_typed_gmor ME_TG sf_K sf_tK c2_D1 c2_tD1 c2_k1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_T2_1:
  is_typed_gmor ME_TG sf_L sf_tL sf_S sf_tS c2_m1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_T2_2:
  is_typed_gmor ME_TG c2_D1 c2_tD1 sf_S sf_tS c2_f1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_T3_0:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_T3_1:
  is_typed_gmor ME_TG sf_R sf_tR c2_A c2_tA c2_n1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_T3_2:
  is_typed_gmor ME_TG c2_D1 c2_tD1 c2_A c2_tA c2_g1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_T2:
  is_typed_gmor ME_TG sf_K sf_tK c2_D1 c2_tD1 c2_k1 /\
  is_typed_gmor ME_TG sf_L sf_tL sf_S sf_tS c2_m1 /\
  is_typed_gmor ME_TG c2_D1 c2_tD1 sf_S sf_tS c2_f1
Proof
  metis_tac[fagt_3_35_c2_aux_s1_T2_0, fagt_3_35_c2_aux_s1_T2_1, fagt_3_35_c2_aux_s1_T2_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_T3:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\
  is_typed_gmor ME_TG sf_R sf_tR c2_A c2_tA c2_n1 /\
  is_typed_gmor ME_TG c2_D1 c2_tD1 c2_A c2_tA c2_g1
Proof
  metis_tac[fagt_3_35_c2_aux_s1_T3_0, fagt_3_35_c2_aux_s1_T3_1, fagt_3_35_c2_aux_s1_T3_2]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_gpoL:
  gpo sf_K sf_L c2_D1 sf_l c2_k1 sf_S c2_f1 c2_m1
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s1_LV, fagt_3_35_c2_aux_s1_LE, fagt_3_35_c2_aux_s1_wf, fagt_3_35_c2_aux_s1_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_gpoR:
  gpo sf_K sf_R c2_D1 sf_r c2_k1 c2_A c2_g1 c2_n1
Proof
  rw[gpo_def, fagt_3_35_c2_aux_s1_RV, fagt_3_35_c2_aux_s1_RE, fagt_3_35_c2_aux_s1_wf, fagt_3_35_c2_aux_s1_G]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_medL:
  gmed sf_L c2_D1 sf_S c2_f1 c2_m1 c2_tD1 sf_tL = sf_tS
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_l`, `c2_k1`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s1_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_medR:
  gmed sf_R c2_D1 c2_A c2_g1 c2_n1 c2_tD1 sf_tR = c2_tA
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_r`, `c2_k1`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c2_aux_s1_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_S_def, c2_D1_def, c2_A_def, c2_k1_def, c2_f1_def, c2_g1_def, c2_m1_def, c2_n1_def, sf_tK_def, sf_tL_def, sf_tR_def, sf_tS_def, c2_tD1_def, c2_tA_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_s1_tp:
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
Theorem fagt_3_35_c2_aux_s1_step:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
            sf_S sf_tS c2_m1 c2_D1 c2_tD1 c2_k1 c2_f1 c2_A c2_tA c2_n1 c2_g1
Proof
  assume_tac fagt_3_35_c2_aux_s1_T1 >> assume_tac fagt_3_35_c2_aux_s1_T2 >>
  assume_tac fagt_3_35_c2_aux_s1_T3 >> assume_tac fagt_3_35_c2_aux_s1_G >>
  assume_tac fagt_3_35_c2_aux_s1_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  strip_assume_tac fagt_3_35_c2_aux_s1_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s1_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s1_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s1_T2, fagt_3_35_c2_aux_s1_G, fagt_3_35_c2_aux_s1_tp, fagt_3_35_c2_aux_s1_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s1_T2, fagt_3_35_c2_aux_s1_T3, fagt_3_35_c2_aux_s1_G, fagt_3_35_c2_aux_s1_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_35_c2_aux_s1_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_35_c2_aux_s1_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_35_c2_aux_s1_T2, fagt_3_35_c2_aux_s1_G, fagt_3_35_c2_aux_s1_tp, fagt_3_35_c2_aux_s1_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_35_c2_aux_s1_T2, fagt_3_35_c2_aux_s1_T3, fagt_3_35_c2_aux_s1_G, fagt_3_35_c2_aux_s1_tp, fagt_2_6_mor_def])]))
QED
