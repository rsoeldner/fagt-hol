Theory graph3_6c7

Ancestors graph3_6c6 graph3_6c5 graph3_6c4 graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.6-c7: context graph D = G4 without the F2 node, its edges and p2's two loops *)
Definition e7_D_def:
  e7_D = <| V := {0n; 1n; 2n; 3n; 5n}; E := {0n; 1n; 4n; 5n; 8n; 9n};
            s := e6_H.s; t := e6_H.t |>
End

(* aux for 3.6-c7: G5 = D plus the new non-active and start loops at p2 *)
Definition e7_H_def:
  e7_H = <| V := {0n; 1n; 2n; 3n; 5n}; E := {0n; 1n; 2n; 3n; 4n; 5n; 8n; 9n};
            s := e6_H.s; t := e6_H.t |>
End

Definition e7_tH_def:
  e7_tH = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else
              if v = 3 then 2 else if v = 5 then 3 else ARB ;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else if e = 2 then 0 else
              if e = 3 then 1 else if e = 4 then 6 else if e = 5 then 7 else
              if e = 8 then 4 else if e = 9 then 5 else ARB |>
End

Definition e7_tD_def:
  e7_tD = <| fV := \v. if v IN e7_D.V then e7_tH.fV v else ARB;
             fE := \e. if e IN e7_D.E then e7_tH.fE e else ARB |>
End

Definition e7_k_def:
  e7_k = <| fV := \v. if v = 0 then 1 else if v = 2 then 3 else ARB;
            fE := \e. ARB |>
End

Definition e7_f_def:
  e7_f = <| fV := \v. if v IN {0n;1n;2n;3n;5n} then v else ARB;
            fE := \e. if e IN {0n;1n;4n;5n;8n;9n} then e else ARB |>
End

Definition e7_g_def:
  e7_g = <| fV := \v. if v IN {0n;1n;2n;3n;5n} then v else ARB;
            fE := \e. if e IN {0n;1n;4n;5n;8n;9n} then e else ARB |>
End

Definition e7_m_def:
  e7_m = <| fV := \v. if v = 0 then 1 else if v = 2 then 3 else if v = 4 then 4 else ARB;
            fE := \e. if e = 2 then 2 else if e = 8 then 3 else if e = 10 then 6 else
                      if e = 11 then 7 else ARB |>
End

Definition e7_n_def:
  e7_n = <| fV := \v. if v = 0 then 1 else if v = 2 then 3 else ARB;
            fE := \e. if e = 0 then 2 else if e = 1 then 3 else ARB |>
End

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_LV:
  spo ex_K.V ex_L.V e7_D.V ex_l.fV e7_k.fV e6_H.V e7_f.fV e7_m.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[e6_H_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_L_def, e7_m_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[e7_D_def, e7_f_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_LE:
  spo ex_K.E ex_L.E e7_D.E ex_l.fE e7_k.fE e6_H.E e7_f.fE e7_m.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[e6_H_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_L_def, e7_m_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[e7_D_def, e7_f_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_RV:
  spo ex_K.V ex_R.V e7_D.V ex_r.fV e7_k.fV e7_H.V e7_g.fV e7_n.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[e7_H_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_R_def, e7_n_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[e7_D_def, e7_g_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_RE:
  spo ex_K.E ex_R.E e7_D.E ex_r.fE e7_k.fE e7_H.E e7_g.fE e7_n.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[e7_H_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[ex_R_def, e7_n_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[e7_D_def, e7_g_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_wf:
  wf_graph e7_D /\ wf_graph e7_H
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_G:
  is_gmor (ex_K : (num,num) graph) ex_L ex_l /\ is_gmor ex_L e6_H e7_m /\ is_gmor e7_D e6_H e7_f /\ is_gmor ex_K ex_R ex_r /\ is_gmor ex_R e7_H e7_n /\ is_gmor e7_D e7_H e7_g /\ is_gmor ex_K e7_D e7_k
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, ex_K_def, ex_L_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, ex_r_def, e7_k_def, e7_f_def, e7_g_def, e7_m_def, e7_n_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_T1:
  is_typed_graph ME_TG e7_D e7_tD /\ is_typed_graph ME_TG e7_H e7_tH
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, e7_tD_def, e7_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_T2_0:
  is_typed_gmor ME_TG ex_K ex_tK e7_D e7_tD e7_k
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_tK_def, ex_L_def, ex_tL_def, e7_D_def, e7_tD_def, e7_tH_def, e6_tH_def, e6_H_def, t1_H_def, sf_H_def, e7_k_def, e7_m_def, e7_f_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_T2_1:
  is_typed_gmor ME_TG ex_L ex_tL e6_H e6_tH e7_m
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_tK_def, ex_L_def, ex_tL_def, e7_D_def, e7_tD_def, e7_tH_def, e6_tH_def, e6_H_def, t1_H_def, sf_H_def, e7_k_def, e7_m_def, e7_f_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_T2_2:
  is_typed_gmor ME_TG e7_D e7_tD e6_H e6_tH e7_f
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_tK_def, ex_L_def, ex_tL_def, e7_D_def, e7_tD_def, e7_tH_def, e6_tH_def, e6_H_def, t1_H_def, sf_H_def, e7_k_def, e7_m_def, e7_f_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_T2:
  is_typed_gmor ME_TG ex_K ex_tK e7_D e7_tD e7_k /\ is_typed_gmor ME_TG ex_L ex_tL e6_H e6_tH e7_m /\ is_typed_gmor ME_TG e7_D e7_tD e6_H e6_tH e7_f
Proof
  metis_tac[fagt_3_6_c7_aux_T2_0, fagt_3_6_c7_aux_T2_1, fagt_3_6_c7_aux_T2_2]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_T3_0:
  is_typed_gmor ME_TG ex_K ex_tK ex_R ex_tR ex_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_tK_def, ex_R_def, ex_tR_def, e7_D_def, e7_tD_def, e7_tH_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_n_def, e7_g_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_T3_1:
  is_typed_gmor ME_TG ex_R ex_tR e7_H e7_tH e7_n
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_tK_def, ex_R_def, ex_tR_def, e7_D_def, e7_tD_def, e7_tH_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_n_def, e7_g_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_T3_2:
  is_typed_gmor ME_TG e7_D e7_tD e7_H e7_tH e7_g
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, ex_K_def, ex_tK_def, ex_R_def, ex_tR_def, e7_D_def, e7_tD_def, e7_tH_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_n_def, e7_g_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_T3:
  is_typed_gmor ME_TG ex_K ex_tK ex_R ex_tR ex_r /\ is_typed_gmor ME_TG ex_R ex_tR e7_H e7_tH e7_n /\ is_typed_gmor ME_TG e7_D e7_tD e7_H e7_tH e7_g
Proof
  metis_tac[fagt_3_6_c7_aux_T3_0, fagt_3_6_c7_aux_T3_1, fagt_3_6_c7_aux_T3_2]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_gpoL:
  gpo ex_K ex_L e7_D ex_l e7_k e6_H e7_f e7_m
Proof
  rw[gpo_def, fagt_3_6_c7_aux_LV, fagt_3_6_c7_aux_LE, fagt_3_6_c6_aux_wf,
     fagt_3_6_c7_aux_G]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_gpoR:
  gpo ex_K ex_R e7_D ex_r e7_k e7_H e7_g e7_n
Proof
  rw[gpo_def, fagt_3_6_c7_aux_RV, fagt_3_6_c7_aux_RE, fagt_3_6_c7_aux_wf,
     fagt_3_6_c7_aux_G]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_medL:
  gmed ex_L e7_D e6_H e7_f e7_m e7_tD ex_tL = e6_tH
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`ex_K`, `ex_l`, `e7_k`] >> conj_tac >-
    (gvs[gcompat_def, ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def, ex_tL_def, e7_tD_def, e7_tH_def, e6_tH_def] >> rw[] >> gvs[]) >- simp[fagt_3_6_c7_aux_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[e7_H_def, e7_tH_def, e7_n_def, ex_R_def, ex_tR_def, e7_g_def, ex_K_def, ex_L_def, e7_D_def, e6_H_def, t1_H_def, sf_H_def, ex_l_def, e7_k_def, e7_f_def, e7_m_def, ex_tL_def, e7_tD_def, e7_tH_def, e6_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_medR:
  gmed ex_R e7_D e7_H e7_g e7_n e7_tD ex_tR = e7_tH
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`ex_K`, `ex_r`, `e7_k`] >> conj_tac >-
    (gvs[gcompat_def, ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def, ex_tR_def, e7_tD_def, e7_tH_def] >> rw[] >> gvs[]) >- simp[fagt_3_6_c7_aux_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[e7_H_def, e7_tH_def, e7_n_def, ex_R_def, ex_tR_def, e7_g_def, ex_K_def, ex_R_def, e7_D_def, e7_H_def, e6_H_def, t1_H_def, sf_H_def, ex_r_def, e7_k_def, e7_g_def, e7_n_def, ex_tR_def, e7_tD_def, e7_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c7 *)
Theorem fagt_3_6_c7_aux_tp:
  wf_graph (ex_K : (num,num) graph) /\ wf_graph (ex_L : (num,num) graph) /\ wf_graph (ex_R : (num,num) graph) /\
  is_typed_gmor ME_TG (ex_K : (num,num) graph) (ex_tK : (num,num,num,num) gmor) (ex_L : (num,num) graph) ex_tL ex_l /\
  is_typed_gmor ME_TG (ex_K : (num,num) graph) (ex_tK : (num,num,num,num) gmor) (ex_R : (num,num) graph) ex_tR ex_r /\
  is_gmor (ex_K : (num,num) graph) (ex_L : (num,num) graph) ex_l /\ is_gmor (ex_K : (num,num) graph) (ex_R : (num,num) graph) ex_r
Proof
  mp_tac fagt_3_6_u1_aux_exit_tprod >>
  REWRITE_TAC[is_tprod_def, fagt_2_6_mor_def] >>
  strip_tac >> rpt conj_tac >> FIRST [metis_tac[], (simp[] >> NO_TAC), (gvs[] >> NO_TAC)]
QED

(* Claim 3.6-c7 p41 l1 | deps: Def 3.1, Def 3.2, Constr 3.6-u1, Claim 3.6-c6 | proof: own *)
Theorem fagt_3_6_c7:
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r
            e6_H e6_tH e7_m e7_D e7_tD e7_k e7_f e7_H e7_tH e7_n e7_g
Proof
  assume_tac fagt_3_6_c7_aux_T1 >> assume_tac fagt_3_6_c7_aux_T2 >>
  assume_tac fagt_3_6_c7_aux_T3 >> assume_tac fagt_3_6_c7_aux_G >>
  assume_tac fagt_3_6_c7_aux_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_c6_aux_wf >>
  assume_tac fagt_3_6_u1_aux_exit_tprod >>
  strip_assume_tac fagt_3_6_c7_aux_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_6_c7_aux_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_6_c7_aux_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_6_c7_aux_T2, fagt_3_6_c7_aux_G, fagt_3_6_c7_aux_tp, fagt_3_6_c7_aux_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_6_c7_aux_T2, fagt_3_6_c7_aux_T3, fagt_3_6_c7_aux_G, fagt_3_6_c7_aux_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_6_c7_aux_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_6_c7_aux_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_6_c7_aux_T2, fagt_3_6_c7_aux_G, fagt_3_6_c7_aux_tp, fagt_3_6_c7_aux_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_6_c7_aux_T2, fagt_3_6_c7_aux_T3, fagt_3_6_c7_aux_G, fagt_3_6_c7_aux_tp, fagt_2_6_mor_def])]))
QED
