Theory graph3_6c6

Ancestors graph3_6c5 graph3_6c4 graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.6-c6: context graph D = G3 without the two loops at p1 *)
Definition e6_D_def:
  e6_D = <| V := {0n; 1n; 2n; 3n; 4n}; E := {2n; 3n; 4n; 5n; 6n; 7n};
            s := t1_H.s; t := t1_H.t |>
End

(* aux for 3.6-c6: G4 = D plus new loops at p1, new node f' (5) and edges p1 -> f' -> r *)
Definition e6_H_def:
  e6_H = <| V := {0n; 1n; 2n; 3n; 4n; 5n}; E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n; 8n; 9n};
            s := (\e. if e = 8 then 0 else if e = 9 then 5 else t1_H.s e);
            t := (\e. if e = 8 then 5 else if e = 9 then 3 else t1_H.t e) |>
End

Definition e6_tH_def:
  e6_tH = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else
              if v = 3 then 2 else if v = 4 then 4 else if v = 5 then 3 else ARB ;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else if e = 2 then 2 else
              if e = 3 then 8 else if e = 4 then 6 else if e = 5 then 7 else
              if e = 6 then 10 else if e = 7 then 11 else if e = 8 then 4 else
              if e = 9 then 5 else ARB |>
End

Definition e6_tD_def:
  e6_tD = <| fV := \v. if v IN e6_D.V then e5_tH.fV v else ARB;
             fE := \e. if e IN e6_D.E then e5_tH.fE e else ARB |>
End

Definition e6_k_def:
  e6_k = <| fV := \v. if v = 0 then 0 else if v = 1 then 3 else ARB;
            fE := \e. ARB |>
End

Definition e6_f_def:
  e6_f = <| fV := \v. if v IN {0n;1n;2n;3n;4n} then v else ARB;
            fE := \e. if e IN {2n;3n;4n;5n;6n;7n} then e else ARB |>
End

Definition e6_g_def:
  e6_g = <| fV := \v. if v IN {0n;1n;2n;3n;4n} then v else ARB;
            fE := \e. if e IN {2n;3n;4n;5n;6n;7n} then e else ARB |>
End

Definition e6_m_def:
  e6_m = <| fV := \v. if v = 0 then 0 else if v = 1 then 3 else ARB;
            fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End

Definition e6_n_def:
  e6_n = <| fV := \v. if v = 0 then 0 else if v = 1 then 5 else if v = 2 then 3 else ARB;
            fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 8 else
                      if e = 3 then 9 else ARB |>
End

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_LV:
  spo sf_K.V sf_L.V e6_D.V sf_l.fV e6_k.fV t1_H.V e6_f.fV e6_m.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[t1_H_def, sf_H_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, e6_m_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[e6_D_def, e6_f_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_LE:
  spo sf_K.E sf_L.E e6_D.E sf_l.fE e6_k.fE t1_H.E e6_f.fE e6_m.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[t1_H_def, sf_H_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_L_def, e6_m_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[e6_D_def, e6_f_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_RV:
  spo sf_K.V sf_R.V e6_D.V sf_r.fV e6_k.fV e6_H.V e6_g.fV e6_n.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[e6_H_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, e6_n_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[e6_D_def, e6_g_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_RE:
  spo sf_K.E sf_R.E e6_D.E sf_r.fE e6_k.fE e6_H.E e6_g.fE e6_n.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[e6_H_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[sf_R_def, e6_n_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[e6_D_def, e6_g_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_wf:
  wf_graph e6_D /\ wf_graph e6_H
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_G:
  is_gmor (sf_K : (num,num) graph) sf_L sf_l /\ is_gmor sf_L t1_H e6_m /\ is_gmor e6_D t1_H e6_f /\ is_gmor sf_K sf_R sf_r /\ is_gmor sf_R e6_H e6_n /\ is_gmor e6_D e6_H e6_g /\ is_gmor sf_K e6_D e6_k
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_L_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_l_def, sf_r_def, e6_k_def, e6_f_def, e6_g_def, e6_m_def, e6_n_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_T1:
  is_typed_graph ME_TG e6_D e6_tD /\ is_typed_graph ME_TG e6_H e6_tH
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, e6_tD_def, e6_tH_def, e5_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_T2:
  is_typed_gmor ME_TG sf_K sf_tK e6_D e6_tD e6_k /\ is_typed_gmor ME_TG sf_L sf_tL t1_H e5_tH e6_m /\ is_typed_gmor ME_TG e6_D e6_tD t1_H e5_tH e6_f
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_tK_def, sf_L_def, sf_tL_def, e6_D_def, e6_tD_def, e5_tH_def, t1_H_def, sf_H_def, e6_k_def, e6_m_def, e6_f_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_T3:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\ is_typed_gmor ME_TG sf_R sf_tR e6_H e6_tH e6_n /\ is_typed_gmor ME_TG e6_D e6_tD e6_H e6_tH e6_g
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_tK_def, sf_R_def, sf_tR_def, e6_D_def, e6_tD_def, e6_tH_def, e5_tH_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_n_def, e6_g_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_gpoL:
  gpo sf_K sf_L e6_D sf_l e6_k t1_H e6_f e6_m
Proof
  rw[gpo_def, fagt_3_6_c6_aux_LV, fagt_3_6_c6_aux_LE, fagt_3_6_c4_aux_wf,
     fagt_3_6_c6_aux_G]
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_gpoR:
  gpo sf_K sf_R e6_D sf_r e6_k e6_H e6_g e6_n
Proof
  rw[gpo_def, fagt_3_6_c6_aux_RV, fagt_3_6_c6_aux_RE, fagt_3_6_c6_aux_wf,
     fagt_3_6_c6_aux_G]
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_medL:
  gmed sf_L e6_D t1_H e6_f e6_m e6_tD sf_tL = e5_tH
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_l`, `e6_k`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def, sf_tL_def, e6_tD_def, e5_tH_def] >> rw[] >> gvs[]) >- simp[fagt_3_6_c6_aux_gpoL] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[e6_H_def, e6_tH_def, e6_n_def, sf_R_def, sf_tR_def, e6_g_def, sf_K_def, sf_L_def, e6_D_def, t1_H_def, sf_H_def, sf_l_def, e6_k_def, e6_f_def, e6_m_def, sf_tL_def, e6_tD_def, e5_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_medR:
  gmed sf_R e6_D e6_H e6_g e6_n e6_tD sf_tR = e6_tH
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_r`, `e6_k`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def, sf_tR_def, e6_tD_def, e6_tH_def, e5_tH_def] >> rw[] >> gvs[]) >- simp[fagt_3_6_c6_aux_gpoR] >> NO_TAC) >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> PURE_REWRITE_TAC[e6_H_def, e6_tH_def, e6_n_def, sf_R_def, sf_tR_def, e6_g_def, sf_K_def, sf_R_def, e6_D_def, e6_H_def, t1_H_def, sf_H_def, sf_r_def, e6_k_def, e6_g_def, e6_n_def, sf_tR_def, e6_tD_def, e6_tH_def, e5_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_wfK:
  wf_graph (sf_K : (num,num) graph)
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_K_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY]
QED

(* aux for 3.6-c6 *)
Theorem fagt_3_6_c6_aux_tp:
  wf_graph (sf_K : (num,num) graph) /\ wf_graph (sf_L : (num,num) graph) /\ wf_graph (sf_R : (num,num) graph) /\
  is_typed_gmor ME_TG (sf_K : (num,num) graph) (sf_tK : (num,num,num,num) gmor) (sf_L : (num,num) graph) sf_tL sf_l /\
  is_typed_gmor ME_TG (sf_K : (num,num) graph) (sf_tK : (num,num,num,num) gmor) (sf_R : (num,num) graph) sf_tR sf_r /\
  is_gmor (sf_K : (num,num) graph) (sf_L : (num,num) graph) sf_l /\ is_gmor (sf_K : (num,num) graph) (sf_R : (num,num) graph) sf_r
Proof
  mp_tac fagt_3_6_u1_aux_setFlag_tprod >>
  REWRITE_TAC[is_tprod_def, fagt_2_6_mor_def] >>
  strip_tac >> rpt conj_tac >> FIRST [metis_tac[], (simp[] >> NO_TAC), (gvs[] >> NO_TAC)]
QED

(* Claim 3.6-c6 p41 l1 | deps: Def 3.1, Def 3.2, Constr 3.6-u1, Claim 3.6-c5 | proof: own *)
Theorem fagt_3_6_c6:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
            t1_H e5_tH e6_m e6_D e6_tD e6_k e6_f e6_H e6_tH e6_n e6_g
Proof
  assume_tac fagt_3_6_c6_aux_T1 >> assume_tac fagt_3_6_c6_aux_T2 >>
  assume_tac fagt_3_6_c6_aux_T3 >> assume_tac fagt_3_6_c6_aux_G >>
  assume_tac fagt_3_6_c6_aux_wf >> assume_tac fagt_3_6_c5_aux_wfTG >>
  assume_tac fagt_3_6_c4_aux_wf >> assume_tac fagt_3_6_c5_aux_T1 >>
  assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  strip_assume_tac fagt_3_6_c6_aux_tp >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_6_c6_aux_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_6_c6_aux_gpoL] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_6_c6_aux_T2, fagt_3_6_c6_aux_G, fagt_3_6_c6_aux_tp, fagt_3_6_c6_aux_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_6_c6_aux_T2, fagt_3_6_c6_aux_T3, fagt_3_6_c6_aux_G, fagt_3_6_c6_aux_tp, fagt_2_6_mor_def])]))
  >- (once_rewrite_tac [GSYM fagt_3_6_c6_aux_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_6_c6_aux_gpoR] >>
      (FIRST [(fs[fagt_2_6_mor_def, is_tprod_def] >> NO_TAC), (simp[fagt_2_6_mor_def, fagt_3_6_c6_aux_T2, fagt_3_6_c6_aux_G, fagt_3_6_c6_aux_tp, fagt_3_6_c6_aux_T3] >> NO_TAC), (rpt strip_tac >> fs[fagt_2_6_mor_def] >> metis_tac[fagt_3_6_c6_aux_T2, fagt_3_6_c6_aux_T3, fagt_3_6_c6_aux_G, fagt_3_6_c6_aux_tp, fagt_2_6_mor_def])]))
QED
