Theory graph3_6c4

Ancestors graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.6-c4: context graph D = G1 without the edges 3 and 4 *)
Definition t1_D_def:
  t1_D = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 1n; 2n; 5n; 6n; 7n};
            s := sf_H.s; t := sf_H.t |>
End

(* aux for 3.6-c4: G2 = G1 with t -> p1 replaced by t -> p2, setTurn loop replaced *)
Definition t1_H_def:
  t1_H = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n};
            s := sf_H.s; t := \e. if e = 4 then 1 else sf_H.t e |>
End

Definition t1_tH_def:
  t1_tH = <|
    fV := sf_tH.fV ;
    fE := \e. if e = 3 then 9 else if e = 4 then 6 else sf_tH.fE e |>
End

Definition t1_tD_def:
  t1_tD = <| fV := \v. if v IN t1_D.V then sf_tH.fV v else ARB;
             fE := \e. if e IN t1_D.E then sf_tH.fE e else ARB |>
End

Definition t1_k_def:
  t1_k = <| fV := \v. if v IN st1_K.V then v else ARB;
            fE := \e. if e = 0 then 0 else if e = 3 then 5 else ARB |>
End

Definition t1_f_def:
  t1_f = <| fV := \v. if v IN {0n;1n;2n;3n;4n} then v else ARB;
            fE := \e. if e IN {0n;1n;2n;5n;6n;7n} then e else ARB |>
End

Definition t1_g_def:
  t1_g = <| fV := \v. if v IN {0n;1n;2n;3n;4n} then v else ARB;
            fE := \e. if e IN {0n;1n;2n;5n;6n;7n} then e else ARB |>
End

Definition t1_m_def:
  t1_m = <| fV := \v. if v IN {0n;1n;2n;3n} then v else ARB;
            fE := \e. if e = 0 then 0 else if e = 1 then 3 else
                      if e = 2 then 4 else if e = 3 then 5 else ARB |>
End

Definition t1_n_def:
  t1_n = <| fV := \v. if v IN {0n;1n;2n;3n} then v else ARB;
            fE := \e. if e = 0 then 0 else if e = 1 then 3 else
                      if e = 2 then 4 else if e = 3 then 5 else ARB |>
End

(* aux for 3.6-c4: induced typing of a pushout object is any compatible typing *)
Theorem fagt_3_6_c4_aux_medgen:
  gpo A B C f g D f' g' /\ gcompat A f g h k /\
  (!b. b IN B.V ==> tX.fV (g'.fV b) = h.fV b) /\
  (!c. c IN C.V ==> tX.fV (f'.fV c) = k.fV c) /\
  (!b. b IN B.E ==> tX.fE (g'.fE b) = h.fE b) /\
  (!c. c IN C.E ==> tX.fE (f'.fE c) = k.fE c) /\
  (!d. d NOTIN D.V ==> tX.fV d = ARB) /\
  (!d. d NOTIN D.E ==> tX.fE d = ARB) ==>
  gmed B C D f' g' k h = tX
Proof
  strip_tac >>
  qpat_assum `gpo _ _ _ _ _ _ _ _` (fn g =>
    qpat_assum `gcompat _ _ _ _ _` (fn c =>
      strip_assume_tac (MATCH_MP gmed_gens (CONJ g c)))) >>
  simp[gmor_component_equality, FUN_EQ_THM] >> conj_tac >> gen_tac
  >- (Cases_on `x IN D.V`
      >- (`(?b. b IN B.V /\ g'.fV b = x) \/ (?c. c IN C.V /\ f'.fV c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >> metis_tac[])
      >- metis_tac[gmed_arb])
  >- (Cases_on `x IN D.E`
      >- (`(?b. b IN B.E /\ g'.fE b = x) \/ (?c. c IN C.E /\ f'.fE c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >> metis_tac[])
      >- metis_tac[gmed_arb])
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_LV:
  spo st1_K.V st1_L.V t1_D.V st1_l.fV t1_k.fV sf_H.V t1_f.fV t1_m.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC)])
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_RV:
  spo st1_K.V st1_R.V t1_D.V st1_r.fV t1_k.fV t1_H.V t1_g.fV t1_n.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC)])
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_LE:
  spo st1_K.E st1_L.E t1_D.E st1_l.fE t1_k.fE sf_H.E t1_f.fE t1_m.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> gvs[st1_K_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[st1_K_def, st1_L_def, t1_D_def, sf_H_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `5` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `6` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `7` >> simp[st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def] >> NO_TAC)])
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_RE:
  spo st1_K.E st1_R.E t1_D.E st1_r.fE t1_k.fE t1_H.E t1_g.fE t1_n.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> gvs[st1_K_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `5` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `6` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `7` >> simp[st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def] >> NO_TAC)])
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_wf:
  wf_graph t1_D /\ wf_graph t1_H
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, t1_D_def, t1_H_def, sf_H_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_G1:
  is_gmor st1_K t1_D t1_k /\ is_gmor st1_L sf_H t1_m /\ is_gmor t1_D sf_H t1_f
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, st1_K_def, st1_L_def,
    t1_D_def, sf_H_def, t1_k_def, t1_m_def, t1_f_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_G2:
  is_gmor st1_K st1_R st1_r /\ is_gmor st1_R t1_H t1_n /\ is_gmor t1_D t1_H t1_g
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, st1_K_def, st1_R_def,
    t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_n_def, t1_g_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_T1:
  is_typed_graph ME_TG t1_D t1_tD /\ is_typed_graph ME_TG t1_H t1_tH /\
  is_typed_graph ME_TG sf_H sf_tH
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def,
    t1_D_def, t1_H_def, sf_H_def, t1_tD_def, t1_tH_def, sf_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_T2:
  is_typed_gmor ME_TG st1_K st1_tK t1_D t1_tD t1_k /\
  is_typed_gmor ME_TG st1_L st1_tL sf_H sf_tH t1_m /\
  is_typed_gmor ME_TG t1_D t1_tD sf_H sf_tH t1_f
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, st1_K_def, st1_tK_def, st1_L_def, st1_tL_def, t1_D_def,
    t1_tD_def, sf_H_def, sf_tH_def, t1_k_def, t1_m_def, t1_f_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_T3:
  is_typed_gmor ME_TG st1_K st1_tK st1_R st1_tR st1_r /\
  is_typed_gmor ME_TG st1_R st1_tR t1_H t1_tH t1_n /\
  is_typed_gmor ME_TG t1_D t1_tD t1_H t1_tH t1_g
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, st1_K_def, st1_tK_def, st1_R_def, st1_tR_def, t1_D_def,
    t1_tD_def, t1_H_def, t1_tH_def, sf_H_def, sf_tH_def, st1_r_def, t1_n_def,
    t1_g_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_gpoL:
  gpo st1_K st1_L t1_D st1_l t1_k sf_H t1_f t1_m
Proof
  rw[gpo_def, fagt_3_6_c4_aux_LV, fagt_3_6_c4_aux_LE, fagt_3_6_c4_aux_G1,
     fagt_3_6_c3_aux_Ga]
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_gpoR:
  gpo st1_K st1_R t1_D st1_r t1_k t1_H t1_g t1_n
Proof
  rw[gpo_def, fagt_3_6_c4_aux_RV, fagt_3_6_c4_aux_RE, fagt_3_6_c4_aux_G2,
     fagt_3_6_c4_aux_wf]
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_medL:
  gmed st1_L t1_D sf_H t1_f t1_m t1_tD st1_tL = sf_tH
Proof
  irule fagt_3_6_c4_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`st1_K`, `st1_l`, `t1_k`] >> conj_tac >-
    (gvs[gcompat_def, st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def, t1_k_def, t1_f_def, t1_m_def, st1_tL_def, t1_tD_def, sf_tH_def] >> rw[] >> gvs[]) >- simp[fagt_3_6_c4_aux_gpoL] >> NO_TAC) >>
  rpt strip_tac >>
  gvs[gcompat_def, st1_K_def, st1_L_def, t1_D_def, sf_H_def, st1_l_def,
      t1_k_def, t1_f_def, t1_m_def, st1_tL_def, t1_tD_def, sf_tH_def] >>
  rw[] >> gvs[]
QED

(* aux for 3.6-c4 *)
Theorem fagt_3_6_c4_aux_medR:
  gmed st1_R t1_D t1_H t1_g t1_n t1_tD st1_tR = t1_tH
Proof
  irule fagt_3_6_c4_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`st1_K`, `st1_r`, `t1_k`] >> conj_tac >-
    (gvs[gcompat_def, st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def, st1_r_def, t1_k_def, t1_g_def, t1_n_def, st1_tR_def, t1_tD_def, t1_tH_def, sf_tH_def] >> rw[] >> gvs[]) >- simp[fagt_3_6_c4_aux_gpoR] >> NO_TAC) >>
  rpt strip_tac >>
  gvs[gcompat_def, st1_K_def, st1_R_def, t1_D_def, t1_H_def, sf_H_def,
      st1_r_def, t1_k_def, t1_g_def, t1_n_def, st1_tR_def, t1_tD_def,
      t1_tH_def, sf_tH_def] >>
  rw[] >> gvs[]
QED

(* Claim 3.6-c4 p41 l1 | deps: Def 3.1, Def 3.2, Constr 3.6-u1, Claim 3.6-c3 | proof: own *)
Theorem fagt_3_6_c4:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
            sf_H sf_tH t1_m t1_D t1_tD t1_k t1_f t1_H t1_tH t1_n t1_g
Proof
  assume_tac fagt_3_6_c4_aux_T1 >> assume_tac fagt_3_6_c4_aux_T2 >>
  assume_tac fagt_3_6_c4_aux_T3 >> assume_tac fagt_3_6_c4_aux_G1 >>
  assume_tac fagt_3_6_c4_aux_G2 >> assume_tac fagt_3_6_c4_aux_wf >>
  assume_tac fagt_3_6_c3_aux_Ga >> assume_tac fagt_3_6_c3_aux_wf >>
  assume_tac fagt_3_6_u1_aux_setTurn1_tprod >>
  `wf_graph st1_K /\ wf_graph st1_L /\ wf_graph st1_R /\
   is_typed_gmor ME_TG st1_K st1_tK st1_L st1_tL st1_l /\
   is_typed_gmor ME_TG st1_K st1_tK st1_R st1_tR st1_r /\
   is_gmor st1_K st1_L st1_l /\ is_gmor st1_K st1_R st1_r` by
    fs[is_tprod_def, fagt_2_6_mor_def] >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_6_c4_aux_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_6_c4_aux_gpoL] >>
      fs[fagt_2_6_mor_def, is_tprod_def])
  >- (once_rewrite_tac [GSYM fagt_3_6_c4_aux_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_6_c4_aux_gpoR] >>
      fs[fagt_2_6_mor_def, is_tprod_def])
QED
