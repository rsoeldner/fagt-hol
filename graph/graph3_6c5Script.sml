Theory graph3_6c5

Ancestors graph3_6c4 graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.6-c5: context graph D = G2 without check loop, f and its edges *)
Definition e5_D_def:
  e5_D = <| V := {0n; 1n; 2n; 3n}; E := {0n; 1n; 2n; 4n; 5n};
            s := sf_H.s; t := t1_H.t |>
End

(* aux for 3.6-c5: typing of G3 (same graph as G2, new node F2, crit loop) *)
Definition e5_tH_def:
  e5_tH = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else if v = 2 then 1 else
              if v = 3 then 2 else if v = 4 then 4 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else
              if e = 3 then 8 else if e = 4 then 6 else if e = 5 then 7 else
              if e = 6 then 10 else if e = 7 then 11 else ARB |>
End

Definition e5_tD_def:
  e5_tD = <| fV := \v. if v IN e5_D.V then e5_tH.fV v else ARB;
             fE := \e. if e IN e5_D.E then e5_tH.fE e else ARB |>
End

Definition e5_k_def:
  e5_k = <| fV := \v. if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 3 else ARB;
            fE := \e. if e = 6 then 4 else if e = 7 then 5 else ARB |>
End

Definition e5_f_def:
  e5_f = <| fV := \v. if v IN {0n;1n;2n;3n} then v else ARB;
            fE := \e. if e IN {0n;1n;2n;4n;5n} then e else ARB |>
End

Definition e5_g_def:
  e5_g = <| fV := \v. if v IN {0n;1n;2n;3n} then v else ARB;
            fE := \e. if e IN {0n;1n;2n;4n;5n} then e else ARB |>
End

Definition e5_m_def:
  e5_m = <| fV := \v. if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 3 else
                      if v = 3 then 4 else ARB;
            fE := \e. if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 4 else
                      if e = 7 then 5 else if e = 9 then 3 else ARB |>
End

Definition e5_n_def:
  e5_n = <| fV := \v. if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 3 else
                      if v = 4 then 4 else ARB;
            fE := \e. if e = 6 then 4 else if e = 7 then 5 else if e = 8 then 3 else
                      if e = 10 then 6 else if e = 11 then 7 else ARB |>
End

(* aux for 3.6-c5: induced typing of a pushout object is any compatible typing *)
Theorem fagt_3_6_c5_aux_medgen:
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

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_LV:
  spo en_K.V en_L.V e5_D.V en_l.fV e5_k.fV t1_H.V e5_f.fV e5_m.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[t1_H_def, sf_H_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `4` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `5` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `6` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `7` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `8` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `9` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `5` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `6` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `7` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `8` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `9` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `10` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `11` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC)])
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_LE:
  spo en_K.E en_L.E e5_D.E en_l.fE e5_k.fE t1_H.E e5_f.fE e5_m.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[t1_H_def, sf_H_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `4` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `5` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `6` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `7` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `8` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `9` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `5` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `6` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `7` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `8` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `9` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `10` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `11` >> simp[en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def] >> NO_TAC)])
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_RV:
  spo en_K.V en_R.V e5_D.V en_r.fV e5_k.fV t1_H.V e5_g.fV e5_n.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[t1_H_def, sf_H_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `4` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `5` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `6` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `7` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `8` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `9` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `5` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `6` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `7` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `8` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `9` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `10` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `11` >> simp[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> NO_TAC)])
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_RE:
  spo en_K.E en_R.E e5_D.E en_r.fE e5_k.fE t1_H.E e5_g.fE e5_n.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> gvs[en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[]))
  >- (rpt strip_tac >> fs[t1_H_def, sf_H_def] >> rpt BasicProvers.VAR_EQ_TAC >>
      FIRST (map (fn n => FIRST [(disj1_tac >> qexists_tac n >> simp[en_R_def, e5_n_def] >> NO_TAC),
                                 (disj2_tac >> qexists_tac n >> simp[e5_D_def, e5_g_def] >> NO_TAC)])
                 (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate(12, fn i => i)))))
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_wf:
  wf_graph e5_D
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, e5_D_def, t1_H_def, sf_H_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_G:
  is_gmor en_K en_L en_l /\ is_gmor en_L t1_H e5_m /\ is_gmor e5_D t1_H e5_f /\ is_gmor en_K en_R en_r /\ is_gmor en_R t1_H e5_n /\ is_gmor e5_D t1_H e5_g /\ is_gmor en_K e5_D e5_k
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, en_K_def, en_L_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, en_r_def, e5_k_def, e5_f_def, e5_g_def, e5_m_def, e5_n_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_T1:
  is_typed_graph ME_TG e5_D e5_tD /\ is_typed_graph ME_TG t1_H e5_tH
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, e5_D_def, t1_H_def, sf_H_def, e5_tD_def, e5_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_T2:
  is_typed_gmor ME_TG en_K en_tK e5_D e5_tD e5_k /\ is_typed_gmor ME_TG en_L en_tL t1_H t1_tH e5_m /\ is_typed_gmor ME_TG e5_D e5_tD t1_H t1_tH e5_f
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_tK_def, en_L_def, en_tL_def, e5_D_def, e5_tD_def, e5_tH_def, t1_H_def, t1_tH_def, sf_H_def, sf_tH_def, e5_k_def, e5_m_def, e5_f_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_T3:
  is_typed_gmor ME_TG en_K en_tK en_R en_tR en_r /\ is_typed_gmor ME_TG en_R en_tR t1_H e5_tH e5_n /\ is_typed_gmor ME_TG e5_D e5_tD t1_H e5_tH e5_g
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, en_K_def, en_tK_def, en_R_def, en_tR_def, e5_D_def, e5_tD_def, e5_tH_def, t1_H_def, sf_H_def, en_r_def, e5_n_def, e5_g_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_gpoL:
  gpo en_K en_L e5_D en_l e5_k t1_H e5_f e5_m
Proof
  rw[gpo_def, fagt_3_6_c5_aux_LV, fagt_3_6_c5_aux_LE, fagt_3_6_c4_aux_wf,
     fagt_3_6_c5_aux_G]
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_gpoR:
  gpo en_K en_R e5_D en_r e5_k t1_H e5_g e5_n
Proof
  rw[gpo_def, fagt_3_6_c5_aux_RV, fagt_3_6_c5_aux_RE, fagt_3_6_c4_aux_wf,
     fagt_3_6_c5_aux_G]
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_medL:
  gmed en_L e5_D t1_H e5_f e5_m e5_tD en_tL = t1_tH
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`en_K`, `en_l`, `e5_k`] >> conj_tac >-
    (gvs[gcompat_def, en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def, en_tL_def, e5_tD_def, e5_tH_def, t1_tH_def, sf_tH_def] >> rw[] >> gvs[]) >- simp[fagt_3_6_c5_aux_gpoL] >> NO_TAC) >>
  rpt strip_tac >> gvs[gcompat_def, en_K_def, en_L_def, e5_D_def, t1_H_def, sf_H_def, en_l_def, e5_k_def, e5_f_def, e5_m_def, en_tL_def, e5_tD_def, e5_tH_def, t1_tH_def, sf_tH_def] >> rw[] >> gvs[]
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_medR:
  gmed en_R e5_D t1_H e5_g e5_n e5_tD en_tR = e5_tH
Proof
  irule fagt_3_6_c5_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`en_K`, `en_r`, `e5_k`] >> conj_tac >-
    (gvs[gcompat_def, en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def, en_tR_def, e5_tD_def, e5_tH_def] >> rw[] >> gvs[]) >- simp[fagt_3_6_c5_aux_gpoR] >> NO_TAC) >>
  rpt strip_tac >> gvs[gcompat_def, en_K_def, en_R_def, e5_D_def, t1_H_def, sf_H_def, en_r_def, e5_k_def, e5_g_def, e5_n_def, en_tR_def, e5_tD_def, e5_tH_def] >> rw[] >> gvs[]
QED

(* aux for 3.6-c5 *)
Theorem fagt_3_6_c5_aux_wfTG:
  wf_graph ME_TG
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, ME_TG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* Claim 3.6-c5 p41 l1 | deps: Def 3.1, Def 3.2, Constr 3.6-u1, Claim 3.6-c4 | proof: own *)
Theorem fagt_3_6_c5:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r
            t1_H t1_tH e5_m e5_D e5_tD e5_k e5_f t1_H e5_tH e5_n e5_g
Proof
  assume_tac fagt_3_6_c5_aux_T1 >> assume_tac fagt_3_6_c5_aux_T2 >>
  assume_tac fagt_3_6_c5_aux_T3 >> assume_tac fagt_3_6_c5_aux_G >>
  assume_tac fagt_3_6_c5_aux_wf >> assume_tac fagt_3_6_c5_aux_wfTG >> assume_tac fagt_3_6_c4_aux_wf >>
  assume_tac fagt_3_6_c4_aux_T1 >>
  assume_tac fagt_3_6_u1_aux_enter_tprod >>
  `wf_graph en_K /\ wf_graph en_L /\ wf_graph en_R /\
   is_typed_gmor ME_TG en_K en_tK en_L en_tL en_l /\
   is_typed_gmor ME_TG en_K en_tK en_R en_tR en_r /\
   is_gmor en_K en_L en_l /\ is_gmor en_K en_R en_r` by
    fs[is_tprod_def, fagt_2_6_mor_def] >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (once_rewrite_tac [GSYM fagt_3_6_c5_aux_medL] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_6_c5_aux_gpoL] >>
      fs[fagt_2_6_mor_def, is_tprod_def])
  >- (once_rewrite_tac [GSYM fagt_3_6_c5_aux_medR] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_6_c5_aux_gpoR] >>
      fs[fagt_2_6_mor_def, is_tprod_def])
QED
