Theory graph3_35c4

Ancestors graph3_16u1 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.35-c4: G1 with pa=0, pb=1, t=2, r=3 *)
Definition c45_G_def:
  c45_G = <| V := {0n; 1n; 2n; 3n; 4n};
    E := {0n; 1n; 2n; 3n; 4n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 2 else if e = 4 then 2 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 0 else if e = 4 then 3 else ARB |>
End

Definition c45_tG_def:
  c45_tG = <| fV := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 2 else if e = 4 then 2 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 3 else if e = 3 then 6 else if e = 4 then 7 else ARB |>
End

(* aux for 3.35-c4: setFlag step, context D1 and result P1 *)
Definition c45_D1_def:
  c45_D1 = <| V := {0n; 1n; 2n; 3n; 4n};
    E := {2n; 3n; 4n};
    s := \e. if e = 2 then 1 else if e = 3 then 2 else if e = 4 then 2 else ARB ;
    t := \e. if e = 2 then 1 else if e = 3 then 0 else if e = 4 then 3 else ARB |>
End

Definition c45_tD1_def:
  c45_tD1 = <| fV := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 2 else if e = 4 then 2 else ARB ;
    fE := \e. if e = 2 then 3 else if e = 3 then 6 else if e = 4 then 7 else ARB |>
End

Definition c45_P1_def:
  c45_P1 = <| V := {0n; 1n; 2n; 3n; 4n; 5n};
    E := {2n; 3n; 4n; 5n; 6n; 7n; 8n};
    s := \e. if e = 2 then 1 else if e = 3 then 2 else if e = 4 then 2 else if e = 5 then 0 else if e = 6 then 0 else if e = 7 then 0 else if e = 8 then 5 else ARB ;
    t := \e. if e = 2 then 1 else if e = 3 then 0 else if e = 4 then 3 else if e = 5 then 0 else if e = 6 then 0 else if e = 7 then 5 else if e = 8 then 4 else ARB |>
End

Definition c45_tP1_def:
  c45_tP1 = <| fV := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 2 else if e = 4 then 2 else if e = 5 then 3 else ARB ;
    fE := \e. if e = 2 then 3 else if e = 3 then 6 else if e = 4 then 7 else if e = 5 then 2 else if e = 6 then 3 else if e = 7 then 4 else if e = 8 then 5 else ARB |>
End

Definition c45_o1_def:
  c45_o1 = <| fV := \e. if e = 0 then 0 else if e = 1 then 4 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End

Definition c45_k1_def:
  c45_k1 = <| fV := \e. if e = 0 then 0 else if e = 1 then 4 else ARB ;
    fE := \e. ARB |>
End

Definition c45_f1_def:
  c45_f1 = <| fV := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else ARB ;
    fE := \e. if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else ARB |>
End

Definition c45_n1_def:
  c45_n1 = <| fV := \e. if e = 0 then 0 else if e = 1 then 5 else if e = 2 then 4 else ARB ;
    fE := \e. if e = 0 then 5 else if e = 1 then 6 else if e = 2 then 7 else if e = 3 then 8 else ARB |>
End

Definition c45_g1_def:
  c45_g1 = <| fV := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else ARB ;
    fE := \e. if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else ARB |>
End

(* aux for 3.35-c4: setTurn1 step, context D2 and result P2 *)
Definition c45_D2_def:
  c45_D2 = <| V := {0n; 1n; 2n; 3n; 4n};
    E := {0n; 1n; 4n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 2 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 3 else ARB |>
End

Definition c45_tD2_def:
  c45_tD2 = <| fV := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 2 else if e = 4 then 2 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 7 else ARB |>
End

Definition c45_P2_def:
  c45_P2 = <| V := {0n; 1n; 2n; 3n; 4n};
    E := {0n; 1n; 4n; 5n; 6n};
    s := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 2 else if e = 5 then 1 else if e = 6 then 2 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 4 then 3 else if e = 5 then 1 else if e = 6 then 1 else ARB |>
End

Definition c45_tP2_def:
  c45_tP2 = <| fV := \e. if e = 0 then 0 else if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 2 else if e = 4 then 2 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 7 else if e = 5 then 9 else if e = 6 then 6 else ARB |>
End

Definition c45_o2_def:
  c45_o2 = <| fV := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else if e = 3 then 3 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 2 else if e = 2 then 3 else if e = 3 then 4 else ARB |>
End

Definition c45_k2_def:
  c45_k2 = <| fV := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else if e = 3 then 3 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 3 then 4 else ARB |>
End

Definition c45_f2_def:
  c45_f2 = <| fV := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 4 else ARB |>
End

Definition c45_n2_def:
  c45_n2 = <| fV := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else if e = 3 then 3 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 5 else if e = 2 then 6 else if e = 3 then 4 else ARB |>
End

Definition c45_g2_def:
  c45_g2 = <| fV := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else if e = 3 then 3 else if e = 4 then 4 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 4 then 4 else ARB |>
End

(* aux for 3.35-c4: induced typing of a pushout object is any compatible typing *)
Theorem fagt_3_35_c4_aux_medgen:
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

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_1LV:
  spo sf_K.V sf_L.V c45_D1.V sf_l.fV c45_k1.fV c45_G.V c45_f1.fV c45_o1.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> fs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC)])
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_1LE:
  spo sf_K.E sf_L.E c45_D1.E sf_l.fE c45_k1.fE c45_G.E c45_f1.fE c45_o1.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> gvs[sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> fs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def] >> NO_TAC)])
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_1RV:
  spo sf_K.V sf_R.V c45_D1.V sf_r.fV c45_k1.fV c45_P1.V c45_g1.fV c45_n1.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> fs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC)])
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_1RE:
  spo sf_K.E sf_R.E c45_D1.E sf_r.fE c45_k1.fE c45_P1.E c45_g1.fE c45_n1.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> gvs[sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> fs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def] >> NO_TAC)])
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_2LV:
  spo st1_K.V st1_L.V c45_D2.V st1_l.fV c45_k2.fV c45_G.V c45_f2.fV c45_o2.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> fs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC)])
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_2LE:
  spo st1_K.E st1_L.E c45_D2.E st1_l.fE c45_k2.fE c45_G.E c45_f2.fE c45_o2.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> gvs[st1_K_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> fs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def] >> NO_TAC)])
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_2RV:
  spo st1_K.V st1_R.V c45_D2.V st1_r.fV c45_k2.fV c45_P2.V c45_g2.fV c45_n2.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> fs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `2` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC)])
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_2RE:
  spo st1_K.E st1_R.E c45_D2.E st1_r.fE c45_k2.fE c45_P2.E c45_g2.fE c45_n2.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> gvs[st1_K_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> rw[] >> fs[] >> rw[] >> TRY (rpt (pop_assum kall_tac) >> SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac >- (FIRST (map (fn n => (qexists_tac n >> rw[] >> NO_TAC)) [`0`,`1`,`2`,`3`,`4`,`5`])) >> rpt strip_tac >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rpt BasicProvers.VAR_EQ_TAC >> fs[]))
  >- (rpt strip_tac >> fs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >> FIRST [
        (disj1_tac >> qexists_tac `0` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `0` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def] >> NO_TAC)])
QED


(* aux for 3.35-c4: generic typed DPO step from concrete data *)
Theorem fagt_3_35_c4_aux_step:
  !(TG : ('a,'b) graph) (L : ('a,'b) graph) tL (K0 : ('a,'b) graph) tK (R : ('a,'b) graph) tR l r (G : ('a,'b) graph) tG m (D : ('a,'b) graph) tD k f (H : ('a,'b) graph) tH n g.
    wf_graph TG /\ wf_graph D /\
    is_tprod TG L tL K0 tK R tR l r /\
    is_typed_graph TG G tG /\ is_typed_graph TG D tD /\ is_typed_graph TG H tH /\
    is_typed_gmor TG K0 tK D tD k /\ is_typed_gmor TG L tL G tG m /\
    is_typed_gmor TG D tD G tG f /\ is_typed_gmor TG R tR H tH n /\
    is_typed_gmor TG D tD H tH g /\
    gpo K0 L D l k G f m /\ gpo K0 R D r k H g n /\
    gmed L D G f m tD tL = tG /\ gmed R D H g n tD tR = tH ==>
    tdpo_step TG L tL K0 tK R tR l r G tG m D tD k f H tH n g
Proof
  rpt strip_tac >>
  `wf_graph K0 /\ wf_graph L /\ wf_graph R /\ is_typed_gmor TG K0 tK L tL l /\
   is_typed_gmor TG K0 tK R tR r /\ is_gmor K0 L l /\ is_gmor K0 R r` by
    fs[is_tprod_def, fagt_2_6_mor_def] >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (irule fagt_3_8_c1_aux_TPO >> fs[fagt_2_6_mor_def])
  >- (irule fagt_3_8_c1_aux_TPO >> fs[fagt_2_6_mor_def])
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_wf_c45_G:
  wf_graph c45_G
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, c45_G_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_wf_c45_D1:
  wf_graph c45_D1
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, c45_D1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_wf_c45_P1:
  wf_graph c45_P1
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, c45_P1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_wf_c45_D2:
  wf_graph c45_D2
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, c45_D2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_wf_c45_P2:
  wf_graph c45_P2
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, c45_P2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_wfTG:
  wf_graph ME_TG
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, ME_TG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_ty_c45_G:
  is_typed_graph ME_TG c45_G c45_tG
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, c45_G_def, c45_tG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_ty_c45_D1:
  is_typed_graph ME_TG c45_D1 c45_tD1
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, c45_D1_def, c45_tD1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_ty_c45_P1:
  is_typed_graph ME_TG c45_P1 c45_tP1
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, c45_P1_def, c45_tP1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_ty_c45_D2:
  is_typed_graph ME_TG c45_D2 c45_tD2
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, c45_D2_def, c45_tD2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_ty_c45_P2:
  is_typed_graph ME_TG c45_P2 c45_tP2
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, c45_P2_def, c45_tP2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_tm1a:
  is_typed_gmor ME_TG sf_K sf_tK c45_D1 c45_tD1 c45_k1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_K_def, sf_tK_def, c45_D1_def, c45_tD1_def, c45_k1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_tm1b:
  is_typed_gmor ME_TG sf_L sf_tL c45_G c45_tG c45_o1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_L_def, sf_tL_def, c45_G_def, c45_tG_def, c45_o1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_tm1c:
  is_typed_gmor ME_TG c45_D1 c45_tD1 c45_G c45_tG c45_f1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, c45_D1_def, c45_tD1_def, c45_G_def, c45_tG_def, c45_f1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_tm1d:
  is_typed_gmor ME_TG sf_R sf_tR c45_P1 c45_tP1 c45_n1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, sf_R_def, sf_tR_def, c45_P1_def, c45_tP1_def, c45_n1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_tm1e:
  is_typed_gmor ME_TG c45_D1 c45_tD1 c45_P1 c45_tP1 c45_g1
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, c45_D1_def, c45_tD1_def, c45_P1_def, c45_tP1_def, c45_g1_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_tm2a:
  is_typed_gmor ME_TG st1_K st1_tK c45_D2 c45_tD2 c45_k2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st1_K_def, st1_tK_def, c45_D2_def, c45_tD2_def, c45_k2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_tm2b:
  is_typed_gmor ME_TG st1_L st1_tL c45_G c45_tG c45_o2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st1_L_def, st1_tL_def, c45_G_def, c45_tG_def, c45_o2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_tm2c:
  is_typed_gmor ME_TG c45_D2 c45_tD2 c45_G c45_tG c45_f2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, c45_D2_def, c45_tD2_def, c45_G_def, c45_tG_def, c45_f2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_tm2d:
  is_typed_gmor ME_TG st1_R st1_tR c45_P2 c45_tP2 c45_n2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, st1_R_def, st1_tR_def, c45_P2_def, c45_tP2_def, c45_n2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_tm2e:
  is_typed_gmor ME_TG c45_D2 c45_tD2 c45_P2 c45_tP2 c45_g2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def, c45_D2_def, c45_tD2_def, c45_P2_def, c45_tP2_def, c45_g2_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_gpo1L:
  gpo sf_K sf_L c45_D1 sf_l c45_k1 c45_G c45_f1 c45_o1
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_35_c4_aux_tm1b) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_35_c4_aux_tm1c) >>
  rw[gpo_def, fagt_3_35_c4_aux_1LV, fagt_3_35_c4_aux_1LE, fagt_3_35_c4_aux_wf_c45_G]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_gpo1R:
  gpo sf_K sf_R c45_D1 sf_r c45_k1 c45_P1 c45_g1 c45_n1
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_35_c4_aux_tm1d) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_35_c4_aux_tm1e) >>
  rw[gpo_def, fagt_3_35_c4_aux_1RV, fagt_3_35_c4_aux_1RE, fagt_3_35_c4_aux_wf_c45_P1]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_gpo2L:
  gpo st1_K st1_L c45_D2 st1_l c45_k2 c45_G c45_f2 c45_o2
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_35_c4_aux_tm2b) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_35_c4_aux_tm2c) >>
  rw[gpo_def, fagt_3_35_c4_aux_2LV, fagt_3_35_c4_aux_2LE, fagt_3_35_c4_aux_wf_c45_G]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_gpo2R:
  gpo st1_K st1_R c45_D2 st1_r c45_k2 c45_P2 c45_g2 c45_n2
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_35_c4_aux_tm2d) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_35_c4_aux_tm2e) >>
  rw[gpo_def, fagt_3_35_c4_aux_2RV, fagt_3_35_c4_aux_2RE, fagt_3_35_c4_aux_wf_c45_P2]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_gm1L:
  gmed sf_L c45_D1 c45_G c45_f1 c45_o1 c45_tD1 sf_tL = c45_tG
Proof
  irule fagt_3_35_c4_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_l`, `c45_k1`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def, sf_tL_def, c45_tD1_def, c45_tG_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c4_aux_gpo1L] >> NO_TAC) >>
  rpt strip_tac >> gvs[sf_K_def, sf_L_def, c45_D1_def, c45_G_def, sf_l_def, c45_k1_def, c45_f1_def, c45_o1_def, sf_tL_def, c45_tD1_def, c45_tG_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_gm1R:
  gmed sf_R c45_D1 c45_P1 c45_g1 c45_n1 c45_tD1 sf_tR = c45_tP1
Proof
  irule fagt_3_35_c4_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, `sf_r`, `c45_k1`] >> conj_tac >-
    (gvs[gcompat_def, sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def, sf_tR_def, c45_tD1_def, c45_tP1_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c4_aux_gpo1R] >> NO_TAC) >>
  rpt strip_tac >> gvs[sf_K_def, sf_R_def, c45_D1_def, c45_P1_def, sf_r_def, c45_k1_def, c45_g1_def, c45_n1_def, sf_tR_def, c45_tD1_def, c45_tP1_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_gm2L:
  gmed st1_L c45_D2 c45_G c45_f2 c45_o2 c45_tD2 st1_tL = c45_tG
Proof
  irule fagt_3_35_c4_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`st1_K`, `st1_l`, `c45_k2`] >> conj_tac >-
    (gvs[gcompat_def, st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def, st1_tL_def, c45_tD2_def, c45_tG_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c4_aux_gpo2L] >> NO_TAC) >>
  rpt strip_tac >> gvs[st1_K_def, st1_L_def, c45_D2_def, c45_G_def, st1_l_def, c45_k2_def, c45_f2_def, c45_o2_def, st1_tL_def, c45_tD2_def, c45_tG_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_gm2R:
  gmed st1_R c45_D2 c45_P2 c45_g2 c45_n2 c45_tD2 st1_tR = c45_tP2
Proof
  irule fagt_3_35_c4_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`st1_K`, `st1_r`, `c45_k2`] >> conj_tac >-
    (gvs[gcompat_def, st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def, st1_tR_def, c45_tD2_def, c45_tP2_def] >> rw[] >> gvs[]) >- simp[fagt_3_35_c4_aux_gpo2R] >> NO_TAC) >>
  rpt strip_tac >> gvs[st1_K_def, st1_R_def, c45_D2_def, c45_P2_def, st1_r_def, c45_k2_def, c45_g2_def, c45_n2_def, st1_tR_def, c45_tD2_def, c45_tP2_def] >> rw[] >> gvs[]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_step1:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c45_G c45_tG c45_o1
            c45_D1 c45_tD1 c45_k1 c45_f1 c45_P1 c45_tP1 c45_n1 c45_g1
Proof
  irule fagt_3_35_c4_aux_step >>
  simp[fagt_3_35_c4_aux_wfTG, fagt_3_35_c4_aux_wf_c45_D1,
       fagt_3_6_u1_aux_setFlag_tprod, fagt_3_35_c4_aux_ty_c45_G,
       fagt_3_35_c4_aux_ty_c45_D1, fagt_3_35_c4_aux_ty_c45_P1,
       fagt_3_35_c4_aux_tm1a, fagt_3_35_c4_aux_tm1b, fagt_3_35_c4_aux_tm1c,
       fagt_3_35_c4_aux_tm1d, fagt_3_35_c4_aux_tm1e, fagt_3_35_c4_aux_gpo1L,
       fagt_3_35_c4_aux_gpo1R, fagt_3_35_c4_aux_gm1L, fagt_3_35_c4_aux_gm1R]
QED

(* aux for 3.35-c4 *)
Theorem fagt_3_35_c4_aux_step2:
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r c45_G c45_tG c45_o2
            c45_D2 c45_tD2 c45_k2 c45_f2 c45_P2 c45_tP2 c45_n2 c45_g2
Proof
  irule fagt_3_35_c4_aux_step >>
  simp[fagt_3_35_c4_aux_wfTG, fagt_3_35_c4_aux_wf_c45_D2,
       fagt_3_6_u1_aux_setTurn1_tprod, fagt_3_35_c4_aux_ty_c45_G,
       fagt_3_35_c4_aux_ty_c45_D2, fagt_3_35_c4_aux_ty_c45_P2,
       fagt_3_35_c4_aux_tm2a, fagt_3_35_c4_aux_tm2b, fagt_3_35_c4_aux_tm2c,
       fagt_3_35_c4_aux_tm2d, fagt_3_35_c4_aux_tm2e, fagt_3_35_c4_aux_gpo2L,
       fagt_3_35_c4_aux_gpo2R, fagt_3_35_c4_aux_gm2L, fagt_3_35_c4_aux_gm2R]
QED

(* aux for 3.35-c4: the matches overlap outside the interface *)
Theorem fagt_3_35_c4_aux_notindep:
  ~((IMAGE c45_o1.fE sf_L.E INTER IMAGE c45_o2.fE st1_L.E) SUBSET
    (IMAGE c45_o1.fE (IMAGE sf_l.fE sf_K.E)))
Proof
  rw[pred_setTheory.SUBSET_DEF] >>
  qexists_tac `0` >>
  `sf_K.E = {}` by simp[sf_K_def] >>
  `0 IN sf_L.E` by simp[sf_L_def] >>
  `0 IN st1_L.E` by simp[st1_L_def] >>
  `c45_o1.fE 0 = 0` by simp[c45_o1_def] >>
  `c45_o2.fE 0 = 0` by simp[c45_o2_def] >>
  rpt conj_tac
  >- (qexists_tac `0` >> simp[])
  >- (qexists_tac `0` >> simp[])
  >> rpt strip_tac >> gvs[]
QED

(* Claim 3.35-c4 p61 l21 | deps: Def 3.15, Def 3.16, Constr 3.6-u1, Claim 3.35-c3 | proof: own *)
Theorem fagt_3_35_c4:
  tparallel_dependent ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c45_G c45_tG c45_o1
    c45_D1 c45_tD1 c45_k1 c45_f1 c45_P1 c45_tP1 c45_n1 c45_g1
    st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r c45_o2
    c45_D2 c45_tD2 c45_k2 c45_f2 c45_P2 c45_tP2 c45_n2 c45_g2 /\
  gmor_inj sf_L c45_G c45_o1 /\ gmor_inj st1_L c45_G c45_o2
Proof
  conj_tac
  >- (simp[fagt_3_16_u1_tparallel_def, fagt_3_35_c4_aux_step1,
           fagt_3_35_c4_aux_step2, fagt_3_15_tparallel_def] >>
      DISJ2_TAC >> DISJ1_TAC >> FIRST [simp[fagt_3_35_c4_aux_notindep], metis_tac[fagt_3_35_c4_aux_notindep], (mp_tac fagt_3_35_c4_aux_notindep >> simp[])]) >>
  conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def,
        sf_L_def, c45_G_def, c45_o1_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      rpt strip_tac >> rw[] >> fs[])
  >- (PURE_REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def,
        st1_L_def, c45_G_def, c45_o2_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      rpt strip_tac >> rw[] >> fs[])
QED
