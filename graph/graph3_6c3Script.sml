Theory graph3_6c3

Ancestors graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.6-c3: G1 = S with the loops at p2 replaced, plus node f (4) *)
Definition sf_H_def:
  sf_H = <|
    V := {0n; 1n; 2n; 3n; 4n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 1 else
              if e = 4 then 2 else if e = 5 then 2 else
              if e = 6 then 1 else if e = 7 then 4 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 1 else
              if e = 4 then 0 else if e = 5 then 3 else
              if e = 6 then 4 else if e = 7 then 3 else ARB |>
End

Definition sf_tH_def:
  sf_tH = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 2 else
              if v = 4 then 3 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else
              if e = 2 then 2 else if e = 3 then 3 else
              if e = 4 then 6 else if e = 5 then 7 else
              if e = 6 then 4 else if e = 7 then 5 else ARB |>
End

Definition sf_n_def:
  sf_n = <|
    fV := \v. if v = 0 then 1 else if v = 1 then 4 else
              if v = 2 then 3 else ARB ;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else
              if e = 2 then 6 else if e = 3 then 7 else ARB |>
End

Definition sf_g_def:
  sf_g = <| fV := \v. if v IN {0n;1n;2n;3n} then v else ARB;
            fE := \e. if e IN {0n;1n;4n;5n} then e else ARB |>
End

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_V:
  spo sf_K.V sf_R.V sf_D.V sf_r.fV sf_k.fV sf_H.V sf_g.fV sf_n.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac >> rpt strip_tac >>
  gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def, sf_S_def, sf_r_def, sf_k_def, sf_g_def, sf_n_def] >> rw[] >> fs[] >> rw[] >> TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[])
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_E:
  spo sf_K.E sf_R.E sf_D.E sf_r.fE sf_k.fE sf_H.E sf_g.fE sf_n.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> gvs[sf_K_def, sf_R_def, sf_D_def, sf_H_def] >> gvs[sf_g_def, sf_n_def] >> rw[] >> fs[])
  >- (rpt strip_tac >> fs[sf_H_def] >>
      rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >>
      FIRST [
        (disj2_tac >> qexists_tac `0` >> simp[sf_D_def, sf_g_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `1` >> simp[sf_D_def, sf_g_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[sf_D_def, sf_g_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `5` >> simp[sf_D_def, sf_g_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `0` >> simp[sf_R_def, sf_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[sf_R_def, sf_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[sf_R_def, sf_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[sf_R_def, sf_n_def] >> NO_TAC)])
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_Ga:
  wf_graph sf_H
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_H_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_Gb:
  is_gmor sf_K sf_D sf_k
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_D_def, sf_k_def, sf_S_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_Gc:
  is_gmor sf_K sf_R sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_K_def, sf_R_def, sf_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_Gd:
  is_gmor sf_D sf_H sf_g
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_D_def, sf_H_def, sf_g_def, sf_S_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_Ge:
  is_gmor sf_R sf_H sf_n
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sf_R_def, sf_H_def, sf_n_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_G:
  wf_graph sf_H /\ is_gmor sf_K sf_D sf_k /\
  is_gmor sf_K sf_R sf_r /\ is_gmor sf_D sf_H sf_g /\ is_gmor sf_R sf_H sf_n
Proof
  metis_tac[fagt_3_6_c3_aux_Ga, fagt_3_6_c3_aux_Gb, fagt_3_6_c3_aux_Gc,
            fagt_3_6_c3_aux_Gd, fagt_3_6_c3_aux_Ge]
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_gpo:
  gpo sf_K sf_R sf_D sf_r sf_k sf_H sf_g sf_n
Proof
  rw[gpo_def, fagt_3_6_c3_aux_G, fagt_3_6_c3_aux_V, fagt_3_6_c3_aux_E,
     fagt_3_8_c1_aux_G]
QED

(* aux for 3.6-c3: the induced typing of H is sf_tH *)
Theorem fagt_3_6_c3_aux_med:
  gmed sf_R sf_D sf_H sf_g sf_n sf_tD sf_tR = sf_tH
Proof
  `gcompat sf_K sf_r sf_k sf_tR sf_tD` by
    (rw[gcompat_def, sf_K_def, sf_r_def, sf_k_def, sf_tR_def, sf_tD_def, sf_f_def, sf_tS_def, sf_S_def,
        sf_D_def, sf_g_def, sf_tH_def] >> rw[]) >>
  assume_tac fagt_3_6_c3_aux_gpo >>
  `(!b. b IN sf_R.V ==> (gmed sf_R sf_D sf_H sf_g sf_n sf_tD sf_tR).fV (sf_n.fV b) = sf_tR.fV b) /\
   (!c. c IN sf_D.V ==> (gmed sf_R sf_D sf_H sf_g sf_n sf_tD sf_tR).fV (sf_g.fV c) = sf_tD.fV c) /\
   (!b. b IN sf_R.E ==> (gmed sf_R sf_D sf_H sf_g sf_n sf_tD sf_tR).fE (sf_n.fE b) = sf_tR.fE b) /\
   (!c. c IN sf_D.E ==> (gmed sf_R sf_D sf_H sf_g sf_n sf_tD sf_tR).fE (sf_g.fE c) = sf_tD.fE c)`
    by (drule_then (qspecl_then [`sf_tD`,`sf_tR`] mp_tac)
          (SIMP_RULE (srw_ss()) [] (GEN_ALL gmed_gens)) >>
        strip_tac >> first_x_assum irule >>
        rw[gcompat_def, sf_K_def, sf_r_def, sf_k_def, sf_tR_def, sf_tD_def, sf_f_def, sf_tS_def, sf_S_def,
           sf_D_def, sf_g_def, sf_tH_def] >> rw[]) >>
  simp[gmor_component_equality, FUN_EQ_THM] >> conj_tac >> gen_tac
  >- (Cases_on `x IN sf_H.V`
      >- (`(?b. b IN sf_R.V /\ sf_n.fV b = x) \/
           (?c. c IN sf_D.V /\ sf_g.fV c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >>
          rpt BasicProvers.VAR_EQ_TAC >> res_tac >> rfs[] >>
          rpt (qpat_x_assum `!x. _` kall_tac) >> rpt (qpat_x_assum `gpo _ _ _ _ _ _ _ _` kall_tac) >> rpt (qpat_x_assum `gcompat _ _ _ _ _` kall_tac) >>
          fs[sf_R_def, sf_D_def, sf_n_def, sf_g_def, sf_tR_def, sf_tD_def, sf_f_def, sf_tS_def, sf_S_def,
             sf_tH_def, sf_H_def] >> rw[] >> fs[])
      >- (`(gmed sf_R sf_D sf_H sf_g sf_n sf_tD sf_tR).fV x = ARB` by
            simp[gmed_def, po_med_def] >>
          simp[sf_tH_def, sf_H_def] >> fs[sf_H_def] >> rw[] >> fs[]))
  >- (Cases_on `x IN sf_H.E`
      >- (`(?b. b IN sf_R.E /\ sf_n.fE b = x) \/
           (?c. c IN sf_D.E /\ sf_g.fE c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >>
          rpt BasicProvers.VAR_EQ_TAC >> res_tac >> rfs[] >>
          rpt (qpat_x_assum `!x. _` kall_tac) >> rpt (qpat_x_assum `gpo _ _ _ _ _ _ _ _` kall_tac) >> rpt (qpat_x_assum `gcompat _ _ _ _ _` kall_tac) >>
          fs[sf_R_def, sf_D_def, sf_n_def, sf_g_def, sf_tR_def, sf_tD_def, sf_f_def, sf_tS_def, sf_S_def,
             sf_tH_def, sf_H_def] >> rw[] >> fs[])
      >- (`(gmed sf_R sf_D sf_H sf_g sf_n sf_tD sf_tR).fE x = ARB` by
            simp[gmed_def, po_med_def] >>
          simp[sf_tH_def, sf_H_def] >> fs[sf_H_def] >> rw[] >> fs[]))
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_tH:
  is_typed_graph ME_TG sf_H sf_tH
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sf_H_def, sf_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_tmors:
  is_typed_graph ME_TG sf_S sf_tS /\ is_typed_graph ME_TG sf_D sf_tD /\
  is_typed_gmor ME_TG sf_K sf_tK sf_D sf_tD sf_k /\
  is_typed_gmor ME_TG sf_L sf_tL sf_S sf_tS sf_m /\
  is_typed_gmor ME_TG sf_R sf_tR sf_H sf_tH sf_n
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
    fagt_2_1_def, ME_TG_def, sf_K_def, sf_tK_def, sf_D_def, sf_tD_def,
    sf_k_def, sf_f_def, sf_S_def, sf_tS_def, sf_L_def, sf_tL_def, sf_m_def,
    sf_R_def, sf_tR_def, sf_H_def, sf_tH_def, sf_n_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.6-c3 *)
Theorem fagt_3_6_c3_aux_wf:
  wf_graph ME_TG /\ wf_graph sf_H
Proof
  conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_1_def, ME_TG_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      rpt strip_tac >> rw[])
  >- metis_tac[fagt_3_6_c3_aux_G]
QED

(* aux for 3.6-c3: sf_D, sf_tD typed over ME_TG *)
Theorem fagt_3_6_c3_aux_tmorsL:
  is_typed_gmor ME_TG sf_K sf_tK sf_L sf_tL sf_l /\
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\
  is_typed_gmor ME_TG sf_D sf_tD sf_S sf_tS sf_f /\
  is_typed_gmor ME_TG sf_D sf_tD sf_H sf_tH sf_g
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
    fagt_2_1_def, ME_TG_def, sf_K_def, sf_tK_def, sf_D_def, sf_tD_def,
    sf_L_def, sf_tL_def, sf_l_def, sf_R_def, sf_tR_def, sf_r_def,
    sf_f_def, sf_S_def, sf_tS_def, sf_H_def, sf_tH_def, sf_g_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* Claim 3.6-c3 p41 l1 | deps: Def 3.1, Def 3.2, Constr 3.6-u1 | proof: own *)
Theorem fagt_3_6_c3:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS sf_m
            sf_D sf_tD sf_k sf_f sf_H sf_tH sf_n sf_g
Proof
  assume_tac fagt_3_6_c3_aux_tmors >>
  assume_tac fagt_3_6_c3_aux_tmorsL >>
  assume_tac fagt_3_6_c3_aux_wf >>
  assume_tac fagt_3_8_c1_aux_G >>
  assume_tac fagt_3_6_c3_aux_G >>
  assume_tac fagt_3_10_c1_aux_2a >>
  rw[tdpo_step_def]
  >- (rw[is_tprod_def, fagt_3_6_u1_aux_setFlag_tprod] >>
      metis_tac[fagt_3_6_u1_aux_setFlag_tprod, is_tprod_def])
  >- (rw[GraphsTG_def] >> fs[])
  >- (once_rewrite_tac [GSYM fagt_3_8_c1_aux_med] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_8_c1_aux_gpo] >> rpt conj_tac >> simp[fagt_3_10_c1_aux_2a, fagt_3_8_c1_aux_G, fagt_3_6_c3_aux_G, fagt_3_6_c3_aux_tmors, fagt_3_6_c3_aux_tmorsL, fagt_3_6_c3_aux_wf, fagt_3_10_c1_aux_2e, fagt_3_10_c1_aux_2c])
  >- (once_rewrite_tac [GSYM fagt_3_6_c3_aux_med] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_6_c3_aux_gpo] >> rpt conj_tac >> simp[fagt_3_10_c1_aux_2a, fagt_3_8_c1_aux_G, fagt_3_6_c3_aux_G, fagt_3_6_c3_aux_tmors, fagt_3_6_c3_aux_tmorsL, fagt_3_6_c3_aux_wf, fagt_3_10_c1_aux_2e, fagt_3_10_c1_aux_2c])
QED
