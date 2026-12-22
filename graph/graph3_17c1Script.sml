Theory graph3_17c1

Ancestors graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.17-c1: the match m' of setFlag at p1 (node 0) and r (node 3) *)
Definition sfp_m_def:
  sfp_m = <| fV := \v. if v = 0 then 0 else if v = 1 then 3 else ARB;
             fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End

(* aux for 3.17-c1: context graph of the step via m', S without the loops at p1 *)
Definition sfp_D_def:
  sfp_D = <| V := {0n; 1n; 2n; 3n}; E := {2n; 3n; 4n; 5n};
             s := sf_S.s; t := sf_S.t |>
End

Definition sfp_k_def:
  sfp_k = <| fV := \v. if v = 0 then 0 else if v = 1 then 3 else ARB;
             fE := \e. ARB |>
End

Definition sfp_f_def:
  sfp_f = <| fV := \v. if v IN {0n;1n;2n;3n} then v else ARB;
             fE := \e. if e IN {2n;3n;4n;5n} then e else ARB |>
End

Definition sfp_tD_def:
  sfp_tD = <| fV := \v. if v IN sfp_D.V then sf_tS.fV (sfp_f.fV v) else ARB;
              fE := \e. if e IN sfp_D.E then sf_tS.fE (sfp_f.fE e) else ARB |>
End

(* aux for 3.17-c1: G' = S with the loops at p1 replaced, plus node f (4) *)
Definition sfp_H_def:
  sfp_H = <|
    V := {0n; 1n; 2n; 3n; 4n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 1 else
              if e = 4 then 2 else if e = 5 then 2 else
              if e = 6 then 0 else if e = 7 then 4 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 1 else
              if e = 4 then 0 else if e = 5 then 3 else
              if e = 6 then 4 else if e = 7 then 3 else ARB |>
End

Definition sfp_tH_def:
  sfp_tH = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 2 else
              if v = 4 then 3 else ARB ;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else
              if e = 2 then 0 else if e = 3 then 1 else
              if e = 4 then 6 else if e = 5 then 7 else
              if e = 6 then 4 else if e = 7 then 5 else ARB |>
End

Definition sfp_n_def:
  sfp_n = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 4 else
              if v = 2 then 3 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else
              if e = 2 then 6 else if e = 3 then 7 else ARB |>
End

Definition sfp_g_def:
  sfp_g = <| fV := \v. if v IN {0n;1n;2n;3n} then v else ARB;
             fE := \e. if e IN {2n;3n;4n;5n} then e else ARB |>
End

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_LV:
  spo sf_K.V sf_L.V sfp_D.V sf_l.fV sfp_k.fV sf_S.V sfp_f.fV sfp_m.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  simp[sf_K_def, sf_L_def, sfp_D_def, sf_S_def, sf_l_def, sfp_k_def, sfp_f_def,
       sfp_m_def] >>
  rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
  TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC)
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_LE:
  spo sf_K.E sf_L.E sfp_D.E sf_l.fE sfp_k.fE sf_S.E sfp_f.fE sfp_m.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  simp[sf_K_def, sf_L_def, sfp_D_def, sf_S_def, sf_l_def, sfp_k_def, sfp_f_def,
       sfp_m_def] >>
  rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
  TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC)
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_LG:
  wf_graph sfp_D /\ is_gmor sf_K sfp_D sfp_k /\
  is_gmor sfp_D sf_S sfp_f /\ is_gmor sf_L sf_S sfp_m
Proof
  rw[fagt_2_1_def, fagt_2_4_def, sfp_D_def, sf_K_def, sf_L_def, sf_S_def,
     sfp_k_def, sfp_f_def, sfp_m_def] >> rw[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_Lgpo:
  gpo sf_K sf_L sfp_D sf_l sfp_k sf_S sfp_f sfp_m
Proof
  rw[gpo_def, fagt_3_17_c1_aux_LG, fagt_3_17_c1_aux_LV, fagt_3_17_c1_aux_LE,
     fagt_3_8_c1_aux_G]
QED

(* aux for 3.17-c1: the induced typing of S is sf_tS *)
Theorem fagt_3_17_c1_aux_Lmed:
  gmed sf_L sfp_D sf_S sfp_f sfp_m sfp_tD sf_tL = sf_tS
Proof
  assume_tac fagt_3_17_c1_aux_Lgpo >>
  `(!b. b IN sf_L.V ==> (gmed sf_L sfp_D sf_S sfp_f sfp_m sfp_tD sf_tL).fV (sfp_m.fV b) = sf_tL.fV b) /\
   (!c. c IN sfp_D.V ==> (gmed sf_L sfp_D sf_S sfp_f sfp_m sfp_tD sf_tL).fV (sfp_f.fV c) = sfp_tD.fV c) /\
   (!b. b IN sf_L.E ==> (gmed sf_L sfp_D sf_S sfp_f sfp_m sfp_tD sf_tL).fE (sfp_m.fE b) = sf_tL.fE b) /\
   (!c. c IN sfp_D.E ==> (gmed sf_L sfp_D sf_S sfp_f sfp_m sfp_tD sf_tL).fE (sfp_f.fE c) = sfp_tD.fE c)`
    by (drule_then (qspecl_then [`sfp_tD`,`sf_tL`] mp_tac)
          (SIMP_RULE (srw_ss()) [] (GEN_ALL gmed_gens)) >>
        strip_tac >> first_x_assum irule >>
        rw[gcompat_def, sf_K_def, sf_l_def, sfp_k_def, sf_tL_def, sfp_tD_def,
           sfp_D_def, sfp_f_def, sf_tS_def] >> rw[]) >>
  simp[gmor_component_equality, FUN_EQ_THM] >> conj_tac >> gen_tac
  >- (Cases_on `x IN sf_S.V`
      >- (`(?b. b IN sf_L.V /\ sfp_m.fV b = x) \/
           (?c. c IN sfp_D.V /\ sfp_f.fV c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >>
          rpt BasicProvers.VAR_EQ_TAC >> res_tac >> rfs[] >>
          rpt (qpat_x_assum `!x. _` kall_tac) >>
          rpt (qpat_x_assum `gpo _ _ _ _ _ _ _ _` kall_tac) >>
          fs[sf_L_def, sfp_D_def, sfp_m_def, sfp_f_def, sf_tL_def, sfp_tD_def,
             sf_tS_def, sf_S_def] >> rw[] >> fs[])
      >- (`(gmed sf_L sfp_D sf_S sfp_f sfp_m sfp_tD sf_tL).fV x = ARB` by
            simp[gmed_def, po_med_def] >>
          simp[sf_tS_def, sf_S_def] >> fs[sf_S_def] >> rw[] >> fs[]))
  >- (Cases_on `x IN sf_S.E`
      >- (`(?b. b IN sf_L.E /\ sfp_m.fE b = x) \/
           (?c. c IN sfp_D.E /\ sfp_f.fE c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >>
          rpt BasicProvers.VAR_EQ_TAC >> res_tac >> rfs[] >>
          rpt (qpat_x_assum `!x. _` kall_tac) >>
          rpt (qpat_x_assum `gpo _ _ _ _ _ _ _ _` kall_tac) >>
          fs[sf_L_def, sfp_D_def, sfp_m_def, sfp_f_def, sf_tL_def, sfp_tD_def,
             sf_tS_def, sf_S_def] >> rw[] >> fs[])
      >- (`(gmed sf_L sfp_D sf_S sfp_f sfp_m sfp_tD sf_tL).fE x = ARB` by
            simp[gmed_def, po_med_def] >>
          simp[sf_tS_def, sf_S_def] >> fs[sf_S_def] >> rw[] >> fs[]))
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_RV:
  spo sf_K.V sf_R.V sfp_D.V sf_r.fV sfp_k.fV sfp_H.V sfp_g.fV sfp_n.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac >> rpt strip_tac >>
  gvs[sf_K_def, sf_R_def, sfp_D_def, sfp_H_def, sf_S_def, sf_r_def, sfp_k_def,
      sfp_g_def, sfp_n_def] >> rw[] >> fs[] >> rw[] >>
  TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[])
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_RE:
  spo sf_K.E sf_R.E sfp_D.E sf_r.fE sfp_k.fE sfp_H.E sfp_g.fE sfp_n.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >~ [`_ \/ _`]
  >- (rpt strip_tac >> fs[sfp_H_def] >>
      rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >>
      FIRST [
        (disj2_tac >> qexists_tac `2` >> simp[sfp_D_def, sfp_g_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `3` >> simp[sfp_D_def, sfp_g_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `4` >> simp[sfp_D_def, sfp_g_def] >> NO_TAC),
        (disj2_tac >> qexists_tac `5` >> simp[sfp_D_def, sfp_g_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `0` >> simp[sf_R_def, sfp_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `1` >> simp[sf_R_def, sfp_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `2` >> simp[sf_R_def, sfp_n_def] >> NO_TAC),
        (disj1_tac >> qexists_tac `3` >> simp[sf_R_def, sfp_n_def] >> NO_TAC)]) >>
  rpt strip_tac >> gvs[sf_K_def, sf_R_def, sfp_D_def, sfp_H_def] >>
  gvs[sfp_g_def, sfp_n_def] >> rw[] >> fs[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_RG:
  wf_graph sfp_H /\ is_gmor sfp_D sfp_H sfp_g /\ is_gmor sf_R sfp_H sfp_n /\
  is_gmor sf_K sf_R sf_r
Proof
  rpt conj_tac >>
  PURE_REWRITE_TAC[fagt_2_4_def, fagt_2_1_def, sfp_D_def, sfp_H_def, sfp_g_def,
    sf_S_def, sf_R_def, sfp_n_def, sf_K_def, sf_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_Rgpo:
  gpo sf_K sf_R sfp_D sf_r sfp_k sfp_H sfp_g sfp_n
Proof
  rw[gpo_def, fagt_3_17_c1_aux_RG, fagt_3_17_c1_aux_LG, fagt_3_17_c1_aux_RV,
     fagt_3_17_c1_aux_RE, fagt_3_8_c1_aux_G, fagt_3_10_c1_aux_2a]
QED

(* aux for 3.17-c1: the induced typing of G' is sfp_tH *)
Theorem fagt_3_17_c1_aux_Rmed:
  gmed sf_R sfp_D sfp_H sfp_g sfp_n sfp_tD sf_tR = sfp_tH
Proof
  assume_tac fagt_3_17_c1_aux_Rgpo >>
  `(!b. b IN sf_R.V ==> (gmed sf_R sfp_D sfp_H sfp_g sfp_n sfp_tD sf_tR).fV (sfp_n.fV b) = sf_tR.fV b) /\
   (!c. c IN sfp_D.V ==> (gmed sf_R sfp_D sfp_H sfp_g sfp_n sfp_tD sf_tR).fV (sfp_g.fV c) = sfp_tD.fV c) /\
   (!b. b IN sf_R.E ==> (gmed sf_R sfp_D sfp_H sfp_g sfp_n sfp_tD sf_tR).fE (sfp_n.fE b) = sf_tR.fE b) /\
   (!c. c IN sfp_D.E ==> (gmed sf_R sfp_D sfp_H sfp_g sfp_n sfp_tD sf_tR).fE (sfp_g.fE c) = sfp_tD.fE c)`
    by (drule_then (qspecl_then [`sfp_tD`,`sf_tR`] mp_tac)
          (SIMP_RULE (srw_ss()) [] (GEN_ALL gmed_gens)) >>
        strip_tac >> first_x_assum irule >>
        rw[gcompat_def, sf_K_def, sf_r_def, sfp_k_def, sf_tR_def, sfp_tD_def,
           sfp_f_def, sf_tS_def, sf_S_def, sfp_D_def] >> rw[]) >>
  simp[gmor_component_equality, FUN_EQ_THM] >> conj_tac >> gen_tac
  >- (Cases_on `x IN sfp_H.V`
      >- (`(?b. b IN sf_R.V /\ sfp_n.fV b = x) \/
           (?c. c IN sfp_D.V /\ sfp_g.fV c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >>
          rpt BasicProvers.VAR_EQ_TAC >> res_tac >> rfs[] >>
          rpt (qpat_x_assum `!x. _` kall_tac) >>
          rpt (qpat_x_assum `gpo _ _ _ _ _ _ _ _` kall_tac) >>
          fs[sf_R_def, sfp_D_def, sfp_n_def, sfp_g_def, sf_tR_def, sfp_tD_def,
             sfp_f_def, sf_tS_def, sf_S_def, sfp_tH_def, sfp_H_def] >> rw[] >> fs[])
      >- (`(gmed sf_R sfp_D sfp_H sfp_g sfp_n sfp_tD sf_tR).fV x = ARB` by
            simp[gmed_def, po_med_def] >>
          simp[sfp_tH_def, sfp_H_def] >> fs[sfp_H_def] >> rw[] >> fs[]))
  >- (Cases_on `x IN sfp_H.E`
      >- (`(?b. b IN sf_R.E /\ sfp_n.fE b = x) \/
           (?c. c IN sfp_D.E /\ sfp_g.fE c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >>
          rpt BasicProvers.VAR_EQ_TAC >> res_tac >> rfs[] >>
          rpt (qpat_x_assum `!x. _` kall_tac) >>
          rpt (qpat_x_assum `gpo _ _ _ _ _ _ _ _` kall_tac) >>
          fs[sf_R_def, sfp_D_def, sfp_n_def, sfp_g_def, sf_tR_def, sfp_tD_def,
             sfp_f_def, sf_tS_def, sf_S_def, sfp_tH_def, sfp_H_def] >> rw[] >> fs[])
      >- (`(gmed sf_R sfp_D sfp_H sfp_g sfp_n sfp_tD sf_tR).fE x = ARB` by
            simp[gmed_def, po_med_def] >>
          simp[sfp_tH_def, sfp_H_def] >> fs[sfp_H_def] >> rw[] >> fs[]))
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_ttS:
  is_typed_graph ME_TG sf_S sf_tS
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sf_S_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_ttD:
  is_typed_graph ME_TG sfp_D sfp_tD
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sfp_D_def, sfp_tD_def, sfp_f_def, sf_S_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_ttH:
  is_typed_graph ME_TG sfp_H sfp_tH
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sfp_H_def, sfp_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_tk:
  is_typed_gmor ME_TG sf_K sf_tK sfp_D sfp_tD sfp_k
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sf_K_def, sf_tK_def, sfp_D_def, sfp_tD_def, sfp_k_def, sfp_f_def, sf_S_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_tm:
  is_typed_gmor ME_TG sf_L sf_tL sf_S sf_tS sfp_m
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sf_L_def, sf_tL_def, sf_S_def, sf_tS_def, sfp_m_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_tn:
  is_typed_gmor ME_TG sf_R sf_tR sfp_H sfp_tH sfp_n
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sf_R_def, sf_tR_def, sfp_H_def, sfp_tH_def, sfp_n_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_tl:
  is_typed_gmor ME_TG sf_K sf_tK sf_L sf_tL sf_l
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sf_K_def, sf_tK_def, sf_L_def, sf_tL_def, sf_l_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_tr:
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sf_K_def, sf_tK_def, sf_R_def, sf_tR_def, sf_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_tf:
  is_typed_gmor ME_TG sfp_D sfp_tD sf_S sf_tS sfp_f
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sfp_D_def, sfp_tD_def, sfp_f_def, sf_S_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.17-c1 *)
Theorem fagt_3_17_c1_aux_tg:
  is_typed_gmor ME_TG sfp_D sfp_tD sfp_H sfp_tH sfp_g
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sfp_D_def, sfp_tD_def, sfp_f_def, sf_S_def, sf_tS_def, sfp_H_def, sfp_tH_def, sfp_g_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.17-c1: the typed graphs and morphisms of the step via m' *)
Theorem fagt_3_17_c1_aux_tmors:
  is_typed_graph ME_TG sf_S sf_tS /\ is_typed_graph ME_TG sfp_D sfp_tD /\
  is_typed_graph ME_TG sfp_H sfp_tH /\
  is_typed_gmor ME_TG sf_K sf_tK sfp_D sfp_tD sfp_k /\
  is_typed_gmor ME_TG sf_L sf_tL sf_S sf_tS sfp_m /\
  is_typed_gmor ME_TG sf_R sf_tR sfp_H sfp_tH sfp_n /\
  is_typed_gmor ME_TG sf_K sf_tK sf_L sf_tL sf_l /\
  is_typed_gmor ME_TG sf_K sf_tK sf_R sf_tR sf_r /\
  is_typed_gmor ME_TG sfp_D sfp_tD sf_S sf_tS sfp_f /\
  is_typed_gmor ME_TG sfp_D sfp_tD sfp_H sfp_tH sfp_g
Proof
  rw[fagt_3_17_c1_aux_ttS, fagt_3_17_c1_aux_ttD, fagt_3_17_c1_aux_ttH, fagt_3_17_c1_aux_tk, fagt_3_17_c1_aux_tm, fagt_3_17_c1_aux_tn, fagt_3_17_c1_aux_tl, fagt_3_17_c1_aux_tr, fagt_3_17_c1_aux_tf, fagt_3_17_c1_aux_tg]
QED

(* aux for 3.17-c1: the step S => G' via m' *)
Theorem fagt_3_17_c1_aux_step:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS sfp_m
            sfp_D sfp_tD sfp_k sfp_f sfp_H sfp_tH sfp_n sfp_g
Proof
  assume_tac fagt_3_17_c1_aux_tmors >>
  assume_tac fagt_3_17_c1_aux_LG >>
  assume_tac fagt_3_17_c1_aux_RG >>
  assume_tac fagt_3_6_c3_aux_wf >>
  assume_tac fagt_3_8_c1_aux_G >>
  assume_tac fagt_3_10_c1_aux_2a >>
  rw[tdpo_step_def]
  >- (rw[is_tprod_def, fagt_3_6_u1_aux_setFlag_tprod] >>
      metis_tac[fagt_3_6_u1_aux_setFlag_tprod, is_tprod_def])
  >- (rw[GraphsTG_def] >> fs[])
  >- (once_rewrite_tac [GSYM fagt_3_17_c1_aux_Lmed] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_17_c1_aux_Lgpo, fagt_3_17_c1_aux_Rgpo, fagt_3_17_c1_aux_LG, fagt_3_17_c1_aux_RG,
           fagt_3_17_c1_aux_tmors, fagt_3_10_c1_aux_2a, fagt_3_8_c1_aux_G, fagt_3_6_c3_aux_wf])
  >- (once_rewrite_tac [GSYM fagt_3_17_c1_aux_Rmed] >>
      irule fagt_3_8_c1_aux_TPO >>
      simp[fagt_3_17_c1_aux_Lgpo, fagt_3_17_c1_aux_Rgpo, fagt_3_17_c1_aux_LG, fagt_3_17_c1_aux_RG,
           fagt_3_17_c1_aux_tmors, fagt_3_10_c1_aux_2a, fagt_3_8_c1_aux_G, fagt_3_6_c3_aux_wf])
QED

(* Claim 3.17-c1 p48 l18 | deps: Def 3.15, Ex 3.6, Constr 3.6-u1 | proof: own *)
Theorem fagt_3_17_c1:
  tparallel_independent ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS sf_m
    sf_D sf_tD sf_k sf_f sf_H sf_tH sf_n sf_g
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sfp_m
    sfp_D sfp_tD sfp_k sfp_f sfp_H sfp_tH sfp_n sfp_g
Proof
  simp[fagt_3_15_tparallel_def, fagt_3_6_c3, fagt_3_17_c1_aux_step] >>
  PURE_REWRITE_TAC[sf_L_def, sf_K_def, sf_l_def, sf_m_def, sfp_m_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
    pred_setTheory.SUBSET_DEF, pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY, pred_setTheory.IN_INTER] >>
  rpt strip_tac >> gvs[] >> qexists_tac `1` >> simp[] >> qexists_tac `1` >> simp[]
QED
