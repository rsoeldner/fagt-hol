Theory graph3_8c1

Ancestors graph3_2 graph2_3 graph2_1 graph3_1

(* aux for 3.8-c1: context graph S minus the loops at the matched process *)
Definition sf_D_def:
  sf_D = <| V := {0n; 1n; 2n; 3n}; E := {0n; 1n; 4n; 5n};
            s := sf_S.s; t := sf_S.t |>
End

Definition sf_k_def:
  sf_k = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB;
            fE := \e. ARB |>
End

Definition sf_f_def:
  sf_f = <| fV := \v. if v IN {0n;1n;2n;3n} then v else ARB;
            fE := \e. if e IN {0n;1n;4n;5n} then e else ARB |>
End

(* aux for 3.8-c1 *)
Theorem fagt_3_8_c1_aux_V:
  spo sf_K.V sf_L.V sf_D.V sf_l.fV sf_k.fV sf_S.V sf_f.fV sf_m.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  simp[sf_K_def, sf_L_def, sf_D_def, sf_S_def, sf_l_def, sf_k_def, sf_f_def,
       sf_m_def] >>
  rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
  TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC)
QED

(* aux for 3.8-c1 *)
Theorem fagt_3_8_c1_aux_E:
  spo sf_K.E sf_L.E sf_D.E sf_l.fE sf_k.fE sf_S.E sf_f.fE sf_m.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  simp[sf_K_def, sf_L_def, sf_D_def, sf_S_def, sf_l_def, sf_k_def, sf_f_def,
       sf_m_def] >>
  rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
  TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC)
QED

(* aux for 3.8-c1 *)
Theorem fagt_3_8_c1_aux_G:
  wf_graph sf_D /\ wf_graph sf_K /\ wf_graph sf_L /\ wf_graph sf_S /\
  is_gmor sf_K sf_L sf_l /\ is_gmor sf_K sf_D sf_k /\
  is_gmor sf_D sf_S sf_f /\ is_gmor sf_L sf_S sf_m
Proof
  rw[fagt_2_1_def, fagt_2_4_def, sf_D_def, sf_K_def, sf_L_def, sf_S_def,
     sf_l_def, sf_k_def, sf_f_def, sf_m_def] >> rw[]
QED

(* aux for 3.8-c1 *)
Theorem fagt_3_8_c1_aux_gpo:
  gpo sf_K sf_L sf_D sf_l sf_k sf_S sf_f sf_m
Proof
  rw[gpo_def, fagt_3_8_c1_aux_G, fagt_3_8_c1_aux_V, fagt_3_8_c1_aux_E]
QED

(* aux for 3.8-c1 *)
Theorem fagt_3_8_c1_aux_PO:
  !(A : ('a,'b) graph) B C f g D f' g'.
    wf_graph A /\ wf_graph B /\ wf_graph C /\ is_gmor A B f /\
    is_gmor A C g /\ gpo A B C f g D f' g' ==>
    is_pushout Graphs (A,B,C,D) (f,g) (f',g')
Proof
  metis_tac[fagt_2_17]
QED

(* aux for 3.8-c1: typing of D, induced from S *)
Definition sf_tD_def:
  sf_tD = <| fV := \v. if v IN sf_D.V then sf_tS.fV (sf_f.fV v) else ARB;
             fE := \e. if e IN sf_D.E then sf_tS.fE (sf_f.fE e) else ARB |>
End

(* aux for 3.8-c1 *)
Theorem fagt_3_8_c1_aux_tD:
  is_typed_graph sf_TG sf_D sf_tD /\ is_typed_gmor sf_TG sf_K sf_tK sf_D sf_tD sf_k
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
    fagt_2_1_def, sf_TG_def, sf_K_def, sf_tK_def, sf_D_def, sf_tD_def,
    sf_k_def, sf_f_def, sf_S_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.8-c1: the induced typing of S is sf_tS *)
Theorem fagt_3_8_c1_aux_med:
  gmed sf_L sf_D sf_S sf_f sf_m sf_tD sf_tL = sf_tS
Proof
  `gcompat sf_K sf_l sf_k sf_tL sf_tD` by
    (rw[gcompat_def, sf_K_def, sf_l_def, sf_k_def, sf_tL_def, sf_tD_def,
        sf_D_def, sf_f_def, sf_tS_def] >> rw[]) >>
  assume_tac fagt_3_8_c1_aux_gpo >>
  `(!b. b IN sf_L.V ==> (gmed sf_L sf_D sf_S sf_f sf_m sf_tD sf_tL).fV (sf_m.fV b) = sf_tL.fV b) /\
   (!c. c IN sf_D.V ==> (gmed sf_L sf_D sf_S sf_f sf_m sf_tD sf_tL).fV (sf_f.fV c) = sf_tD.fV c) /\
   (!b. b IN sf_L.E ==> (gmed sf_L sf_D sf_S sf_f sf_m sf_tD sf_tL).fE (sf_m.fE b) = sf_tL.fE b) /\
   (!c. c IN sf_D.E ==> (gmed sf_L sf_D sf_S sf_f sf_m sf_tD sf_tL).fE (sf_f.fE c) = sf_tD.fE c)`
    by (drule_then (qspecl_then [`sf_tD`,`sf_tL`] mp_tac)
          (SIMP_RULE (srw_ss()) [] (GEN_ALL gmed_gens)) >>
        strip_tac >> first_x_assum irule >>
        rw[gcompat_def, sf_K_def, sf_l_def, sf_k_def, sf_tL_def, sf_tD_def,
           sf_D_def, sf_f_def, sf_tS_def] >> rw[]) >>
  simp[gmor_component_equality, FUN_EQ_THM] >> conj_tac >> gen_tac
  >- (Cases_on `x IN sf_S.V`
      >- (`(?b. b IN sf_L.V /\ sf_m.fV b = x) \/
           (?c. c IN sf_D.V /\ sf_f.fV c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >>
          rpt BasicProvers.VAR_EQ_TAC >> res_tac >> rfs[] >>
          fs[sf_L_def, sf_D_def, sf_m_def, sf_f_def, sf_tL_def, sf_tD_def,
             sf_tS_def, sf_S_def] >> rw[] >> fs[])
      >- (`(gmed sf_L sf_D sf_S sf_f sf_m sf_tD sf_tL).fV x = ARB` by
            simp[gmed_def, po_med_def] >>
          simp[sf_tS_def, sf_S_def] >> fs[sf_S_def] >> rw[] >> fs[]))
  >- (Cases_on `x IN sf_S.E`
      >- (`(?b. b IN sf_L.E /\ sf_m.fE b = x) \/
           (?c. c IN sf_D.E /\ sf_f.fE c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >>
          rpt BasicProvers.VAR_EQ_TAC >> res_tac >> rfs[] >>
          fs[sf_L_def, sf_D_def, sf_m_def, sf_f_def, sf_tL_def, sf_tD_def,
             sf_tS_def, sf_S_def] >> rw[] >> fs[])
      >- (`(gmed sf_L sf_D sf_S sf_f sf_m sf_tD sf_tL).fE x = ARB` by
            simp[gmed_def, po_med_def] >>
          simp[sf_tS_def, sf_S_def] >> fs[sf_S_def] >> rw[] >> fs[]))
QED

(* aux for 3.8-c1 *)
Theorem fagt_3_8_c1_aux_TG:
  wf_graph sf_TG
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_TG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.8-c1: typed pushout from Fact 2.17 *)
Theorem fagt_3_8_c1_aux_TPO:
  !(TG : ('a,'b) graph) (A : ('a,'b) graph) B C f g D f' g' tA tB tC.
    wf_graph TG /\ wf_graph A /\ wf_graph B /\ wf_graph C /\
    is_gmor A B f /\ is_gmor A C g /\ gpo A B C f g D f' g' /\
    is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG A tA C tC g ==>
    is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,gmed B C D f' g' tC tB))
               (f,g) (f',g')
Proof
  metis_tac[fagt_2_17]
QED

(* Claim 3.8-c1 p44 l14 | deps: Def 3.7, Ex 3.6 | proof: own *)
Theorem fagt_3_8_c1:
  tapplicable sf_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS sf_m
Proof
  rw[fagt_3_7_tapplicable_def, fagt_3_10_c1_aux_2] >>
  qexistsl_tac [`sf_D`,`sf_tD`,`sf_k`,`sf_f`] >>
  once_rewrite_tac [GSYM fagt_3_8_c1_aux_med] >>
  irule fagt_3_8_c1_aux_TPO >>
  simp[fagt_3_8_c1_aux_gpo, fagt_3_8_c1_aux_G, fagt_3_8_c1_aux_tD,
       fagt_3_10_c1_aux_2e, fagt_3_10_c1_aux_2a, fagt_3_10_c1_aux_2g, fagt_3_8_c1_aux_TG]
QED
