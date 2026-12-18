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

(* Claim 3.8-c1 p44 l14 | deps: Def 3.7, Ex 3.6 | proof: own *)
Theorem fagt_3_8_c1:
  applicable sf_L sf_K sf_R sf_l sf_r sf_S sf_m
Proof
  rw[fagt_3_7_def, fagt_3_10_c1_aux_7] >>
  qexistsl_tac [`sf_D`,`sf_k`,`sf_f`] >>
  irule fagt_3_8_c1_aux_PO >>
  simp[fagt_3_8_c1_aux_gpo, fagt_3_8_c1_aux_G]
QED
