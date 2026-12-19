Theory hlr5_7c1

Ancestors hlr5_6 hlr5_1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.7-c1: M = injective graph morphisms *)
Definition e57_M_def:
  e57_M = {f | ?A B. gmor_inj (A : (num,num) graph) (B : (num,num) graph) f}
End

(* aux for 5.7-c1: a = 0, b = 1, c = 2, d = 3; edges e1 = 0, e2 = 1, e3 = 2 *)
Definition e57_S_def:
  e57_S = <| V := {0n;1;2;3}; E := {0n;1}; s := (\e. 0n); t := (\e. 1n) |>
End

Definition e57_G_def:
  e57_G = <| V := {0n;1;2;3}; E := {0n;1;2};
             s := (\e. if e = 2 then 2n else 0n); t := (\e. if e = 2 then 0n else 1n) |>
End

Definition e57_D4_def:
  e57_D4 = <| V := {0n;1;2;3}; E := {0n;2};
              s := (\e. if e = 2 then 2n else 0n); t := (\e. if e = 2 then 0n else 1n) |>
End

Definition e57_L2_def:
  e57_L2 = <| V := {0n;1}; E := {}; s := (\e. ARB); t := (\e. ARB) |>
End

Definition e57_R2_def:
  e57_R2 = <| V := {0n;1}; E := {0n}; s := (\e. 0n); t := (\e. 1n) |>
End

Definition e57_L4_def:
  e57_L4 = <| V := {0n;1}; E := {0n;1}; s := (\e. 0n); t := (\e. 1n) |>
End

Definition e57_K4_def:
  e57_K4 = <| V := {0n;1}; E := {0n}; s := (\e. 0n); t := (\e. 1n) |>
End

(* inclusion-style morphisms, ARB outside the source *)
Definition e57_incl_def:
  e57_incl (A : (num,num) graph) = <| fV := (\v. if v IN A.V then v else ARB);
                                      fE := (\e. if e IN A.E then e else ARB) |>
End

Definition e57_m2_def:
  e57_m2 = <| fV := (\v. if v = 0n then 2n else if v = 1 then 0n else ARB);
              fE := (\e. ARB) |>
End

Definition e57_m4_def:
  e57_m4 = <| fV := (\v. if v IN {0n;1} then v else ARB);
              fE := (\e. if e IN {0n;1} then e else ARB) |>
End

(* aux for 5.7-c1 *)
Theorem fagt_5_7_c1_aux_PO:
  !(A : (num,num) graph) B C f g D f' g'.
    wf_graph A /\ wf_graph B /\ wf_graph C /\ is_gmor A B f /\
    is_gmor A C g /\ gpo A B C f g D f' g' ==>
    is_pushout Graphs (A,B,C,D) (f,g) (f',g')
Proof
  metis_tac[fagt_2_17]
QED

(* aux for 5.7-c1: first complement, D = S, k = m2, f = identity *)
Theorem fagt_5_7_c1_aux_1:
  is_applicable Graphs e57_M (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
                e57_S e57_m2
Proof
  `gpo e57_L2 e57_L2 e57_S (e57_incl e57_L2) e57_m2 e57_S (e57_incl e57_S) e57_m2` by
    (rw[gpo_def]
     >- rw[fagt_2_1_def, e57_S_def]
     >- rw[fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def]
     >- rw[fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def]
     >- (irule fagt_2_25_c2_aux_spo >>
         simp[e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def] >>
         rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
         TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
     >- (irule fagt_2_25_c2_aux_spo >>
         simp[e57_S_def, e57_L2_def, e57_incl_def, e57_m2_def] >>
         rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
         TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))) >>
  rw[fagt_5_6_def, fagt_5_1_def, Graphs_def, e57_M_def] >>
  TRY (simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_L2`,`e57_L2`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_L2`,`e57_R2`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def] >> NO_TAC) >>
  qexistsl_tac [`e57_S`,`e57_m2`,`e57_incl e57_S`] >>
  conj_tac >- simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def] >>
  conj_tac >- simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def] >>
  conj_tac >- simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def] >>
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_L2_def, e57_R2_def, e57_incl_def, e57_m2_def]
QED

(* aux for 5.7-c1: second complement, D = G minus e2 *)
Theorem fagt_5_7_c1_aux_2:
  is_applicable Graphs e57_M (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)
                e57_G e57_m4
Proof
  `gpo e57_K4 e57_L4 e57_D4 (e57_incl e57_K4) (e57_incl e57_K4) e57_G (e57_incl e57_D4) e57_m4` by
    (rw[gpo_def]
     >- rw[fagt_2_1_def, e57_G_def]
     >- rw[fagt_2_4_def, fagt_2_1_def, e57_G_def, e57_D4_def, e57_incl_def]
     >- rw[fagt_2_4_def, fagt_2_1_def, e57_G_def, e57_L4_def, e57_m4_def]
     >- (irule fagt_2_25_c2_aux_spo >>
         simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_G_def, e57_D4_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m4_def] >>
         rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
         TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
     >- (irule fagt_2_25_c2_aux_spo >>
         simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_G_def, e57_D4_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m4_def] >>
         rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
         TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))) >>
  rw[fagt_5_6_def, fagt_5_1_def, Graphs_def, e57_M_def] >>
  TRY (simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_G_def, e57_D4_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m4_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_K4`,`e57_L4`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_G_def, e57_D4_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m4_def] >> NO_TAC) >>
  TRY (qexistsl_tac [`e57_K4`,`e57_K4`] >> simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_G_def, e57_D4_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m4_def] >> NO_TAC) >>
  qexistsl_tac [`e57_D4`,`e57_incl e57_K4`,`e57_incl e57_D4`] >>
  rpt conj_tac >> TRY (simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_G_def, e57_D4_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m4_def] >> NO_TAC) >>
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_G_def, e57_D4_def, e57_L4_def, e57_K4_def, e57_incl_def, e57_m4_def]
QED

(* Claim 5.7-c1 p104 l32 | deps: Def 5.6, Ex 5.5 | proof: own *)
Theorem fagt_5_7_c1:
  is_applicable Graphs e57_M (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
                e57_S e57_m2 /\
  is_applicable Graphs e57_M (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)
                e57_G e57_m4
Proof
  simp[fagt_5_7_c1_aux_1, fagt_5_7_c1_aux_2]
QED
