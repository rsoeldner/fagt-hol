Theory hlr5_7c2

Ancestors hlr5_6 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.7-c2: S with a = 0, b = 1, c = 2, d = 3; edges e1 = 0, e2 = 1 *)
Definition e572_S_def:
  e572_S = <| V := {0n;1;2;3}; E := {0n;1}; s := (\e. 0n); t := (\e. 1n) |>
End

Definition e572_K_def:
  e572_K = <| V := {}; E := {}; s := (\e. ARB); t := (\e. ARB) |> : (num,num) graph
End

Definition e572_L_def:
  e572_L = <| V := {0n}; E := {}; s := (\e. ARB); t := (\e. ARB) |>
End

Definition e572_l_def:
  e572_l = <| fV := (\v. ARB); fE := (\e. ARB) |> : (num,num,num,num) gmor
End

Definition e572_n_def:
  e572_n = <| fV := (\v. if v = 0n then 0n else ARB); fE := (\e. ARB) |>
End

(* aux for 5.7-c2: test graph, two nodes and a loop at the second *)
Definition e572_X_def:
  e572_X = <| V := {0n;1}; E := {0n}; s := (\e. 1n); t := (\e. 1n) |>
End

Definition e572_h_def:
  e572_h = <| fV := (\v. if v = 0n then 0n else ARB); fE := (\e. ARB) |>
End

Definition e572_kD_def:
  e572_kD (D : (num,num) graph) =
    <| fV := (\v. if v IN D.V then 1n else ARB);
       fE := (\e. if e IN D.E then 0n else ARB) |>
End

(* Claim 5.7-c2 p104 l35 | deps: Def 5.6, Ex 5.5, Def 3.9 | proof: own *)
Theorem fagt_5_7_c2:
  ~(?D k f. is_pushout Graphs (e572_K,e572_L,D,e572_S) (e572_l,k) (f,e572_n))
Proof
  strip_tac >>
  fs[fagt_2_16_def, Graphs_def] >>
  first_x_assum (qspecl_then [`e572_X`, `e572_h`, `e572_kD D`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac >>
      TRY (simp[fagt_2_1_def, e572_X_def] >> NO_TAC) >>
      TRY (simp[fagt_2_4_def, fagt_2_1_def, e572_X_def, e572_L_def, e572_h_def] >> NO_TAC) >>
      TRY (fs[fagt_2_1_def] >> simp[fagt_2_4_def, e572_X_def, e572_kD_def] >>
           rw[] >> res_tac >> simp[] >> NO_TAC) >>
      simp[gmor_comp_def, restrict_def, e572_K_def, gmor_component_equality, FUN_EQ_THM]) >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `x.fV 0 = 0` by
    (qpat_x_assum `gmor_comp e572_L x e572_n = e572_h`
       (mp_tac o AP_TERM ``\g : (num,num,num,num) gmor. g.fV 0n``) >>
     simp[gmor_comp_def, restrict_def, e572_L_def, e572_n_def, e572_h_def]) >>
  `x.fV (e572_S.s 0) = e572_X.s (x.fE 0)` by
    (qpat_x_assum `is_gmor e572_S e572_X x` mp_tac >>
     simp[fagt_2_4_def, e572_S_def]) >>
  `x.fE 0 IN e572_X.E` by
    (qpat_x_assum `is_gmor e572_S e572_X x` mp_tac >>
     simp[fagt_2_4_def, e572_S_def]) >>
  fs[e572_S_def, e572_X_def]
QED
