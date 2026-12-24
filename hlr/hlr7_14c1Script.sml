Theory hlr7_14c1

Ancestors hlr7_11 hlr7_12c1 graph2_2 graph2_1 catA_1 pred_set

(* aux for 7.14-c1: a graph morphism given by vertex and edge maps on G *)
Definition e714_mor_def:
  e714_mor (G : (num,num) graph) fv fe =
    <| fV := restrict G.V fv ; fE := restrict G.E fe |>
End

(* aux for 7.14-c1: P = ({v},{}) with v = 3 *)
Definition e714_P_def:
  e714_P = <| V := {3n}; E := {}; s := (\e. 0n); t := (\e. 0n) |>
End

(* aux for 7.14-c1: C = ({v},{l}) with l = 1 a loop at v *)
Definition e714_C_def:
  e714_C = <| V := {3n}; E := {1n}; s := (\e. 3n); t := (\e. 3n) |>
End

(* aux for 7.14-c1: R = ({1,2},{e}) with e = 0 : 1 -> 2 *)
Definition e714_R_def:
  e714_R = <| V := {1n;2}; E := {0n}; s := (\e. 1n); t := (\e. 2n) |>
End

(* aux for 7.14-c1: S1 = R + P *)
Definition e714_S1_def:
  e714_S1 = <| V := {1n;2;3}; E := {0n}; s := (\e. 1n); t := (\e. 2n) |>
End

(* aux for 7.14-c1: S4 = ({u,v},{e}) with u = 4 and e a loop at u *)
Definition e714_S4_def:
  e714_S4 = <| V := {3n;4}; E := {0n}; s := (\e. 4n); t := (\e. 4n) |>
End

(* aux for 7.14-c1: S5 = ({u},{e}) with e a loop at u *)
Definition e714_S5_def:
  e714_S5 = <| V := {4n}; E := {0n}; s := (\e. 4n); t := (\e. 4n) |>
End

(* aux for 7.14-c1: the five gluings (S_j, s_j, p_j) of R and P *)
Definition e714_gl_def:
  e714_gl (j : num) =
    if j = 1 then (e714_S1, e714_mor e714_R (\x. x) (\x. x),
                   e714_mor e714_P (\x. x) (\x. x))
    else if j = 2 then (e714_R, e714_mor e714_R (\x. x) (\x. x),
                        e714_mor e714_P (\x. 1) (\x. x))
    else if j = 3 then (e714_R, e714_mor e714_R (\x. x) (\x. x),
                        e714_mor e714_P (\x. 2) (\x. x))
    else if j = 4 then (e714_S4, e714_mor e714_R (\x. 4) (\x. x),
                        e714_mor e714_P (\x. x) (\x. x))
    else (e714_S5, e714_mor e714_R (\x. 4) (\x. x),
          e714_mor e714_P (\x. 4) (\x. x))
End

(* aux for 7.14-c1: each S_j is a graph, s_j and p_j are morphisms, p_j is injective *)
Theorem e714_gl_mor:
  !j. 1 <= j /\ j <= 5 ==>
      wf_graph (FST (e714_gl j)) /\
      is_gmor e714_R (FST (e714_gl j)) (FST (SND (e714_gl j))) /\
      gmor_inj e714_P (FST (e714_gl j)) (SND (SND (e714_gl j)))
Proof
  rpt strip_tac >>
  `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by decide_tac >>
  rw[e714_gl_def, fagt_2_1_def, fagt_2_4_inj_def, fagt_2_4_def, e714_mor_def,
     restrict_def, e714_R_def, e714_P_def, e714_S1_def, e714_S4_def, e714_S5_def]
QED

(* aux for 7.14-c1: each (s_j, p_j) is jointly surjective *)
Theorem e714_gl_surj:
  !j. 1 <= j /\ j <= 5 ==>
      IMAGE (FST (SND (e714_gl j))).fV e714_R.V UNION
      IMAGE (SND (SND (e714_gl j))).fV e714_P.V = (FST (e714_gl j)).V /\
      IMAGE (FST (SND (e714_gl j))).fE e714_R.E UNION
      IMAGE (SND (SND (e714_gl j))).fE e714_P.E = (FST (e714_gl j)).E
Proof
  rpt strip_tac >>
  `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by decide_tac >>
  rw[e714_gl_def, e714_mor_def, restrict_def, e714_R_def, e714_P_def,
     e714_S1_def, e714_S4_def, e714_S5_def, EXTENSION] >>
  metis_tac[]
QED
