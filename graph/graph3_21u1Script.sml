Theory graph3_21u1

Ancestors graph2_1 graph2_2 graph3_6u1

(* aux for 3.21-u1: G' (nodes 0 P1, 1 P2, 2 T, 3 R, 4 F1) *)
Definition ex321_Gp_def:
  ex321_Gp = <|
    V := {0n; 1n; 2n; 3n; 4n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 0 else if e = 3 then 4 else
              if e = 4 then 2 else if e = 5 then 2 else
              if e = 6 then 1 else if e = 7 then 1 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 4 else if e = 3 then 3 else
              if e = 4 then 0 else if e = 5 then 3 else
              if e = 6 then 1 else if e = 7 then 1 else ARB |>
End

Definition ex321_tGp_def:
  ex321_tGp = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 2 else
              if v = 4 then 3 else ARB ;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else
              if e = 2 then 4 else if e = 3 then 5 else
              if e = 4 then 6 else if e = 5 then 7 else
              if e = 6 then 0 else if e = 7 then 1 else ARB |>
End

(* aux for 3.21-u1: X (nodes as G', plus 5 F1') *)
Definition ex321_X_def:
  ex321_X = <|
    V := {0n; 1n; 2n; 3n; 4n; 5n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n; 8n; 9n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 0 else if e = 3 then 4 else
              if e = 4 then 2 else if e = 5 then 2 else
              if e = 6 then 1 else if e = 7 then 1 else
              if e = 8 then 1 else if e = 9 then 5 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 4 else if e = 3 then 3 else
              if e = 4 then 0 else if e = 5 then 3 else
              if e = 6 then 1 else if e = 7 then 1 else
              if e = 8 then 5 else if e = 9 then 3 else ARB |>
End

Definition ex321_tX_def:
  ex321_tX = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 2 else
              if v = 4 then 3 else if v = 5 then 3 else ARB ;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else
              if e = 2 then 4 else if e = 3 then 5 else
              if e = 4 then 6 else if e = 5 then 7 else
              if e = 6 then 2 else if e = 7 then 3 else
              if e = 8 then 4 else if e = 9 then 5 else ARB |>
End

(* aux for 3.21-u1: G'_3 (nodes 0 P1, 1 P2, 2 T, 3 R, 4 F1, 5 F1') *)
Definition ex321_G3p_def:
  ex321_G3p = <|
    V := {0n; 1n; 2n; 3n; 4n; 5n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n; 8n; 9n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 0 else if e = 3 then 4 else
              if e = 4 then 1 else if e = 5 then 1 else
              if e = 6 then 1 else if e = 7 then 5 else
              if e = 8 then 2 else if e = 9 then 2 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 4 else if e = 3 then 3 else
              if e = 4 then 1 else if e = 5 then 1 else
              if e = 6 then 5 else if e = 7 then 3 else
              if e = 8 then 1 else if e = 9 then 3 else ARB |>
End

Definition ex321_tG3p_def:
  ex321_tG3p = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 2 else
              if v = 4 then 3 else if v = 5 then 3 else ARB ;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else
              if e = 2 then 4 else if e = 3 then 5 else
              if e = 4 then 2 else if e = 5 then 9 else
              if e = 6 then 4 else if e = 7 then 5 else
              if e = 8 then 6 else if e = 9 then 7 else ARB |>
End

(* Constr 3.21-u1 p51 l21 | deps: Constr 3.6-u1 | proof: own *)
Definition fagt_3_21_u1_def:
  ex321_data =
    ((ex321_Gp, ex321_tGp), (ex321_X, ex321_tX), (ex321_G3p, ex321_tG3p))
End

(* aux for 3.21-u1 *)
Theorem fagt_3_21_u1_typed:
  is_typed_graph ME_TG ex321_Gp ex321_tGp /\
  is_typed_graph ME_TG ex321_X ex321_tX /\
  is_typed_graph ME_TG ex321_G3p ex321_tG3p
Proof
  rpt conj_tac >>
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, ex321_Gp_def, ex321_tGp_def, ex321_X_def, ex321_tX_def,
    ex321_G3p_def, ex321_tG3p_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED
