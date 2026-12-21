Theory graph3_51c2

Ancestors graph2_1 graph2_2 graph3_2 graph3_4 graph3_6u1

(* aux for 3.51-c2: H2 = S plus t', r' attached to p2 (nodes 4 t', 5 r') *)
Definition n352_H_def:
  n352_H = <|
    V := {0n; 1n; 2n; 3n; 4n; 5n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 1 else
              if e = 4 then 2 else if e = 5 then 2 else
              if e = 6 then 4 else if e = 7 then 4 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 1 else
              if e = 4 then 0 else if e = 5 then 3 else
              if e = 6 then 1 else if e = 7 then 5 else ARB |>
End

Definition n352_tH_def:
  n352_tH = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 2 else
              if v = 4 then 1 else if v = 5 then 2 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else
              if e = 2 then 0 else if e = 3 then 1 else
              if e = 4 then 6 else if e = 5 then 7 else
              if e = 6 then 6 else if e = 7 then 7 else ARB |>
End

(* aux for 3.51-c2: R, nodes 0 P, 1 T, 2 R *)
Definition n352_R_def:
  n352_R = <| V := {0n; 1n; 2n}; E := {0n; 1n};
              s := (\e. 1n); t := (\e. if e = 0 then 0n else 2n) |>
End

Definition n352_tR_def:
  n352_tR = <| fV := (\v. if v = 0 then 0n else if v = 1 then 1 else if v = 2 then 2 else ARB);
               fE := (\e. if e = 0 then 6n else if e = 1 then 7 else ARB) |>
End

(* aux for 3.51-c2: X1 = R plus T0 (node 3) and edge 2 : T0 -> P *)
Definition n352_X_def:
  n352_X = <| V := {0n; 1n; 2n; 3n}; E := {0n; 1n; 2n};
              s := (\e. if e = 2 then 3n else 1n);
              t := (\e. if e = 0 then 0n else if e = 1 then 2n else 0n) |>
End

Definition n352_tX_def:
  n352_tX = <| fV := (\v. if v = 0 then 0n else if v = 1 then 1 else
                          if v = 2 then 2 else if v = 3 then 1 else ARB);
               fE := (\e. if e = 0 then 6n else if e = 1 then 7 else
                          if e = 2 then 6 else ARB) |>
End

Definition n352_x_def:
  n352_x = <| fV := (\v. if v = 0 then 0n else if v = 1 then 1 else
                         if v = 2 then 2 else ARB);
              fE := (\e. if e = 0 then 0n else if e = 1 then 1 else ARB) |>
End

Definition n352_y_def:
  n352_y = <| fV := (\v. if v = 0 then 0n else if v = 1 then 1 else
                         if v = 2 then 2 else if v = 3 then 1 else ARB);
              fE := (\e. if e = 0 then 0n else if e = 1 then 1 else
                         if e = 2 then 0 else ARB) |>
End

Definition n352_n_def:
  n352_n = <| fV := (\v. if v = 0 then 1n else if v = 1 then 4 else
                         if v = 2 then 5 else ARB);
              fE := (\e. if e = 0 then 6n else if e = 1 then 7 else ARB) |>
End

(* aux for 3.51-c2 *)
Theorem fagt_3_51_c2_aux_1:
  wf_graph n352_H /\ wf_graph n352_R /\ wf_graph n352_X /\
  is_typed_graph ME_TG n352_H n352_tH /\
  is_typed_graph ME_TG n352_R n352_tR /\
  is_typed_graph ME_TG n352_X n352_tX /\
  is_typed_gmor ME_TG n352_R n352_tR n352_H n352_tH n352_n /\
  is_typed_gmor ME_TG n352_R n352_tR n352_X n352_tX n352_x /\
  is_typed_gmor ME_TG n352_X n352_tX n352_R n352_tR n352_y
Proof
  rpt conj_tac >>
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, n352_H_def, n352_tH_def, n352_R_def, n352_tR_def,
    n352_X_def, n352_tX_def, n352_x_def, n352_y_def, n352_n_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> simp[]
QED

(* aux for 3.51-c2 *)
Theorem fagt_3_51_c2_aux_3:
  !e. e IN n352_H.E /\ n352_tH.fE e = 6 ==> e = 4 \/ e = 6
Proof
  rpt strip_tac >>
  qpat_x_assum `e IN _` mp_tac >> simp[n352_H_def] >> strip_tac >>
  gvs[n352_tH_def]
QED

(* aux for 3.51-c2 *)
Theorem fagt_3_51_c2_aux_2:
  ~(?p. is_typed_gmor ME_TG n352_X n352_tX n352_H n352_tH p /\
        gmor_inj n352_X n352_H p)
Proof
  strip_tac >>
  qpat_x_assum `is_typed_gmor _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE[fagt_2_6_mor_def, fagt_2_4_def]) >>
  qpat_x_assum `gmor_inj _ _ _` (strip_assume_tac o PURE_REWRITE_RULE[fagt_2_4_inj_def]) >>
  `0n IN n352_X.E /\ 2n IN n352_X.E` by (PURE_REWRITE_TAC[n352_X_def] >> SIMP_TAC (srw_ss()) []) >>
  `p.fE 0 IN n352_H.E /\ p.fE 2 IN n352_H.E` by metis_tac[] >>
  `n352_tH.fE (p.fE 0) = n352_tX.fE 0 /\ n352_tH.fE (p.fE 2) = n352_tX.fE 2` by metis_tac[] >>
  `n352_tX.fE 0 = 6 /\ n352_tX.fE 2 = 6` by (PURE_REWRITE_TAC[n352_tX_def] >> SIMP_TAC (srw_ss()) []) >>
  `p.fE 0 = 4 \/ p.fE 0 = 6` by metis_tac[fagt_3_51_c2_aux_3] >>
  `p.fE 2 = 4 \/ p.fE 2 = 6` by metis_tac[fagt_3_51_c2_aux_3] >>
  `p.fE 0 <> p.fE 2` by
    (strip_tac >>
     qpat_x_assum `!e1 e2. e1 IN n352_X.E /\ e2 IN n352_X.E /\ p.fE e1 = p.fE e2 ==> e1 = e2`
       (qspecl_then [`0`,`2`] mp_tac) >>
     simp[]) >>
  `p.fV (n352_X.t 0) = n352_H.t (p.fE 0)` by metis_tac[] >>
  `p.fV (n352_X.t 2) = n352_H.t (p.fE 2)` by metis_tac[] >>
  `n352_X.t 0 = n352_X.t 2` by (PURE_REWRITE_TAC[n352_X_def] >> SIMP_TAC (srw_ss()) []) >>
  `n352_H.t (p.fE 0) = n352_H.t (p.fE 2)` by metis_tac[] >>
  `n352_H.t 4 = 0 /\ n352_H.t 6 = 1` by
    (PURE_REWRITE_TAC[n352_H_def] >> SIMP_TAC (srw_ss()) []) >>
  `p.fE 0 = 4 \/ p.fE 0 = 6` by metis_tac[fagt_3_51_c2_aux_3] >>
  `p.fE 2 = 4 \/ p.fE 2 = 6` by metis_tac[fagt_3_51_c2_aux_3] >>
  `(p.fE 0 = 4 /\ p.fE 2 = 6) \/ (p.fE 0 = 6 /\ p.fE 2 = 4)` by metis_tac[] >>
  `(0n:num) = 1` by metis_tac[] >>
  pop_assum mp_tac >> CONV_TAC numLib.REDUCE_CONV
QED

(* Claim 3.51-c2 p70 l29 | deps: Ex 3.6, Def 3.45, Def 3.50, Constr 3.6-u1 | proof: book *)
Theorem fagt_3_51_c2:
  is_typed_gmor ME_TG n352_R n352_tR n352_H n352_tH n352_n /\
  ~(?p. is_typed_gmor ME_TG n352_X n352_tX n352_H n352_tH p /\
        gmor_inj n352_X n352_H p) /\
  tacon_sat ME_TG n352_R n352_tR n352_H n352_tH n352_n
    (tacon_atom {0n} n352_X n352_tX n352_x (\i. n352_R) (\i. n352_tR) (\i. n352_y))
Proof
  rpt conj_tac
  >- simp[fagt_3_51_c2_aux_1]
  >- ACCEPT_TAC fagt_3_51_c2_aux_2
  >- (simp[tacon_sat_def, fagt_3_51_c2_aux_1] >> rpt strip_tac >>
      metis_tac[fagt_3_51_c2_aux_2])
QED
