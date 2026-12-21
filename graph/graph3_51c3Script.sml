Theory graph3_51c3

Ancestors graph2_1 graph2_2 graph3_2 graph3_4 graph3_6u1 graph3_51c2

(* aux for 3.51-c3: H1 = S plus t' (4), r' (5) attached to p1 (0) *)
Definition n353_H_def:
  n353_H = <|
    V := {0n; 1n; 2n; 3n; 4n; 5n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 1 else
              if e = 4 then 2 else if e = 5 then 2 else
              if e = 6 then 4 else if e = 7 then 4 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 1 else
              if e = 4 then 0 else if e = 5 then 3 else
              if e = 6 then 0 else if e = 7 then 5 else ARB |>
End

Definition n353_n_def:
  n353_n = <| fV := (\v. if v = 0 then 0n else if v = 1 then 4 else
                         if v = 2 then 5 else ARB);
              fE := (\e. if e = 0 then 6n else if e = 1 then 7 else ARB) |>
End

Definition n353_p_def:
  n353_p = <| fV := (\v. if v = 0 then 0n else if v = 1 then 4 else
                         if v = 2 then 5 else if v = 3 then 2 else ARB);
              fE := (\e. if e = 0 then 6n else if e = 1 then 7 else
                         if e = 2 then 4 else ARB) |>
End

(* aux for 3.51-c3 *)
Theorem fagt_3_51_c3_aux_1:
  wf_graph n353_H /\ is_typed_graph ME_TG n353_H n352_tH /\
  is_typed_gmor ME_TG n352_R n352_tR n353_H n352_tH n353_n /\
  is_typed_gmor ME_TG n352_X n352_tX n353_H n352_tH n353_p /\
  gmor_inj n352_X n353_H n353_p /\
  gmor_comp n352_R n353_p n352_x = n353_n
Proof
  rpt conj_tac >>
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_4_inj_def,
    fagt_2_1_def, gmor_comp_def, restrict_def, ME_TG_def, n353_H_def, n352_tH_def,
    n352_R_def, n352_tR_def, n352_X_def, n352_tX_def, n352_x_def, n353_n_def,
    n353_p_def, DB.fetch "graph2_1" "gmor_component_equality"] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY,
    FUN_EQ_THM] >>
  rpt strip_tac >> rw[] >> simp[]
QED

(* aux for 3.51-c3 *)
Theorem fagt_3_51_c3_aux_2:
  ~(?q. gmor_comp n352_X q n352_y = n353_p)
Proof
  strip_tac >>
  `(gmor_comp n352_X q n352_y).fV 3 = n353_p.fV 3` by simp[] >>
  `(gmor_comp n352_X q n352_y).fV 1 = n353_p.fV 1` by simp[] >>
  qpat_x_assum `(gmor_comp _ _ _).fV 3 = _`
    (mp_tac o PURE_REWRITE_RULE[gmor_comp_def, restrict_def, n352_X_def, n352_y_def, n353_p_def]) >>
  qpat_x_assum `(gmor_comp _ _ _).fV 1 = _`
    (mp_tac o PURE_REWRITE_RULE[gmor_comp_def, restrict_def, n352_X_def, n352_y_def, n353_p_def]) >>
  SIMP_TAC (srw_ss()) []
QED

(* Claim 3.51-c3 p71 l3 | deps: Ex 3.6, Def 3.45, Def 3.50, Constr 3.6-u1 | proof: book *)
Theorem fagt_3_51_c3:
  is_typed_gmor ME_TG n352_R n352_tR n353_H n352_tH n353_n /\
  is_typed_gmor ME_TG n352_X n352_tX n353_H n352_tH n353_p /\
  gmor_inj n352_X n353_H n353_p /\
  gmor_comp n352_R n353_p n352_x = n353_n /\
  ~(?q. is_typed_gmor ME_TG n352_R n352_tR n353_H n352_tH q /\
        gmor_inj n352_R n353_H q /\
        gmor_comp n352_X q n352_y = n353_p) /\
  ~tacon_sat ME_TG n352_R n352_tR n353_H n352_tH n353_n
    (tacon_atom {0n} n352_X n352_tX n352_x (\i. n352_R) (\i. n352_tR) (\i. n352_y))
Proof
  rpt conj_tac
  >- simp[fagt_3_51_c3_aux_1]
  >- simp[fagt_3_51_c3_aux_1]
  >- simp[fagt_3_51_c3_aux_1]
  >- simp[fagt_3_51_c3_aux_1]
  >- metis_tac[fagt_3_51_c3_aux_2]
  >- (simp[tacon_sat_def] >> rpt disj2_tac >>
      qexists_tac `n353_p` >> simp[fagt_3_51_c3_aux_1] >>
      metis_tac[fagt_3_51_c3_aux_2])
QED
