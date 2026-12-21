Theory graph3_51c1

Ancestors graph2_1 graph2_2 graph3_2 graph3_4 graph3_4b graph3_6u1

(* aux for 3.51-c1: L, a single P node *)
Definition n351_L_def:
  n351_L = <| V := {0n}; E := ({} : num set); s := (\e. ARB); t := (\e. ARB) |>
End

Definition n351_tL_def:
  n351_tL = <| fV := (\v:num. if v = 0 then 0n else ARB); fE := (\e:num. ARB:num) |>
End

(* aux for 3.51-c1: X, L plus a loop of type active *)
Definition n351_X_def:
  n351_X = <| V := {0n}; E := {0n}; s := (\e. 0n); t := (\e. 0n) |>
End

Definition n351_tX_def:
  n351_tX = <| fV := (\v. if v = 0 then 0n else ARB);
               fE := (\e. if e = 0 then 2n else ARB) |>
End

Definition n351_x_def:
  n351_x = <| fV := (\v. if v = 0 then 0n else ARB); fE := (\e:num. ARB:num) |>
End

(* aux for 3.51-c1: the matches onto p1 and p2 *)
Definition n351_m_def:
  n351_m (i : num) = <| fV := (\v:num. if v = 0 then i else ARB); fE := (\e:num. ARB:num) |>
End

(* aux for 3.51-c1 *)
Theorem fagt_3_51_c1_aux_1:
  wf_graph n351_L /\ wf_graph n351_X /\ wf_graph sf_S /\
  is_typed_graph ME_TG n351_L n351_tL /\
  is_typed_graph ME_TG n351_X n351_tX /\
  is_typed_graph ME_TG sf_S sf_tS
Proof
  rpt conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_1_def, n351_L_def] >> simp[])
  >- (PURE_REWRITE_TAC[fagt_2_1_def, n351_X_def] >> simp[])
  >- (PURE_REWRITE_TAC[fagt_2_1_def, sf_S_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      rpt strip_tac >> rw[])
  >- (PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def,
        n351_L_def, n351_tL_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY])
  >- (PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def,
        n351_X_def, n351_tX_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      rpt strip_tac >> rw[])
  >- ACCEPT_TAC fagt_3_6_u1_aux_S_typed
QED

(* aux for 3.51-c1 *)
Theorem fagt_3_51_c1_aux_2:
  !m. is_typed_gmor ME_TG n351_L n351_tL sf_S sf_tS m <=>
      m = n351_m 0 \/ m = n351_m 1
Proof
  gen_tac >> EQ_TAC
  >- (PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_4_def] >> strip_tac >>
      fs[n351_L_def, n351_tL_def] >>
      `m.fV 0 = 0 \/ m.fV 0 = 1` by
        (qpat_x_assum `m.fV 0 IN sf_S.V` mp_tac >> qpat_x_assum `sf_tS.fV _ = _` mp_tac >>
         simp[sf_S_def, sf_tS_def] >> rw[] >> gvs[]) >>
      `m.fV = (\v. if v = 0 then m.fV 0 else ARB)` by
        (rw[FUN_EQ_THM] >> rw[]) >>
      `m.fE = (\e. ARB)` by simp[FUN_EQ_THM] >>
      gvs[n351_m_def, DB.fetch "graph2_1" "gmor_component_equality"] >>
      metis_tac[])
  >- (strip_tac >> gvs[n351_m_def] >>
      PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_4_def] >>
      simp[fagt_3_51_c1_aux_1, n351_L_def, sf_S_def, n351_tL_def, sf_tS_def] >>
      rw[] >> simp[])
QED

(* aux for 3.51-c1 *)
Theorem fagt_3_51_c1_aux_3:
  ~(?p. is_typed_gmor ME_TG n351_X n351_tX sf_S sf_tS p)
Proof
  strip_tac >>
  fs[fagt_2_6_mor_def, fagt_2_4_def] >>
  fs[n351_X_def, n351_tX_def] >>
  `p.fE 0 IN sf_S.E` by metis_tac[] >>
  `sf_tS.fE (p.fE 0) = 2` by metis_tac[] >>
  `sf_S.E = {0n;1;2;3;4;5}` by simp[sf_S_def] >>
  `!e. e IN {0n;1;2;3;4;5} ==> sf_tS.fE e <> 2` by
    (SIMP_TAC (srw_ss()) [sf_tS_def, pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
     rpt strip_tac >> rw[]) >>
  metis_tac[]
QED

(* aux for 3.51-c1 *)
Theorem fagt_3_51_c1_aux_4:
  is_typed_gmor ME_TG n351_L n351_tL n351_X n351_tX n351_x
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_4_def] >>
  simp[fagt_3_51_c1_aux_1] >>
  SIMP_TAC (srw_ss()) [n351_L_def, n351_X_def, n351_tL_def, n351_tX_def, n351_x_def]
QED

(* Claim 3.51-c1 p70 l24 | deps: Ex 3.6, Def 3.47, Def 3.50, Constr 3.6-u1 | proof: book *)
Theorem fagt_3_51_c1:
  (!m. is_typed_gmor ME_TG n351_L n351_tL sf_S sf_tS m <=>
       m = n351_m 0 \/ m = n351_m 1) /\
  n351_m 0 <> n351_m 1 /\
  tacon_sat ME_TG n351_L n351_tL sf_S sf_tS (n351_m 0)
    (tacon_atom ({} : num set) n351_X n351_tX n351_x (\i. ARB) (\i. ARB) (\i. ARB)) /\
  tacon_sat ME_TG n351_L n351_tL sf_S sf_tS (n351_m 1)
    (tacon_atom ({} : num set) n351_X n351_tX n351_x (\i. ARB) (\i. ARB) (\i. ARB))
Proof
  `!m. is_typed_gmor ME_TG n351_L n351_tL sf_S sf_tS m ==>
       tacon_sat ME_TG n351_L n351_tL sf_S sf_tS m
         (tacon_atom ({} : num set) n351_X n351_tX n351_x (\i. ARB) (\i. ARB) (\i. ARB))` by
    (rpt strip_tac >> simp[tacon_sat_def, fagt_3_51_c1_aux_1, fagt_3_51_c1_aux_4] >>
     rpt strip_tac >> metis_tac[fagt_3_51_c1_aux_3]) >>
  rpt conj_tac
  >- ACCEPT_TAC fagt_3_51_c1_aux_2
  >- (simp[n351_m_def, DB.fetch "graph2_1" "gmor_component_equality", FUN_EQ_THM] >>
      qexists_tac `0` >> simp[])
  >- (first_x_assum irule >> simp[fagt_3_51_c1_aux_2])
  >- (first_x_assum irule >> simp[fagt_3_51_c1_aux_2])
QED
