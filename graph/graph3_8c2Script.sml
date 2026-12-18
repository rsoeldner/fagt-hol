Theory graph3_8c2

Ancestors graph3_2 graph2_2 graph2_1 graph3_1

(* aux for 3.8-c2: S plus an isolated extra vertex 4 of type P *)
Definition dx_X_def:
  dx_X = <| V := {0n; 1n; 2n; 3n; 4n}; E := sf_S.E; s := sf_S.s; t := sf_S.t |>
End

Definition dx_tX_def:
  dx_tX = <| fV := (\v. if v = 4 then 0 else sf_tS.fV v); fE := sf_tS.fE |>
End

Definition dx_j_def:
  dx_j = <| fV := (\v. if v IN sf_S.V then v else ARB);
            fE := (\e. if e IN sf_S.E then e else ARB) |>
End

Definition dx_h_def:
  dx_h = <| fV := (\v. if v = 0 then 4 else ARB); fE := (\e. ARB) |>
End

(* aux for 3.8-c2 *)
Theorem fagt_3_8_c2_aux_X:
  wf_graph dx_X /\ is_typed_graph sf_TG dx_X dx_tX /\
  is_typed_gmor sf_TG sf_S sf_tS dx_X dx_tX dx_j /\
  is_typed_gmor sf_TG dp_L dp_tL dx_X dx_tX dx_h
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    sf_TG_def, dx_X_def, dx_tX_def, dx_j_def, dx_h_def, sf_S_def,
    sf_tS_def, dp_L_def, dp_tL_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.8-c2: S plus a parallel edge 6 to na_2 *)
Definition dy_Y_def:
  dy_Y = <| V := sf_S.V; E := {0n; 1n; 2n; 3n; 4n; 5n; 6n};
            s := (\e. if e = 6 then 1 else sf_S.s e);
            t := (\e. if e = 6 then 1 else sf_S.t e) |>
End

Definition dy_tY_def:
  dy_tY = <| fV := sf_tS.fV; fE := (\e. if e = 6 then 0 else sf_tS.fE e) |>
End

Definition dy_j_def:
  dy_j = <| fV := (\v. if v IN sf_S.V then v else ARB);
            fE := (\e. if e IN sf_S.E then e else ARB) |>
End

Definition dy_j2_def:
  dy_j2 = <| fV := (\v. if v IN sf_S.V then v else ARB);
             fE := (\e. if e IN sf_S.E then (if e = 2 then 6 else e) else ARB) |>
End

(* aux for 3.8-c2 *)
Theorem fagt_3_8_c2_aux_Y:
  wf_graph dy_Y /\ is_typed_graph sf_TG dy_Y dy_tY /\
  is_typed_gmor sf_TG sf_S sf_tS dy_Y dy_tY dy_j /\
  is_typed_gmor sf_TG sf_S sf_tS dy_Y dy_tY dy_j2
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    sf_TG_def, dy_Y_def, dy_tY_def, dy_j_def, dy_j2_def, sf_S_def,
    sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.8-c2: universal property of the pushout square *)
Theorem fagt_3_8_c2_aux_univ:
  !D tD k f (X : (num,num) graph) (tX : (num,num,num,num) gmor) (h : (num,num,num,num) gmor) (g : (num,num,num,num) gmor).
    is_pushout (GraphsTG sf_TG)
      ((dp_K,dp_tK),(dp_L,dp_tL),(D,tD),(sf_S,sf_tS)) (dp_l,k) (f,dp_m) /\
    wf_graph X /\ is_typed_graph sf_TG X tX /\
    is_typed_gmor sf_TG dp_L dp_tL X tX h /\
    is_typed_gmor sf_TG D tD X tX g ==>
    ?!x. is_typed_gmor sf_TG sf_S sf_tS X tX x /\
         gmor_comp dp_L x dp_m = h /\ gmor_comp D x f = g
Proof
  rw[fagt_2_16_def] >>
  first_x_assum (qspecl_then [`(X,tX)`,`h`,`g`] mp_tac) >>
  impl_tac
  >- (simp[GraphsTG_def, gmor_comp_def, restrict_def, dp_K_def,
           gmor_component_equality, FUN_EQ_THM] >> rw[]) >>
  simp[GraphsTG_def]
QED

(* aux for 3.8-c2: typed morphisms compose *)
Theorem fagt_3_8_c2_aux_comp:
  wf_graph A /\ is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG B tB C tC g ==>
  is_typed_gmor TG A tA C tC (gmor_comp A g f)
Proof
  rw[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, gmor_comp_def, restrict_def] >>
  rw[] >> fs[] >> metis_tac[]
QED

(* aux for 3.8-c2: dx_X has the edges of sf_S *)
Theorem fagt_3_8_c2_aux_Ex:
  dx_X.E = sf_S.E
Proof
  simp[dx_X_def]
QED

(* Claim 3.8-c2 p44 l17 | deps: Def 3.7, Def 3.2, Ex 3.6 | proof: own *)
Theorem fagt_3_8_c2:
  ~tapplicable sf_TG dp_L dp_tL dp_K dp_tK dp_R dp_tR dp_l dp_r sf_S sf_tS dp_m
Proof
  rw[fagt_3_7_tapplicable_def, fagt_3_10_c2_aux_2] >>
  rpt strip_tac >>
  rename1 `is_pushout _ (_,_,(D,tD),_) (_,k) (f,_)` >>
  `wf_graph D /\ is_typed_gmor sf_TG D tD sf_S sf_tS f` by
    fs[fagt_2_16_def, GraphsTG_def, fagt_2_6_def, fagt_2_6_mor_def] >>
  mp_tac (Q.SPECL [`D`,`tD`,`k`,`f`,`dx_X`,`dx_tX`,`dx_h`,
                   `gmor_comp D dx_j f`] fagt_3_8_c2_aux_univ) >>
  impl_tac
  >- (simp[fagt_3_8_c2_aux_X] >> irule fagt_3_8_c2_aux_comp >> conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`sf_S`,`sf_tS`] >> simp[fagt_3_8_c2_aux_X]) >>
  strip_tac >> fs[EXISTS_UNIQUE_THM] >>
  `x.fV 1 = 4` by
    (qpat_x_assum `gmor_comp dp_L _ _ = dx_h`
       (mp_tac o Q.AP_TERM `\m:(num,num,num,num) gmor. m.fV 0`) >>
     simp_tac (srw_ss()) [gmor_comp_def, restrict_def, dp_L_def, dp_m_def, dx_h_def]) >>
  qpat_x_assum `is_typed_gmor sf_TG sf_S sf_tS dx_X dx_tX x`
    (strip_assume_tac o REWRITE_RULE [fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def]) >>
  `2 IN sf_S.E` by simp[sf_S_def] >>
  `x.fE 2 IN sf_S.E` by metis_tac[dx_X_def, fagt_3_8_c2_aux_Ex] >>
  `x.fV (sf_S.s 2) = dx_X.s (x.fE 2)` by metis_tac[] >>
  pop_assum mp_tac >> pop_assum mp_tac >>
  simp_tac (srw_ss()) [sf_S_def, dx_X_def] >>
  rpt strip_tac >> rpt (qpat_x_assum `!e. _` kall_tac) >>
  rpt (qpat_x_assum `!v. _` kall_tac) >> fs[]
QED
