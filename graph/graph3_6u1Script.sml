Theory graph3_6u1

Ancestors graph2_1 graph2_2 graph3_1 graph3_2 graph3_4

(* aux for 3.6-u1: type graph TG of MutualExclusion *)
Definition ME_TG_def:
  ME_TG = <|
    V := {0n; 1n; 2n; 3n; 4n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n; 8n; 9n; 10n; 11n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 0 else if e = 3 then 0 else
              if e = 4 then 0 else if e = 5 then 3 else
              if e = 6 then 1 else if e = 7 then 1 else
              if e = 8 then 0 else if e = 9 then 0 else
              if e = 10 then 0 else if e = 11 then 4 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 0 else if e = 3 then 0 else
              if e = 4 then 3 else if e = 5 then 2 else
              if e = 6 then 0 else if e = 7 then 2 else
              if e = 8 then 0 else if e = 9 then 0 else
              if e = 10 then 4 else if e = 11 then 2 else ARB |>
End

(* aux for 3.6-u1: setTurn1 production graphs and morphisms *)
Definition st1_L_def:
  st1_L = <|
    V := {0n; 1n; 2n; 3n} ;
    E := {0n; 1n; 2n; 3n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 1 else
              if e = 2 then 2 else if e = 3 then 2 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 1 else
              if e = 2 then 0 else if e = 3 then 3 else ARB |>
End

Definition st1_K_def:
  st1_K = <|
    V := {0n; 1n; 2n; 3n} ;
    E := {0n; 3n} ;
    s := \e. if e = 0 then 0 else if e = 3 then 2 else ARB ;
    t := \e. if e = 0 then 0 else if e = 3 then 3 else ARB |>
End

Definition st1_R_def:
  st1_R = <|
    V := {0n; 1n; 2n; 3n} ;
    E := {0n; 1n; 2n; 3n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 1 else
              if e = 2 then 2 else if e = 3 then 2 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 1 else
              if e = 2 then 1 else if e = 3 then 3 else ARB |>
End

Definition st1_tL_def:
  st1_tL = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 2 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 3 else
              if e = 2 then 6 else if e = 3 then 7 else ARB |>
End

Definition st1_tK_def:
  st1_tK = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 2 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 3 then 7 else ARB |>
End

Definition st1_tR_def:
  st1_tR = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 2 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 9 else
              if e = 2 then 6 else if e = 3 then 7 else ARB |>
End

Definition st1_l_def:
  st1_l = <|
    fV := \v. if v IN st1_K.V then v else ARB ;
    fE := \e. if e = 0 then 0 else if e = 3 then 3 else ARB |>
End

Definition st1_r_def:
  st1_r = <|
    fV := \v. if v IN st1_K.V then v else ARB ;
    fE := \e. if e = 0 then 0 else if e = 3 then 3 else ARB |>
End

(* aux for 3.6-u1: setTurn2 production graphs and morphisms *)
Definition st2_L_def:
  st2_L = <|
    V := {0n; 1n; 2n} ;
    E := {0n; 1n; 2n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 1 else
              if e = 2 then 1 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 2 else ARB |>
End

Definition st2_K_def:
  st2_K = <|
    V := {0n; 1n; 2n} ;
    E := {1n; 2n} ;
    s := \e. if e = 1 then 1 else if e = 2 then 1 else ARB ;
    t := \e. if e = 1 then 0 else if e = 2 then 2 else ARB |>
End

Definition st2_R_def:
  st2_R = <|
    V := {0n; 1n; 2n} ;
    E := {0n; 1n; 2n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 1 else
              if e = 2 then 1 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 2 else ARB |>
End

Definition st2_tL_def:
  st2_tL = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 1 else
              if v = 2 then 2 else ARB ;
    fE := \e. if e = 0 then 3 else if e = 1 then 6 else
              if e = 2 then 7 else ARB |>
End

Definition st2_tK_def:
  st2_tK = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 1 else
              if v = 2 then 2 else ARB ;
    fE := \e. if e = 1 then 6 else if e = 2 then 7 else ARB |>
End

Definition st2_tR_def:
  st2_tR = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 1 else
              if v = 2 then 2 else ARB ;
    fE := \e. if e = 0 then 9 else if e = 1 then 6 else
              if e = 2 then 7 else ARB |>
End

Definition st2_l_def:
  st2_l = <|
    fV := \v. if v IN st2_K.V then v else ARB ;
    fE := \e. if e = 1 then 1 else if e = 2 then 2 else ARB |>
End

Definition st2_r_def:
  st2_r = <|
    fV := \v. if v IN st2_K.V then v else ARB ;
    fE := \e. if e = 1 then 1 else if e = 2 then 2 else ARB |>
End

(* aux for 3.6-u1: enter production graphs and morphisms *)
Definition en_L_def:
  en_L = <|
    V := {0n; 1n; 2n; 3n} ;
    E := {4n; 5n; 6n; 7n; 9n} ;
    s := \e. if e = 4 then 0 else if e = 5 then 3 else
              if e = 6 then 1 else if e = 7 then 1 else
              if e = 9 then 0 else ARB ;
    t := \e. if e = 4 then 3 else if e = 5 then 2 else
              if e = 6 then 0 else if e = 7 then 2 else
              if e = 9 then 0 else ARB |>
End

Definition en_K_def:
  en_K = <|
    V := {0n; 1n; 2n} ;
    E := {6n; 7n} ;
    s := \e. if e = 6 then 1 else if e = 7 then 1 else ARB ;
    t := \e. if e = 6 then 0 else if e = 7 then 2 else ARB |>
End

Definition en_R_def:
  en_R = <|
    V := {0n; 1n; 2n; 4n} ;
    E := {6n; 7n; 8n; 10n; 11n} ;
    s := \e. if e = 6 then 1 else if e = 7 then 1 else
              if e = 8 then 0 else if e = 10 then 0 else
              if e = 11 then 4 else ARB ;
    t := \e. if e = 6 then 0 else if e = 7 then 2 else
              if e = 8 then 0 else if e = 10 then 4 else
              if e = 11 then 2 else ARB |>
End

Definition en_tL_def:
  en_tL = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 1 else
              if v = 2 then 2 else if v = 3 then 3 else ARB ;
    fE := \e. if e = 4 then 4 else if e = 5 then 5 else
              if e = 6 then 6 else if e = 7 then 7 else
              if e = 9 then 9 else ARB |>
End

Definition en_tK_def:
  en_tK = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 1 else
              if v = 2 then 2 else ARB ;
    fE := \e. if e = 6 then 6 else if e = 7 then 7 else ARB |>
End

Definition en_tR_def:
  en_tR = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 1 else
              if v = 2 then 2 else if v = 4 then 4 else ARB ;
    fE := \e. if e = 6 then 6 else if e = 7 then 7 else
              if e = 8 then 8 else if e = 10 then 10 else
              if e = 11 then 11 else ARB |>
End

Definition en_l_def:
  en_l = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 1 else
              if v = 2 then 2 else ARB ;
    fE := \e. if e = 6 then 6 else if e = 7 then 7 else ARB |>
End

Definition en_r_def:
  en_r = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 1 else
              if v = 2 then 2 else ARB ;
    fE := \e. if e = 6 then 6 else if e = 7 then 7 else ARB |>
End

(* aux for 3.6-u1: exit production graphs and morphisms *)
Definition ex_L_def:
  ex_L = <|
    V := {0n; 2n; 4n} ;
    E := {2n; 8n; 10n; 11n} ;
    s := \e. if e = 2 then 0 else if e = 8 then 0 else
              if e = 10 then 0 else if e = 11 then 4 else ARB ;
    t := \e. if e = 2 then 0 else if e = 8 then 0 else
              if e = 10 then 4 else if e = 11 then 2 else ARB |>
End

Definition ex_K_def:
  ex_K = <|
    V := {0n; 2n} ;
    E := EMPTY ;
    s := \e. ARB ;
    t := \e. ARB |>
End

Definition ex_R_def:
  ex_R = <|
    V := {0n; 2n} ;
    E := {0n; 1n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else ARB |>
End

Definition ex_tL_def:
  ex_tL = <|
    fV := \v. if v = 0 then 0 else if v = 2 then 2 else
              if v = 4 then 4 else ARB ;
    fE := \e. if e = 2 then 2 else if e = 8 then 8 else
              if e = 10 then 10 else if e = 11 then 11 else ARB |>
End

Definition ex_tK_def:
  ex_tK = <|
    fV := \v. if v = 0 then 0 else if v = 2 then 2 else ARB ;
    fE := \e. ARB |>
End

Definition ex_tR_def:
  ex_tR = <|
    fV := \v. if v = 0 then 0 else if v = 2 then 2 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End

Definition ex_l_def:
  ex_l = <|
    fV := \v. if v = 0 then 0 else if v = 2 then 2 else ARB ;
    fE := \e. ARB |>
End

Definition ex_r_def:
  ex_r = <|
    fV := \v. if v = 0 then 0 else if v = 2 then 2 else ARB ;
    fE := \e. ARB |>
End

(* aux for 3.6-u1: the five typed productions *)
Definition ME_setFlag_def:
  ME_setFlag = ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),sf_l,sf_r)
End

Definition ME_setTurn1_def:
  ME_setTurn1 = ((st1_L,st1_tL),(st1_K,st1_tK),(st1_R,st1_tR),st1_l,st1_r)
End

Definition ME_setTurn2_def:
  ME_setTurn2 = ((st2_L,st2_tL),(st2_K,st2_tK),(st2_R,st2_tR),st2_l,st2_r)
End

Definition ME_enter_def:
  ME_enter = ((en_L,en_tL),(en_K,en_tK),(en_R,en_tR),en_l,en_r)
End

Definition ME_exit_def:
  ME_exit = ((ex_L,ex_tL),(ex_K,ex_tK),(ex_R,ex_tR),ex_l,ex_r)
End

(* aux for 3.6-u1: production set of MutualExclusion *)
Definition ME_prods_def:
  ME_prods =
    {ME_setFlag; ME_setTurn1; ME_setTurn2; ME_enter; ME_exit}
End

(* Constr 3.6-u1 p39 l12 | deps: Def 2.1, Def 2.6, Def 3.1, Def 3.4 | proof: own *)
Definition fagt_3_6_u1_def:
  mutual_exclusion = (ME_TG, ME_prods, sf_S, sf_tS)
End

(* aux for 3.6-u1 *)
Theorem fagt_3_6_u1_aux_setFlag_tprod:
  is_tprod ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
Proof
  PURE_REWRITE_TAC[is_tprod_def, fagt_3_1_def, fagt_2_6_def,
    fagt_2_6_mor_def, fagt_2_4_def, fagt_2_4_inj_def, fagt_2_1_def,
    ME_TG_def, sf_L_def, sf_tL_def, sf_K_def, sf_tK_def,
    sf_R_def, sf_tR_def, sf_l_def, sf_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-u1 *)
Theorem fagt_3_6_u1_aux_setTurn1_tprod:
  is_tprod ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
Proof
  PURE_REWRITE_TAC[is_tprod_def, fagt_3_1_def, fagt_2_6_def,
    fagt_2_6_mor_def, fagt_2_4_def, fagt_2_4_inj_def, fagt_2_1_def,
    ME_TG_def, st1_L_def, st1_tL_def, st1_K_def, st1_tK_def,
    st1_R_def, st1_tR_def, st1_l_def, st1_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-u1 *)
Theorem fagt_3_6_u1_aux_setTurn2_tprod:
  is_tprod ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r
Proof
  PURE_REWRITE_TAC[is_tprod_def, fagt_3_1_def, fagt_2_6_def,
    fagt_2_6_mor_def, fagt_2_4_def, fagt_2_4_inj_def, fagt_2_1_def,
    ME_TG_def, st2_L_def, st2_tL_def, st2_K_def, st2_tK_def,
    st2_R_def, st2_tR_def, st2_l_def, st2_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-u1 *)
Theorem fagt_3_6_u1_aux_enter_tprod:
  is_tprod ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r
Proof
  PURE_REWRITE_TAC[is_tprod_def, fagt_3_1_def, fagt_2_6_def,
    fagt_2_6_mor_def, fagt_2_4_def, fagt_2_4_inj_def, fagt_2_1_def,
    ME_TG_def, en_L_def, en_tL_def, en_K_def, en_tK_def,
    en_R_def, en_tR_def, en_l_def, en_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-u1 *)
Theorem fagt_3_6_u1_aux_exit_tprod:
  is_tprod ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r
Proof
  PURE_REWRITE_TAC[is_tprod_def, fagt_3_1_def, fagt_2_6_def,
    fagt_2_6_mor_def, fagt_2_4_def, fagt_2_4_inj_def, fagt_2_1_def,
    ME_TG_def, ex_L_def, ex_tL_def, ex_K_def, ex_tK_def,
    ex_R_def, ex_tR_def, ex_l_def, ex_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-u1 *)
Theorem fagt_3_6_u1_aux_TG_wf:
  wf_graph ME_TG
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, ME_TG_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-u1 *)
Theorem fagt_3_6_u1_aux_S_typed:
  is_typed_graph ME_TG sf_S sf_tS
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, sf_S_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.6-u1 *)
Theorem fagt_3_6_u1_aux_is_tgts:
  is_tgts ME_TG ME_prods
Proof
  rw[is_tgts_def, fagt_3_6_u1_aux_TG_wf, ME_prods_def,
     ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def,
     ME_enter_def, ME_exit_def] >>
  rw[fagt_3_6_u1_aux_setFlag_tprod, fagt_3_6_u1_aux_setTurn1_tprod,
     fagt_3_6_u1_aux_setTurn2_tprod, fagt_3_6_u1_aux_enter_tprod,
     fagt_3_6_u1_aux_exit_tprod]
QED

(* Constr 3.6-u1 p39 l12 | deps: Def 2.1, Def 2.6, Def 3.1, Def 3.4 | proof: own *)
Theorem fagt_3_6_u1:
  wf_graph ME_TG /\
  is_typed_graph ME_TG sf_S sf_tS /\
  is_prod sf_L sf_K sf_R sf_l sf_r /\
  is_tprod ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r /\
  is_prod st1_L st1_K st1_R st1_l st1_r /\
  is_tprod ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r /\
  is_prod st2_L st2_K st2_R st2_l st2_r /\
  is_tprod ME_TG st2_L st2_tL st2_K st2_tK st2_R st2_tR st2_l st2_r /\
  is_prod en_L en_K en_R en_l en_r /\
  is_tprod ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r /\
  is_prod ex_L ex_K ex_R ex_l ex_r /\
  is_tprod ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r /\
  ME_setFlag IN ME_prods /\ ME_setTurn1 IN ME_prods /\
  ME_setTurn2 IN ME_prods /\ ME_enter IN ME_prods /\
  ME_exit IN ME_prods /\
  is_typed_graph_grammar (ME_TG, ME_prods, sf_S, sf_tS)
Proof
  rpt conj_tac
  >- ACCEPT_TAC fagt_3_6_u1_aux_TG_wf
  >- ACCEPT_TAC fagt_3_6_u1_aux_S_typed
  >- (metis_tac[fagt_3_6_u1_aux_setFlag_tprod, is_tprod_def, fagt_3_1_def])
  >- ACCEPT_TAC fagt_3_6_u1_aux_setFlag_tprod
  >- (metis_tac[fagt_3_6_u1_aux_setTurn1_tprod, is_tprod_def, fagt_3_1_def])
  >- ACCEPT_TAC fagt_3_6_u1_aux_setTurn1_tprod
  >- (metis_tac[fagt_3_6_u1_aux_setTurn2_tprod, is_tprod_def, fagt_3_1_def])
  >- ACCEPT_TAC fagt_3_6_u1_aux_setTurn2_tprod
  >- (metis_tac[fagt_3_6_u1_aux_enter_tprod, is_tprod_def, fagt_3_1_def])
  >- ACCEPT_TAC fagt_3_6_u1_aux_enter_tprod
  >- (metis_tac[fagt_3_6_u1_aux_exit_tprod, is_tprod_def, fagt_3_1_def])
  >- ACCEPT_TAC fagt_3_6_u1_aux_exit_tprod
  >- simp[ME_prods_def]
  >- simp[ME_prods_def]
  >- simp[ME_prods_def]
  >- simp[ME_prods_def]
  >- simp[ME_prods_def]
  >- (rw[is_typed_graph_grammar_def, fagt_3_6_u1_aux_is_tgts,
        fagt_3_10_c1_aux_8, fagt_3_6_u1_aux_S_typed,
        tgt_star_def, relationTheory.RTC_REFL])
QED
