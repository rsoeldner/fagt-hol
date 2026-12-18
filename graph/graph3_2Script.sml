Theory graph3_2

Ancestors graph2_1 graph2_2 graph3_1

(* aux for 3.9 *)
Definition gluing_points_def:
  gluing_points (K : ('v,'e) graph) (l : ('v,'v,'e,'e) gmor) =
    (IMAGE l.fV K.V, IMAGE l.fE K.E)
End

Definition identification_points_def:
  identification_points (L : ('v,'e) graph) (m : ('v,'v,'e,'e) gmor) =
    ({v | v IN L.V /\ (?w. w IN L.V /\ w <> v /\ m.fV v = m.fV w)},
     {e | e IN L.E /\ (?f. f IN L.E /\ f <> e /\ m.fE e = m.fE f)})
End

Definition dangling_points_def:
  dangling_points (L : ('v,'e) graph) (G : ('v,'e) graph)
                  (m : ('v,'v,'e,'e) gmor) =
    {v | v IN L.V /\
         (?e. e IN G.E /\ e NOTIN IMAGE m.fE L.E /\
              (G.s e = m.fV v \/ G.t e = m.fV v))}
End

(* Def 3.9 p44 l55 | deps: Def 3.1, Def 2.1, Def 2.4 | proof: book *)
Definition fagt_3_9_def:
  gluing_condition
    (L : ('v,'e) graph) (K : ('v,'e) graph) (R : ('v,'e) graph)
    (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor)
    (G : ('v,'e) graph) (m : ('v,'v,'e,'e) gmor) <=>
    is_prod L K R l r /\ wf_graph G /\ is_gmor L G m /\
    (FST (identification_points L m) UNION dangling_points L G m)
      SUBSET FST (gluing_points K l) /\
    SND (identification_points L m) SUBSET SND (gluing_points K l)
End

(* aux for 3.9 *)
Definition tgluing_condition_def:
  tgluing_condition
    TG
    (L : ('v,'e) graph) (tL : ('v,'vt,'e,'et) gmor)
    (K : ('v,'e) graph) (tK : ('v,'vt,'e,'et) gmor)
    (R : ('v,'e) graph) (tR : ('v,'vt,'e,'et) gmor)
    (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor)
    (G : ('v,'e) graph) (tG : ('v,'vt,'e,'et) gmor)
    (m : ('v,'v,'e,'e) gmor) <=>
    is_tprod TG L tL K tK R tR l r /\
    is_typed_graph TG G tG /\
    is_typed_gmor TG L tL G tG m /\
    (FST (identification_points L m) UNION dangling_points L G m)
      SUBSET FST (gluing_points K l) /\
    SND (identification_points L m) SUBSET SND (gluing_points K l)
End

(* aux for 3.10-c1 *)
Definition sf_TG_def:
  sf_TG = <|
    V := {0n; 1n; 2n; 3n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 0 else if e = 3 then 0 else
              if e = 4 then 0 else if e = 5 then 3 else
              if e = 6 then 1 else if e = 7 then 1 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 0 else if e = 3 then 0 else
              if e = 4 then 3 else if e = 5 then 2 else
              if e = 6 then 0 else if e = 7 then 2 else ARB |>
End

Definition sf_L_def:
  sf_L = <|
    V := {0n; 1n} ;
    E := {0n; 1n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else ARB |>
End

Definition sf_K_def:
  sf_K = <|
    V := {0n; 1n} ;
    E := EMPTY ;
    s := \e. ARB ;
    t := \e. ARB |>
End

Definition sf_R_def:
  sf_R = <|
    V := {0n; 1n; 2n} ;
    E := {0n; 1n; 2n; 3n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 0 else if e = 3 then 1 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 2 else ARB |>
End

Definition sf_S_def:
  sf_S = <|
    V := {0n; 1n; 2n; 3n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n} ;
    s := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 1 else
              if e = 4 then 2 else if e = 5 then 2 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 0 else
              if e = 2 then 1 else if e = 3 then 1 else
              if e = 4 then 0 else if e = 5 then 3 else ARB |>
End

Definition sf_tL_def:
  sf_tL = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 2 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End

Definition sf_tK_def:
  sf_tK = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 2 else ARB ;
    fE := \e. ARB |>
End

Definition sf_tR_def:
  sf_tR = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 3 else
              if v = 2 then 2 else ARB ;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else
              if e = 2 then 4 else if e = 3 then 5 else ARB |>
End

Definition sf_tS_def:
  sf_tS = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 2 else ARB ;
    fE := \e. if e = 0 then 0 else if e = 1 then 1 else
              if e = 2 then 0 else if e = 3 then 1 else
              if e = 4 then 6 else if e = 5 then 7 else ARB |>
End

Definition sf_l_def:
  sf_l = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 1 else ARB ;
    fE := \e. ARB |>
End

Definition sf_r_def:
  sf_r = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 2 else ARB ;
    fE := \e. ARB |>
End

Definition sf_m_def:
  sf_m = <|
    fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB ;
    fE := \e. if e = 0 then 2 else if e = 1 then 3 else ARB |>
End

(* aux for 3.10-c1 *)
Theorem fagt_3_10_c1_aux_1:
  gluing_points sf_K sf_l = ({0n; 1n}, EMPTY)
Proof
rw[gluing_points_def, sf_K_def, sf_l_def]
QED

Theorem fagt_3_10_c1_aux_2a:
  wf_graph sf_L /\ wf_graph sf_K /\ wf_graph sf_R
Proof
  rw[fagt_2_1_def, sf_L_def, sf_K_def, sf_R_def]
QED

Theorem fagt_3_10_c1_aux_2b:
  is_typed_graph sf_TG sf_L sf_tL
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    sf_TG_def, sf_L_def, sf_tL_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_2c:
  is_typed_graph sf_TG sf_K sf_tK
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    sf_TG_def, sf_K_def, sf_tK_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_2d:
  is_typed_graph sf_TG sf_R sf_tR
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    sf_TG_def, sf_R_def, sf_tR_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_2e:
  is_typed_gmor sf_TG sf_K sf_tK sf_L sf_tL sf_l
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
    fagt_2_1_def, sf_TG_def, sf_K_def, sf_tK_def, sf_L_def,
    sf_tL_def, sf_l_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_2f:
  is_typed_gmor sf_TG sf_K sf_tK sf_R sf_tR sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
    fagt_2_1_def, sf_TG_def, sf_K_def, sf_tK_def, sf_R_def,
    sf_tR_def, sf_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_2g:
  gmor_inj sf_K sf_L sf_l
Proof
  PURE_REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def,
    sf_K_def, sf_L_def, sf_l_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_2h:
  gmor_inj sf_K sf_R sf_r
Proof
  PURE_REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def,
    sf_K_def, sf_R_def, sf_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_2:
  is_tprod sf_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
Proof
  rw[is_tprod_def, fagt_3_10_c1_aux_2a, fagt_3_10_c1_aux_2b,
     fagt_3_10_c1_aux_2c, fagt_3_10_c1_aux_2d,
     fagt_3_10_c1_aux_2e, fagt_3_10_c1_aux_2f,
     fagt_3_10_c1_aux_2g, fagt_3_10_c1_aux_2h]
QED

Theorem fagt_3_10_c1_aux_3:
  is_typed_graph sf_TG sf_S sf_tS
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    sf_TG_def, sf_S_def, sf_tS_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_4:
  is_typed_gmor sf_TG sf_L sf_tL sf_S sf_tS sf_m
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
    fagt_2_1_def, sf_TG_def, sf_L_def, sf_tL_def, sf_S_def,
    sf_tS_def, sf_m_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_5:
  identification_points sf_L sf_m = (EMPTY, EMPTY)
Proof
PURE_REWRITE_TAC[identification_points_def, sf_L_def, sf_m_def] >>
EVAL_TAC >>
SIMP_TAC (bool_ss) [pred_setTheory.SUBSET_DEF, pred_setTheory.IN_GSPEC_IFF,
  pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
rw[]
QED

Theorem fagt_3_10_c1_aux_6:
  dangling_points sf_L sf_S sf_m = {1n}
Proof
PURE_REWRITE_TAC[dangling_points_def, sf_L_def, sf_S_def, sf_m_def] >>
EVAL_TAC >>
SIMP_TAC (bool_ss) [pred_setTheory.SUBSET_DEF, pred_setTheory.IN_GSPEC_IFF,
  pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
CONJ_TAC >> TRY (GEN_TAC >> rpt strip_tac >> rw[]) >>
TRY (qexists_tac `5` >> EVAL_TAC)
QED

Theorem fagt_3_10_c1_aux_7:
  is_prod sf_L sf_K sf_R sf_l sf_r
Proof
  PURE_REWRITE_TAC[fagt_3_1_def, fagt_2_4_inj_def, fagt_2_4_def,
    fagt_2_1_def, sf_L_def, sf_K_def, sf_R_def, sf_l_def, sf_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_8:
  wf_graph sf_S
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, sf_S_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_9:
  is_gmor sf_L sf_S sf_m
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, sf_L_def, sf_S_def, sf_m_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c1_aux_10:
  gluing_condition sf_L sf_K sf_R sf_l sf_r sf_S sf_m
Proof
  rw[fagt_3_9_def, fagt_3_10_c1_aux_7, fagt_3_10_c1_aux_8,
     fagt_3_10_c1_aux_9, fagt_3_10_c1_aux_1, fagt_3_10_c1_aux_5,
     fagt_3_10_c1_aux_6, pred_setTheory.SUBSET_DEF]
QED

Theorem fagt_3_10_c1_aux_11:
  tgluing_condition sf_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR
                    sf_l sf_r sf_S sf_tS sf_m
Proof
  rw[tgluing_condition_def, fagt_3_10_c1_aux_2, fagt_3_10_c1_aux_3,
     fagt_3_10_c1_aux_4, fagt_3_10_c1_aux_1, fagt_3_10_c1_aux_5,
     fagt_3_10_c1_aux_6, pred_setTheory.SUBSET_DEF]
QED

(* Claim 3.10-c1 p45 l18 | deps: Def 3.9, Ex 3.6 | proof: book *)
Theorem fagt_3_10_c1:
  is_tprod sf_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r /\
  is_typed_graph sf_TG sf_S sf_tS /\
  is_typed_gmor sf_TG sf_L sf_tL sf_S sf_tS sf_m /\
  gluing_points sf_K sf_l = ({0n; 1n}, EMPTY) /\
  identification_points sf_L sf_m = (EMPTY, EMPTY) /\
  dangling_points sf_L sf_S sf_m = {1n} /\
  gluing_condition sf_L sf_K sf_R sf_l sf_r sf_S sf_m /\
  tgluing_condition sf_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR
                    sf_l sf_r sf_S sf_tS sf_m
Proof
  rw[fagt_3_10_c1_aux_1, fagt_3_10_c1_aux_2, fagt_3_10_c1_aux_3,
     fagt_3_10_c1_aux_4, fagt_3_10_c1_aux_5, fagt_3_10_c1_aux_6,
     fagt_3_10_c1_aux_10, fagt_3_10_c1_aux_11]
QED

(* aux for 3.10-c2 *)
Definition dp_L_def:
  dp_L = <| V := {0n}; E := EMPTY; s := \e. ARB; t := \e. ARB |>
End

Definition dp_K_def:
  dp_K = <| V := EMPTY; E := EMPTY; s := \e. ARB; t := \e. ARB |>
End

Definition dp_R_def:
  dp_R = <| V := EMPTY; E := EMPTY; s := \e. ARB; t := \e. ARB |>
End

Definition dp_tL_def:
  dp_tL = <|
    fV := \v. if v = 0 then 0 else ARB ;
    fE := \e. ARB |>
End

Definition dp_tK_def:
  dp_tK = <| fV := \v. ARB; fE := \e. ARB |>
End

Definition dp_tR_def:
  dp_tR = <| fV := \v. ARB; fE := \e. ARB |>
End

Definition dp_l_def:
  dp_l = <| fV := \v. ARB; fE := \e. ARB |>
End

Definition dp_r_def:
  dp_r = <| fV := \v. ARB; fE := \e. ARB |>
End

Definition dp_m_def:
  dp_m = <|
    fV := \v. if v = 0 then 1 else ARB ;
    fE := \e. ARB |>
End

(* aux for 3.10-c2 *)
Theorem fagt_3_10_c2_aux_1:
  gluing_points dp_K dp_l = (EMPTY, EMPTY)
Proof
  rw[gluing_points_def, dp_K_def, dp_l_def]
QED

Theorem fagt_3_10_c2_aux_2:
  is_tprod sf_TG dp_L dp_tL dp_K dp_tK dp_R dp_tR dp_l dp_r
Proof
  PURE_REWRITE_TAC[is_tprod_def, fagt_2_6_def, fagt_2_6_mor_def,
    fagt_2_4_def, fagt_2_4_inj_def, fagt_2_1_def,
    sf_TG_def, dp_L_def, dp_tL_def, dp_K_def, dp_tK_def,
    dp_R_def, dp_tR_def, dp_l_def, dp_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c2_aux_4:
  is_typed_gmor sf_TG dp_L dp_tL sf_S sf_tS dp_m
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
    fagt_2_1_def, sf_TG_def, dp_L_def, dp_tL_def, sf_S_def,
    sf_tS_def, dp_m_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.10-c2 *)
Theorem fagt_3_10_c2_aux_5:
  identification_points dp_L dp_m = (EMPTY, EMPTY)
Proof
  PURE_REWRITE_TAC[identification_points_def, dp_L_def, dp_m_def] >>
  EVAL_TAC >>
  SIMP_TAC (bool_ss) [pred_setTheory.SUBSET_DEF, pred_setTheory.IN_GSPEC_IFF,
    pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rw[]
QED

Theorem fagt_3_10_c2_aux_6:
  dangling_points dp_L sf_S dp_m = {0n}
Proof
  PURE_REWRITE_TAC[dangling_points_def, dp_L_def, sf_S_def, dp_m_def] >>
  EVAL_TAC >>
  SIMP_TAC (bool_ss) [pred_setTheory.SUBSET_DEF, pred_setTheory.IN_GSPEC_IFF,
    pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  qexists_tac `2` >> EVAL_TAC
QED

Theorem fagt_3_10_c2_aux_7:
  is_prod dp_L dp_K dp_R dp_l dp_r
Proof
  PURE_REWRITE_TAC[fagt_3_1_def, fagt_2_4_inj_def, fagt_2_4_def,
    fagt_2_1_def, dp_L_def, dp_K_def, dp_R_def, dp_l_def, dp_r_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c2_aux_9:
  is_gmor dp_L sf_S dp_m
Proof
  PURE_REWRITE_TAC[fagt_2_4_def, dp_L_def, sf_S_def, dp_m_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

Theorem fagt_3_10_c2_aux_10:
  ~gluing_condition dp_L dp_K dp_R dp_l dp_r sf_S dp_m
Proof
  rw[fagt_3_9_def, fagt_3_10_c2_aux_7, fagt_3_10_c1_aux_8,
     fagt_3_10_c2_aux_9, fagt_3_10_c2_aux_1, fagt_3_10_c2_aux_5,
     fagt_3_10_c2_aux_6, pred_setTheory.SUBSET_DEF]
QED

Theorem fagt_3_10_c2_aux_11:
  ~tgluing_condition sf_TG dp_L dp_tL dp_K dp_tK dp_R dp_tR
                    dp_l dp_r sf_S sf_tS dp_m
Proof
  rw[tgluing_condition_def, fagt_3_10_c2_aux_2, fagt_3_10_c1_aux_3,
     fagt_3_10_c2_aux_4, fagt_3_10_c2_aux_1, fagt_3_10_c2_aux_5,
     fagt_3_10_c2_aux_6, pred_setTheory.SUBSET_DEF]
QED

(* Claim 3.10-c2 p45 l29 | deps: Def 3.9, Ex 3.8 | proof: book *)
Theorem fagt_3_10_c2:
  is_tprod sf_TG dp_L dp_tL dp_K dp_tK dp_R dp_tR dp_l dp_r /\
  is_typed_graph sf_TG sf_S sf_tS /\
  is_typed_gmor sf_TG dp_L dp_tL sf_S sf_tS dp_m /\
  gluing_points dp_K dp_l = (EMPTY, EMPTY) /\
  identification_points dp_L dp_m = (EMPTY, EMPTY) /\
  dangling_points dp_L sf_S dp_m = {0n} /\
  ~gluing_condition dp_L dp_K dp_R dp_l dp_r sf_S dp_m /\
  ~tgluing_condition sf_TG dp_L dp_tL dp_K dp_tK dp_R dp_tR
                    dp_l dp_r sf_S sf_tS dp_m
Proof
  rw[fagt_3_10_c2_aux_1, fagt_3_10_c2_aux_2,
     fagt_3_10_c1_aux_3, fagt_3_10_c2_aux_4,
     fagt_3_10_c2_aux_5, fagt_3_10_c2_aux_6,
     fagt_3_10_c2_aux_10, fagt_3_10_c2_aux_11]
QED

(* Def 3.2 p38 l3 | deps: Def 3.1, Def 2.16, Def 2.6, Fact 2.17 | proof: book *)
Definition fagt_3_2_def:
  dpo_step (L : ('v,'e) graph) (K : ('v,'e) graph) (R : ('v,'e) graph)
           (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor)
           (G : ('v,'e) graph) (m : ('v,'v,'e,'e) gmor)
           (D : ('v,'e) graph) (k : ('v,'v,'e,'e) gmor)
           (f : ('v,'v,'e,'e) gmor) (H : ('v,'e) graph)
           (n : ('v,'v,'e,'e) gmor) (g : ('v,'v,'e,'e) gmor) <=>
    is_prod L K R l r /\ m IN Graphs.hom L G /\
    is_pushout Graphs (K, L, D, G) (l, k) (f, m) /\
    is_pushout Graphs (K, R, D, H) (r, k) (g, n)
End

(* aux for 3.2: typed direct transformation *)
Definition tdpo_step_def:
  tdpo_step TG (L : ('v,'e) graph) tL (K : ('v,'e) graph) tK
            (R : ('v,'e) graph) tR
            (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor)
            (G : ('v,'e) graph) tG (m : ('v,'v,'e,'e) gmor)
            (D : ('v,'e) graph) tD (k : ('v,'v,'e,'e) gmor)
            (f : ('v,'v,'e,'e) gmor) (H : ('v,'e) graph) tH
            (n : ('v,'v,'e,'e) gmor) (g : ('v,'v,'e,'e) gmor) <=>
    is_tprod TG L tL K tK R tR l r /\
    m IN (GraphsTG TG).hom (L,tL) (G,tG) /\
    is_pushout (GraphsTG TG) ((K,tK), (L,tL), (D,tD), (G,tG)) (l, k) (f, m) /\
    is_pushout (GraphsTG TG) ((K,tK), (R,tR), (D,tD), (H,tH)) (r, k) (g, n)
End

(* aux for 3.2: G => H by some production of the set P *)
Definition gt_direct_def:
  gt_direct P (G : ('v,'e) graph) (H : ('v,'e) graph) <=>
    ?L K R l r m D k f n g. (L,K,R,l,r) IN P /\
      dpo_step L K R l r G m D k f H n g
End

(* aux for 3.2: =>* closed under isomorphism, as the book allows for n = 0 *)
Definition gt_star_def:
  gt_star P (G : ('v,'e) graph) (H : ('v,'e) graph) <=>
    RTC (\G1 H1. gt_direct P G1 H1 \/ ?i. iso Graphs G1 H1 i) G H
End

Definition tgt_direct_def:
  tgt_direct TG P (G : ('v,'e) graph, tG) (H : ('v,'e) graph, tH) <=>
    ?L tL K tK R tR l r m D tD k f n g.
      ((L,tL),(K,tK),(R,tR),l,r) IN P /\
      tdpo_step TG L tL K tK R tR l r G tG m D tD k f H tH n g
End

Definition tgt_star_def:
  tgt_star TG P GG HH <=>
    RTC (\G1 H1. tgt_direct TG P G1 H1 \/
                 ?i. iso (GraphsTG TG) G1 H1 i) GG HH
End

(* aux for 3.4 *)
Definition is_gts_def:
  is_gts P <=>
    !L K R l r. (L,K,R,l,r) IN P ==> is_prod L K R l r
End

Definition is_tgts_def:
  is_tgts TG P <=>
    wf_graph TG /\
    !L tL K tK R tR l r. ((L,tL),(K,tK),(R,tR),l,r) IN P ==>
      is_tprod TG L tL K tK R tR l r
End

Definition is_graph_grammar_def:
  is_graph_grammar (P,S) <=> is_gts P /\ wf_graph S /\ gt_star P S S
End

Definition is_typed_graph_grammar_def:
  is_typed_graph_grammar (TG,P,S,tS) <=>
    is_tgts TG P /\ wf_graph S /\ is_typed_graph TG S tS /\
    tgt_star TG P (S,tS) (S,tS)
End

(* Def 3.4 p38 l45 | deps: Def 3.1, Def 3.2, Def 2.6 | proof: book *)
Definition fagt_3_4_def:
  graph_language P S = {G | gt_star P S G}
End

Definition typed_graph_language_def:
  typed_graph_language TG P S tS = {G | tgt_star TG P (S,tS) G}
End

(* Def 3.7 p44 l3 | deps: Def 3.1, Def 3.2, Def 2.16 | proof: book *)
Definition fagt_3_7_def:
  applicable L K R l r G m <=>
    is_prod L K R l r /\
    ?D k f. is_pushout Graphs (K,L,D,G) (l,k) (f,m)
End

(* Def 3.7 p44 l3 | deps: Def 3.1, Def 3.2, Def 2.16 | proof: book *)
Definition fagt_3_7_tapplicable_def:
  tapplicable TG L tL K tK R tR l r G tG m <=>
    is_tprod TG L tL K tK R tR l r /\
    ?D tD k f. is_pushout (GraphsTG TG)
      ((K,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m)
End

(* Def 3.15 p47 l43 | deps: Def 3.1, Def 3.2, Def 3.9 | proof: book *)
Definition fagt_3_15_def:
  parallel_independent
    L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 <=>
    dpo_step L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 /\
    dpo_step L2 K2 R2 l2 r2 G m2 D2 k2 f2 H2 n2 g2 /\
    (IMAGE m1.fV L1.V INTER IMAGE m2.fV L2.V) SUBSET
      (IMAGE m1.fV (IMAGE l1.fV K1.V) INTER IMAGE m2.fV (IMAGE l2.fV K2.V)) /\
    (IMAGE m1.fE L1.E INTER IMAGE m2.fE L2.E) SUBSET
      (IMAGE m1.fE (IMAGE l1.fE K1.E) INTER IMAGE m2.fE (IMAGE l2.fE K2.E))
End

(* Def 3.15 p47 l43 | deps: Def 3.1, Def 3.2, Def 3.9 | proof: book *)
Definition fagt_3_15_sequential_def:
  sequential_independent
    L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 <=>
    dpo_step L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 /\
    dpo_step L2 K2 R2 l2 r2 H1 m2 D2 k2 f2 H2 n2 g2 /\
    (IMAGE n1.fV R1.V INTER IMAGE m2.fV L2.V) SUBSET
      (IMAGE n1.fV (IMAGE r1.fV K1.V) INTER IMAGE m2.fV (IMAGE l2.fV K2.V)) /\
    (IMAGE n1.fE R1.E INTER IMAGE m2.fE L2.E) SUBSET
      (IMAGE n1.fE (IMAGE r1.fE K1.E) INTER IMAGE m2.fE (IMAGE l2.fE K2.E))
End

(* Def 3.15 p47 l43 | deps: Def 3.1, Def 3.2, Def 3.9 | proof: book *)
Definition fagt_3_15_tparallel_def:
  tparallel_independent TG
    L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
    L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 <=>
    tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 /\
    tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2 D2 tD2 k2 f2 H2 tH2 n2 g2 /\
    (IMAGE m1.fV L1.V INTER IMAGE m2.fV L2.V) SUBSET
      (IMAGE m1.fV (IMAGE l1.fV K1.V) INTER IMAGE m2.fV (IMAGE l2.fV K2.V)) /\
    (IMAGE m1.fE L1.E INTER IMAGE m2.fE L2.E) SUBSET
      (IMAGE m1.fE (IMAGE l1.fE K1.E) INTER IMAGE m2.fE (IMAGE l2.fE K2.E))
End

(* Def 3.15 p47 l43 | deps: Def 3.1, Def 3.2, Def 3.9 | proof: book *)
Definition fagt_3_15_tsequential_def:
  tsequential_independent TG
    L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
    L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 <=>
    tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 /\
    tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 H1 tH1 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 /\
    (IMAGE n1.fV R1.V INTER IMAGE m2.fV L2.V) SUBSET
      (IMAGE n1.fV (IMAGE r1.fV K1.V) INTER IMAGE m2.fV (IMAGE l2.fV K2.V)) /\
    (IMAGE n1.fE R1.E INTER IMAGE m2.fE L2.E) SUBSET
      (IMAGE n1.fE (IMAGE r1.fE K1.E) INTER IMAGE m2.fE (IMAGE l2.fE K2.E))
End
