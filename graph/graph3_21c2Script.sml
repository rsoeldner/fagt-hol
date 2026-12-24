Theory graph3_21c2

Ancestors graph3_21c1 graph3_21u1 graph3_17c2 graph3_6c6 graph3_6c5 graph3_6c4 graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.21-c2: setFlag at p1 in G2, typing of the context e6_D *)
Definition c321c2_tD1_def:
  c321c2_tD1 = <| fV := \v. if v IN e6_D.V then t1_tH.fV v else ARB;
                  fE := \e. if e IN e6_D.E then t1_tH.fE e else ARB |>
End

(* aux for 3.21-c2: D -> G'_3 (flag of p2 is node 5 there) *)
Definition c321c2_g1_def:
  c321c2_g1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else
                           if v = 2 then 2 else if v = 3 then 3 else
                           if v = 4 then 5 else ARB;
                 fE := \e. if e = 2 then 4 else if e = 3 then 5 else if e = 4 then 8 else
                           if e = 5 then 9 else if e = 6 then 6 else if e = 7 then 7 else ARB |>
End

(* aux for 3.21-c2: R -> G'_3 *)
Definition c321c2_n1_def:
  c321c2_n1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 4 else if v = 2 then 3 else ARB;
                 fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 2 else
                           if e = 3 then 3 else ARB |>
End

(* aux for 3.21-c2: enter at p2 in G'_3, match *)
Definition c321c2_m2_def:
  c321c2_m2 = <| fV := \v. if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 3 else
                           if v = 3 then 5 else ARB;
                 fE := \e. if e = 4 then 6 else if e = 5 then 7 else if e = 6 then 8 else
                           if e = 7 then 9 else if e = 9 then 5 else ARB |>
End

(* aux for 3.21-c2: G'_3 without p2's flag, its edges and the check loop *)
Definition c321c2_D2_def:
  c321c2_D2 = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 1n; 2n; 3n; 4n; 8n; 9n};
                 s := ex321_G3p.s; t := ex321_G3p.t |>
End

Definition c321c2_tD2_def:
  c321c2_tD2 = <| fV := \v. if v IN c321c2_D2.V then ex321_tG3p.fV v else ARB;
                  fE := \e. if e IN c321c2_D2.E then ex321_tG3p.fE e else ARB |>
End

Definition c321c2_k2_def:
  c321c2_k2 = <| fV := \v. if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 3 else ARB;
                 fE := \e. if e = 6 then 8 else if e = 7 then 9 else ARB |>
End

Definition c321c2_f2_def:
  c321c2_f2 = <| fV := \v. if v IN {0n;1n;2n;3n;4n} then v else ARB;
                 fE := \e. if e IN {0n;1n;2n;3n;4n;8n;9n} then e else ARB |>
End

(* aux for 3.21-c2: D -> G4 (flag of p1 is node 5 in G4) *)
Definition c321c2_g2_def:
  c321c2_g2 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else
                           if v = 2 then 2 else if v = 3 then 3 else
                           if v = 4 then 5 else ARB;
                 fE := \e. if e = 0 then 0 else if e = 1 then 1 else if e = 2 then 8 else
                           if e = 3 then 9 else if e = 4 then 2 else if e = 8 then 4 else
                           if e = 9 then 5 else ARB |>
End

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_wf:
  wf_graph c321c2_D2 /\ wf_graph ex321_G3p
Proof
  PURE_REWRITE_TAC[fagt_2_1_def, c321c2_D2_def, ex321_G3p_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tyD1:
  is_typed_graph ME_TG e6_D c321c2_tD1
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def,
    e6_D_def, c321c2_tD1_def, t1_H_def, t1_tH_def, sf_H_def, sf_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tyD2:
  is_typed_graph ME_TG c321c2_D2 c321c2_tD2
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def,
    c321c2_D2_def, c321c2_tD2_def, ex321_G3p_def, ex321_tG3p_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

val tys_th =
  LIST_CONJ [fagt_3_21_c2_aux_tyD1, fagt_3_21_c2_aux_tyD2, fagt_3_6_c4_aux_T1,
    fagt_3_6_c6_aux_T1, fagt_3_21_u1_typed,
    REWRITE_RULE [is_tprod_def] fagt_3_6_u1_aux_setFlag_tprod,
    REWRITE_RULE [is_tprod_def] fagt_3_6_u1_aux_enter_tprod];

fun tm_tac ths =
  REWRITE_TAC[fagt_2_6_mor_def, fagt_2_4_def, tys_th] >>
  PURE_REWRITE_TAC (ths @ [fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def]) >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[];

val H_defs = [t1_H_def, t1_tH_def, sf_H_def, sf_tH_def];
val G3_defs = [ex321_G3p_def, ex321_tG3p_def];
val H4_defs = [e6_H_def, e6_tH_def, t1_H_def, sf_H_def];

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tm1a:
  is_typed_gmor ME_TG sf_K sf_tK e6_D c321c2_tD1 e6_k
Proof
  tm_tac ([sf_K_def, sf_tK_def, e6_D_def, c321c2_tD1_def, e6_k_def] @ H_defs)
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tm1b:
  is_typed_gmor ME_TG sf_L sf_tL t1_H t1_tH e6_m
Proof
  tm_tac ([sf_L_def, sf_tL_def, e6_m_def] @ H_defs)
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tm1c:
  is_typed_gmor ME_TG e6_D c321c2_tD1 t1_H t1_tH e6_f
Proof
  tm_tac ([e6_D_def, c321c2_tD1_def, e6_f_def] @ H_defs)
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tm1d:
  is_typed_gmor ME_TG sf_R sf_tR ex321_G3p ex321_tG3p c321c2_n1
Proof
  tm_tac ([sf_R_def, sf_tR_def, c321c2_n1_def] @ G3_defs)
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tm1e:
  is_typed_gmor ME_TG e6_D c321c2_tD1 ex321_G3p ex321_tG3p c321c2_g1
Proof
  tm_tac ([e6_D_def, c321c2_tD1_def, c321c2_g1_def] @ H_defs @ G3_defs)
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tm2a:
  is_typed_gmor ME_TG en_K en_tK c321c2_D2 c321c2_tD2 c321c2_k2
Proof
  tm_tac ([en_K_def, en_tK_def, c321c2_D2_def, c321c2_tD2_def, c321c2_k2_def] @ G3_defs)
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tm2b:
  is_typed_gmor ME_TG en_L en_tL ex321_G3p ex321_tG3p c321c2_m2
Proof
  tm_tac ([en_L_def, en_tL_def, c321c2_m2_def] @ G3_defs)
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tm2c:
  is_typed_gmor ME_TG c321c2_D2 c321c2_tD2 ex321_G3p ex321_tG3p c321c2_f2
Proof
  tm_tac ([c321c2_D2_def, c321c2_tD2_def, c321c2_f2_def] @ G3_defs)
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tm2d:
  is_typed_gmor ME_TG en_R en_tR e6_H e6_tH e5_n
Proof
  tm_tac ([en_R_def, en_tR_def, e5_n_def] @ H4_defs)
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_tm2e:
  is_typed_gmor ME_TG c321c2_D2 c321c2_tD2 e6_H e6_tH c321c2_g2
Proof
  tm_tac ([c321c2_D2_def, c321c2_tD2_def, c321c2_g2_def] @ G3_defs @ H4_defs)
QED

val spo_one =
  PURE_REWRITE_TAC[EXISTS_UNIQUE_THM, sf_K_def, sf_R_def, sf_r_def,
    en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, e6_D_def, e6_k_def,
    e5_n_def, e6_H_def, t1_H_def, sf_H_def, ex321_G3p_def,
    c321c2_g1_def, c321c2_n1_def, c321c2_m2_def, c321c2_D2_def,
    c321c2_k2_def, c321c2_f2_def, c321c2_g2_def] >>
  simp_tac (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY,
    DISJ_IMP_THM, FORALL_AND_THM, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR,
    EXISTS_OR_THM] >>
  rw[] >> simp_tac (srw_ss()) [EXISTS_UNIQUE_THM] >> rw[];

val spo_tac = irule fagt_2_25_c2_aux_spo >> spo_one;

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_1RV:
  spo sf_K.V sf_R.V e6_D.V sf_r.fV e6_k.fV ex321_G3p.V c321c2_g1.fV c321c2_n1.fV
Proof
  spo_tac
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_1RE:
  spo sf_K.E sf_R.E e6_D.E sf_r.fE e6_k.fE ex321_G3p.E c321c2_g1.fE c321c2_n1.fE
Proof
  spo_tac
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_2LV:
  spo en_K.V en_L.V c321c2_D2.V en_l.fV c321c2_k2.fV ex321_G3p.V c321c2_f2.fV c321c2_m2.fV
Proof
  spo_tac
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_2LE:
  spo en_K.E en_L.E c321c2_D2.E en_l.fE c321c2_k2.fE ex321_G3p.E c321c2_f2.fE c321c2_m2.fE
Proof
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_2RV:
  spo en_K.V en_R.V c321c2_D2.V en_r.fV c321c2_k2.fV e6_H.V c321c2_g2.fV e5_n.fV
Proof
  spo_tac
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_2RE:
  spo en_K.E en_R.E c321c2_D2.E en_r.fE c321c2_k2.fE e6_H.E c321c2_g2.fE e5_n.fE
Proof
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
  >- spo_one
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_gpo1R:
  gpo sf_K sf_R e6_D sf_r e6_k ex321_G3p c321c2_g1 c321c2_n1
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c2_aux_tm1d) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c2_aux_tm1e) >>
  rw[gpo_def, fagt_3_21_c2_aux_1RV, fagt_3_21_c2_aux_1RE, fagt_3_21_c2_aux_wf]
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_gpo2L:
  gpo en_K en_L c321c2_D2 en_l c321c2_k2 ex321_G3p c321c2_f2 c321c2_m2
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c2_aux_tm2b) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c2_aux_tm2c) >>
  rw[gpo_def, fagt_3_21_c2_aux_2LV, fagt_3_21_c2_aux_2LE, fagt_3_21_c2_aux_wf]
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_gpo2R:
  gpo en_K en_R c321c2_D2 en_r c321c2_k2 e6_H c321c2_g2 e5_n
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c2_aux_tm2d) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c2_aux_tm2e) >>
  rw[gpo_def, fagt_3_21_c2_aux_2RV, fagt_3_21_c2_aux_2RE, fagt_3_6_c6_aux_wf]
QED

val gm_defs = [sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_tL_def,
  sf_tR_def, en_K_def, en_L_def, en_R_def, en_l_def, en_r_def, en_tL_def,
  en_tR_def, t1_H_def, t1_tH_def, sf_H_def, sf_tH_def, e6_H_def, e6_tH_def,
  ex321_G3p_def, ex321_tG3p_def, e6_D_def, c321c2_tD1_def, e6_k_def, e6_f_def,
  e6_m_def, e5_n_def, c321c2_g1_def, c321c2_n1_def, c321c2_m2_def,
  c321c2_D2_def, c321c2_tD2_def, c321c2_k2_def, c321c2_f2_def, c321c2_g2_def];

fun gm_tac K l k gp =
  irule fagt_3_21_c1_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [K, l, k] >> conj_tac >-
    (PURE_REWRITE_TAC (gcompat_def :: gm_defs) >>
     simp_tac (srw_ss()) [pred_setTheory.IN_INSERT,
       pred_setTheory.NOT_IN_EMPTY, DISJ_IMP_THM, FORALL_AND_THM] >> rw[])
    >- simp[gp] >> NO_TAC) >>
  PURE_REWRITE_TAC gm_defs >>
  simp_tac (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY,
    DISJ_IMP_THM, FORALL_AND_THM] >> rw[];

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_gm1L:
  gmed sf_L e6_D t1_H e6_f e6_m c321c2_tD1 sf_tL = t1_tH
Proof
  gm_tac `sf_K` `sf_l` `e6_k` fagt_3_6_c6_aux_gpoL
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_gm1R:
  gmed sf_R e6_D ex321_G3p c321c2_g1 c321c2_n1 c321c2_tD1 sf_tR = ex321_tG3p
Proof
  gm_tac `sf_K` `sf_r` `e6_k` fagt_3_21_c2_aux_gpo1R
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_gm2L:
  gmed en_L c321c2_D2 ex321_G3p c321c2_f2 c321c2_m2 c321c2_tD2 en_tL = ex321_tG3p
Proof
  gm_tac `en_K` `en_l` `c321c2_k2` fagt_3_21_c2_aux_gpo2L
QED

(* aux for 3.21-c2 *)
Theorem fagt_3_21_c2_aux_gm2R:
  gmed en_R c321c2_D2 e6_H c321c2_g2 e5_n c321c2_tD2 en_tR = e6_tH
Proof
  gm_tac `en_K` `en_r` `c321c2_k2` fagt_3_21_c2_aux_gpo2R
QED

(* aux for 3.21-c2: G2 => G'_3 by setFlag at p1 *)
Theorem fagt_3_21_c2_aux_step1:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r t1_H t1_tH e6_m
            e6_D c321c2_tD1 e6_k e6_f ex321_G3p ex321_tG3p c321c2_n1 c321c2_g1
Proof
  irule fagt_3_21_c1_aux_step >>
  simp[fagt_3_21_c2_aux_wf, fagt_3_6_c6_aux_wf, fagt_3_6_c5_aux_wfTG,
       fagt_3_6_u1_aux_setFlag_tprod, tys_th,
       fagt_3_21_c2_aux_tm1a, fagt_3_21_c2_aux_tm1b, fagt_3_21_c2_aux_tm1c,
       fagt_3_21_c2_aux_tm1d, fagt_3_21_c2_aux_tm1e, fagt_3_6_c6_aux_gpoL,
       fagt_3_21_c2_aux_gpo1R, fagt_3_21_c2_aux_gm1L, fagt_3_21_c2_aux_gm1R]
QED

(* aux for 3.21-c2: G'_3 => G4 by enter at p2 *)
Theorem fagt_3_21_c2_aux_step2:
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r ex321_G3p ex321_tG3p c321c2_m2
            c321c2_D2 c321c2_tD2 c321c2_k2 c321c2_f2 e6_H e6_tH e5_n c321c2_g2
Proof
  irule fagt_3_21_c1_aux_step >>
  simp[fagt_3_21_c2_aux_wf, fagt_3_6_c6_aux_wf, fagt_3_6_c5_aux_wfTG,
       fagt_3_6_u1_aux_enter_tprod, tys_th,
       fagt_3_21_c2_aux_tm2a, fagt_3_21_c2_aux_tm2b, fagt_3_21_c2_aux_tm2c,
       fagt_3_21_c2_aux_tm2d, fagt_3_21_c2_aux_tm2e, fagt_3_21_c2_aux_gpo2L,
       fagt_3_21_c2_aux_gpo2R, fagt_3_21_c2_aux_gm2L, fagt_3_21_c2_aux_gm2R]
QED

(* typed graphs are pairs: G2 = (t1_H, t1_tH), G3 = (t1_H, e5_tH) as in Claim 3.6-c5, G'_3 = (ex321_G3p, ex321_tG3p), G4 = (e6_H, e6_tH) *)
(* Claim 3.21-c2 p52 l1 | deps: Thm 3.20, Ex 3.17, Ex 3.6, Constr 3.6-u1, Constr 3.21-u1 | proof: own *)
Theorem fagt_3_21_c2:
  tsequential_independent ME_TG
    en_L en_tL en_K en_tK en_R en_tR en_l en_r t1_H t1_tH e5_m
    e5_D e5_tD e5_k e5_f t1_H e5_tH e5_n e5_g
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r e6_m
    e6_D e6_tD e6_k e6_f e6_H e6_tH e6_n e6_g /\
  tsequential_independent ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r t1_H t1_tH e6_m
    e6_D c321c2_tD1 e6_k e6_f ex321_G3p ex321_tG3p c321c2_n1 c321c2_g1
    en_L en_tL en_K en_tK en_R en_tR en_l en_r c321c2_m2
    c321c2_D2 c321c2_tD2 c321c2_k2 c321c2_f2 e6_H e6_tH e5_n c321c2_g2 /\
  tparallel_independent ME_TG
    en_L en_tL en_K en_tK en_R en_tR en_l en_r t1_H t1_tH e5_m
    e5_D e5_tD e5_k e5_f t1_H e5_tH e5_n e5_g
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r e6_m
    e6_D c321c2_tD1 e6_k e6_f ex321_G3p ex321_tG3p c321c2_n1 c321c2_g1
Proof
  rpt conj_tac
  >- simp[fagt_3_17_c2]
  >> simp[fagt_3_15_tsequential_def, fagt_3_15_tparallel_def, fagt_3_6_c5,
          fagt_3_21_c2_aux_step1, fagt_3_21_c2_aux_step2] >>
  PURE_REWRITE_TAC[sf_L_def, sf_K_def, sf_R_def, sf_l_def, sf_r_def,
    en_L_def, en_K_def, en_l_def, e5_m_def, e6_m_def, c321c2_n1_def,
    c321c2_m2_def] >>
  simp_tac (srw_ss()) [pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY] >>
  simp_tac (srw_ss()) [pred_setTheory.SUBSET_DEF, pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY, pred_setTheory.IN_INTER] >>
  rpt strip_tac >> fs[] >> simp[pred_setTheory.EXTENSION] >> rw[]
QED
