Theory graph3_21c1

Ancestors graph3_21u1 graph3_17c1 graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* aux for 3.21-c1: match of setFlag in G1 at p1, m' carried along *)
Definition c321_m1_def:
  c321_m1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 3 else ARB ;
               fE := \e. if e = 0 then 0 else if e = 1 then 1 else ARB |>
End

(* aux for 3.21-c1: G1 without the loops at p1 *)
Definition c321_D1_def:
  c321_D1 = <| V := {0n; 1n; 2n; 3n; 4n}; E := {2n; 3n; 4n; 5n; 6n; 7n};
               s := sf_H.s; t := sf_H.t |>
End

Definition c321_tD1_def:
  c321_tD1 = <| fV := \v. if v IN c321_D1.V then sf_tH.fV v else ARB ;
                fE := \e. if e IN c321_D1.E then sf_tH.fE e else ARB |>
End

Definition c321_k1_def:
  c321_k1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 3 else ARB ;
               fE := \e. ARB |>
End

Definition c321_f1_def:
  c321_f1 = <| fV := \v. if v IN {0n;1n;2n;3n;4n} then v else ARB ;
               fE := \e. if e IN {2n;3n;4n;5n;6n;7n} then e else ARB |>
End

Definition c321_g1_def:
  c321_g1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 1 else
                         if v = 2 then 2 else if v = 3 then 3 else
                         if v = 4 then 5 else ARB ;
               fE := \e. if e = 2 then 6 else if e = 3 then 7 else
                         if e = 4 then 4 else if e = 5 then 5 else
                         if e = 6 then 8 else if e = 7 then 9 else ARB |>
End

Definition c321_n1_def:
  c321_n1 = <| fV := \v. if v = 0 then 0 else if v = 1 then 4 else
                         if v = 2 then 3 else ARB ;
               fE := \e. if e = 0 then 0 else if e = 1 then 1 else
                         if e = 2 then 2 else if e = 3 then 3 else ARB |>
End

(* aux for 3.21-c1: match of setFlag in G' at p2, m carried along *)
Definition c321_m2_def:
  c321_m2 = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB ;
               fE := \e. if e = 0 then 2 else if e = 1 then 3 else ARB |>
End

(* aux for 3.21-c1: G' without the loops at p2 *)
Definition c321_D2_def:
  c321_D2 = <| V := {0n; 1n; 2n; 3n; 4n}; E := {0n; 1n; 4n; 5n; 6n; 7n};
               s := sfp_H.s; t := sfp_H.t |>
End

Definition c321_tD2_def:
  c321_tD2 = <| fV := \v. if v IN c321_D2.V then sfp_tH.fV v else ARB ;
                fE := \e. if e IN c321_D2.E then sfp_tH.fE e else ARB |>
End

Definition c321_k2_def:
  c321_k2 = <| fV := \v. if v = 0 then 1 else if v = 1 then 3 else ARB ;
               fE := \e. ARB |>
End

Definition c321_f2_def:
  c321_f2 = <| fV := \v. if v IN {0n;1n;2n;3n;4n} then v else ARB ;
               fE := \e. if e IN {0n;1n;4n;5n;6n;7n} then e else ARB |>
End

Definition c321_g2_def:
  c321_g2 = <| fV := \v. if v IN {0n;1n;2n;3n;4n} then v else ARB ;
               fE := \e. if e = 0 then 0 else if e = 1 then 1 else
                         if e = 4 then 4 else if e = 5 then 5 else
                         if e = 6 then 2 else if e = 7 then 3 else ARB |>
End

Definition c321_n2_def:
  c321_n2 = <| fV := \v. if v = 0 then 1 else if v = 1 then 5 else
                         if v = 2 then 3 else ARB ;
               fE := \e. if e = 0 then 6 else if e = 1 then 7 else
                         if e = 2 then 8 else if e = 3 then 9 else ARB |>
End

(* aux for 3.21-c1: induced typing of a pushout object is any compatible typing *)
Theorem fagt_3_21_c1_aux_medgen:
  gpo A B C f g D f' g' /\ gcompat A f g h k /\
  (!b. b IN B.V ==> tX.fV (g'.fV b) = h.fV b) /\
  (!c. c IN C.V ==> tX.fV (f'.fV c) = k.fV c) /\
  (!b. b IN B.E ==> tX.fE (g'.fE b) = h.fE b) /\
  (!c. c IN C.E ==> tX.fE (f'.fE c) = k.fE c) /\
  (!d. d NOTIN D.V ==> tX.fV d = ARB) /\
  (!d. d NOTIN D.E ==> tX.fE d = ARB) ==>
  gmed B C D f' g' k h = tX
Proof
  strip_tac >>
  qpat_assum `gpo _ _ _ _ _ _ _ _` (fn g =>
    qpat_assum `gcompat _ _ _ _ _` (fn c =>
      strip_assume_tac (MATCH_MP gmed_gens (CONJ g c)))) >>
  simp[gmor_component_equality, FUN_EQ_THM] >> conj_tac >> gen_tac
  >- (Cases_on `x IN D.V`
      >- (`(?b. b IN B.V /\ g'.fV b = x) \/ (?c. c IN C.V /\ f'.fV c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >> metis_tac[])
      >- metis_tac[gmed_arb])
  >- (Cases_on `x IN D.E`
      >- (`(?b. b IN B.E /\ g'.fE b = x) \/ (?c. c IN C.E /\ f'.fE c = x)` by
            (fs[gpo_def, spo_def] >> metis_tac[]) >> metis_tac[])
      >- metis_tac[gmed_arb])
QED

(* aux for 3.21-c1: typed DPO step from concrete squares *)
Theorem fagt_3_21_c1_aux_step:
  !(TG : ('a,'b) graph) (L : ('a,'b) graph) tL (K0 : ('a,'b) graph) tK (R : ('a,'b) graph) tR l r (G : ('a,'b) graph) tG m (D : ('a,'b) graph) tD k f (H : ('a,'b) graph) tH n g.
    wf_graph TG /\ wf_graph D /\
    is_tprod TG L tL K0 tK R tR l r /\
    is_typed_graph TG G tG /\ is_typed_graph TG D tD /\ is_typed_graph TG H tH /\
    is_typed_gmor TG K0 tK D tD k /\ is_typed_gmor TG L tL G tG m /\
    is_typed_gmor TG D tD G tG f /\ is_typed_gmor TG R tR H tH n /\
    is_typed_gmor TG D tD H tH g /\
    gpo K0 L D l k G f m /\ gpo K0 R D r k H g n /\
    gmed L D G f m tD tL = tG /\ gmed R D H g n tD tR = tH ==>
    tdpo_step TG L tL K0 tK R tR l r G tG m D tD k f H tH n g
Proof
  rpt strip_tac >>
  `wf_graph K0 /\ wf_graph L /\ wf_graph R /\ is_typed_gmor TG K0 tK L tL l /\
   is_typed_gmor TG K0 tK R tR r /\ is_gmor K0 L l /\ is_gmor K0 R r` by
    fs[is_tprod_def, fagt_2_6_mor_def] >>
  rw[tdpo_step_def]
  >- (rw[GraphsTG_def] >> fs[fagt_2_6_mor_def])
  >- (irule fagt_3_8_c1_aux_TPO >> fs[fagt_2_6_mor_def])
  >- (irule fagt_3_8_c1_aux_TPO >> fs[fagt_2_6_mor_def])
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_wf:
  wf_graph ME_TG /\ wf_graph c321_D1 /\ wf_graph c321_D2 /\ wf_graph ex321_X
Proof
  rpt conj_tac >>
  PURE_REWRITE_TAC[fagt_2_1_def, ME_TG_def, c321_D1_def, c321_D2_def,
    ex321_X_def, sf_H_def, sfp_H_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tyD1:
  is_typed_graph ME_TG c321_D1 c321_tD1
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def,
    c321_D1_def, c321_tD1_def, sf_H_def, sf_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tyD2:
  is_typed_graph ME_TG c321_D2 c321_tD2
Proof
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def,
    c321_D2_def, c321_tD2_def, sfp_H_def, sfp_tH_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

val tys_th =
  LIST_CONJ [fagt_3_21_c1_aux_tyD1, fagt_3_21_c1_aux_tyD2, fagt_3_6_c3_aux_tH,
    fagt_3_17_c1_aux_ttH, fagt_3_21_u1_typed,
    REWRITE_RULE [is_tprod_def] fagt_3_6_u1_aux_setFlag_tprod];

fun tm_tac ths =
  REWRITE_TAC[fagt_2_6_mor_def, fagt_2_4_def, tys_th] >>
  PURE_REWRITE_TAC (ths @ [fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, ME_TG_def]) >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[];

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tm1a:
  is_typed_gmor ME_TG sf_K sf_tK c321_D1 c321_tD1 c321_k1
Proof
  tm_tac [sf_K_def, sf_tK_def, c321_D1_def, c321_tD1_def, sf_H_def, sf_tH_def, c321_k1_def]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tm1b:
  is_typed_gmor ME_TG sf_L sf_tL sf_H sf_tH c321_m1
Proof
  tm_tac [sf_L_def, sf_tL_def, sf_H_def, sf_tH_def, c321_m1_def]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tm1c:
  is_typed_gmor ME_TG c321_D1 c321_tD1 sf_H sf_tH c321_f1
Proof
  tm_tac [c321_D1_def, c321_tD1_def, sf_H_def, sf_tH_def, sf_H_def, sf_tH_def, c321_f1_def]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tm1d:
  is_typed_gmor ME_TG sf_R sf_tR ex321_X ex321_tX c321_n1
Proof
  tm_tac [sf_R_def, sf_tR_def, ex321_X_def, ex321_tX_def, c321_n1_def]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tm1e:
  is_typed_gmor ME_TG c321_D1 c321_tD1 ex321_X ex321_tX c321_g1
Proof
  tm_tac [c321_D1_def, c321_tD1_def, sf_H_def, sf_tH_def, ex321_X_def, ex321_tX_def, c321_g1_def]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tm2a:
  is_typed_gmor ME_TG sf_K sf_tK c321_D2 c321_tD2 c321_k2
Proof
  tm_tac [sf_K_def, sf_tK_def, c321_D2_def, c321_tD2_def, sfp_H_def, sfp_tH_def, c321_k2_def]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tm2b:
  is_typed_gmor ME_TG sf_L sf_tL sfp_H sfp_tH c321_m2
Proof
  tm_tac [sf_L_def, sf_tL_def, sfp_H_def, sfp_tH_def, c321_m2_def]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tm2c:
  is_typed_gmor ME_TG c321_D2 c321_tD2 sfp_H sfp_tH c321_f2
Proof
  tm_tac [c321_D2_def, c321_tD2_def, sfp_H_def, sfp_tH_def, sfp_H_def, sfp_tH_def, c321_f2_def]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tm2d:
  is_typed_gmor ME_TG sf_R sf_tR ex321_X ex321_tX c321_n2
Proof
  tm_tac [sf_R_def, sf_tR_def, ex321_X_def, ex321_tX_def, c321_n2_def]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_tm2e:
  is_typed_gmor ME_TG c321_D2 c321_tD2 ex321_X ex321_tX c321_g2
Proof
  tm_tac [c321_D2_def, c321_tD2_def, sfp_H_def, sfp_tH_def, ex321_X_def, ex321_tX_def, c321_g2_def]
QED

val spo_tac =
  irule fagt_2_25_c2_aux_spo >>
  PURE_REWRITE_TAC[EXISTS_UNIQUE_THM, sf_K_def, sf_L_def, sf_R_def, sf_l_def,
    sf_r_def, sf_H_def, sfp_H_def, ex321_X_def, c321_D1_def, c321_D2_def,
    c321_m1_def, c321_k1_def, c321_f1_def, c321_g1_def, c321_n1_def,
    c321_m2_def, c321_k2_def, c321_f2_def, c321_g2_def, c321_n2_def] >>
  simp_tac (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY,
    DISJ_IMP_THM, FORALL_AND_THM, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR,
    EXISTS_OR_THM] >>
  rw[] >> simp_tac (srw_ss()) [EXISTS_UNIQUE_THM] >> rw[];

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_1LV:
  spo sf_K.V sf_L.V c321_D1.V sf_l.fV c321_k1.fV sf_H.V c321_f1.fV c321_m1.fV
Proof
  spo_tac
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_1LE:
  spo sf_K.E sf_L.E c321_D1.E sf_l.fE c321_k1.fE sf_H.E c321_f1.fE c321_m1.fE
Proof
  spo_tac
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_1RV:
  spo sf_K.V sf_R.V c321_D1.V sf_r.fV c321_k1.fV ex321_X.V c321_g1.fV c321_n1.fV
Proof
  spo_tac
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_1RE:
  spo sf_K.E sf_R.E c321_D1.E sf_r.fE c321_k1.fE ex321_X.E c321_g1.fE c321_n1.fE
Proof
  spo_tac
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_2LV:
  spo sf_K.V sf_L.V c321_D2.V sf_l.fV c321_k2.fV sfp_H.V c321_f2.fV c321_m2.fV
Proof
  spo_tac
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_2LE:
  spo sf_K.E sf_L.E c321_D2.E sf_l.fE c321_k2.fE sfp_H.E c321_f2.fE c321_m2.fE
Proof
  spo_tac
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_2RV:
  spo sf_K.V sf_R.V c321_D2.V sf_r.fV c321_k2.fV ex321_X.V c321_g2.fV c321_n2.fV
Proof
  spo_tac
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_2RE:
  spo sf_K.E sf_R.E c321_D2.E sf_r.fE c321_k2.fE ex321_X.E c321_g2.fE c321_n2.fE
Proof
  spo_tac
QED


(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_gpo1L:
  gpo sf_K sf_L c321_D1 sf_l c321_k1 sf_H c321_f1 c321_m1
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c1_aux_tm1b) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c1_aux_tm1c) >>
  rw[gpo_def, fagt_3_21_c1_aux_1LV, fagt_3_21_c1_aux_1LE, fagt_3_6_c3_aux_wf]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_gpo1R:
  gpo sf_K sf_R c321_D1 sf_r c321_k1 ex321_X c321_g1 c321_n1
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c1_aux_tm1d) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c1_aux_tm1e) >>
  rw[gpo_def, fagt_3_21_c1_aux_1RV, fagt_3_21_c1_aux_1RE, fagt_3_21_c1_aux_wf]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_gpo2L:
  gpo sf_K sf_L c321_D2 sf_l c321_k2 sfp_H c321_f2 c321_m2
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c1_aux_tm2b) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c1_aux_tm2c) >>
  rw[gpo_def, fagt_3_21_c1_aux_2LV, fagt_3_21_c1_aux_2LE, fagt_3_17_c1_aux_RG]
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_gpo2R:
  gpo sf_K sf_R c321_D2 sf_r c321_k2 ex321_X c321_g2 c321_n2
Proof
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c1_aux_tm2d) >>
  strip_assume_tac (REWRITE_RULE [fagt_2_6_mor_def] fagt_3_21_c1_aux_tm2e) >>
  rw[gpo_def, fagt_3_21_c1_aux_2RV, fagt_3_21_c1_aux_2RE, fagt_3_21_c1_aux_wf]
QED

val gm_defs = [sf_K_def, sf_L_def, sf_R_def, sf_l_def, sf_r_def, sf_tL_def,
  sf_tR_def, sf_H_def, sf_tH_def, sfp_H_def, sfp_tH_def, ex321_X_def,
  ex321_tX_def, c321_D1_def, c321_tD1_def, c321_D2_def, c321_tD2_def,
  c321_m1_def, c321_k1_def, c321_f1_def, c321_g1_def, c321_n1_def,
  c321_m2_def, c321_k2_def, c321_f2_def, c321_g2_def, c321_n2_def];

fun gm_tac l k gp =
  irule fagt_3_21_c1_aux_medgen >>
  rpt conj_tac >>
  TRY (qexistsl_tac [`sf_K`, l, k] >> conj_tac >-
    (PURE_REWRITE_TAC (gcompat_def :: gm_defs) >>
     simp_tac (srw_ss()) [pred_setTheory.IN_INSERT,
       pred_setTheory.NOT_IN_EMPTY, DISJ_IMP_THM, FORALL_AND_THM] >> rw[])
    >- simp[gp] >> NO_TAC) >>
  PURE_REWRITE_TAC gm_defs >>
  simp_tac (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY,
    DISJ_IMP_THM, FORALL_AND_THM] >> rw[];

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_gm1L:
  gmed sf_L c321_D1 sf_H c321_f1 c321_m1 c321_tD1 sf_tL = sf_tH
Proof
  gm_tac `sf_l` `c321_k1` fagt_3_21_c1_aux_gpo1L
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_gm1R:
  gmed sf_R c321_D1 ex321_X c321_g1 c321_n1 c321_tD1 sf_tR = ex321_tX
Proof
  gm_tac `sf_r` `c321_k1` fagt_3_21_c1_aux_gpo1R
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_gm2L:
  gmed sf_L c321_D2 sfp_H c321_f2 c321_m2 c321_tD2 sf_tL = sfp_tH
Proof
  gm_tac `sf_l` `c321_k2` fagt_3_21_c1_aux_gpo2L
QED

(* aux for 3.21-c1 *)
Theorem fagt_3_21_c1_aux_gm2R:
  gmed sf_R c321_D2 ex321_X c321_g2 c321_n2 c321_tD2 sf_tR = ex321_tX
Proof
  gm_tac `sf_r` `c321_k2` fagt_3_21_c1_aux_gpo2R
QED

(* aux for 3.21-c1: G1 => X by setFlag at p1 *)
Theorem fagt_3_21_c1_aux_step1:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_H sf_tH c321_m1
            c321_D1 c321_tD1 c321_k1 c321_f1 ex321_X ex321_tX c321_n1 c321_g1
Proof
  irule fagt_3_21_c1_aux_step >>
  simp[fagt_3_21_c1_aux_wf, fagt_3_6_u1_aux_setFlag_tprod, tys_th,
       fagt_3_21_c1_aux_tm1a, fagt_3_21_c1_aux_tm1b, fagt_3_21_c1_aux_tm1c,
       fagt_3_21_c1_aux_tm1d, fagt_3_21_c1_aux_tm1e, fagt_3_21_c1_aux_gpo1L,
       fagt_3_21_c1_aux_gpo1R, fagt_3_21_c1_aux_gm1L, fagt_3_21_c1_aux_gm1R]
QED

(* aux for 3.21-c1: G' => X by setFlag at p2 *)
Theorem fagt_3_21_c1_aux_step2:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sfp_H sfp_tH c321_m2
            c321_D2 c321_tD2 c321_k2 c321_f2 ex321_X ex321_tX c321_n2 c321_g2
Proof
  irule fagt_3_21_c1_aux_step >>
  simp[fagt_3_21_c1_aux_wf, fagt_3_6_u1_aux_setFlag_tprod, tys_th,
       fagt_3_21_c1_aux_tm2a, fagt_3_21_c1_aux_tm2b, fagt_3_21_c1_aux_tm2c,
       fagt_3_21_c1_aux_tm2d, fagt_3_21_c1_aux_tm2e, fagt_3_21_c1_aux_gpo2L,
       fagt_3_21_c1_aux_gpo2R, fagt_3_21_c1_aux_gm2L, fagt_3_21_c1_aux_gm2R]
QED

(* Claim 3.21-c1 p51 l21 | deps: Ex 3.17, Ex 3.6, Constr 3.6-u1, Constr 3.21-u1 | proof: own *)
Theorem fagt_3_21_c1:
  tsequential_independent ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS sf_m
    sf_D sf_tD sf_k sf_f sf_H sf_tH sf_n sf_g
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c321_m1
    c321_D1 c321_tD1 c321_k1 c321_f1 ex321_X ex321_tX c321_n1 c321_g1 /\
  tsequential_independent ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS sfp_m
    sfp_D sfp_tD sfp_k sfp_f sfp_H sfp_tH sfp_n sfp_g
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r c321_m2
    c321_D2 c321_tD2 c321_k2 c321_f2 ex321_X ex321_tX c321_n2 c321_g2
Proof
  simp[fagt_3_15_tsequential_def, fagt_3_6_c3, fagt_3_17_c1_aux_step,
       fagt_3_21_c1_aux_step1, fagt_3_21_c1_aux_step2] >>
  PURE_REWRITE_TAC[sf_L_def, sf_K_def, sf_R_def, sf_l_def, sf_r_def, sf_n_def,
    sfp_n_def, c321_m1_def, c321_m2_def] >>
  simp_tac (srw_ss()) [pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY] >>
  simp_tac (srw_ss()) [pred_setTheory.SUBSET_DEF, pred_setTheory.IN_INSERT,
    pred_setTheory.NOT_IN_EMPTY, pred_setTheory.IN_INTER] >>
  rpt strip_tac >> fs[] >> simp[pred_setTheory.EXTENSION] >> rw[]
QED
