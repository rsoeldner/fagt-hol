Theory catA_3

Ancestors catA_1 algB_9 algB_8 algB_7 algB_1 pred_set list

(* aux for A.3-c6 *)
Theorem fagt_A_3_c6_aux_1:
  !P args w.
    LENGTH args = LENGTH w /\ (!i. i < LENGTH w ==> P i) ==>
    GENLIST (\i. if P i then EL i args else ARB) (LENGTH w) = args
Proof
  rpt strip_tac >>
  MATCH_MP_TAC GENLIST_EL >>
  rw[]
QED

(* aux for A.3-c6 *)
Theorem fagt_A_3_c6_aux_2:
  !P h n.
    (!i. i < n ==> P i) ==>
    GENLIST (\i. if P i then h i else ARB) n = GENLIST h n
Proof
  rpt strip_tac >>
  rw[GENLIST_FUN_EQ]
QED

(* aux for A.3-c6 *)
Theorem fagt_A_3_c6_aux_3:
  !n f g.
    GENLIST (\i. g i (EL i (GENLIST f n))) n =
    GENLIST (\i. g i (f i)) n
Proof
  rpt strip_tac >>
  rw[GENLIST_FUN_EQ, EL_GENLIST]
QED

(* Claim A.3-c6 p330 l23 | deps: Def A.1, Def B.1, Def B.7, Def B.8, Def B.9 | proof: book *)
Theorem fagt_A_3_c6:
  !SIG. is_category (Alg SIG)
Proof
  rpt strip_tac >>
  rw[fagt_2_10_def, fagt_B_9_def, fagt_B_8_def, fagt_B_7_def] >>
  rw[fagt_A_3_c6_aux_1, fagt_A_3_c6_aux_2, fagt_A_3_c6_aux_3] >>
  TRY (qpat_x_assum
    `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
       f s (A.opfn op args) =
       B.opfn op (GENLIST (\i. f (EL i w) (EL i args)) (LENGTH w))`
    (qspecl_then [`w`,`s`,`op`,`args`] mp_tac)) >>
  TRY (impl_tac >- metis_tac[]) >>
  TRY strip_tac >>
  TRY (qpat_x_assum
    `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN B.carrier (EL i w)) ==>
       g s (B.opfn op args) =
       Cc.opfn op (GENLIST (\i. g (EL i w) (EL i args)) (LENGTH w))`
    (qspecl_then [`w`,`s`,`op`,
      `GENLIST (\i. f (EL i w) (EL i args)) (LENGTH w)`] mp_tac)) >>
  TRY (impl_tac >- (rw[EL_GENLIST, LENGTH_GENLIST] >> metis_tac[])) >>
  TRY strip_tac >>
  TRY (rw[fagt_A_3_c6_aux_3]) >>
  TRY (metis_tac[])
QED
