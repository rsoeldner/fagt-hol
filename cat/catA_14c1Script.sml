Theory catA_14c1

Ancestors algB_9 algB_8 algB_7 algB_1 catA_1 graph2_2b pred_set list

(* aux for A.14-c1 *)
Definition kcar_def:
  kcar (p : 'a # 'a -> 'a) (A : ('a,'o,'s) alg) (h : 's -> 'a -> 'a) s =
    {a | ?x y. a = p (x,y) /\ x IN A.carrier s /\ y IN A.carrier s /\
               h s x = h s y}
End

(* aux for A.14-c1 *)
Definition kalg_def:
  kalg (p : 'a # 'a -> 'a) SIG (A : ('a,'o,'s) alg) (h : 's -> 'a -> 'a) =
    <| carrier := kcar p A h ;
       opfn := \op args.
         if ?w s. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
                  !i. i < LENGTH w ==> EL i args IN kcar p A h (EL i w)
         then p (A.opfn op (MAP (\k. FST (pb_dec p k)) args),
                 A.opfn op (MAP (\k. SND (pb_dec p k)) args))
         else ARB |>
End

(* aux for A.14-c1 *)
Definition kpr1_def:
  kpr1 (p : 'a # 'a -> 'a) (A : ('a,'o,'s) alg) (h : 's -> 'a -> 'a) =
    \s k. if k IN kcar p A h s then FST (pb_dec p k) else ARB
End

(* aux for A.14-c1 *)
Definition kpr2_def:
  kpr2 (p : 'a # 'a -> 'a) (A : ('a,'o,'s) alg) (h : 's -> 'a -> 'a) =
    \s k. if k IN kcar p A h s then SND (pb_dec p k) else ARB
End

(* aux for A.14-c1 *)
Theorem fagt_A_14_c1_aux_0:
  !p (A : ('a,'o,'s) alg) h s k. pb_inj p /\ k IN kcar p A h s ==>
    FST (pb_dec p k) IN A.carrier s /\ SND (pb_dec p k) IN A.carrier s /\
    h s (FST (pb_dec p k)) = h s (SND (pb_dec p k))
Proof
  rw[kcar_def] >> simp[pb_dec_p]
QED

(* aux for A.14-c1 *)
Theorem fagt_A_14_c1_aux_4:
  !p SIG (A : ('a,'o,'s) alg) B h op w s args.
    pb_inj p /\ is_hom SIG A B h /\ op IN SIG.ops (w,s) /\
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN kcar p A h (EL i w)) ==>
    p (A.opfn op (MAP (\k. FST (pb_dec p k)) args),
       A.opfn op (MAP (\k. SND (pb_dec p k)) args)) IN kcar p A h s
Proof
  rpt strip_tac >>
  qabbrev_tac `xs = MAP (\k. FST (pb_dec p k)) args` >>
  qabbrev_tac `ys = MAP (\k. SND (pb_dec p k)) args` >>
  `LENGTH xs = LENGTH w /\ LENGTH ys = LENGTH w` by
    simp[Abbr `xs`, Abbr `ys`] >>
  `!i. i < LENGTH w ==>
       EL i xs IN A.carrier (EL i w) /\ EL i ys IN A.carrier (EL i w) /\
       h (EL i w) (EL i xs) = h (EL i w) (EL i ys)` by
    (rpt gen_tac >> strip_tac >>
     `EL i args IN kcar p A h (EL i w)` by simp[] >>
     drule_all fagt_A_14_c1_aux_0 >>
     simp[Abbr `xs`, Abbr `ys`, EL_MAP]) >>
  qpat_x_assum `is_hom _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  qpat_x_assum `is_alg SIG A`
    (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
  `A.opfn op xs IN A.carrier s /\ A.opfn op ys IN A.carrier s` by
    metis_tac[] >>
  `h s (A.opfn op xs) =
     B.opfn op (GENLIST (\i. h (EL i w) (EL i xs)) (LENGTH w)) /\
   h s (A.opfn op ys) =
     B.opfn op (GENLIST (\i. h (EL i w) (EL i ys)) (LENGTH w))` by
    metis_tac[] >>
  `GENLIST (\i. h (EL i w) (EL i xs)) (LENGTH w) =
   GENLIST (\i. h (EL i w) (EL i ys)) (LENGTH w)` by
    simp[GENLIST_FUN_EQ] >>
  simp[kcar_def] >> metis_tac[]
QED

(* aux for A.14-c1 *)
Theorem fagt_A_14_c1_aux_1:
  !p SIG (A : ('a,'o,'s) alg) B h. pb_inj p /\ is_hom SIG A B h ==>
    is_alg SIG (kalg p SIG A h)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG A` by fs[fagt_B_8_def] >>
  simp[fagt_B_7_def, kalg_def] >> rpt conj_tac
  >- (rpt strip_tac >> fs[fagt_B_7_def] >>
      simp[kcar_def, EXTENSION] >> metis_tac[NOT_IN_EMPTY])
  >- (rpt strip_tac >> IF_CASES_TAC
      >- (irule fagt_A_14_c1_aux_4 >> metis_tac[]) >>
      metis_tac[])
  >> rpt strip_tac >> IF_CASES_TAC >> metis_tac[]
QED

(* aux for A.14-c1 *)
Theorem fagt_A_14_c1_aux_2a:
  !p SIG (A : ('a,'o,'s) alg) B h. pb_inj p /\ is_hom SIG A B h ==>
    is_hom SIG (kalg p SIG A h) A (kpr1 p A h)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG A` by fs[fagt_B_8_def] >>
  `is_alg SIG (kalg p SIG A h)` by metis_tac[fagt_A_14_c1_aux_1] >>
  simp[fagt_B_8_def] >> rpt conj_tac
  >- (rpt strip_tac >> fs[kalg_def, kpr1_def] >> metis_tac[fagt_A_14_c1_aux_0])
  >- (rpt strip_tac >> fs[kalg_def, kpr1_def])
  >> rpt strip_tac >>
  `!i. i < LENGTH w ==> EL i args IN kcar p A h (EL i w)` by fs[kalg_def] >>
  `p (A.opfn op (MAP (\k. FST (pb_dec p k)) args),
      A.opfn op (MAP (\k. SND (pb_dec p k)) args)) IN kcar p A h s` by
    metis_tac[fagt_A_14_c1_aux_4] >>
  `(kalg p SIG A h).opfn op args =
     p (A.opfn op (MAP (\k. FST (pb_dec p k)) args),
        A.opfn op (MAP (\k. SND (pb_dec p k)) args))` by
    (simp[kalg_def] >> metis_tac[]) >>
  simp[kpr1_def, pb_dec_p] >>
  AP_TERM_TAC >> irule LIST_EQ >> simp[EL_MAP]
QED

(* aux for A.14-c1 *)
Theorem fagt_A_14_c1_aux_2b:
  !p SIG (A : ('a,'o,'s) alg) B h. pb_inj p /\ is_hom SIG A B h ==>
    is_hom SIG (kalg p SIG A h) A (kpr2 p A h)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG A` by fs[fagt_B_8_def] >>
  `is_alg SIG (kalg p SIG A h)` by metis_tac[fagt_A_14_c1_aux_1] >>
  simp[fagt_B_8_def] >> rpt conj_tac
  >- (rpt strip_tac >> fs[kalg_def, kpr2_def] >> metis_tac[fagt_A_14_c1_aux_0])
  >- (rpt strip_tac >> fs[kalg_def, kpr2_def])
  >> rpt strip_tac >>
  `!i. i < LENGTH w ==> EL i args IN kcar p A h (EL i w)` by fs[kalg_def] >>
  `p (A.opfn op (MAP (\k. FST (pb_dec p k)) args),
      A.opfn op (MAP (\k. SND (pb_dec p k)) args)) IN kcar p A h s` by
    metis_tac[fagt_A_14_c1_aux_4] >>
  `(kalg p SIG A h).opfn op args =
     p (A.opfn op (MAP (\k. FST (pb_dec p k)) args),
        A.opfn op (MAP (\k. SND (pb_dec p k)) args))` by
    (simp[kalg_def] >> metis_tac[]) >>
  simp[kpr2_def, pb_dec_p] >>
  AP_TERM_TAC >> irule LIST_EQ >> simp[EL_MAP]
QED

(* aux for A.14-c1 *)
Theorem fagt_A_14_c1_aux_2:
  !p SIG (A : ('a,'o,'s) alg) B h. pb_inj p /\ is_hom SIG A B h ==>
    is_hom SIG (kalg p SIG A h) A (kpr1 p A h) /\
    is_hom SIG (kalg p SIG A h) A (kpr2 p A h)
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (irule fagt_A_14_c1_aux_2a >> metis_tac[])
  >> irule fagt_A_14_c1_aux_2b >> metis_tac[]
QED

(* aux for A.14-c1 *)
Theorem fagt_A_14_c1_aux_3:
  !p SIG (A : ('a,'o,'s) alg) B h. pb_inj p /\ is_hom SIG A B h ==>
    (Alg SIG).comp (kalg p SIG A h) A B h (kpr1 p A h) =
    (Alg SIG).comp (kalg p SIG A h) A B h (kpr2 p A h)
Proof
  rpt gen_tac >> strip_tac >>
  simp[fagt_B_9_def, FUN_EQ_THM] >> rpt gen_tac >>
  `!k. k IN (kalg p SIG A h).carrier s ==> k IN kcar p A h s` by
    simp[kalg_def] >>
  rw[kpr1_def, kpr2_def] >> metis_tac[fagt_A_14_c1_aux_0]
QED

(* Claim A.14-c1 p333 l12 | deps: Def A.12, Fact 2.15, Def 2.13, Ex A.3, Def B.8, Def B.9 | proof: own *)
Theorem fagt_A_14_c1:
  (!SIG (A : ('a,'o,'s) alg) B (h : 's -> 'a -> 'a).
     is_hom SIG A B h /\ (!s. INJ (h s) (A.carrier s) (B.carrier s)) ==>
     mono (Alg SIG) A B h) /\
  (INFINITE univ(:'a) ==>
   !SIG (A : ('a,'o,'s) alg) B (h : 's -> 'a -> 'a).
     mono (Alg SIG) A B h <=>
     is_hom SIG A B h /\ !s. INJ (h s) (A.carrier s) (B.carrier s))
Proof
  `!SIG (A : ('a,'o,'s) alg) B (h : 's -> 'a -> 'a).
     is_hom SIG A B h /\ (!s. INJ (h s) (A.carrier s) (B.carrier s)) ==>
     mono (Alg SIG) A B h` by
    (rpt strip_tac >> fs[fagt_A_12_def, fagt_B_9_def] >>
     `is_alg SIG A /\ is_alg SIG B` by fs[fagt_B_8_def] >>
     simp[] >> rpt strip_tac >> simp[FUN_EQ_THM] >> qx_genl_tac [`s`, `a`] >>
     Cases_on `a IN A'.carrier s`
     >- (fs[FUN_EQ_THM] >>
         first_x_assum (qspecl_then [`s`, `a`] mp_tac) >> simp[] >>
         fs[fagt_B_8_def, INJ_DEF] >> metis_tac[]) >>
     fs[fagt_B_8_def]) >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >> eq_tac >- (
    strip_tac >> drule pb_exists_p >> strip_tac >>
    `is_hom SIG A B h` by fs[fagt_A_12_def, fagt_B_9_def] >>
    simp[] >> gen_tac >> simp[INJ_DEF] >> conj_tac
    >- fs[fagt_B_8_def] >>
    rpt strip_tac >>
    `p (x,y) IN kcar p A h s` by (simp[kcar_def] >> metis_tac[]) >>
    `kpr1 p A h s (p (x,y)) = x /\ kpr2 p A h s (p (x,y)) = y` by
      simp[kpr1_def, kpr2_def, pb_dec_p] >>
    `kpr1 p A h = kpr2 p A h` by
      (qpat_x_assum `mono _ _ _ _` mp_tac >>
       simp[fagt_A_12_def] >> strip_tac >> first_x_assum irule >>
       qexists_tac `kalg p SIG A h` >>
       `is_alg SIG (kalg p SIG A h)` by metis_tac[fagt_A_14_c1_aux_1] >>
       `is_hom SIG (kalg p SIG A h) A (kpr1 p A h) /\
        is_hom SIG (kalg p SIG A h) A (kpr2 p A h)` by
         metis_tac[fagt_A_14_c1_aux_2] >>
       `(Alg SIG).comp (kalg p SIG A h) A B h (kpr1 p A h) =
        (Alg SIG).comp (kalg p SIG A h) A B h (kpr2 p A h)` by
         metis_tac[fagt_A_14_c1_aux_3] >>
       fs[fagt_B_9_def]) >>
    metis_tac[]) >>
  metis_tac[]
QED
