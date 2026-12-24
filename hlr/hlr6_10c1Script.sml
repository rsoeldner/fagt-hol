Theory hlr6_10c1

Ancestors hlr6_9 hlr6_4 hlr5_2 hlr4_13 hlr4_4 catA_1b catA_1 rich_list list arithmetic pred_set

(* aux for 6.10-c1: the objects G, D, H of a step (p,(G,D,H),(m,k,n,f,g)) *)
Definition st_G_def:
  st_G s = FST (FST (SND s))
End

(* aux for 6.10-c1 *)
Definition st_D_def:
  st_D s = FST (SND (FST (SND s)))
End

(* aux for 6.10-c1 *)
Definition st_H_def:
  st_H s = SND (SND (FST (SND s)))
End

(* aux for 6.10-c1: the span legs f : D -> G and g : D -> H of a step *)
Definition st_f_def:
  st_f s = FST (SND (SND (SND (SND (SND s)))))
End

(* aux for 6.10-c1 *)
Definition st_g_def:
  st_g s = SND (SND (SND (SND (SND (SND s)))))
End

(* aux for 6.10-c1: every step has objects G, D, H and legs f, g *)
Definition steps_ok_def:
  steps_ok (C : ('o,'m) cat) ts <=>
    !i. i < LENGTH ts ==>
      st_G (EL i ts) IN C.obj /\ st_D (EL i ts) IN C.obj /\
      st_H (EL i ts) IN C.obj /\
      st_f (EL i ts) IN C.hom (st_D (EL i ts)) (st_G (EL i ts)) /\
      st_g (EL i ts) IN C.hom (st_D (EL i ts)) (st_H (EL i ts)) /\
      (SUC i < LENGTH ts ==> st_H (EL i ts) = st_G (EL (SUC i) ts))
End

(* aux for 6.10-c1: a cone from X over the zigzag G_0 <- D_0 -> G_1 <- ... -> G_n *)
Definition zcone_def:
  zcone (C : ('o,'m) cat) ts X x <=>
    X IN C.obj /\
    (!i. i < LENGTH ts ==> x i IN C.hom X (st_D (EL i ts))) /\
    (!i. SUC i < LENGTH ts ==>
       C.comp X (st_D (EL i ts)) (st_H (EL i ts)) (st_g (EL i ts)) (x i) =
       C.comp X (st_D (EL (SUC i) ts)) (st_G (EL (SUC i) ts))
         (st_f (EL (SUC i) ts)) (x (SUC i)))
End

(* aux for 6.10-c1: spans of the steps composed by pullbacks, in any bracketing *)
Inductive bspan:
  (!C M p G D H m k n f g.
     is_direct_trans C M p (G,D,H) (m,k,n,f,g) ==>
     bspan C M [(p,(G,D,H),(m,k,n,f,g))] G D H f g) /\
  (!C M ts1 ts2 G0 D1 Gk a0 a1 D2 Gn b0 b1 D x1 x2.
     bspan C M ts1 G0 D1 Gk a0 a1 /\ bspan C M ts2 Gk D2 Gn b0 b1 /\
     is_pullback C (D,D2,D1,Gk) (a1,b0) (x2,x1) ==>
     bspan C M (ts1 ++ ts2) G0 D Gn
       (C.comp D D1 G0 a0 x1) (C.comp D D2 Gn b1 x2))
End

(* aux for 6.10-c1: D with projections pr is a limit of the zigzag, with legs d0, d1 *)
Definition zlim_def:
  zlim (C : ('o,'m) cat) ts G0 D Gn d0 d1 pr <=>
    ts <> [] /\ D IN C.obj /\ steps_ok C ts /\
    st_G (EL 0 ts) = G0 /\ st_H (EL (LENGTH ts - 1) ts) = Gn /\
    zcone C ts D pr /\
    d0 = C.comp D (st_D (EL 0 ts)) G0 (st_f (EL 0 ts)) (pr 0) /\
    d1 = C.comp D (st_D (EL (LENGTH ts - 1) ts)) Gn
           (st_g (EL (LENGTH ts - 1) ts)) (pr (LENGTH ts - 1)) /\
    (!X x. zcone C ts X x ==>
       ?u. u IN C.hom X D /\
           !i. i < LENGTH ts ==> C.comp X D (st_D (EL i ts)) (pr i) u = x i) /\
    (!X u v. X IN C.obj /\ u IN C.hom X D /\ v IN C.hom X D /\
       (!i. i < LENGTH ts ==>
          C.comp X D (st_D (EL i ts)) (pr i) u =
          C.comp X D (st_D (EL i ts)) (pr i) v) ==> u = v)
End

(* aux for 6.10-c1: composites are morphisms *)
Theorem fagt_6_10_c1_aux_1:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc ==>
    C.comp A B Cc g f IN C.hom A Cc
Proof
  metis_tac[fagt_2_10_def]
QED

(* aux for 6.10-c1: composition is associative *)
Theorem fagt_6_10_c1_aux_2:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A Cc D h (C.comp A B Cc g f) =
    C.comp A B D (C.comp B Cc D h g) f
Proof
  metis_tac[fagt_2_10_def]
QED

(* aux for 6.10-c1: identities *)
Theorem fagt_6_10_c1_aux_3:
  !(C : ('o,'m) cat) A B f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    C.id A IN C.hom A A /\ C.comp A A B f (C.id A) = f /\
    C.comp A B B (C.id B) f = f
Proof
  metis_tac[fagt_2_10_def]
QED

(* aux for 6.10-c1: a cone composed with a morphism is a cone *)
Theorem fagt_6_10_c1_aux_4:
  !(C : ('o,'m) cat) ts X Y y u.
    is_category C /\ steps_ok C ts /\ zcone C ts Y y /\
    X IN C.obj /\ u IN C.hom X Y ==>
    zcone C ts X (\i. C.comp X Y (st_D (EL i ts)) (y i) u)
Proof
  rw[zcone_def] >> fs[steps_ok_def]
  >- (irule fagt_6_10_c1_aux_1 >> simp[])
  >> `i < LENGTH ts` by decide_tac >>
  `st_H (EL i ts) = st_G (EL (SUC i) ts)` by metis_tac[] >>
  metis_tac[fagt_6_10_c1_aux_2]
QED

(* aux for 6.10-c1: a cone over ts1 ++ ts2 restricts to cones over ts1 and ts2 *)
Theorem fagt_6_10_c1_aux_5:
  !(C : ('o,'m) cat) ts1 ts2 X x.
    zcone C (ts1 ++ ts2) X x ==>
    zcone C ts1 X x /\ zcone C ts2 X (\i. x (i + LENGTH ts1))
Proof
  rw[zcone_def] >> rpt strip_tac
  >- (qpat_x_assum `!i. i < _ ==> x i IN _` (qspec_then `i` mp_tac) >>
      simp[EL_APPEND1])
  >- (qpat_x_assum `!i. SUC i < _ ==> _` (qspec_then `i` mp_tac) >>
      simp[EL_APPEND1])
  >- (qpat_x_assum `!i. i < _ ==> x i IN _` (qspec_then `i + LENGTH ts1` mp_tac) >>
      simp[EL_APPEND2])
  >> qpat_x_assum `!i. SUC i < _ ==> _` (qspec_then `i + LENGTH ts1` mp_tac) >>
  `SUC (i + LENGTH ts1) = SUC i + LENGTH ts1` by decide_tac >>
  simp[EL_APPEND2]
QED

(* aux for 6.10-c1: cones over ts1 and ts2 that agree on the joint glue to a cone *)
Theorem fagt_6_10_c1_aux_6:
  !(C : ('o,'m) cat) ts1 ts2 X x1 x2.
    ts1 <> [] /\ ts2 <> [] /\
    zcone C ts1 X x1 /\ zcone C ts2 X x2 /\
    st_H (EL (LENGTH ts1 - 1) ts1) = st_G (EL 0 ts2) /\
    C.comp X (st_D (EL (LENGTH ts1 - 1) ts1)) (st_H (EL (LENGTH ts1 - 1) ts1))
      (st_g (EL (LENGTH ts1 - 1) ts1)) (x1 (LENGTH ts1 - 1)) =
    C.comp X (st_D (EL 0 ts2)) (st_G (EL 0 ts2)) (st_f (EL 0 ts2)) (x2 0) ==>
    zcone C (ts1 ++ ts2) X
      (\i. if i < LENGTH ts1 then x1 i else x2 (i - LENGTH ts1))
Proof
  rw[zcone_def]
  >- (rw[EL_APPEND1, EL_APPEND2])
  >> Cases_on `SUC i < LENGTH ts1`
  >- (`i < LENGTH ts1` by decide_tac >> simp[EL_APPEND1])
  >> Cases_on `i < LENGTH ts1`
  >- (`i = LENGTH ts1 - 1` by decide_tac >>
      `SUC i - LENGTH ts1 = 0` by decide_tac >>
      `SUC i = LENGTH ts1 + 0` by decide_tac >>
      asm_simp_tac std_ss [EL_APPEND1, EL_APPEND2] >>
      Cases_on `ts2` >> fs[] >> metis_tac[])
  >> `SUC i - LENGTH ts1 = SUC (i - LENGTH ts1)` by decide_tac >>
  `~(SUC i < LENGTH ts1)` by decide_tac >>
  simp[EL_APPEND2] >>
  first_x_assum irule >> fs[]
QED

(* aux for 6.10-c1: the span of one direct step is a limit of its zigzag *)
Theorem fagt_6_10_c1_aux_7:
  !(C : ('o,'m) cat) M p G D H m k n f g.
    is_category C /\ is_direct_trans C M p (G,D,H) (m,k,n,f,g) ==>
    zlim C [(p,(G,D,H),(m,k,n,f,g))] G D H f g (\i. C.id D)
Proof
  rpt gen_tac >> strip_tac >>
  `?L K R l r. p = (L,K,R,l,r)` by metis_tac[pairTheory.PAIR] >>
  gvs[fagt_5_2_def] >>
  simp[zlim_def, steps_ok_def, zcone_def, st_G_def, st_D_def, st_H_def,
       st_f_def, st_g_def] >>
  rpt strip_tac
  >- metis_tac[fagt_6_10_c1_aux_3]
  >- metis_tac[fagt_6_10_c1_aux_3]
  >- metis_tac[fagt_6_10_c1_aux_3]
  >- (qexists_tac `x 0` >> metis_tac[fagt_6_10_c1_aux_3])
  >> metis_tac[fagt_6_10_c1_aux_3]
QED

(* aux for 6.10-c1: steps_ok for a concatenation *)
Theorem fagt_6_10_c1_aux_8:
  !(C : ('o,'m) cat) ts1 ts2.
    steps_ok C ts1 /\ steps_ok C ts2 /\ ts1 <> [] /\ ts2 <> [] /\
    st_H (EL (LENGTH ts1 - 1) ts1) = st_G (EL 0 ts2) ==>
    steps_ok C (ts1 ++ ts2)
Proof
  rw[steps_ok_def] >> Cases_on `i < LENGTH ts1` >> simp[EL_APPEND1, EL_APPEND2]
  >- (Cases_on `SUC i < LENGTH ts1` >> simp[EL_APPEND1, EL_APPEND2] >>
      `i = LENGTH ts1 - 1 /\ SUC i - LENGTH ts1 = 0` by decide_tac >>
      Cases_on `ts2` >> asm_simp_tac std_ss [EL] >> fs[])
  >> `SUC i - LENGTH ts1 = SUC (i - LENGTH ts1)` by decide_tac >>
  `~(SUC i < LENGTH ts1)` by decide_tac >> simp[EL_APPEND2] >>
  first_x_assum (qspec_then `i - LENGTH ts1` mp_tac) >> simp[]
QED

(* aux for 6.10-c1: the pullback of two zigzag limits is a limit of the joined zigzag *)
Theorem fagt_6_10_c1_aux_9:
  !(C : ('o,'m) cat) ts1 ts2 G0 D1 Gk a0 a1 pr1 D2 Gn b0 b1 pr2 D x1 x2.
    is_category C /\
    zlim C ts1 G0 D1 Gk a0 a1 pr1 /\ zlim C ts2 Gk D2 Gn b0 b1 pr2 /\
    is_pullback C (D,D2,D1,Gk) (a1,b0) (x2,x1) ==>
    zlim C (ts1 ++ ts2) G0 D Gn (C.comp D D1 G0 a0 x1) (C.comp D D2 Gn b1 x2)
      (\i. if i < LENGTH ts1
           then C.comp D D1 (st_D (EL i ts1)) (pr1 i) x1
           else C.comp D D2 (st_D (EL (i - LENGTH ts1) ts2)) (pr2 (i - LENGTH ts1)) x2)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `n1 = LENGTH ts1` >> qabbrev_tac `n2 = LENGTH ts2` >>
  `ts1 <> [] /\ ts2 <> [] /\ D1 IN C.obj /\ D2 IN C.obj /\
   steps_ok C ts1 /\ steps_ok C ts2 /\ zcone C ts1 D1 pr1 /\ zcone C ts2 D2 pr2 /\
   st_G (EL 0 ts1) = G0 /\ st_H (EL (n1 - 1) ts1) = Gk /\
   st_G (EL 0 ts2) = Gk /\ st_H (EL (n2 - 1) ts2) = Gn`
    by (fs[zlim_def] >> metis_tac[]) >>
  `0 < n1 /\ 0 < n2` by (unabbrev_all_tac >> Cases_on `ts1` >> Cases_on `ts2` >> fs[]) >>
  `D IN C.obj /\ Gk IN C.obj /\ x1 IN C.hom D D1 /\ x2 IN C.hom D D2 /\
   a1 IN C.hom D1 Gk /\ b0 IN C.hom D2 Gk /\
   C.comp D D2 Gk b0 x2 = C.comp D D1 Gk a1 x1` by fs[fagt_A_22_def] >>
  `zcone C ts1 D (\i. C.comp D D1 (st_D (EL i ts1)) (pr1 i) x1) /\
   zcone C ts2 D (\i. C.comp D D2 (st_D (EL i ts2)) (pr2 i) x2)`
    by metis_tac[fagt_6_10_c1_aux_4] >>
  `!i. i < n1 ==> st_D (EL i ts1) IN C.obj /\ pr1 i IN C.hom D1 (st_D (EL i ts1))`
    by fs[steps_ok_def, zcone_def] >>
  `!i. i < n2 ==> st_D (EL i ts2) IN C.obj /\ pr2 i IN C.hom D2 (st_D (EL i ts2))`
    by fs[steps_ok_def, zcone_def] >>
  `a1 = C.comp D1 (st_D (EL (n1 - 1) ts1)) Gk (st_g (EL (n1 - 1) ts1)) (pr1 (n1 - 1)) /\
   a0 = C.comp D1 (st_D (EL 0 ts1)) G0 (st_f (EL 0 ts1)) (pr1 0) /\
   b0 = C.comp D2 (st_D (EL 0 ts2)) Gk (st_f (EL 0 ts2)) (pr2 0) /\
   b1 = C.comp D2 (st_D (EL (n2 - 1) ts2)) Gn (st_g (EL (n2 - 1) ts2)) (pr2 (n2 - 1))`
    by (qpat_x_assum `zlim C ts1 _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
        qpat_x_assum `zlim C ts2 _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
        unabbrev_all_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!i. i < n1 ==> st_f (EL i ts1) IN C.hom (st_D (EL i ts1)) (st_G (EL i ts1)) /\
                  st_g (EL i ts1) IN C.hom (st_D (EL i ts1)) (st_H (EL i ts1)) /\
                  st_G (EL i ts1) IN C.obj /\ st_H (EL i ts1) IN C.obj`
    by fs[steps_ok_def] >>
  `!i. i < n2 ==> st_f (EL i ts2) IN C.hom (st_D (EL i ts2)) (st_G (EL i ts2)) /\
                  st_g (EL i ts2) IN C.hom (st_D (EL i ts2)) (st_H (EL i ts2)) /\
                  st_G (EL i ts2) IN C.obj /\ st_H (EL i ts2) IN C.obj`
    by fs[steps_ok_def] >>
  `n1 - 1 < n1 /\ 0 < n1 /\ 0 < n2 /\ n2 - 1 < n2` by decide_tac >>
  simp[zlim_def] >> rpt conj_tac
  >- (irule fagt_6_10_c1_aux_8 >> simp[])
  >- (Cases_on `ts1` >> fs[])
  >- (`n1 + n2 - 1 - n1 = n2 - 1 /\ ~(n1 + n2 - 1 < n1)` by decide_tac >>
      `LENGTH ts1 <= n1 + n2 - 1` by (unabbrev_all_tac >> decide_tac) >>
      simp[EL_APPEND2] >> unabbrev_all_tac >> fs[])
  >- (qmatch_goalsub_abbrev_tac `zcone C _ D pr` >>
      `pr = (\i. if i < LENGTH ts1
                 then (\i. C.comp D D1 (st_D (EL i ts1)) (pr1 i) x1) i
                 else (\i. C.comp D D2 (st_D (EL i ts2)) (pr2 i) x2) (i - LENGTH ts1))`
        by (unabbrev_all_tac >> simp[FUN_EQ_THM] >> rw[] >> simp[EL_APPEND2]) >>
      pop_assum SUBST1_TAC >>
      irule fagt_6_10_c1_aux_6 >> simp[] >>
      `HD ts2 = EL 0 ts2` by simp[] >> pop_assum SUBST1_TAC >>
      qpat_x_assum `C.comp D D2 Gk b0 x2 = _` mp_tac >>
      qpat_x_assum `a1 = _` SUBST1_TAC >> qpat_x_assum `b0 = _` SUBST1_TAC >>
      `st_g (EL (n1 - 1) ts1) IN C.hom (st_D (EL (n1 - 1) ts1)) Gk /\
       st_f (EL 0 ts2) IN C.hom (st_D (EL 0 ts2)) Gk` by metis_tac[] >>
      metis_tac[fagt_6_10_c1_aux_2])
  >- (`HD (ts1 ++ ts2) = EL 0 ts1 /\ HD ts1 = EL 0 ts1` by (Cases_on `ts1` >> fs[]) >>
      asm_rewrite_tac[] >>
      `st_f (EL 0 ts1) IN C.hom (st_D (EL 0 ts1)) G0` by metis_tac[] >>
      metis_tac[fagt_6_10_c1_aux_2])
  >- (`n1 + n2 - 1 - n1 = n2 - 1 /\ ~(n1 + n2 - 1 < n1)` by decide_tac >>
      `LENGTH ts1 <= n1 + n2 - 1` by (unabbrev_all_tac >> decide_tac) >>
      simp[EL_APPEND2] >>
      `st_g (EL (n2 - 1) ts2) IN C.hom (st_D (EL (n2 - 1) ts2)) Gn` by metis_tac[] >>
      metis_tac[fagt_6_10_c1_aux_2])
  >- (rpt strip_tac >>
      drule fagt_6_10_c1_aux_5 >> strip_tac >>
      `?u1. u1 IN C.hom X D1 /\ !i. i < n1 ==> C.comp X D1 (st_D (EL i ts1)) (pr1 i) u1 = x i`
        by (qpat_x_assum `zlim C ts1 _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
            unabbrev_all_tac >> metis_tac[]) >>
      `?u2. u2 IN C.hom X D2 /\
            !i. i < n2 ==> C.comp X D2 (st_D (EL i ts2)) (pr2 i) u2 = x (i + n1)`
        by (qpat_x_assum `zlim C ts2 _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
            unabbrev_all_tac >>
            first_x_assum (qspecl_then [`X`,`\i. x (i + LENGTH ts1)`] mp_tac) >>
            simp[]) >>
      `X IN C.obj` by fs[zcone_def] >>
      `C.comp X D1 Gk a1 u1 = C.comp X D2 Gk b0 u2`
        by (qpat_x_assum `zcone C (ts1 ++ ts2) X x` mp_tac >>
            simp[zcone_def] >> strip_tac >>
            first_x_assum (qspec_then `n1 - 1` mp_tac) >>
            `SUC (n1 - 1) = n1 + 0 /\ SUC (n1 - 1) < LENGTH ts1 + LENGTH ts2` by
              (unabbrev_all_tac >> decide_tac) >>
            asm_simp_tac std_ss [EL_APPEND1, EL_APPEND2] >>
            `n1 - 1 < LENGTH ts1` by (unabbrev_all_tac >> decide_tac) >>
            asm_simp_tac std_ss [EL_APPEND1] >> strip_tac >>
            `x (n1 - 1) = C.comp X D1 (st_D (EL (n1 - 1) ts1)) (pr1 (n1 - 1)) u1 /\
             x n1 = C.comp X D2 (st_D (EL 0 ts2)) (pr2 0) u2`
              by (conj_tac >- metis_tac[] >>
                  qpat_x_assum `!i. i < n2 ==> C.comp X D2 _ _ u2 = _`
                    (qspec_then `0` mp_tac) >> simp[]) >>
            `HD ts2 = EL 0 ts2` by simp[] >> asm_rewrite_tac[] >>
            qpat_x_assum `a1 = _` SUBST1_TAC >> qpat_x_assum `b0 = _` SUBST1_TAC >>
            `st_g (EL (n1 - 1) ts1) IN C.hom (st_D (EL (n1 - 1) ts1)) Gk /\
             st_f (EL 0 ts2) IN C.hom (st_D (EL 0 ts2)) Gk` by metis_tac[] >>
            `st_D (EL (n1 - 1) ts1) IN C.obj /\ pr1 (n1 - 1) IN C.hom D1 (st_D (EL (n1 - 1) ts1)) /\
             st_D (EL 0 ts2) IN C.obj /\ pr2 0 IN C.hom D2 (st_D (EL 0 ts2))` by metis_tac[] >>
            metis_tac[fagt_6_10_c1_aux_2]) >>
      `?u. u IN C.hom X D /\ C.comp X D D2 x2 u = u2 /\ C.comp X D D1 x1 u = u1`
        by (qpat_x_assum `is_pullback _ _ _ _` mp_tac >>
            rewrite_tac[fagt_A_22_def, EXISTS_UNIQUE_THM] >> strip_tac >>
            first_x_assum (qspecl_then [`X`,`u2`,`u1`] mp_tac) >>
            impl_tac >- metis_tac[] >> metis_tac[]) >>
      qexists_tac `u` >> rw[]
      >- (`i < n1` by (unabbrev_all_tac >> decide_tac) >>
          simp[EL_APPEND1] >>
          `st_D (EL i ts1) IN C.obj /\ pr1 i IN C.hom D1 (st_D (EL i ts1))` by metis_tac[] >>
          metis_tac[fagt_6_10_c1_aux_2])
      >> `i - n1 < n2 /\ ~(i < n1)` by (unabbrev_all_tac >> decide_tac) >>
      `i - n1 + n1 = i` by decide_tac >>
      `LENGTH ts1 <= i` by (unabbrev_all_tac >> decide_tac) >>
      simp[EL_APPEND2] >>
      `st_D (EL (i - n1) ts2) IN C.obj /\ pr2 (i - n1) IN C.hom D2 (st_D (EL (i - n1) ts2))`
        by metis_tac[] >>
      `LENGTH ts1 = n1` by simp[Abbr `n1`] >> pop_assum SUBST1_TAC >>
      metis_tac[fagt_6_10_c1_aux_2])
  >> rpt strip_tac >>
  `!i. i < n1 + n2 ==>
       C.comp X D (st_D (EL i (ts1 ++ ts2))) (if i < n1 then C.comp D D1 (st_D (EL i ts1)) (pr1 i) x1
          else C.comp D D2 (st_D (EL (i - n1) ts2)) (pr2 (i - n1)) x2) u =
       C.comp X D (st_D (EL i (ts1 ++ ts2))) (if i < n1 then C.comp D D1 (st_D (EL i ts1)) (pr1 i) x1
          else C.comp D D2 (st_D (EL (i - n1) ts2)) (pr2 (i - n1)) x2) v`
    by (unabbrev_all_tac >> fs[]) >>
  `C.comp X D D1 x1 u IN C.hom X D1 /\ C.comp X D D1 x1 v IN C.hom X D1 /\
   C.comp X D D2 x2 u IN C.hom X D2 /\ C.comp X D D2 x2 v IN C.hom X D2`
    by metis_tac[fagt_6_10_c1_aux_1] >>
  `C.comp X D D1 x1 u = C.comp X D D1 x1 v`
    by (qpat_x_assum `zlim C ts1 _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
        qpat_x_assum `!X u v. _ ==> u = v` irule >> qexists_tac `X` >> simp[] >>
        rpt strip_tac >>
        qpat_x_assum `!i. i < n1 + n2 ==> _` (qspec_then `i` mp_tac) >>
        `i < n1 + n2 /\ i < n1` by (unabbrev_all_tac >> decide_tac) >>
        simp[EL_APPEND1] >>
        `st_D (EL i ts1) IN C.obj /\ pr1 i IN C.hom D1 (st_D (EL i ts1))` by metis_tac[] >>
        metis_tac[fagt_6_10_c1_aux_2]) >>
  `C.comp X D D2 x2 u = C.comp X D D2 x2 v`
    by (qpat_x_assum `zlim C ts2 _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
        qpat_x_assum `!X u v. _ ==> u = v` irule >> qexists_tac `X` >> simp[] >>
        rpt strip_tac >>
        qpat_x_assum `!i. i < n1 + n2 ==> _` (qspec_then `i + n1` mp_tac) >>
        `i + n1 < n1 + n2 /\ ~(i + n1 < n1) /\ i + n1 - n1 = i /\ LENGTH ts1 <= i + n1`
          by (unabbrev_all_tac >> decide_tac) >>
        `i + n1 - LENGTH ts1 = i` by (unabbrev_all_tac >> decide_tac) >>
        asm_simp_tac std_ss [EL_APPEND2] >>
        `st_D (EL i ts2) IN C.obj /\ pr2 i IN C.hom D2 (st_D (EL i ts2))` by metis_tac[] >>
        metis_tac[fagt_6_10_c1_aux_2]) >>
  qpat_x_assum `is_pullback _ _ _ _` mp_tac >>
  rewrite_tac[fagt_A_22_def, EXISTS_UNIQUE_THM] >> strip_tac >>
  first_x_assum (qspecl_then [`X`,`C.comp X D D2 x2 u`,`C.comp X D D1 x1 u`] mp_tac) >>
  impl_tac >- metis_tac[fagt_6_10_c1_aux_1, fagt_6_10_c1_aux_2] >>
  metis_tac[]
QED

(* aux for 6.10-c1: every span composed in any bracketing is a limit of the zigzag *)
Theorem fagt_6_10_c1_aux_10:
  !C M ts G0 D Gn d0 d1.
    bspan C M ts G0 D Gn d0 d1 ==>
    is_category C ==> ?pr. zlim C ts G0 D Gn d0 d1 pr
Proof
  Induct_on `bspan` >> rpt strip_tac
  >- (qexists_tac `\i. C.id D` >> irule fagt_6_10_c1_aux_7 >> metis_tac[])
  >> fs[] >> metis_tac[fagt_6_10_c1_aux_9]
QED

(* aux for 6.10-c1: two limits of the same zigzag are isomorphic over both legs *)
Theorem fagt_6_10_c1_aux_11:
  !(C : ('o,'m) cat) ts G0 D Gn d0 d1 pr D' d0' d1' pr'.
    is_category C /\
    zlim C ts G0 D Gn d0 d1 pr /\ zlim C ts G0 D' Gn d0' d1' pr' ==>
    ?i. iso C D D' i /\ C.comp D D' G0 d0' i = d0 /\ C.comp D D' Gn d1' i = d1
Proof
  rpt strip_tac >>
  `D IN C.obj /\ D' IN C.obj /\ zcone C ts D pr /\ zcone C ts D' pr' /\ steps_ok C ts /\
   ts <> []`
    by fs[zlim_def] >>
  `0 < LENGTH ts /\ LENGTH ts - 1 < LENGTH ts`
    by (Cases_on `ts` >> fs[]) >>
  `?i. i IN C.hom D D' /\ !k. k < LENGTH ts ==> C.comp D D' (st_D (EL k ts)) (pr' k) i = pr k`
    by (qpat_x_assum `zlim C ts G0 D' _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
        metis_tac[]) >>
  `?j. j IN C.hom D' D /\ !k. k < LENGTH ts ==> C.comp D' D (st_D (EL k ts)) (pr k) j = pr' k`
    by (qpat_x_assum `zlim C ts G0 D _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
        metis_tac[]) >>
  `!k. k < LENGTH ts ==> st_D (EL k ts) IN C.obj /\ pr k IN C.hom D (st_D (EL k ts)) /\
                         pr' k IN C.hom D' (st_D (EL k ts))`
    by fs[steps_ok_def, zcone_def] >>
  `C.comp D D' D j i = C.id D`
    by (qpat_x_assum `zlim C ts G0 D _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
        qpat_x_assum `!X u v. _ ==> u = v` irule >> qexists_tac `D` >> rename1 `_` >>
        `C.comp D D' D j i IN C.hom D D /\ C.id D IN C.hom D D`
          by metis_tac[fagt_6_10_c1_aux_1, fagt_6_10_c1_aux_3] >>
        simp[] >> rpt strip_tac >> rename1 `k < LENGTH ts` >>
        `st_D (EL k ts) IN C.obj /\ pr k IN C.hom D (st_D (EL k ts)) /\ pr' k IN C.hom D' (st_D (EL k ts))` by metis_tac[] >>
        `C.comp D D (st_D (EL k ts)) (pr k) (C.id D) = pr k`
          by metis_tac[fagt_6_10_c1_aux_3] >>
        `C.comp D D (st_D (EL k ts)) (pr k) (C.comp D D' D j i) =
         C.comp D D' (st_D (EL k ts)) (C.comp D' D (st_D (EL k ts)) (pr k) j) i`
          by metis_tac[fagt_6_10_c1_aux_2] >>
        simp[]) >>
  `C.comp D' D D' i j = C.id D'`
    by (qpat_x_assum `zlim C ts G0 D' _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
        qpat_x_assum `!X u v. _ ==> u = v` irule >> qexists_tac `D'` >>
        `C.comp D' D D' i j IN C.hom D' D' /\ C.id D' IN C.hom D' D'`
          by metis_tac[fagt_6_10_c1_aux_1, fagt_6_10_c1_aux_3] >>
        simp[] >> rpt strip_tac >> rename1 `k < LENGTH ts` >>
        `st_D (EL k ts) IN C.obj /\ pr k IN C.hom D (st_D (EL k ts)) /\ pr' k IN C.hom D' (st_D (EL k ts))` by metis_tac[] >>
        `C.comp D' D' (st_D (EL k ts)) (pr' k) (C.id D') = pr' k`
          by metis_tac[fagt_6_10_c1_aux_3] >>
        `C.comp D' D' (st_D (EL k ts)) (pr' k) (C.comp D' D D' i j) =
         C.comp D' D (st_D (EL k ts)) (C.comp D D' (st_D (EL k ts)) (pr' k) i) j`
          by metis_tac[fagt_6_10_c1_aux_2] >>
        simp[]) >>
  qexists_tac `i` >> rpt conj_tac
  >- (simp[fagt_A_9_def] >> metis_tac[])
  >> qpat_x_assum `zlim C ts G0 D' _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
  qpat_x_assum `zlim C ts G0 D _ _ _ _` (strip_assume_tac o REWRITE_RULE [zlim_def]) >>
  `st_f (EL 0 ts) IN C.hom (st_D (EL 0 ts)) (st_G (EL 0 ts)) /\
   st_g (EL (LENGTH ts - 1) ts) IN C.hom (st_D (EL (LENGTH ts - 1) ts)) (st_H (EL (LENGTH ts - 1) ts)) /\
   st_G (EL 0 ts) IN C.obj /\ st_H (EL (LENGTH ts - 1) ts) IN C.obj`
    by (qpat_x_assum `steps_ok C ts` (fn th =>
          strip_assume_tac (REWRITE_RULE [steps_ok_def] th) >> assume_tac th) >>
        first_assum (qspec_then `0` mp_tac) >>
        first_x_assum (qspec_then `LENGTH ts - 1` mp_tac) >>
        asm_rewrite_tac[] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  metis_tac[fagt_6_10_c1_aux_2]
QED

(* Claim 6.10-c1 p131 l72 | deps: Def 6.9, Def 5.2, Def A.22, Def A.9 | proof: ours (both spans are limits of the zigzag of t) *)
Theorem fagt_6_10_c1:
  !C M ts G0 D Gn d0 d1 D' d0' d1'.
    is_category C /\
    bspan C M ts G0 D Gn d0 d1 /\ bspan C M ts G0 D' Gn d0' d1' ==>
    ?i. iso C D D' i /\ C.comp D D' G0 d0' i = d0 /\ C.comp D D' Gn d1' i = d1
Proof
  rpt strip_tac >>
  `?pr. zlim C ts G0 D Gn d0 d1 pr` by metis_tac[fagt_6_10_c1_aux_10] >>
  `?pr'. zlim C ts G0 D' Gn d0' d1' pr'` by metis_tac[fagt_6_10_c1_aux_10] >>
  metis_tac[fagt_6_10_c1_aux_11]
QED
