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
