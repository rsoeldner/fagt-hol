Theory catA_43c2

Ancestors catA_4 catA_1b catA_1 pred_set

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_assoc:
  !(D : ('m,'o) cat) A B Cc X f g h.
    is_category D /\ A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\ X IN D.obj /\
    f IN D.hom A B /\ g IN D.hom B Cc /\ h IN D.hom Cc X ==>
    D.comp A B X (D.comp B Cc X h g) f = D.comp A Cc X h (D.comp A B Cc g f)
Proof
  rw[fagt_2_10_def]
QED

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_comphom:
  !(D : ('m,'o) cat) A B Cc f g.
    is_category D /\ A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\
    f IN D.hom A B /\ g IN D.hom B Cc ==> D.comp A B Cc g f IN D.hom A Cc
Proof
  rw[fagt_2_10_def]
QED

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_med:
  !(D : ('m,'o) cat) P Q R S0 f g f' g' X h k.
    is_pullback D (P,Q,R,S0) (f,g) (f',g') /\ X IN D.obj /\
    h IN D.hom X Q /\ k IN D.hom X R /\
    D.comp X R S0 f k = D.comp X Q S0 g h ==>
    ?x. x IN D.hom X P /\ D.comp X P Q f' x = h /\ D.comp X P R g' x = k
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_A_22_def] >>
  first_x_assum (qspecl_then [`X`,`h`,`k`] mp_tac) >> simp[] >>
  metis_tac[EXISTS_UNIQUE_THM]
QED

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_uniq:
  !(D : ('m,'o) cat) P Q R S0 f g f' g' X y z.
    is_category D /\
    is_pullback D (P,Q,R,S0) (f,g) (f',g') /\ X IN D.obj /\
    y IN D.hom X P /\ z IN D.hom X P /\
    D.comp X P Q f' y = D.comp X P Q f' z /\
    D.comp X P R g' y = D.comp X P R g' z ==> y = z
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_A_22_def] >>
  `D.comp X R S0 f (D.comp X P R g' y) = D.comp X Q S0 g (D.comp X P Q f' y)`
    by metis_tac[fagt_A_43_c2_aux_assoc] >>
  first_x_assum (qspecl_then [`X`,`D.comp X P Q f' y`,`D.comp X P R g' y`]
                 mp_tac) >>
  impl_tac >- metis_tac[fagt_A_43_c2_aux_comphom] >>
  disch_then (mp_tac o CONJUNCT2 o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  disch_then (qspecl_then [`y`,`z`] mp_tac) >> simp[]
QED

(* aux for A.43-c2: the induced C-cone over the G-images commutes *)
Theorem fagt_A_43_c2_aux_opcompat:
  !(C : ('m,'o) cat) Q0 Q1 Q2 Q3 R0 R1 R2 e1 e2 q0 q1 q2 d1 d2 w1 w2.
    is_category C /\ Q0 IN C.obj /\ Q1 IN C.obj /\ Q2 IN C.obj /\
    Q3 IN C.obj /\ R0 IN C.obj /\ R1 IN C.obj /\ R2 IN C.obj /\
    e1 IN C.hom Q3 Q1 /\ e2 IN C.hom Q3 Q2 /\ q0 IN C.hom Q0 R0 /\
    q1 IN C.hom Q1 R1 /\ q2 IN C.hom Q2 R2 /\ d1 IN C.hom Q1 Q0 /\
    d2 IN C.hom Q2 Q0 /\ w1 IN C.hom R1 R0 /\ w2 IN C.hom R2 R0 /\
    C.comp Q1 R1 R0 w1 q1 = C.comp Q1 Q0 R0 q0 d1 /\
    C.comp Q2 R2 R0 w2 q2 = C.comp Q2 Q0 R0 q0 d2 /\
    C.comp Q3 Q1 Q0 d1 e1 = C.comp Q3 Q2 Q0 d2 e2 ==>
    C.comp Q3 R2 R0 w2 (C.comp Q3 Q2 R2 q2 e2) =
    C.comp Q3 R1 R0 w1 (C.comp Q3 Q1 R1 q1 e1)
Proof
  rpt strip_tac >>
  `C.comp Q3 Q1 R0 (C.comp Q1 R1 R0 w1 q1) e1 =
   C.comp Q3 R1 R0 w1 (C.comp Q3 Q1 R1 q1 e1)`
    by (irule fagt_A_43_c2_aux_assoc >> simp[]) >>
  `C.comp Q3 Q1 R0 (C.comp Q1 Q0 R0 q0 d1) e1 =
   C.comp Q3 Q0 R0 q0 (C.comp Q3 Q1 Q0 d1 e1)`
    by (irule fagt_A_43_c2_aux_assoc >> simp[]) >>
  `C.comp Q3 Q2 R0 (C.comp Q2 R2 R0 w2 q2) e2 =
   C.comp Q3 R2 R0 w2 (C.comp Q3 Q2 R2 q2 e2)`
    by (irule fagt_A_43_c2_aux_assoc >> simp[]) >>
  `C.comp Q3 Q2 R0 (C.comp Q2 Q0 R0 q0 d2) e2 =
   C.comp Q3 Q0 R0 q0 (C.comp Q3 Q2 Q0 d2 e2)`
    by (irule fagt_A_43_c2_aux_assoc >> simp[]) >>
  metis_tac[]
QED

(* aux for A.43-c2: the mediator respects the C-components *)
Theorem fagt_A_43_c2_aux_medcompat:
  !(C : ('m,'o) cat) P Q U S0 T0 Rr px ub y p3 fua p1 ff gh fh.
    is_category C /\ P IN C.obj /\ Q IN C.obj /\ U IN C.obj /\
    S0 IN C.obj /\ T0 IN C.obj /\ Rr IN C.obj /\
    px IN C.hom P Rr /\ ub IN C.hom Rr S0 /\ y IN C.hom S0 T0 /\
    p3 IN C.hom Q S0 /\ fua IN C.hom P Q /\ p1 IN C.hom U T0 /\
    ff IN C.hom Q U /\ gh IN C.hom Rr T0 /\ fh IN C.hom P U /\
    C.comp Rr S0 T0 y ub = gh /\
    C.comp P Rr T0 gh px = C.comp P U T0 p1 fh /\
    C.comp Q S0 T0 y p3 = C.comp Q U T0 p1 ff /\
    C.comp P Q U ff fua = fh ==>
    C.comp P S0 T0 y (C.comp P Rr S0 ub px) =
    C.comp P S0 T0 y (C.comp P Q S0 p3 fua)
Proof
  rpt strip_tac >>
  `C.comp P Rr T0 (C.comp Rr S0 T0 y ub) px = C.comp P S0 T0 y (C.comp P Rr S0 ub px)`
    by (irule fagt_A_43_c2_aux_assoc >> simp[]) >>
  `C.comp P Q T0 (C.comp Q S0 T0 y p3) fua = C.comp P S0 T0 y (C.comp P Q S0 p3 fua)`
    by (irule fagt_A_43_c2_aux_assoc >> simp[]) >>
  `C.comp P Q T0 (C.comp Q U T0 p1 ff) fua = C.comp P U T0 p1 (C.comp P Q U ff fua)`
    by (irule fagt_A_43_c2_aux_assoc >> simp[]) >>
  metis_tac[]
QED

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_obj:
  (a,b,p) IN (fagt_A_41 A B C Fn Gn Idx).obj <=>
    a IN A.obj /\ b IN B.obj /\
    (!i. i IN Idx ==> p i IN C.hom (Fn.fobj a) (Gn.fobj b)) /\
    (!i. i NOTIN Idx ==> p i = ARB)
Proof
  simp[fagt_A_41_def]
QED

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_hom:
  (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a,b,p) (a',b',p') <=>
    (a,b,p) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a',b',p') IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    fa IN A.hom a a' /\ fb IN B.hom b b' /\
    !i. i IN Idx ==>
      C.comp (Fn.fobj a) (Gn.fobj b) (Gn.fobj b') (Gn.fmor b b' fb) (p i) =
      C.comp (Fn.fobj a) (Fn.fobj a') (Gn.fobj b') (p' i) (Fn.fmor a a' fa)
Proof
  simp[fagt_A_41_def] >> eq_tac >> rw[]
QED

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_comp:
  (fagt_A_41 A B C Fn Gn Idx).comp (a,b,p) (a',b',p') (a'',b'',p'')
    (fa',fb') (fa,fb) =
  (A.comp a a' a'' fa' fa, B.comp b b' b'' fb' fb)
Proof
  simp[fagt_A_41_def]
QED

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_pbtype:
  !(D : ('m,'o) cat) P Q R S0 f g f' g'.
    is_pullback D (P,Q,R,S0) (f,g) (f',g') ==>
    P IN D.obj /\ Q IN D.obj /\ R IN D.obj /\ S0 IN D.obj /\
    f IN D.hom R S0 /\ g IN D.hom Q S0 /\ f' IN D.hom P Q /\ g' IN D.hom P R /\
    D.comp P Q S0 g f' = D.comp P R S0 f g'
Proof
  rw[fagt_A_22_def]
QED

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_ftype:
  !A C Fn a a' f.
    is_functor A C Fn /\ a IN A.obj /\ a' IN A.obj /\ f IN A.hom a a' ==>
    Fn.fobj a IN C.obj /\ Fn.fobj a' IN C.obj /\
    Fn.fmor a a' f IN C.hom (Fn.fobj a) (Fn.fobj a')
Proof
  rw[fagt_A_33_def]
QED

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_fcomp:
  !A C Fn a a' a'' f g.
    is_functor A C Fn /\ a IN A.obj /\ a' IN A.obj /\ a'' IN A.obj /\
    f IN A.hom a a' /\ g IN A.hom a' a'' ==>
    Fn.fmor a a'' (A.comp a a' a'' g f) =
    C.comp (Fn.fobj a) (Fn.fobj a') (Fn.fobj a'') (Fn.fmor a' a'' g) (Fn.fmor a a' f)
Proof
  rw[fagt_A_33_def]
QED

(* aux for A.43-c2: the C-components of the pullback object, induced by the
   pullback G(b3) of the G-images *)
Definition comma_pb_op_def:
  comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2 =
    \i. if i IN Idx then
          @x. x IN C.hom (Fn.fobj a3) (Gn.fobj b3) /\
              C.comp (Fn.fobj a3) (Gn.fobj b3) (Gn.fobj b1) (Gn.fmor b3 b1 fb') x =
              C.comp (Fn.fobj a3) (Fn.fobj a1) (Gn.fobj b1) (p1 i) (Fn.fmor a3 a1 fa') /\
              C.comp (Fn.fobj a3) (Gn.fobj b3) (Gn.fobj b2) (Gn.fmor b3 b2 gb') x =
              C.comp (Fn.fobj a3) (Fn.fobj a2) (Gn.fobj b2) (p2 i) (Fn.fmor a3 a2 ga')
        else ARB
End

(* aux for A.43-c2 *)
Theorem fagt_A_43_c2_aux_opspec:
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (a0,b0,p0) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a1,b1,p1) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a2,b2,p2) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a0,b0,p0) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a0,b0,p0) /\
    is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
    is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb') /\
    is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
      (Gn.fmor b2 b0 fb,Gn.fmor b1 b0 gb) (Gn.fmor b3 b1 fb',Gn.fmor b3 b2 gb') ==>
  !i. i IN Idx ==>
    (comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2 i) IN C.hom (Fn.fobj a3) (Gn.fobj b3) /\
    C.comp (Fn.fobj a3) (Gn.fobj b3) (Gn.fobj b1) (Gn.fmor b3 b1 fb') (comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2 i) =
      C.comp (Fn.fobj a3) (Fn.fobj a1) (Gn.fobj b1) (p1 i) (Fn.fmor a3 a1 fa') /\
    C.comp (Fn.fobj a3) (Gn.fobj b3) (Gn.fobj b2) (Gn.fmor b3 b2 gb') (comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2 i) =
      C.comp (Fn.fobj a3) (Fn.fobj a2) (Gn.fobj b2) (p2 i) (Fn.fmor a3 a2 ga')
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  fs[fagt_A_43_c2_aux_hom, fagt_A_43_c2_aux_obj] >>
  imp_res_tac fagt_A_43_c2_aux_pbtype >>
  `Fn.fobj a1 IN C.obj /\ Fn.fobj a0 IN C.obj /\
   Fn.fmor a1 a0 ga IN C.hom (Fn.fobj a1) (Fn.fobj a0)`
    by fs[fagt_A_33_def] >>
  `Fn.fobj a2 IN C.obj /\ Fn.fobj a0 IN C.obj /\
   Fn.fmor a2 a0 fa IN C.hom (Fn.fobj a2) (Fn.fobj a0)`
    by fs[fagt_A_33_def] >>
  `Fn.fobj a3 IN C.obj /\ Fn.fobj a1 IN C.obj /\
   Fn.fmor a3 a1 fa' IN C.hom (Fn.fobj a3) (Fn.fobj a1)`
    by fs[fagt_A_33_def] >>
  `Fn.fobj a3 IN C.obj /\ Fn.fobj a2 IN C.obj /\
   Fn.fmor a3 a2 ga' IN C.hom (Fn.fobj a3) (Fn.fobj a2)`
    by fs[fagt_A_33_def] >>
  `Gn.fobj b1 IN C.obj /\ Gn.fobj b0 IN C.obj /\
   Gn.fmor b1 b0 gb IN C.hom (Gn.fobj b1) (Gn.fobj b0)`
    by fs[fagt_A_33_def] >>
  `Gn.fobj b2 IN C.obj /\ Gn.fobj b0 IN C.obj /\
   Gn.fmor b2 b0 fb IN C.hom (Gn.fobj b2) (Gn.fobj b0)`
    by fs[fagt_A_33_def] >>
  `Gn.fobj b3 IN C.obj /\ Gn.fobj b1 IN C.obj /\
   Gn.fmor b3 b1 fb' IN C.hom (Gn.fobj b3) (Gn.fobj b1)`
    by fs[fagt_A_33_def] >>
  `Gn.fobj b3 IN C.obj /\ Gn.fobj b2 IN C.obj /\
   Gn.fmor b3 b2 gb' IN C.hom (Gn.fobj b3) (Gn.fobj b2)`
    by fs[fagt_A_33_def] >>
  `C.comp (Fn.fobj a3) (Fn.fobj a1) (Fn.fobj a0) (Fn.fmor a1 a0 ga) (Fn.fmor a3 a1 fa') =
   C.comp (Fn.fobj a3) (Fn.fobj a2) (Fn.fobj a0) (Fn.fmor a2 a0 fa) (Fn.fmor a3 a2 ga')`
    by metis_tac[fagt_A_43_c2_aux_fcomp] >>
  qspecl_then [`C`,`Fn.fobj a0`,`Fn.fobj a1`,`Fn.fobj a2`,`Fn.fobj a3`,
               `Gn.fobj b0`,`Gn.fobj b1`,`Gn.fobj b2`,
               `Fn.fmor a3 a1 fa'`,`Fn.fmor a3 a2 ga'`,`p0 i`,`p1 i`,`p2 i`,
               `Fn.fmor a1 a0 ga`,`Fn.fmor a2 a0 fa`,
               `Gn.fmor b1 b0 gb`,`Gn.fmor b2 b0 fb`]
    mp_tac fagt_A_43_c2_aux_opcompat >>
  impl_tac >- (rpt conj_tac >> fs[]) >> strip_tac >>
  qspecl_then [`C`,`Gn.fobj b3`,`Gn.fobj b1`,`Gn.fobj b2`,`Gn.fobj b0`,
               `Gn.fmor b2 b0 fb`,`Gn.fmor b1 b0 gb`,
               `Gn.fmor b3 b1 fb'`,`Gn.fmor b3 b2 gb'`,`Fn.fobj a3`,
               `C.comp (Fn.fobj a3) (Fn.fobj a1) (Gn.fobj b1) (p1 i) (Fn.fmor a3 a1 fa')`,
               `C.comp (Fn.fobj a3) (Fn.fobj a2) (Gn.fobj b2) (p2 i) (Fn.fmor a3 a2 ga')`]
    mp_tac fagt_A_43_c2_aux_med >>
  impl_tac >- (rpt conj_tac >> fs[] >> metis_tac[fagt_A_43_c2_aux_comphom]) >>
  strip_tac >>
  simp[comma_pb_op_def] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for A.43-c2: the componentwise mediator *)
Theorem fagt_A_43_c2_aux_univ:
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (a0,b0,p0) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a1,b1,p1) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a2,b2,p2) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a0,b0,p0) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a0,b0,p0) /\
    is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
    is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb') /\
    is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
      (Gn.fmor b2 b0 fb,Gn.fmor b1 b0 gb) (Gn.fmor b3 b1 fb',Gn.fmor b3 b2 gb') /\
    (xa,xb,px) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (ha,hb) IN (fagt_A_41 A B C Fn Gn Idx).hom (xa,xb,px) (a1,b1,p1) /\
    (ka,kb) IN (fagt_A_41 A B C Fn Gn Idx).hom (xa,xb,px) (a2,b2,p2) /\
    A.comp xa a2 a0 fa ka = A.comp xa a1 a0 ga ha /\
    B.comp xb b2 b0 fb kb = B.comp xb b1 b0 gb hb ==>
    ?ua ub. (ua,ub) IN (fagt_A_41 A B C Fn Gn Idx).hom (xa,xb,px) (a3,b3,comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2) /\
      A.comp xa a3 a1 fa' ua = ha /\ A.comp xa a3 a2 ga' ua = ka /\
      B.comp xb b3 b1 fb' ub = hb /\ B.comp xb b3 b2 gb' ub = kb
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac fagt_A_43_c2_aux_opspec >> impl_tac >- fs[] >> strip_tac >>
  qabbrev_tac `p3 = comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2` >>
  `!i. i NOTIN Idx ==> p3 i = ARB` by simp[Abbr`p3`, comma_pb_op_def] >>
  fs[fagt_A_43_c2_aux_hom, fagt_A_43_c2_aux_obj] >>
  imp_res_tac fagt_A_43_c2_aux_pbtype >>
  qspecl_then [`A`,`a3`,`a1`,`a2`,`a0`,`fa`,`ga`,`fa'`,`ga'`,`xa`,`ha`,`ka`]
    mp_tac fagt_A_43_c2_aux_med >> simp[] >>
  disch_then (qx_choose_then `ua` strip_assume_tac) >>
  qspecl_then [`B`,`b3`,`b1`,`b2`,`b0`,`fb`,`gb`,`fb'`,`gb'`,`xb`,`hb`,`kb`]
    mp_tac fagt_A_43_c2_aux_med >> simp[] >>
  disch_then (qx_choose_then `ub` strip_assume_tac) >>
  qexistsl_tac [`ua`,`ub`] >> fs[] >>
  rpt strip_tac >>
  `!x y f. x IN A.obj /\ y IN A.obj /\ f IN A.hom x y ==>
     Fn.fobj x IN C.obj /\ Fn.fobj y IN C.obj /\
     Fn.fmor x y f IN C.hom (Fn.fobj x) (Fn.fobj y)`
    by metis_tac[fagt_A_43_c2_aux_ftype] >>
  `!x y f. x IN B.obj /\ y IN B.obj /\ f IN B.hom x y ==>
     Gn.fobj x IN C.obj /\ Gn.fobj y IN C.obj /\
     Gn.fmor x y f IN C.hom (Gn.fobj x) (Gn.fobj y)`
    by metis_tac[fagt_A_43_c2_aux_ftype] >>
  `Gn.fmor xb b1 hb =
   C.comp (Gn.fobj xb) (Gn.fobj b3) (Gn.fobj b1) (Gn.fmor b3 b1 fb') (Gn.fmor xb b3 ub) /\
   Gn.fmor xb b2 kb =
   C.comp (Gn.fobj xb) (Gn.fobj b3) (Gn.fobj b2) (Gn.fmor b3 b2 gb') (Gn.fmor xb b3 ub) /\
   Fn.fmor xa a1 ha =
   C.comp (Fn.fobj xa) (Fn.fobj a3) (Fn.fobj a1) (Fn.fmor a3 a1 fa') (Fn.fmor xa a3 ua) /\
   Fn.fmor xa a2 ka =
   C.comp (Fn.fobj xa) (Fn.fobj a3) (Fn.fobj a2) (Fn.fmor a3 a2 ga') (Fn.fmor xa a3 ua)`
    by metis_tac[fagt_A_43_c2_aux_fcomp] >>
  `C.comp (Fn.fobj xa) (Gn.fobj b3) (Gn.fobj b1) (Gn.fmor b3 b1 fb')
     (C.comp (Fn.fobj xa) (Gn.fobj xb) (Gn.fobj b3) (Gn.fmor xb b3 ub) (px i)) =
   C.comp (Fn.fobj xa) (Gn.fobj b3) (Gn.fobj b1) (Gn.fmor b3 b1 fb')
     (C.comp (Fn.fobj xa) (Fn.fobj a3) (Gn.fobj b3) (p3 i) (Fn.fmor xa a3 ua))`
    by (qspecl_then [`C`,`Fn.fobj xa`,`Fn.fobj a3`,`Fn.fobj a1`,`Gn.fobj b3`,
                     `Gn.fobj b1`,`Gn.fobj xb`,`px i`,`Gn.fmor xb b3 ub`,
                     `Gn.fmor b3 b1 fb'`,`p3 i`,`Fn.fmor xa a3 ua`,`p1 i`,
                     `Fn.fmor a3 a1 fa'`,`Gn.fmor xb b1 hb`,
                     `Fn.fmor xa a1 ha`] mp_tac fagt_A_43_c2_aux_medcompat >>
        impl_tac >- (rpt conj_tac >> metis_tac[fagt_A_43_c2_aux_comphom]) >>
        simp[]) >>
  `C.comp (Fn.fobj xa) (Gn.fobj b3) (Gn.fobj b2) (Gn.fmor b3 b2 gb')
     (C.comp (Fn.fobj xa) (Gn.fobj xb) (Gn.fobj b3) (Gn.fmor xb b3 ub) (px i)) =
   C.comp (Fn.fobj xa) (Gn.fobj b3) (Gn.fobj b2) (Gn.fmor b3 b2 gb')
     (C.comp (Fn.fobj xa) (Fn.fobj a3) (Gn.fobj b3) (p3 i) (Fn.fmor xa a3 ua))`
    by (qspecl_then [`C`,`Fn.fobj xa`,`Fn.fobj a3`,`Fn.fobj a2`,`Gn.fobj b3`,
                     `Gn.fobj b2`,`Gn.fobj xb`,`px i`,`Gn.fmor xb b3 ub`,
                     `Gn.fmor b3 b2 gb'`,`p3 i`,`Fn.fmor xa a3 ua`,`p2 i`,
                     `Fn.fmor a3 a2 ga'`,`Gn.fmor xb b2 kb`,
                     `Fn.fmor xa a2 ka`] mp_tac fagt_A_43_c2_aux_medcompat >>
        impl_tac >- (rpt conj_tac >> metis_tac[fagt_A_43_c2_aux_comphom]) >>
        simp[]) >>
  qspecl_then [`C`,`Gn.fobj b3`,`Gn.fobj b1`,`Gn.fobj b2`,`Gn.fobj b0`,
               `Gn.fmor b2 b0 fb`,`Gn.fmor b1 b0 gb`,
               `Gn.fmor b3 b1 fb'`,`Gn.fmor b3 b2 gb'`,`Fn.fobj xa`,
               `C.comp (Fn.fobj xa) (Gn.fobj xb) (Gn.fobj b3) (Gn.fmor xb b3 ub) (px i)`,
               `C.comp (Fn.fobj xa) (Fn.fobj a3) (Gn.fobj b3) (p3 i) (Fn.fmor xa a3 ua)`]
    mp_tac fagt_A_43_c2_aux_uniq >>
  impl_tac >- (rpt conj_tac >> metis_tac[fagt_A_43_c2_aux_comphom]) >>
  simp[]
QED

(* aux for A.43-c2: the componentwise square is a pullback *)
Theorem fagt_A_43_c2_aux_pb:
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (a0,b0,p0) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a1,b1,p1) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a2,b2,p2) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a0,b0,p0) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a0,b0,p0) /\
    is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
    is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb') /\
    is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
      (Gn.fmor b2 b0 fb,Gn.fmor b1 b0 gb) (Gn.fmor b3 b1 fb',Gn.fmor b3 b2 gb') ==>
    is_pullback (fagt_A_41 A B C Fn Gn Idx)
      ((a3,b3,comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
      ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb'))
Proof
  strip_tac >>
  mp_tac fagt_A_43_c2_aux_opspec >> impl_tac >- fs[] >> strip_tac >>
  qabbrev_tac `p3 = comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2` >>
  `!i. i NOTIN Idx ==> p3 i = ARB` by simp[Abbr`p3`, comma_pb_op_def] >>
  simp[Once fagt_A_22_def] >>
  fs[fagt_A_43_c2_aux_hom, fagt_A_43_c2_aux_obj, fagt_A_43_c2_aux_comp] >>
  imp_res_tac fagt_A_43_c2_aux_pbtype >> fs[] >>
  simp[pairTheory.FORALL_PROD] >>
  qx_genl_tac [`xa`,`xb`,`px`,`ha`,`hb`,`ka`,`kb`] >> strip_tac >>
  fs[fagt_A_43_c2_aux_comp, fagt_A_43_c2_aux_hom] >>
  simp[EXISTS_UNIQUE_THM, pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD,
       fagt_A_43_c2_aux_comp] >>
  conj_tac
  >- (qunabbrev_tac `p3` >> mp_tac fagt_A_43_c2_aux_univ >>
      impl_tac >- fs[fagt_A_43_c2_aux_hom, fagt_A_43_c2_aux_obj] >>
      simp[fagt_A_43_c2_aux_hom, fagt_A_43_c2_aux_obj] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (qspecl_then [`A`,`a3`,`a1`,`a2`,`a0`,`fa`,`ga`,`fa'`,`ga'`,
                   `xa`,`p_1`,`p_1'`] mp_tac fagt_A_43_c2_aux_uniq >>
      impl_tac >- fs[fagt_A_43_c2_aux_obj, fagt_A_43_c2_aux_hom] >> simp[]) >>
  qspecl_then [`B`,`b3`,`b1`,`b2`,`b0`,`fb`,`gb`,`fb'`,`gb'`,
               `xb`,`p_2`,`p_2'`] mp_tac fagt_A_43_c2_aux_uniq >>
  impl_tac >- fs[fagt_A_43_c2_aux_obj, fagt_A_43_c2_aux_hom] >> simp[]
QED

(* Claim A.43-c2 p350 l24 | deps: Def A.41, Def A.33, Def A.22 | proof: own *)
Theorem fagt_A_43_c2:
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (!a0 a1 a2 f g.
       a0 IN A.obj /\ a1 IN A.obj /\ a2 IN A.obj /\
       f IN A.hom a2 a0 /\ g IN A.hom a1 a0 ==>
       ?a3 f' g'. is_pullback A (a3,a1,a2,a0) (f,g) (f',g')) /\
    (!b0 b1 b2 f g.
       b0 IN B.obj /\ b1 IN B.obj /\ b2 IN B.obj /\
       f IN B.hom b2 b0 /\ g IN B.hom b1 b0 ==>
       ?b3 f' g'. is_pullback B (b3,b1,b2,b0) (f,g) (f',g')) /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g)
         (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) ==>
    !X0 X1 X2 M N.
      X0 IN (fagt_A_41 A B C Fn Gn Idx).obj /\
      X1 IN (fagt_A_41 A B C Fn Gn Idx).obj /\
      X2 IN (fagt_A_41 A B C Fn Gn Idx).obj /\
      M IN (fagt_A_41 A B C Fn Gn Idx).hom X2 X0 /\
      N IN (fagt_A_41 A B C Fn Gn Idx).hom X1 X0 ==>
      ?X3 M' N'.
        is_pullback (fagt_A_41 A B C Fn Gn Idx) (X3,X1,X2,X0) (M,N) (M',N') /\
        is_pullback A (FST X3,FST X1,FST X2,FST X0)
          (FST M,FST N) (FST M',FST N') /\
        is_pullback B (FST (SND X3),FST (SND X1),FST (SND X2),FST (SND X0))
          (SND M,SND N) (SND M',SND N')
Proof
  rpt gen_tac >> strip_tac >> simp[pairTheory.FORALL_PROD] >>
  qx_genl_tac [`a0`,`b0`,`p0`,`a1`,`b1`,`p1`,`a2`,`b2`,`p2`,
               `fa`,`fb`,`ga`,`gb`] >>
  strip_tac >>
  `fa IN A.hom a2 a0 /\ ga IN A.hom a1 a0 /\ fb IN B.hom b2 b0 /\
   gb IN B.hom b1 b0 /\ a0 IN A.obj /\ a1 IN A.obj /\ a2 IN A.obj /\
   b0 IN B.obj /\ b1 IN B.obj /\ b2 IN B.obj`
    by fs[fagt_A_43_c2_aux_hom, fagt_A_43_c2_aux_obj] >>
  `?a3 fa' ga'. is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga')` by metis_tac[] >>
  `?b3 fb' gb'. is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb')` by metis_tac[] >>
  qexistsl_tac [`(a3,b3,comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2)`,
                `(fa',fb')`,`(ga',gb')`] >>
  simp[] >> irule fagt_A_43_c2_aux_pb >> simp[]
QED
