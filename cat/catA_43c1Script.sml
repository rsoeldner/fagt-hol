Theory catA_43c1

Ancestors catA_4 catA_1b catA_1 pred_set

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_assoc:
  !(D : ('m,'o) cat) A B Cc X f g h.
    is_category D /\ A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\ X IN D.obj /\
    f IN D.hom A B /\ g IN D.hom B Cc /\ h IN D.hom Cc X ==>
    D.comp A B X (D.comp B Cc X h g) f = D.comp A Cc X h (D.comp A B Cc g f)
Proof
  rw[fagt_2_10_def]
QED

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_comphom:
  !(D : ('m,'o) cat) A B Cc f g.
    is_category D /\ A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\
    f IN D.hom A B /\ g IN D.hom B Cc ==> D.comp A B Cc g f IN D.hom A Cc
Proof
  rw[fagt_2_10_def]
QED

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_med:
  !(D : ('m,'o) cat) A B Cc P f g f' g' X h k.
    is_pushout D (A,B,Cc,P) (f,g) (f',g') /\ X IN D.obj /\
    h IN D.hom B X /\ k IN D.hom Cc X /\
    D.comp A Cc X k g = D.comp A B X h f ==>
    ?x. x IN D.hom P X /\ D.comp B P X x g' = h /\ D.comp Cc P X x f' = k
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_A_17_def] >>
  first_x_assum (qspecl_then [`X`,`h`,`k`] mp_tac) >> simp[] >>
  metis_tac[EXISTS_UNIQUE_THM]
QED

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_uniq:
  !(D : ('m,'o) cat) A B Cc P f g f' g' X y z.
    is_category D /\
    is_pushout D (A,B,Cc,P) (f,g) (f',g') /\ X IN D.obj /\
    y IN D.hom P X /\ z IN D.hom P X /\
    D.comp B P X y g' = D.comp B P X z g' /\
    D.comp Cc P X y f' = D.comp Cc P X z f' ==> y = z
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_A_17_def] >>
  `D.comp A Cc X (D.comp Cc P X y f') g = D.comp A B X (D.comp B P X y g') f`
    by metis_tac[fagt_A_43_c1_aux_assoc] >>
  first_x_assum (qspecl_then [`X`,`D.comp B P X y g'`,`D.comp Cc P X y f'`]
                 mp_tac) >>
  impl_tac >- metis_tac[fagt_A_43_c1_aux_comphom] >>
  disch_then (mp_tac o CONJUNCT2 o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  disch_then (qspecl_then [`y`,`z`] mp_tac) >> simp[]
QED

(* aux for A.43-c1: the induced C-components agree on the span *)
Theorem fagt_A_43_c1_aux_opcompat:
  !(C : ('m,'o) cat) Q0 Q1 Q2 R0 R1 R2 R3 e1 e2 q0 q1 q2 d1 d2 w1 w2.
    is_category C /\ Q0 IN C.obj /\ Q1 IN C.obj /\ Q2 IN C.obj /\
    R0 IN C.obj /\ R1 IN C.obj /\ R2 IN C.obj /\ R3 IN C.obj /\
    e1 IN C.hom Q0 Q1 /\ e2 IN C.hom Q0 Q2 /\ q0 IN C.hom Q0 R0 /\
    q1 IN C.hom Q1 R1 /\ q2 IN C.hom Q2 R2 /\ d1 IN C.hom R0 R1 /\
    d2 IN C.hom R0 R2 /\ w1 IN C.hom R1 R3 /\ w2 IN C.hom R2 R3 /\
    C.comp Q0 R0 R1 d1 q0 = C.comp Q0 Q1 R1 q1 e1 /\
    C.comp Q0 R0 R2 d2 q0 = C.comp Q0 Q2 R2 q2 e2 /\
    C.comp R0 R1 R3 w1 d1 = C.comp R0 R2 R3 w2 d2 ==>
    C.comp Q0 Q2 R3 (C.comp Q2 R2 R3 w2 q2) e2 =
    C.comp Q0 Q1 R3 (C.comp Q1 R1 R3 w1 q1) e1
Proof
  rpt strip_tac >>
  `C.comp Q0 Q2 R3 (C.comp Q2 R2 R3 w2 q2) e2 =
   C.comp Q0 R2 R3 w2 (C.comp Q0 Q2 R2 q2 e2)`
    by (irule fagt_A_43_c1_aux_assoc >> simp[]) >>
  `C.comp Q0 R0 R3 (C.comp R0 R2 R3 w2 d2) q0 =
   C.comp Q0 R2 R3 w2 (C.comp Q0 R0 R2 d2 q0)`
    by (irule fagt_A_43_c1_aux_assoc >> simp[]) >>
  `C.comp Q0 R0 R3 (C.comp R0 R1 R3 w1 d1) q0 =
   C.comp Q0 R1 R3 w1 (C.comp Q0 R0 R1 d1 q0)`
    by (irule fagt_A_43_c1_aux_assoc >> simp[]) >>
  `C.comp Q0 Q1 R3 (C.comp Q1 R1 R3 w1 q1) e1 =
   C.comp Q0 R1 R3 w1 (C.comp Q0 Q1 R1 q1 e1)`
    by (irule fagt_A_43_c1_aux_assoc >> simp[]) >>
  metis_tac[]
QED

(* aux for A.43-c1: the mediator respects the C-components *)
Theorem fagt_A_43_c1_aux_medcompat:
  !(C : ('m,'o) cat) P Q R S0 T0 U g y3 l y1 hb h1b y' ha h1a.
    is_category C /\ P IN C.obj /\ Q IN C.obj /\ R IN C.obj /\
    S0 IN C.obj /\ T0 IN C.obj /\ U IN C.obj /\
    g IN C.hom P Q /\ y3 IN C.hom Q S0 /\ l IN C.hom R S0 /\ y1 IN C.hom P R /\
    hb IN C.hom S0 T0 /\ h1b IN C.hom R T0 /\ y' IN C.hom U T0 /\
    ha IN C.hom Q U /\ h1a IN C.hom P U /\
    C.comp P Q S0 y3 g = C.comp P R S0 l y1 /\
    C.comp R S0 T0 hb l = h1b /\
    C.comp P R T0 h1b y1 = C.comp P U T0 y' h1a /\
    C.comp P Q U ha g = h1a ==>
    C.comp P Q T0 (C.comp Q S0 T0 hb y3) g = C.comp P Q T0 (C.comp Q U T0 y' ha) g
Proof
  rpt strip_tac >>
  `C.comp P Q T0 (C.comp Q S0 T0 hb y3) g = C.comp P S0 T0 hb (C.comp P Q S0 y3 g)`
    by (irule fagt_A_43_c1_aux_assoc >> simp[]) >>
  `C.comp P R T0 (C.comp R S0 T0 hb l) y1 = C.comp P S0 T0 hb (C.comp P R S0 l y1)`
    by (irule fagt_A_43_c1_aux_assoc >> simp[]) >>
  `C.comp P Q T0 (C.comp Q U T0 y' ha) g = C.comp P U T0 y' (C.comp P Q U ha g)`
    by (irule fagt_A_43_c1_aux_assoc >> simp[]) >>
  metis_tac[]
QED

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_obj:
  (a,b,p) IN (fagt_A_41 A B C Fn Gn Idx).obj <=>
    a IN A.obj /\ b IN B.obj /\
    (!i. i IN Idx ==> p i IN C.hom (Fn.fobj a) (Gn.fobj b)) /\
    (!i. i NOTIN Idx ==> p i = ARB)
Proof
  simp[fagt_A_41_def]
QED

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_hom:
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

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_comp:
  (fagt_A_41 A B C Fn Gn Idx).comp (a,b,p) (a',b',p') (a'',b'',p'')
    (fa',fb') (fa,fb) =
  (A.comp a a' a'' fa' fa, B.comp b b' b'' fb' fb)
Proof
  simp[fagt_A_41_def]
QED

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_homcases:
  M IN (fagt_A_41 A B C Fn Gn Idx).hom X Y ==> ?fa fb. M = (fa,fb)
Proof
  simp[fagt_A_41_def] >> metis_tac[]
QED

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_potype:
  !(D : ('m,'o) cat) A B Cc P f g f' g'.
    is_pushout D (A,B,Cc,P) (f,g) (f',g') ==>
    A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\ P IN D.obj /\
    f IN D.hom A B /\ g IN D.hom A Cc /\ f' IN D.hom Cc P /\ g' IN D.hom B P /\
    D.comp A Cc P f' g = D.comp A B P g' f
Proof
  rw[fagt_A_17_def]
QED

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_ftype:
  !A C Fn a a' f.
    is_functor A C Fn /\ a IN A.obj /\ a' IN A.obj /\ f IN A.hom a a' ==>
    Fn.fobj a IN C.obj /\ Fn.fobj a' IN C.obj /\
    Fn.fmor a a' f IN C.hom (Fn.fobj a) (Fn.fobj a')
Proof
  rw[fagt_A_33_def]
QED

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_fcomp:
  !A C Fn a a' a'' f g.
    is_functor A C Fn /\ a IN A.obj /\ a' IN A.obj /\ a'' IN A.obj /\
    f IN A.hom a a' /\ g IN A.hom a' a'' ==>
    Fn.fmor a a'' (A.comp a a' a'' g f) =
    C.comp (Fn.fobj a) (Fn.fobj a') (Fn.fobj a'') (Fn.fmor a' a'' g) (Fn.fmor a a' f)
Proof
  rw[fagt_A_33_def]
QED

(* aux for A.43-c1: the C-components of the pushout object, induced by the
   pushout F(a3) of the F-images *)
Definition comma_po_op_def:
  comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 ma' fa' mb' fb' p1 p2 =
    \i. if i IN Idx then
          @x. x IN C.hom (Fn.fobj a3) (Gn.fobj b3) /\
              C.comp (Fn.fobj a1) (Fn.fobj a3) (Gn.fobj b3) x (Fn.fmor a1 a3 fa') =
              C.comp (Fn.fobj a1) (Gn.fobj b1) (Gn.fobj b3) (Gn.fmor b1 b3 fb') (p1 i) /\
              C.comp (Fn.fobj a2) (Fn.fobj a3) (Gn.fobj b3) x (Fn.fmor a2 a3 ma') =
              C.comp (Fn.fobj a2) (Gn.fobj b2) (Gn.fobj b3) (Gn.fmor b2 b3 mb') (p2 i)
        else ARB
End

(* aux for A.43-c1 *)
Theorem fagt_A_43_c1_aux_opspec:
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (a0,b0,p0) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a1,b1,p1) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a2,b2,p2) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (ma,mb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a1,b1,p1) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a2,b2,p2) /\
    is_pushout A (a0,a1,a2,a3) (ma,fa) (ma',fa') /\
    is_pushout B (b0,b1,b2,b3) (mb,fb) (mb',fb') /\
    is_pushout C ((Fn.fobj a0),(Fn.fobj a1),(Fn.fobj a2),(Fn.fobj a3))
      ((Fn.fmor a0 a1 ma),(Fn.fmor a0 a2 fa)) ((Fn.fmor a2 a3 ma'),(Fn.fmor a1 a3 fa')) ==>
  !i. i IN Idx ==>
    (comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 ma' fa' mb' fb' p1 p2 i) IN C.hom (Fn.fobj a3) (Gn.fobj b3) /\
    C.comp (Fn.fobj a1) (Fn.fobj a3) (Gn.fobj b3) (comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 ma' fa' mb' fb' p1 p2 i) (Fn.fmor a1 a3 fa') =
      C.comp (Fn.fobj a1) (Gn.fobj b1) (Gn.fobj b3) (Gn.fmor b1 b3 fb') (p1 i) /\
    C.comp (Fn.fobj a2) (Fn.fobj a3) (Gn.fobj b3) (comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 ma' fa' mb' fb' p1 p2 i) (Fn.fmor a2 a3 ma') =
      C.comp (Fn.fobj a2) (Gn.fobj b2) (Gn.fobj b3) (Gn.fmor b2 b3 mb') (p2 i)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  fs[fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj] >>
  imp_res_tac fagt_A_43_c1_aux_potype >>
  `Fn.fobj a0 IN C.obj /\ Fn.fobj a1 IN C.obj /\
   Fn.fmor a0 a1 ma IN C.hom (Fn.fobj a0) (Fn.fobj a1)`
    by fs[fagt_A_33_def] >>
  `Fn.fobj a0 IN C.obj /\ Fn.fobj a2 IN C.obj /\
   Fn.fmor a0 a2 fa IN C.hom (Fn.fobj a0) (Fn.fobj a2)`
    by fs[fagt_A_33_def] >>
  `Fn.fobj a2 IN C.obj /\ Fn.fobj a3 IN C.obj /\
   Fn.fmor a2 a3 ma' IN C.hom (Fn.fobj a2) (Fn.fobj a3)`
    by fs[fagt_A_33_def] >>
  `Fn.fobj a1 IN C.obj /\ Fn.fobj a3 IN C.obj /\
   Fn.fmor a1 a3 fa' IN C.hom (Fn.fobj a1) (Fn.fobj a3)`
    by fs[fagt_A_33_def] >>
  `Gn.fobj b0 IN C.obj /\ Gn.fobj b1 IN C.obj /\
   Gn.fmor b0 b1 mb IN C.hom (Gn.fobj b0) (Gn.fobj b1)`
    by fs[fagt_A_33_def] >>
  `Gn.fobj b0 IN C.obj /\ Gn.fobj b2 IN C.obj /\
   Gn.fmor b0 b2 fb IN C.hom (Gn.fobj b0) (Gn.fobj b2)`
    by fs[fagt_A_33_def] >>
  `Gn.fobj b2 IN C.obj /\ Gn.fobj b3 IN C.obj /\
   Gn.fmor b2 b3 mb' IN C.hom (Gn.fobj b2) (Gn.fobj b3)`
    by fs[fagt_A_33_def] >>
  `Gn.fobj b1 IN C.obj /\ Gn.fobj b3 IN C.obj /\
   Gn.fmor b1 b3 fb' IN C.hom (Gn.fobj b1) (Gn.fobj b3)`
    by fs[fagt_A_33_def] >>
  `C.comp (Gn.fobj b0) (Gn.fobj b1) (Gn.fobj b3) (Gn.fmor b1 b3 fb') (Gn.fmor b0 b1 mb) =
   C.comp (Gn.fobj b0) (Gn.fobj b2) (Gn.fobj b3) (Gn.fmor b2 b3 mb') (Gn.fmor b0 b2 fb)`
    by metis_tac[fagt_A_43_c1_aux_fcomp] >>
  qspecl_then [`C`,`(Fn.fobj a0)`,`(Fn.fobj a1)`,`(Fn.fobj a2)`,`(Gn.fobj b0)`,`(Gn.fobj b1)`,`(Gn.fobj b2)`,`(Gn.fobj b3)`,`(Fn.fmor a0 a1 ma)`,`(Fn.fmor a0 a2 fa)`,`p0 i`,`p1 i`,`p2 i`,`(Gn.fmor b0 b1 mb)`,`(Gn.fmor b0 b2 fb)`,`(Gn.fmor b1 b3 fb')`,`(Gn.fmor b2 b3 mb')`]
    mp_tac fagt_A_43_c1_aux_opcompat >>
  impl_tac >- (rpt conj_tac >> fs[]) >> strip_tac >>
  qspecl_then [`C`,`(Fn.fobj a0)`,`(Fn.fobj a1)`,`(Fn.fobj a2)`,`(Fn.fobj a3)`,`(Fn.fmor a0 a1 ma)`,`(Fn.fmor a0 a2 fa)`,`(Fn.fmor a2 a3 ma')`,`(Fn.fmor a1 a3 fa')`,`(Gn.fobj b3)`,`C.comp (Fn.fobj a1) (Gn.fobj b1) (Gn.fobj b3) (Gn.fmor b1 b3 fb') (p1 i)`,`C.comp (Fn.fobj a2) (Gn.fobj b2) (Gn.fobj b3) (Gn.fmor b2 b3 mb') (p2 i)`]
    mp_tac fagt_A_43_c1_aux_med >>
  impl_tac >- (rpt conj_tac >> fs[] >> metis_tac[fagt_A_43_c1_aux_comphom]) >>
  strip_tac >>
  simp[comma_po_op_def] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for A.43-c1: general form of composition in the comma category *)
Theorem fagt_A_43_c1_aux_compg:
  (fagt_A_41 A B C Fn Gn Idx).comp X Y Z M2 M1 =
  (A.comp (FST X) (FST Y) (FST Z) (FST M2) (FST M1),
   B.comp (FST (SND X)) (FST (SND Y)) (FST (SND Z)) (SND M2) (SND M1))
Proof
  simp[fagt_A_41_def]
QED

(* aux for A.43-c1: the componentwise mediator *)
Theorem fagt_A_43_c1_aux_univ:
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (a0,b0,p0) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a1,b1,p1) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a2,b2,p2) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (ma,mb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a1,b1,p1) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a2,b2,p2) /\
    is_pushout A (a0,a1,a2,a3) (ma,fa) (ma',fa') /\
    is_pushout B (b0,b1,b2,b3) (mb,fb) (mb',fb') /\
    is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
      (Fn.fmor a0 a1 ma,Fn.fmor a0 a2 fa) (Fn.fmor a2 a3 ma',Fn.fmor a1 a3 fa') /\
    (xa,xb,px) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (ha,hb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (xa,xb,px) /\
    (ka,kb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (xa,xb,px) /\
    A.comp a0 a2 xa ka fa = A.comp a0 a1 xa ha ma /\
    B.comp b0 b2 xb kb fb = B.comp b0 b1 xb hb mb ==>
    ?ua ub. (ua,ub) IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 ma' fa' mb' fb' p1 p2) (xa,xb,px) /\
      A.comp a1 a3 xa ua fa' = ha /\ A.comp a2 a3 xa ua ma' = ka /\
      B.comp b1 b3 xb ub fb' = hb /\ B.comp b2 b3 xb ub mb' = kb
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac fagt_A_43_c1_aux_opspec >> impl_tac >- fs[] >> strip_tac >>
  qabbrev_tac `p3 = comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 ma' fa' mb' fb' p1 p2` >>
  `!i. i NOTIN Idx ==> p3 i = ARB` by simp[Abbr`p3`, comma_po_op_def] >>
  fs[fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj] >>
  imp_res_tac fagt_A_43_c1_aux_potype >>
  qspecl_then [`A`,`a0`,`a1`,`a2`,`a3`,`ma`,`fa`,`ma'`,`fa'`,`xa`,`ha`,`ka`]
    mp_tac fagt_A_43_c1_aux_med >> simp[] >>
  disch_then (qx_choose_then `ua` strip_assume_tac) >>
  qspecl_then [`B`,`b0`,`b1`,`b2`,`b3`,`mb`,`fb`,`mb'`,`fb'`,`xb`,`hb`,`kb`]
    mp_tac fagt_A_43_c1_aux_med >> simp[] >>
  disch_then (qx_choose_then `ub` strip_assume_tac) >>
  qexistsl_tac [`ua`,`ub`] >> simp[] >>
  rpt strip_tac >>
  `!x y f. x IN A.obj /\ y IN A.obj /\ f IN A.hom x y ==>
     Fn.fobj x IN C.obj /\ Fn.fobj y IN C.obj /\
     Fn.fmor x y f IN C.hom (Fn.fobj x) (Fn.fobj y)`
    by metis_tac[fagt_A_43_c1_aux_ftype] >>
  `!x y f. x IN B.obj /\ y IN B.obj /\ f IN B.hom x y ==>
     Gn.fobj x IN C.obj /\ Gn.fobj y IN C.obj /\
     Gn.fmor x y f IN C.hom (Gn.fobj x) (Gn.fobj y)`
    by metis_tac[fagt_A_43_c1_aux_ftype] >>
  `Gn.fmor b1 xb hb =
   C.comp (Gn.fobj b1) (Gn.fobj b3) (Gn.fobj xb) (Gn.fmor b3 xb ub) (Gn.fmor b1 b3 fb') /\
   Gn.fmor b2 xb kb =
   C.comp (Gn.fobj b2) (Gn.fobj b3) (Gn.fobj xb) (Gn.fmor b3 xb ub) (Gn.fmor b2 b3 mb') /\
   Fn.fmor a1 xa ha =
   C.comp (Fn.fobj a1) (Fn.fobj a3) (Fn.fobj xa) (Fn.fmor a3 xa ua) (Fn.fmor a1 a3 fa') /\
   Fn.fmor a2 xa ka =
   C.comp (Fn.fobj a2) (Fn.fobj a3) (Fn.fobj xa) (Fn.fmor a3 xa ua) (Fn.fmor a2 a3 ma')`
    by metis_tac[fagt_A_43_c1_aux_fcomp] >>
  `C.comp (Fn.fobj a1) (Fn.fobj a3) (Gn.fobj xb)
     (C.comp (Fn.fobj a3) (Gn.fobj b3) (Gn.fobj xb) (Gn.fmor b3 xb ub) (p3 i))
     (Fn.fmor a1 a3 fa') =
   C.comp (Fn.fobj a1) (Fn.fobj a3) (Gn.fobj xb)
     (C.comp (Fn.fobj a3) (Fn.fobj xa) (Gn.fobj xb) (px i) (Fn.fmor a3 xa ua))
     (Fn.fmor a1 a3 fa')`
    by (qspecl_then [`C`,`Fn.fobj a1`,`Fn.fobj a3`,`Gn.fobj b1`,`Gn.fobj b3`,
                     `Gn.fobj xb`,`Fn.fobj xa`,`Fn.fmor a1 a3 fa'`,`p3 i`,
                     `Gn.fmor b1 b3 fb'`,`p1 i`,`Gn.fmor b3 xb ub`,
                     `Gn.fmor b1 xb hb`,`px i`,`Fn.fmor a3 xa ua`,
                     `Fn.fmor a1 xa ha`] mp_tac fagt_A_43_c1_aux_medcompat >>
        impl_tac >- (rpt conj_tac >> metis_tac[fagt_A_43_c1_aux_comphom]) >>
        simp[]) >>
  `C.comp (Fn.fobj a2) (Fn.fobj a3) (Gn.fobj xb)
     (C.comp (Fn.fobj a3) (Gn.fobj b3) (Gn.fobj xb) (Gn.fmor b3 xb ub) (p3 i))
     (Fn.fmor a2 a3 ma') =
   C.comp (Fn.fobj a2) (Fn.fobj a3) (Gn.fobj xb)
     (C.comp (Fn.fobj a3) (Fn.fobj xa) (Gn.fobj xb) (px i) (Fn.fmor a3 xa ua))
     (Fn.fmor a2 a3 ma')`
    by (qspecl_then [`C`,`Fn.fobj a2`,`Fn.fobj a3`,`Gn.fobj b2`,`Gn.fobj b3`,
                     `Gn.fobj xb`,`Fn.fobj xa`,`Fn.fmor a2 a3 ma'`,`p3 i`,
                     `Gn.fmor b2 b3 mb'`,`p2 i`,`Gn.fmor b3 xb ub`,
                     `Gn.fmor b2 xb kb`,`px i`,`Fn.fmor a3 xa ua`,
                     `Fn.fmor a2 xa ka`] mp_tac fagt_A_43_c1_aux_medcompat >>
        impl_tac >- (rpt conj_tac >> metis_tac[fagt_A_43_c1_aux_comphom]) >>
        simp[]) >>
  qspecl_then [`C`,`Fn.fobj a0`,`Fn.fobj a1`,`Fn.fobj a2`,`Fn.fobj a3`,
               `Fn.fmor a0 a1 ma`,`Fn.fmor a0 a2 fa`,`Fn.fmor a2 a3 ma'`,
               `Fn.fmor a1 a3 fa'`,`Gn.fobj xb`,
               `C.comp (Fn.fobj a3) (Gn.fobj b3) (Gn.fobj xb) (Gn.fmor b3 xb ub) (p3 i)`,
               `C.comp (Fn.fobj a3) (Fn.fobj xa) (Gn.fobj xb) (px i) (Fn.fmor a3 xa ua)`]
    mp_tac fagt_A_43_c1_aux_uniq >>
  impl_tac >- (rpt conj_tac >> metis_tac[fagt_A_43_c1_aux_comphom]) >>
  simp[]
QED

(* aux for A.43-c1: the componentwise square is a pushout *)
Theorem fagt_A_43_c1_aux_po:
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (a0,b0,p0) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a1,b1,p1) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a2,b2,p2) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (ma,mb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a1,b1,p1) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a2,b2,p2) /\
    is_pushout A (a0,a1,a2,a3) (ma,fa) (ma',fa') /\
    is_pushout B (b0,b1,b2,b3) (mb,fb) (mb',fb') /\
    is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
      (Fn.fmor a0 a1 ma,Fn.fmor a0 a2 fa) (Fn.fmor a2 a3 ma',Fn.fmor a1 a3 fa') ==>
    is_pushout (fagt_A_41 A B C Fn Gn Idx)
      ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),
       (a3,b3,comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 ma' fa' mb' fb' p1 p2))
      ((ma,mb),(fa,fb)) ((ma',mb'),(fa',fb'))
Proof
  strip_tac >>
  mp_tac fagt_A_43_c1_aux_opspec >> impl_tac >- fs[] >> strip_tac >>
  qabbrev_tac `p3 = comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 ma' fa' mb' fb' p1 p2` >>
  `!i. i NOTIN Idx ==> p3 i = ARB` by simp[Abbr`p3`, comma_po_op_def] >>
  simp[Once fagt_A_17_def] >>
  fs[fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj, fagt_A_43_c1_aux_comp] >>
  imp_res_tac fagt_A_43_c1_aux_potype >> fs[] >>
  simp[pairTheory.FORALL_PROD] >>
  qx_genl_tac [`xa`,`xb`,`px`,`ha`,`hb`,`ka`,`kb`] >> strip_tac >>
  fs[fagt_A_43_c1_aux_comp, fagt_A_43_c1_aux_hom] >>
  simp[EXISTS_UNIQUE_THM, pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD,
       fagt_A_43_c1_aux_comp] >>
  conj_tac
  >- (qunabbrev_tac `p3` >> mp_tac fagt_A_43_c1_aux_univ >>
      impl_tac >- fs[fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj] >>
      simp[fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (qspecl_then [`A`,`a0`,`a1`,`a2`,`a3`,`ma`,`fa`,`ma'`,`fa'`,
                   `xa`,`p_1`,`p_1'`] mp_tac fagt_A_43_c1_aux_uniq >>
      impl_tac >- fs[fagt_A_43_c1_aux_obj, fagt_A_43_c1_aux_hom] >> simp[]) >>
  qspecl_then [`B`,`b0`,`b1`,`b2`,`b3`,`mb`,`fb`,`mb'`,`fb'`,
               `xb`,`p_2`,`p_2'`] mp_tac fagt_A_43_c1_aux_uniq >>
  impl_tac >- fs[fagt_A_43_c1_aux_obj, fagt_A_43_c1_aux_hom] >> simp[]
QED

(* Claim A.43-c1 p350 l24 | deps: Def A.41, Def A.33, Def A.17 | proof: own *)
Theorem fagt_A_43_c1:
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (!a0 a1 a2 f g.
       a0 IN A.obj /\ a1 IN A.obj /\ a2 IN A.obj /\
       f IN A.hom a0 a1 /\ g IN A.hom a0 a2 ==>
       ?a3 f' g'. is_pushout A (a0,a1,a2,a3) (f,g) (f',g')) /\
    (!b0 b1 b2 f g.
       b0 IN B.obj /\ b1 IN B.obj /\ b2 IN B.obj /\
       f IN B.hom b0 b1 /\ g IN B.hom b0 b2 ==>
       ?b3 f' g'. is_pushout B (b0,b1,b2,b3) (f,g) (f',g')) /\
    (!a0 a1 a2 a3 f g f' g'.
       is_pushout A (a0,a1,a2,a3) (f,g) (f',g') ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 f,Fn.fmor a0 a2 g)
         (Fn.fmor a2 a3 f',Fn.fmor a1 a3 g')) ==>
    !X0 X1 X2 M N.
      X0 IN (fagt_A_41 A B C Fn Gn Idx).obj /\
      X1 IN (fagt_A_41 A B C Fn Gn Idx).obj /\
      X2 IN (fagt_A_41 A B C Fn Gn Idx).obj /\
      M IN (fagt_A_41 A B C Fn Gn Idx).hom X0 X1 /\
      N IN (fagt_A_41 A B C Fn Gn Idx).hom X0 X2 ==>
      ?X3 M' N'.
        is_pushout (fagt_A_41 A B C Fn Gn Idx) (X0,X1,X2,X3) (M,N) (M',N') /\
        is_pushout A (FST X0,FST X1,FST X2,FST X3)
          (FST M,FST N) (FST M',FST N') /\
        is_pushout B (FST (SND X0),FST (SND X1),FST (SND X2),FST (SND X3))
          (SND M,SND N) (SND M',SND N')
Proof
  rpt gen_tac >> strip_tac >> simp[pairTheory.FORALL_PROD] >>
  qx_genl_tac [`a0`,`b0`,`p0`,`a1`,`b1`,`p1`,`a2`,`b2`,`p2`,
               `ma`,`mb`,`fa`,`fb`] >>
  strip_tac >>
  `ma IN A.hom a0 a1 /\ fa IN A.hom a0 a2 /\ mb IN B.hom b0 b1 /\
   fb IN B.hom b0 b2 /\ a0 IN A.obj /\ a1 IN A.obj /\ a2 IN A.obj /\
   b0 IN B.obj /\ b1 IN B.obj /\ b2 IN B.obj`
    by fs[fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj] >>
  `?a3 ma' fa'. is_pushout A (a0,a1,a2,a3) (ma,fa) (ma',fa')` by metis_tac[] >>
  `?b3 mb' fb'. is_pushout B (b0,b1,b2,b3) (mb,fb) (mb',fb')` by metis_tac[] >>
  qexistsl_tac [`(a3,b3,comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 ma' fa' mb' fb' p1 p2)`,
                `(ma',mb')`,`(fa',fb')`] >>
  simp[] >> irule fagt_A_43_c1_aux_po >> simp[]
QED
