Theory catA_37c1

Ancestors catA_4 catA_1b catA_1 pred_set

(* aux for A.37-c1: the morphism induced by a pushout (B,Cc,P) (f',g') *)
Definition po_med_def:
  po_med (D : ('o,'m) cat) (B,Cc,P) (f',g') X h k =
    @x. x IN D.hom P X /\ D.comp B P X x g' = h /\ D.comp Cc P X x f' = k
End

(* aux for A.37-c1: a family restricted to the objects of C *)
Definition on_obj_def:
  on_obj (C : ('o,'m) cat) eta = \A. if A IN C.obj then eta A else ARB
End

(* aux for A.37-c1: the functor K of chosen pointwise pushouts *)
Definition pw_po_functor_def:
  pw_po_functor (C : ('m1,'o1) cat) (D : ('m2,'o2) cat)
                (G : ('m1,'m2,'o1,'o2) functor) H Kobj gamma delta =
    <| fobj := \A. if A IN C.obj then Kobj A else ARB ;
       fmor := \A B u.
         if A IN C.obj /\ B IN C.obj /\ u IN C.hom A B then
           po_med D (H.fobj A, G.fobj A, Kobj A) (delta A, gamma A) (Kobj B)
             (D.comp (H.fobj A) (H.fobj B) (Kobj B) (gamma B) (H.fmor A B u))
             (D.comp (G.fobj A) (G.fobj B) (Kobj B) (delta B) (G.fmor A B u))
         else ARB |>
End

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_med:
  !(D : ('o,'m) cat) A B Cc P f g f' g' X h k.
    is_pushout D (A,B,Cc,P) (f,g) (f',g') /\ X IN D.obj /\
    h IN D.hom B X /\ k IN D.hom Cc X /\
    D.comp A Cc X k g = D.comp A B X h f ==>
    po_med D (B,Cc,P) (f',g') X h k IN D.hom P X /\
    D.comp B P X (po_med D (B,Cc,P) (f',g') X h k) g' = h /\
    D.comp Cc P X (po_med D (B,Cc,P) (f',g') X h k) f' = k
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_A_17_def] >>
  first_x_assum (qspecl_then [`X`,`h`,`k`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `x` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  simp[po_med_def] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_uniq:
  !(D : ('o,'m) cat) A B Cc P f g f' g' X y z.
    is_category D /\
    is_pushout D (A,B,Cc,P) (f,g) (f',g') /\ X IN D.obj /\
    y IN D.hom P X /\ z IN D.hom P X /\
    D.comp B P X y g' = D.comp B P X z g' /\
    D.comp Cc P X y f' = D.comp Cc P X z f' ==> y = z
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_A_17_def] >>
  `D.comp A Cc X (D.comp Cc P X y f') g = D.comp A B X (D.comp B P X y g') f`
    by metis_tac[fagt_2_10_def] >>
  first_x_assum (qspecl_then [`X`,`D.comp B P X y g'`,`D.comp Cc P X y f'`]
                 mp_tac) >>
  impl_tac >- metis_tac[fagt_2_10_def] >>
  simp[EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_assoc:
  !(D : ('o,'m) cat) A B Cc X f g h.
    is_category D /\ A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\ X IN D.obj /\
    f IN D.hom A B /\ g IN D.hom B Cc /\ h IN D.hom Cc X ==>
    D.comp A B X (D.comp B Cc X h g) f = D.comp A Cc X h (D.comp A B Cc g f)
Proof
  rw[fagt_2_10_def]
QED

(* aux for A.37-c1: the data of the claim *)
Definition pw_po_data_def:
  pw_po_data (C : ('m1,'o1) cat) (D : ('m2,'o2) cat)
             (F0 : ('m1,'m2,'o1,'o2) functor) G H alpha beta Kobj gamma delta <=>
    is_category C /\ is_category D /\
    is_functor C D F0 /\ is_functor C D G /\ is_functor C D H /\
    is_nat_trans C D F0 G alpha /\ is_nat_trans C D F0 H beta /\
    !A. A IN C.obj ==>
      is_pushout D (F0.fobj A, H.fobj A, G.fobj A, Kobj A)
        (beta A, alpha A) (delta A, gamma A)
End

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_typing:
  !C D F0 G H alpha beta Kobj gamma delta A B u.
    pw_po_data C D F0 G H alpha beta Kobj gamma delta /\
    A IN C.obj /\ B IN C.obj /\ u IN C.hom A B ==>
    F0.fobj A IN D.obj /\ G.fobj A IN D.obj /\ H.fobj A IN D.obj /\
    Kobj A IN D.obj /\
    alpha A IN D.hom (F0.fobj A) (G.fobj A) /\
    beta A IN D.hom (F0.fobj A) (H.fobj A) /\
    delta A IN D.hom (G.fobj A) (Kobj A) /\
    gamma A IN D.hom (H.fobj A) (Kobj A) /\
    F0.fmor A B u IN D.hom (F0.fobj A) (F0.fobj B) /\
    G.fmor A B u IN D.hom (G.fobj A) (G.fobj B) /\
    H.fmor A B u IN D.hom (H.fobj A) (H.fobj B) /\
    D.comp (F0.fobj A) (G.fobj A) (Kobj A) (delta A) (alpha A) =
    D.comp (F0.fobj A) (H.fobj A) (Kobj A) (gamma A) (beta A)
Proof
  rpt gen_tac >> strip_tac >> fs[pw_po_data_def] >>
  `is_pushout D (F0.fobj A, H.fobj A, G.fobj A, Kobj A)
     (beta A, alpha A) (delta A, gamma A)` by metis_tac[] >>
  fs[fagt_A_17_def] >> fs[fagt_A_33_def]
QED

(* aux for A.37-c1: K(u) is induced by the pushout at A *)
Theorem fagt_A_37_c1_aux_fmor:
  !C D F0 G H alpha beta Kobj gamma delta A B u.
    pw_po_data C D F0 G H alpha beta Kobj gamma delta /\
    A IN C.obj /\ B IN C.obj /\ u IN C.hom A B ==>
    let k = (pw_po_functor C D G H Kobj gamma delta).fmor A B u in
    k IN D.hom (Kobj A) (Kobj B) /\
    D.comp (H.fobj A) (Kobj A) (Kobj B) k (gamma A) =
    D.comp (H.fobj A) (H.fobj B) (Kobj B) (gamma B) (H.fmor A B u) /\
    D.comp (G.fobj A) (Kobj A) (Kobj B) k (delta A) =
    D.comp (G.fobj A) (G.fobj B) (Kobj B) (delta B) (G.fmor A B u)
Proof
  rpt gen_tac >> strip_tac >> simp[pw_po_functor_def] >>
  `C.id B IN C.hom B B` by fs[pw_po_data_def, fagt_2_10_def] >>
  drule fagt_A_37_c1_aux_typing >>
  disch_then (fn th => qspecl_then [`A`,`B`,`u`] mp_tac th >>
                       qspecl_then [`B`,`B`,`C.id B`] mp_tac th) >>
  simp[] >> rpt strip_tac >>
  `is_pushout D (F0.fobj A, H.fobj A, G.fobj A, Kobj A)
     (beta A, alpha A) (delta A, gamma A)` by fs[pw_po_data_def] >>
  `is_category D` by fs[pw_po_data_def] >>
  `D.comp (F0.fobj A) (F0.fobj B) (G.fobj B) (alpha B) (F0.fmor A B u) =
   D.comp (F0.fobj A) (G.fobj A) (G.fobj B) (G.fmor A B u) (alpha A) /\
   D.comp (F0.fobj A) (F0.fobj B) (H.fobj B) (beta B) (F0.fmor A B u) =
   D.comp (F0.fobj A) (H.fobj A) (H.fobj B) (H.fmor A B u) (beta A)`
    by fs[pw_po_data_def, fagt_A_35_def] >>
  qabbrev_tac `FA = F0.fobj A` >> qabbrev_tac `FB = F0.fobj B` >>
  qabbrev_tac `GA = G.fobj A` >> qabbrev_tac `GB = G.fobj B` >>
  qabbrev_tac `HA = H.fobj A` >> qabbrev_tac `HB = H.fobj B` >>
  qabbrev_tac `KB = Kobj B` >>
  `D.comp FA GA KB (D.comp GA GB KB (delta B) (G.fmor A B u)) (alpha A) =
   D.comp FA HA KB (D.comp HA HB KB (gamma B) (H.fmor A B u)) (beta A)`
    by (`D.comp FA GA KB (D.comp GA GB KB (delta B) (G.fmor A B u)) (alpha A) =
         D.comp FA GB KB (delta B) (D.comp FA GA GB (G.fmor A B u) (alpha A))`
          by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
        `D.comp FA HA KB (D.comp HA HB KB (gamma B) (H.fmor A B u)) (beta A) =
         D.comp FA HB KB (gamma B) (D.comp FA HA HB (H.fmor A B u) (beta A))`
          by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
        `D.comp FA GB KB (delta B) (D.comp FA FB GB (alpha B) (F0.fmor A B u)) =
         D.comp FA FB KB (D.comp FB GB KB (delta B) (alpha B)) (F0.fmor A B u)`
          by (irule (GSYM fagt_A_37_c1_aux_assoc) >> simp[]) >>
        `D.comp FA HB KB (gamma B) (D.comp FA FB HB (beta B) (F0.fmor A B u)) =
         D.comp FA FB KB (D.comp FB HB KB (gamma B) (beta B)) (F0.fmor A B u)`
          by (irule (GSYM fagt_A_37_c1_aux_assoc) >> simp[]) >>
        metis_tac[]) >>
  `D.comp GA GB KB (delta B) (G.fmor A B u) IN D.hom GA KB /\
   D.comp HA HB KB (gamma B) (H.fmor A B u) IN D.hom HA KB`
    by metis_tac[fagt_2_10_def] >>
  drule fagt_A_37_c1_aux_med >> simp[]
QED

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_comphom:
  !(D : ('o,'m) cat) A B Cc f g.
    is_category D /\ A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\
    f IN D.hom A B /\ g IN D.hom B Cc ==> D.comp A B Cc g f IN D.hom A Cc
Proof
  rw[fagt_2_10_def]
QED

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_idlr:
  !(D : ('o,'m) cat) A B f.
    is_category D /\ A IN D.obj /\ B IN D.obj /\ f IN D.hom A B ==>
    D.comp A A B f (D.id A) = f /\ D.comp A B B (D.id B) f = f /\
    D.id A IN D.hom A A
Proof
  rw[fagt_2_10_def]
QED

(* aux for A.37-c1: pasting two commutative squares *)
Theorem fagt_A_37_c1_aux_paste:
  !(D : ('o,'m) cat) X1 X2 X3 Y1 Y2 Y3 a b c p q r s.
    is_category D /\ X1 IN D.obj /\ X2 IN D.obj /\ X3 IN D.obj /\
    Y1 IN D.obj /\ Y2 IN D.obj /\ Y3 IN D.obj /\
    a IN D.hom X1 Y1 /\ b IN D.hom X2 Y2 /\ c IN D.hom X3 Y3 /\
    p IN D.hom X1 X2 /\ q IN D.hom X2 X3 /\
    r IN D.hom Y1 Y2 /\ s IN D.hom Y2 Y3 /\
    D.comp X1 Y1 Y2 r a = D.comp X1 X2 Y2 b p /\
    D.comp X2 Y2 Y3 s b = D.comp X2 X3 Y3 c q ==>
    D.comp X1 Y1 Y3 (D.comp Y1 Y2 Y3 s r) a =
    D.comp X1 X3 Y3 c (D.comp X1 X2 X3 q p)
Proof
  rpt strip_tac >>
  `D.comp X1 Y1 Y3 (D.comp Y1 Y2 Y3 s r) a =
   D.comp X1 Y2 Y3 s (D.comp X1 Y1 Y2 r a)`
    by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
  `D.comp X1 X2 Y3 (D.comp X2 Y2 Y3 s b) p =
   D.comp X1 Y2 Y3 s (D.comp X1 X2 Y2 b p)`
    by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
  `D.comp X1 X2 Y3 (D.comp X2 X3 Y3 c q) p =
   D.comp X1 X3 Y3 c (D.comp X1 X2 X3 q p)`
    by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
  metis_tac[]
QED

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_obj:
  !C D F0 G H alpha beta Kobj gamma delta A.
    pw_po_data C D F0 G H alpha beta Kobj gamma delta /\ A IN C.obj ==>
    is_category C /\ is_category D /\
    F0.fobj A IN D.obj /\ G.fobj A IN D.obj /\ H.fobj A IN D.obj /\
    Kobj A IN D.obj /\
    alpha A IN D.hom (F0.fobj A) (G.fobj A) /\
    beta A IN D.hom (F0.fobj A) (H.fobj A) /\
    delta A IN D.hom (G.fobj A) (Kobj A) /\
    gamma A IN D.hom (H.fobj A) (Kobj A) /\
    is_pushout D (F0.fobj A, H.fobj A, G.fobj A, Kobj A)
      (beta A, alpha A) (delta A, gamma A)
Proof
  rpt gen_tac >> strip_tac >> fs[pw_po_data_def] >>
  `is_pushout D (F0.fobj A, H.fobj A, G.fobj A, Kobj A)
     (beta A, alpha A) (delta A, gamma A)` by metis_tac[] >>
  fs[fagt_A_17_def]
QED

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_ffun:
  !C D (Fn : ('m1,'m2,'o1,'o2) functor) A B Cc f g.
    is_functor C D Fn /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc ==>
    Fn.fmor A Cc (C.comp A B Cc g f) =
    D.comp (Fn.fobj A) (Fn.fobj B) (Fn.fobj Cc) (Fn.fmor B Cc g) (Fn.fmor A B f) /\
    Fn.fmor A A (C.id A) = D.id (Fn.fobj A)
Proof
  rw[fagt_A_33_def]
QED

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_fobj:
  (pw_po_functor C D G H Kobj gamma delta).fobj A =
  if A IN C.obj then Kobj A else ARB
Proof
  simp[pw_po_functor_def]
QED

(* aux for A.37-c1: K preserves composition *)
Theorem fagt_A_37_c1_aux_comp:
  !C D F0 G H alpha beta Kobj gamma delta A B Cc f g.
    pw_po_data C D F0 G H alpha beta Kobj gamma delta /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc ==>
    (pw_po_functor C D G H Kobj gamma delta).fmor A Cc (C.comp A B Cc g f) =
    D.comp (Kobj A) (Kobj B) (Kobj Cc)
      ((pw_po_functor C D G H Kobj gamma delta).fmor B Cc g)
      ((pw_po_functor C D G H Kobj gamma delta).fmor A B f)
Proof
  rpt gen_tac >> strip_tac >>
  `is_category C /\ is_functor C D G /\ is_functor C D H`
    by fs[pw_po_data_def] >>
  `C.comp A B Cc g f IN C.hom A Cc`
    by (irule fagt_A_37_c1_aux_comphom >> simp[]) >>
  drule fagt_A_37_c1_aux_obj >>
  disch_then (fn th => qspec_then `A` mp_tac th >> qspec_then `B` mp_tac th >>
                       qspec_then `Cc` mp_tac th) >>
  simp[] >> rpt strip_tac >>
  drule fagt_A_37_c1_aux_typing >>
  disch_then (fn th => qspecl_then [`A`,`B`,`f`] mp_tac th >>
                       qspecl_then [`B`,`Cc`,`g`] mp_tac th) >>
  simp[] >> rpt strip_tac >>
  drule fagt_A_37_c1_aux_fmor >>
  disch_then (fn th => qspecl_then [`A`,`B`,`f`] mp_tac th >>
                       qspecl_then [`B`,`Cc`,`g`] mp_tac th >>
                       qspecl_then [`A`,`Cc`,`C.comp A B Cc g f`] mp_tac th) >>
  simp[] >> rpt strip_tac >>
  `G.fmor A Cc (C.comp A B Cc g f) =
   D.comp (G.fobj A) (G.fobj B) (G.fobj Cc) (G.fmor B Cc g) (G.fmor A B f) /\
   H.fmor A Cc (C.comp A B Cc g f) =
   D.comp (H.fobj A) (H.fobj B) (H.fobj Cc) (H.fmor B Cc g) (H.fmor A B f)`
    by metis_tac[fagt_A_37_c1_aux_ffun] >>
  qabbrev_tac `kf = (pw_po_functor C D G H Kobj gamma delta).fmor A B f` >>
  qabbrev_tac `kg = (pw_po_functor C D G H Kobj gamma delta).fmor B Cc g` >>
  qabbrev_tac `kgf = (pw_po_functor C D G H Kobj gamma delta).fmor A Cc
                       (C.comp A B Cc g f)` >>
  `D.comp (Kobj A) (Kobj B) (Kobj Cc) kg kf IN D.hom (Kobj A) (Kobj Cc)`
    by (irule fagt_A_37_c1_aux_comphom >> simp[]) >>
  `D.comp (H.fobj A) (Kobj A) (Kobj Cc)
     (D.comp (Kobj A) (Kobj B) (Kobj Cc) kg kf) (gamma A) =
   D.comp (H.fobj A) (H.fobj Cc) (Kobj Cc) (gamma Cc)
     (D.comp (H.fobj A) (H.fobj B) (H.fobj Cc) (H.fmor B Cc g) (H.fmor A B f))`
    by (qspecl_then [`D`,`H.fobj A`,`H.fobj B`,`H.fobj Cc`,`Kobj A`,`Kobj B`,
                     `Kobj Cc`,`gamma A`,`gamma B`,`gamma Cc`,`H.fmor A B f`,
                     `H.fmor B Cc g`,`kf`,`kg`] mp_tac fagt_A_37_c1_aux_paste >>
        simp[]) >>
  `D.comp (G.fobj A) (Kobj A) (Kobj Cc)
     (D.comp (Kobj A) (Kobj B) (Kobj Cc) kg kf) (delta A) =
   D.comp (G.fobj A) (G.fobj Cc) (Kobj Cc) (delta Cc)
     (D.comp (G.fobj A) (G.fobj B) (G.fobj Cc) (G.fmor B Cc g) (G.fmor A B f))`
    by (qspecl_then [`D`,`G.fobj A`,`G.fobj B`,`G.fobj Cc`,`Kobj A`,`Kobj B`,
                     `Kobj Cc`,`delta A`,`delta B`,`delta Cc`,`G.fmor A B f`,
                     `G.fmor B Cc g`,`kf`,`kg`] mp_tac fagt_A_37_c1_aux_paste >>
        simp[]) >>
  qspecl_then [`D`,`F0.fobj A`,`H.fobj A`,`G.fobj A`,`Kobj A`,`beta A`,
               `alpha A`,`delta A`,`gamma A`,`Kobj Cc`,`kgf`,
               `D.comp (Kobj A) (Kobj B) (Kobj Cc) kg kf`]
    mp_tac fagt_A_37_c1_aux_uniq >>
  simp[]
QED

(* aux for A.37-c1: K preserves identities *)
Theorem fagt_A_37_c1_aux_id:
  !C D F0 G H alpha beta Kobj gamma delta A.
    pw_po_data C D F0 G H alpha beta Kobj gamma delta /\ A IN C.obj ==>
    (pw_po_functor C D G H Kobj gamma delta).fmor A A (C.id A) =
    D.id (Kobj A)
Proof
  rpt gen_tac >> strip_tac >>
  `is_category C /\ is_functor C D G /\ is_functor C D H`
    by fs[pw_po_data_def] >>
  `C.id A IN C.hom A A` by fs[fagt_2_10_def] >>
  drule_all fagt_A_37_c1_aux_obj >> strip_tac >>
  drule fagt_A_37_c1_aux_fmor >>
  disch_then (qspecl_then [`A`,`A`,`C.id A`] mp_tac) >>
  simp[] >> strip_tac >>
  `G.fmor A A (C.id A) = D.id (G.fobj A) /\
   H.fmor A A (C.id A) = D.id (H.fobj A)`
    by metis_tac[fagt_A_37_c1_aux_ffun] >>
  fs[] >>
  qabbrev_tac `ki = (pw_po_functor C D G H Kobj gamma delta).fmor A A (C.id A)` >>
  `D.comp (H.fobj A) (H.fobj A) (Kobj A) (gamma A) (D.id (H.fobj A)) = gamma A /\
   D.comp (H.fobj A) (Kobj A) (Kobj A) (D.id (Kobj A)) (gamma A) = gamma A /\
   D.comp (G.fobj A) (G.fobj A) (Kobj A) (delta A) (D.id (G.fobj A)) = delta A /\
   D.comp (G.fobj A) (Kobj A) (Kobj A) (D.id (Kobj A)) (delta A) = delta A /\
   D.id (Kobj A) IN D.hom (Kobj A) (Kobj A)`
    by metis_tac[fagt_A_37_c1_aux_idlr] >>
  qspecl_then [`D`,`F0.fobj A`,`H.fobj A`,`G.fobj A`,`Kobj A`,`beta A`,
               `alpha A`,`delta A`,`gamma A`,`Kobj A`,`ki`,`D.id (Kobj A)`]
    mp_tac fagt_A_37_c1_aux_uniq >>
  simp[]
QED

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_isfun:
  !C D F0 G H alpha beta Kobj gamma delta.
    pw_po_data C D F0 G H alpha beta Kobj gamma delta ==>
    is_functor C D (pw_po_functor C D G H Kobj gamma delta)
Proof
  rpt gen_tac >> strip_tac >>
  simp[fagt_A_33_def, fagt_A_37_c1_aux_fobj] >> rpt conj_tac >>
  rpt strip_tac >> fs[]
  >- metis_tac[fagt_A_37_c1_aux_obj]
  >- (drule_all fagt_A_37_c1_aux_fmor >> simp[])
  >- simp[pw_po_functor_def]
  >- simp[pw_po_functor_def]
  >- simp[pw_po_functor_def]
  >- metis_tac[fagt_A_37_c1_aux_comp]
  >> metis_tac[fagt_A_37_c1_aux_id]
QED

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_nat:
  !C D F0 G H alpha beta Kobj gamma delta.
    pw_po_data C D F0 G H alpha beta Kobj gamma delta ==>
    is_nat_trans C D H (pw_po_functor C D G H Kobj gamma delta)
      (on_obj C gamma) /\
    is_nat_trans C D G (pw_po_functor C D G H Kobj gamma delta)
      (on_obj C delta)
Proof
  rpt gen_tac >> strip_tac >>
  simp[fagt_A_35_def, fagt_A_37_c1_aux_fobj, on_obj_def] >>
  rpt strip_tac >> fs[] >>
  FIRST [drule_all fagt_A_37_c1_aux_fmor >> simp[] >> NO_TAC,
         metis_tac[fagt_A_37_c1_aux_obj]]
QED

(* aux for A.37-c1: the mediating transformation, pointwise *)
Definition pw_po_med_def:
  pw_po_med (C : ('m1,'o1) cat) (D : ('m2,'o2) cat)
            (G : ('m1,'m2,'o1,'o2) functor) H Kobj gamma delta
            (X : ('m1,'m2,'o1,'o2) functor) h k =
    \A. if A IN C.obj then
          po_med D (H.fobj A, G.fobj A, Kobj A) (delta A, gamma A)
            (X.fobj A) (h A) (k A)
        else ARB
End

(* aux for A.37-c1 *)
Theorem fagt_A_37_c1_aux_natarb:
  !C D F1 F2 e A. is_nat_trans C D F1 F2 e /\ A NOTIN C.obj ==> e A = ARB
Proof
  rw[fagt_A_35_def]
QED

(* aux for A.37-c1: one side of the naturality square of the mediator *)
Theorem fagt_A_37_c1_aux_natside:
  !(D : ('o,'m) cat) HA HB KA KB XA XB gA gB Hu Ku xA xB Xu hA hB.
    is_category D /\ HA IN D.obj /\ HB IN D.obj /\ KA IN D.obj /\
    KB IN D.obj /\ XA IN D.obj /\ XB IN D.obj /\
    gA IN D.hom HA KA /\ gB IN D.hom HB KB /\ Hu IN D.hom HA HB /\
    Ku IN D.hom KA KB /\ xA IN D.hom KA XA /\ xB IN D.hom KB XB /\
    Xu IN D.hom XA XB /\ hA IN D.hom HA XA /\ hB IN D.hom HB XB /\
    D.comp HA KA KB Ku gA = D.comp HA HB KB gB Hu /\
    D.comp HB KB XB xB gB = hB /\ D.comp HA KA XA xA gA = hA /\
    D.comp HA HB XB hB Hu = D.comp HA XA XB Xu hA ==>
    D.comp HA KA XB (D.comp KA KB XB xB Ku) gA =
    D.comp HA KA XB (D.comp KA XA XB Xu xA) gA
Proof
  rpt strip_tac >>
  `D.comp HA KA XB (D.comp KA KB XB xB Ku) gA =
   D.comp HA KB XB xB (D.comp HA KA KB Ku gA)`
    by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
  `D.comp HA HB XB (D.comp HB KB XB xB gB) Hu =
   D.comp HA KB XB xB (D.comp HA HB KB gB Hu)`
    by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
  `D.comp HA KA XB (D.comp KA XA XB Xu xA) gA =
   D.comp HA XA XB Xu (D.comp HA KA XA xA gA)`
    by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
  metis_tac[]
QED

(* aux for A.37-c1: the mediator is natural and splits the cocone *)
Theorem fagt_A_37_c1_aux_univ:
  !C D F0 G H alpha beta Kobj gamma delta X h k.
    pw_po_data C D F0 G H alpha beta Kobj gamma delta /\
    is_functor C D X /\ is_nat_trans C D H X h /\ is_nat_trans C D G X k /\
    (!A. A IN C.obj ==>
       D.comp (F0.fobj A) (G.fobj A) (X.fobj A) (k A) (alpha A) =
       D.comp (F0.fobj A) (H.fobj A) (X.fobj A) (h A) (beta A)) ==>
    is_nat_trans C D (pw_po_functor C D G H Kobj gamma delta) X
      (pw_po_med C D G H Kobj gamma delta X h k) /\
    !A. A IN C.obj ==>
      D.comp (H.fobj A) (Kobj A) (X.fobj A)
        (pw_po_med C D G H Kobj gamma delta X h k A) (gamma A) = h A /\
      D.comp (G.fobj A) (Kobj A) (X.fobj A)
        (pw_po_med C D G H Kobj gamma delta X h k A) (delta A) = k A
Proof
  rpt gen_tac >> strip_tac >>
  `!A. A IN C.obj ==>
     pw_po_med C D G H Kobj gamma delta X h k A IN
       D.hom (Kobj A) (X.fobj A) /\
     D.comp (H.fobj A) (Kobj A) (X.fobj A)
       (pw_po_med C D G H Kobj gamma delta X h k A) (gamma A) = h A /\
     D.comp (G.fobj A) (Kobj A) (X.fobj A)
       (pw_po_med C D G H Kobj gamma delta X h k A) (delta A) = k A`
    by (rpt gen_tac >> strip_tac >> simp[pw_po_med_def] >>
        drule_all fagt_A_37_c1_aux_obj >> strip_tac >>
        irule fagt_A_37_c1_aux_med >> fs[fagt_A_35_def, fagt_A_33_def] >>
        metis_tac[]) >>
  simp[] >>
  simp[fagt_A_35_def, fagt_A_37_c1_aux_fobj] >>
  rpt conj_tac
  >- simp[pw_po_med_def]
  >> rpt strip_tac >> simp[] >>
  qabbrev_tac `m = pw_po_med C D G H Kobj gamma delta X h k` >>
  drule fagt_A_37_c1_aux_obj >>
  disch_then (fn th => qspec_then `A` mp_tac th >> qspec_then `B` mp_tac th) >>
  simp[] >> rpt strip_tac >>
  drule_all fagt_A_37_c1_aux_fmor >> simp[] >> strip_tac >>
  qabbrev_tac `Ku = (pw_po_functor C D G H Kobj gamma delta).fmor A B f` >>
  `X.fobj A IN D.obj /\ X.fobj B IN D.obj /\
   X.fmor A B f IN D.hom (X.fobj A) (X.fobj B) /\
   G.fmor A B f IN D.hom (G.fobj A) (G.fobj B) /\
   H.fmor A B f IN D.hom (H.fobj A) (H.fobj B)`
    by fs[pw_po_data_def, fagt_A_33_def] >>
  `h A IN D.hom (H.fobj A) (X.fobj A) /\ h B IN D.hom (H.fobj B) (X.fobj B) /\
   k A IN D.hom (G.fobj A) (X.fobj A) /\ k B IN D.hom (G.fobj B) (X.fobj B) /\
   D.comp (H.fobj A) (H.fobj B) (X.fobj B) (h B) (H.fmor A B f) =
   D.comp (H.fobj A) (X.fobj A) (X.fobj B) (X.fmor A B f) (h A) /\
   D.comp (G.fobj A) (G.fobj B) (X.fobj B) (k B) (G.fmor A B f) =
   D.comp (G.fobj A) (X.fobj A) (X.fobj B) (X.fmor A B f) (k A)`
    by fs[fagt_A_35_def] >>
  `m A IN D.hom (Kobj A) (X.fobj A) /\ m B IN D.hom (Kobj B) (X.fobj B)`
    by metis_tac[] >>
  qspecl_then [`D`,`F0.fobj A`,`H.fobj A`,`G.fobj A`,`Kobj A`,`beta A`,
               `alpha A`,`delta A`,`gamma A`,`X.fobj B`,
               `D.comp (Kobj A) (Kobj B) (X.fobj B) (m B) Ku`,
               `D.comp (Kobj A) (X.fobj A) (X.fobj B) (X.fmor A B f) (m A)`]
    mp_tac fagt_A_37_c1_aux_uniq >>
  simp[fagt_A_37_c1_aux_comphom] >> disch_then irule >> conj_tac
  >- (qspecl_then [`D`,`G.fobj A`,`G.fobj B`,`Kobj A`,`Kobj B`,
                    `X.fobj A`,`X.fobj B`,`delta A`,`delta B`,`G.fmor A B f`,`Ku`,
                    `m A`,`m B`,`X.fmor A B f`,`k A`,`k B`]
        mp_tac fagt_A_37_c1_aux_natside >>
      impl_tac >- (simp[] >> metis_tac[]) >> simp[])
  >> (qspecl_then [`D`,`H.fobj A`,`H.fobj B`,`Kobj A`,`Kobj B`,
                    `X.fobj A`,`X.fobj B`,`gamma A`,`gamma B`,`H.fmor A B f`,`Ku`,
                    `m A`,`m B`,`X.fmor A B f`,`h A`,`h B`]
        mp_tac fagt_A_37_c1_aux_natside >>
      impl_tac >- (simp[] >> metis_tac[]) >> simp[])
QED

(* aux for A.37-c1: (K, gamma, delta) is a pushout in [C,D] *)
Theorem fagt_A_37_c1_aux_po:
  !C D F0 G H alpha beta Kobj gamma delta.
    pw_po_data C D F0 G H alpha beta Kobj gamma delta ==>
    is_pushout (functor_cat C D)
      (F0, H, G, pw_po_functor C D G H Kobj gamma delta) (beta, alpha)
      (on_obj C delta, on_obj C gamma)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_A_37_c1_aux_isfun >> drule fagt_A_37_c1_aux_nat >>
  rpt strip_tac >>
  `is_functor C D F0 /\ is_functor C D G /\ is_functor C D H /\
   is_nat_trans C D F0 G alpha /\ is_nat_trans C D F0 H beta`
    by fs[pw_po_data_def] >>
  simp[fagt_A_17_def, fagt_A_36_def, IN_DEF] >>
  `!A. A IN C.obj ==>
     (pw_po_functor C D G H Kobj gamma delta).fobj A = Kobj A`
    by simp[fagt_A_37_c1_aux_fobj] >>
  conj_tac
  >- (simp[FUN_EQ_THM, on_obj_def] >> rw[] >>
      drule fagt_A_37_c1_aux_obj >> disch_then (qspec_then `A` mp_tac) >>
      fs[IN_DEF, fagt_A_17_def]) >>
  rpt strip_tac >>
  `!A. A IN C.obj ==>
     D.comp (F0.fobj A) (G.fobj A) (X.fobj A) (k A) (alpha A) =
     D.comp (F0.fobj A) (H.fobj A) (X.fobj A) (h A) (beta A)`
    by (rpt strip_tac >> fs[FUN_EQ_THM] >>
        first_x_assum (qspec_then `A` mp_tac) >> fs[IN_DEF]) >>
  `is_functor C D X` by fs[IN_DEF] >>
  `is_nat_trans C D H X h /\ is_nat_trans C D G X k` by fs[IN_DEF] >>
  drule_all fagt_A_37_c1_aux_univ >> strip_tac >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `pw_po_med C D G H Kobj gamma delta X h k` >>
      fs[IN_DEF] >> simp[FUN_EQ_THM, on_obj_def] >> rw[] >>
      fs[IN_DEF] >> metis_tac[fagt_A_37_c1_aux_natarb, IN_DEF]) >>
  rpt strip_tac >> fs[IN_DEF] >> simp[FUN_EQ_THM] >> qx_gen_tac `A` >>
  reverse (Cases_on `A IN C.obj`)
  >- metis_tac[fagt_A_37_c1_aux_natarb, IN_DEF] >>
  drule_all fagt_A_37_c1_aux_obj >> strip_tac >>
  `X.fobj A IN D.obj` by fs[fagt_A_33_def] >>
  `x A IN D.hom (Kobj A) (X.fobj A) /\ x' A IN D.hom (Kobj A) (X.fobj A)`
    by (fs[fagt_A_35_def] >> metis_tac[IN_DEF]) >>
  qspecl_then [`D`,`F0.fobj A`,`H.fobj A`,`G.fobj A`,`Kobj A`,`beta A`,
               `alpha A`,`delta A`,`gamma A`,`X.fobj A`,`x A`,`x' A`]
    mp_tac fagt_A_37_c1_aux_uniq >>
  simp[] >> disch_then irule >>
  qpat_x_assum `_ = h` (mp_tac o GSYM) >>
  qpat_x_assum `_ = k` (mp_tac o GSYM) >>
  qpat_x_assum `_ = h` (mp_tac o GSYM) >>
  qpat_x_assum `_ = k` (mp_tac o GSYM) >>
  simp[FUN_EQ_THM, on_obj_def] >> rpt strip_tac >>
  rpt (first_x_assum (qspec_then `A` mp_tac)) >> fs[IN_DEF]
QED

(* Claim A.37-c1 p345 l24 | deps: Def A.36, Def A.35, Def A.33, Def A.17, A.8-u1 | proof: book *)
Theorem fagt_A_37_c1:
  (!(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) F0 G H alpha beta.
     is_category C /\ is_category D /\
     (!A B Cc f g. A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\
        f IN D.hom A B /\ g IN D.hom A Cc ==>
        ?P f' g'. is_pushout D (A,B,Cc,P) (f,g) (f',g')) /\
     is_functor C D F0 /\ is_functor C D G /\ is_functor C D H /\
     is_nat_trans C D F0 G alpha /\ is_nat_trans C D F0 H beta ==>
     ?Kobj gamma delta.
       !A. A IN C.obj ==>
         is_pushout D (F0.fobj A, H.fobj A, G.fobj A, Kobj A)
           (beta A, alpha A) (delta A, gamma A)) /\
  (!(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) F0 G H alpha beta Kobj gamma delta.
     is_category C /\ is_category D /\
     is_functor C D F0 /\ is_functor C D G /\ is_functor C D H /\
     is_nat_trans C D F0 G alpha /\ is_nat_trans C D F0 H beta /\
     (!A. A IN C.obj ==>
        is_pushout D (F0.fobj A, H.fobj A, G.fobj A, Kobj A)
          (beta A, alpha A) (delta A, gamma A)) ==>
     let K = pw_po_functor C D G H Kobj gamma delta in
     is_functor C D K /\
     is_nat_trans C D H K (on_obj C gamma) /\
     is_nat_trans C D G K (on_obj C delta) /\
     is_pushout (functor_cat C D) (F0, H, G, K) (beta, alpha)
       (on_obj C delta, on_obj C gamma))
Proof
  conj_tac
  >- (rpt strip_tac >>
      `!A. ?P d g'. A IN C.obj ==>
         is_pushout D (F0.fobj A, H.fobj A, G.fobj A, P)
           (beta A, alpha A) (d, g')`
        by (rpt strip_tac >> Cases_on `A IN C.obj` >> simp[] >>
            first_x_assum irule >> fs[fagt_A_35_def, fagt_A_33_def]) >>
      fs[SKOLEM_THM] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `pw_po_data C D F0 G H alpha beta Kobj gamma delta`
    by simp[pw_po_data_def] >>
  simp[] >>
  metis_tac[fagt_A_37_c1_aux_isfun, fagt_A_37_c1_aux_nat, fagt_A_37_c1_aux_po]
QED
