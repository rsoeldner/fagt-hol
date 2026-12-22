Theory catA_37c2

Ancestors catA_37c1 catA_4 catA_1b catA_1 pred_set

(* aux for A.37-c2: the morphism induced by a pullback (P,Q,R) (f',g') *)
Definition pb_med_def:
  pb_med (D : ('o,'m) cat) (P,Q,R) (f',g') X h k =
    @x. x IN D.hom X P /\ D.comp X P Q f' x = h /\ D.comp X P R g' x = k
End

(* aux for A.37-c2: the functor K of chosen pointwise pullbacks *)
Definition pw_pb_functor_def:
  pw_pb_functor (C : ('m1,'o1) cat) (D : ('m2,'o2) cat)
                (G : ('m1,'m2,'o1,'o2) functor) H Kobj gamma delta =
    <| fobj := \A. if A IN C.obj then Kobj A else ARB ;
       fmor := \A B u.
         if A IN C.obj /\ B IN C.obj /\ u IN C.hom A B then
           pb_med D (Kobj B, H.fobj B, G.fobj B) (delta B, gamma B) (Kobj A)
             (D.comp (Kobj A) (H.fobj A) (H.fobj B) (H.fmor A B u) (delta A))
             (D.comp (Kobj A) (G.fobj A) (G.fobj B) (G.fmor A B u) (gamma A))
         else ARB |>
End

(* aux for A.37-c2 *)
Theorem fagt_A_37_c2_aux_med:
  !(D : ('o,'m) cat) P Q R S0 f g f' g' X h k.
    is_pullback D (P,Q,R,S0) (f,g) (f',g') /\ X IN D.obj /\
    h IN D.hom X Q /\ k IN D.hom X R /\
    D.comp X R S0 f k = D.comp X Q S0 g h ==>
    pb_med D (P,Q,R) (f',g') X h k IN D.hom X P /\
    D.comp X P Q f' (pb_med D (P,Q,R) (f',g') X h k) = h /\
    D.comp X P R g' (pb_med D (P,Q,R) (f',g') X h k) = k
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_A_22_def] >>
  first_x_assum (qspecl_then [`X`,`h`,`k`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `x` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  simp[pb_med_def] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for A.37-c2 *)
Theorem fagt_A_37_c2_aux_uniq:
  !(D : ('o,'m) cat) P Q R S0 f g f' g' X y z.
    is_category D /\
    is_pullback D (P,Q,R,S0) (f,g) (f',g') /\ X IN D.obj /\
    y IN D.hom X P /\ z IN D.hom X P /\
    D.comp X P Q f' y = D.comp X P Q f' z /\
    D.comp X P R g' y = D.comp X P R g' z ==> y = z
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_A_22_def] >>
  `D.comp X R S0 f (D.comp X P R g' y) = D.comp X Q S0 g (D.comp X P Q f' y)`
    by metis_tac[fagt_A_37_c1_aux_assoc] >>
  first_x_assum (qspecl_then [`X`,`D.comp X P Q f' y`,`D.comp X P R g' y`]
                 mp_tac) >>
  impl_tac >- metis_tac[fagt_A_37_c1_aux_comphom] >>
  simp[EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for A.37-c2: the data of the claim *)
Definition pw_pb_data_def:
  pw_pb_data (C : ('m1,'o1) cat) (D : ('m2,'o2) cat)
             (F0 : ('m1,'m2,'o1,'o2) functor) G H alpha beta Kobj gamma delta <=>
    is_category C /\ is_category D /\
    is_functor C D F0 /\ is_functor C D G /\ is_functor C D H /\
    is_nat_trans C D G F0 alpha /\ is_nat_trans C D H F0 beta /\
    !A. A IN C.obj ==>
      is_pullback D (Kobj A, H.fobj A, G.fobj A, F0.fobj A)
        (alpha A, beta A) (delta A, gamma A)
End

(* aux for A.37-c2 *)
Theorem fagt_A_37_c2_aux_typing:
  !C D F0 G H alpha beta Kobj gamma delta A B u.
    pw_pb_data C D F0 G H alpha beta Kobj gamma delta /\
    A IN C.obj /\ B IN C.obj /\ u IN C.hom A B ==>
    F0.fobj A IN D.obj /\ G.fobj A IN D.obj /\ H.fobj A IN D.obj /\
    Kobj A IN D.obj /\
    alpha A IN D.hom (G.fobj A) (F0.fobj A) /\
    beta A IN D.hom (H.fobj A) (F0.fobj A) /\
    delta A IN D.hom (Kobj A) (H.fobj A) /\
    gamma A IN D.hom (Kobj A) (G.fobj A) /\
    F0.fmor A B u IN D.hom (F0.fobj A) (F0.fobj B) /\
    G.fmor A B u IN D.hom (G.fobj A) (G.fobj B) /\
    H.fmor A B u IN D.hom (H.fobj A) (H.fobj B) /\
    D.comp (Kobj A) (H.fobj A) (F0.fobj A) (beta A) (delta A) =
    D.comp (Kobj A) (G.fobj A) (F0.fobj A) (alpha A) (gamma A)
Proof
  rpt gen_tac >> strip_tac >> fs[pw_pb_data_def] >>
  `is_pullback D (Kobj A, H.fobj A, G.fobj A, F0.fobj A)
     (alpha A, beta A) (delta A, gamma A)` by metis_tac[] >>
  fs[fagt_A_22_def] >> fs[fagt_A_33_def]
QED

(* aux for A.37-c2: K(u) is induced by the pullback at B *)
Theorem fagt_A_37_c2_aux_fmor:
  !C D F0 G H alpha beta Kobj gamma delta A B u.
    pw_pb_data C D F0 G H alpha beta Kobj gamma delta /\
    A IN C.obj /\ B IN C.obj /\ u IN C.hom A B ==>
    let k = (pw_pb_functor C D G H Kobj gamma delta).fmor A B u in
    k IN D.hom (Kobj A) (Kobj B) /\
    D.comp (Kobj A) (Kobj B) (H.fobj B) (delta B) k =
    D.comp (Kobj A) (H.fobj A) (H.fobj B) (H.fmor A B u) (delta A) /\
    D.comp (Kobj A) (Kobj B) (G.fobj B) (gamma B) k =
    D.comp (Kobj A) (G.fobj A) (G.fobj B) (G.fmor A B u) (gamma A)
Proof
  rpt gen_tac >> strip_tac >> simp[pw_pb_functor_def] >>
  `C.id B IN C.hom B B` by fs[pw_pb_data_def, fagt_2_10_def] >>
  drule fagt_A_37_c2_aux_typing >>
  disch_then (fn th => qspecl_then [`A`,`B`,`u`] mp_tac th >>
                       qspecl_then [`B`,`B`,`C.id B`] mp_tac th) >>
  simp[] >> rpt strip_tac >>
  `is_pullback D (Kobj B, H.fobj B, G.fobj B, F0.fobj B)
     (alpha B, beta B) (delta B, gamma B)` by fs[pw_pb_data_def] >>
  `is_category D` by fs[pw_pb_data_def] >>
  `D.comp (G.fobj A) (G.fobj B) (F0.fobj B) (alpha B) (G.fmor A B u) =
   D.comp (G.fobj A) (F0.fobj A) (F0.fobj B) (F0.fmor A B u) (alpha A) /\
   D.comp (H.fobj A) (H.fobj B) (F0.fobj B) (beta B) (H.fmor A B u) =
   D.comp (H.fobj A) (F0.fobj A) (F0.fobj B) (F0.fmor A B u) (beta A)`
    by fs[pw_pb_data_def, fagt_A_35_def] >>
  qabbrev_tac `FA = F0.fobj A` >> qabbrev_tac `FB = F0.fobj B` >>
  qabbrev_tac `GA = G.fobj A` >> qabbrev_tac `GB = G.fobj B` >>
  qabbrev_tac `HA = H.fobj A` >> qabbrev_tac `HB = H.fobj B` >>
  qabbrev_tac `KA = Kobj A` >>
  `D.comp KA GB FB (alpha B) (D.comp KA GA GB (G.fmor A B u) (gamma A)) =
   D.comp KA HB FB (beta B) (D.comp KA HA HB (H.fmor A B u) (delta A))`
    by (`D.comp KA GA FB (D.comp GA GB FB (alpha B) (G.fmor A B u)) (gamma A) =
         D.comp KA GB FB (alpha B) (D.comp KA GA GB (G.fmor A B u) (gamma A))`
          by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
        `D.comp KA HA FB (D.comp HA HB FB (beta B) (H.fmor A B u)) (delta A) =
         D.comp KA HB FB (beta B) (D.comp KA HA HB (H.fmor A B u) (delta A))`
          by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
        `D.comp KA GA FB (D.comp GA FA FB (F0.fmor A B u) (alpha A)) (gamma A) =
         D.comp KA FA FB (F0.fmor A B u) (D.comp KA GA FA (alpha A) (gamma A))`
          by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
        `D.comp KA HA FB (D.comp HA FA FB (F0.fmor A B u) (beta A)) (delta A) =
         D.comp KA FA FB (F0.fmor A B u) (D.comp KA HA FA (beta A) (delta A))`
          by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
        metis_tac[]) >>
  `D.comp KA GA GB (G.fmor A B u) (gamma A) IN D.hom KA GB /\
   D.comp KA HA HB (H.fmor A B u) (delta A) IN D.hom KA HB`
    by metis_tac[fagt_2_10_def] >>
  drule fagt_A_37_c2_aux_med >> simp[]
QED

(* aux for A.37-c2 *)
Theorem fagt_A_37_c2_aux_obj:
  !C D F0 G H alpha beta Kobj gamma delta A.
    pw_pb_data C D F0 G H alpha beta Kobj gamma delta /\ A IN C.obj ==>
    is_category C /\ is_category D /\
    F0.fobj A IN D.obj /\ G.fobj A IN D.obj /\ H.fobj A IN D.obj /\
    Kobj A IN D.obj /\
    alpha A IN D.hom (G.fobj A) (F0.fobj A) /\
    beta A IN D.hom (H.fobj A) (F0.fobj A) /\
    delta A IN D.hom (Kobj A) (H.fobj A) /\
    gamma A IN D.hom (Kobj A) (G.fobj A) /\
    is_pullback D (Kobj A, H.fobj A, G.fobj A, F0.fobj A)
      (alpha A, beta A) (delta A, gamma A)
Proof
  rpt gen_tac >> strip_tac >> fs[pw_pb_data_def] >>
  `is_pullback D (Kobj A, H.fobj A, G.fobj A, F0.fobj A)
     (alpha A, beta A) (delta A, gamma A)` by metis_tac[] >>
  fs[fagt_A_22_def]
QED

(* aux for A.37-c2 *)
Theorem fagt_A_37_c2_aux_fobj:
  (pw_pb_functor C D G H Kobj gamma delta).fobj A =
  if A IN C.obj then Kobj A else ARB
Proof
  simp[pw_pb_functor_def]
QED

(* aux for A.37-c2: K preserves composition *)
Theorem fagt_A_37_c2_aux_comp:
  !C D F0 G H alpha beta Kobj gamma delta A B Cc f g.
    pw_pb_data C D F0 G H alpha beta Kobj gamma delta /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc ==>
    (pw_pb_functor C D G H Kobj gamma delta).fmor A Cc (C.comp A B Cc g f) =
    D.comp (Kobj A) (Kobj B) (Kobj Cc)
      ((pw_pb_functor C D G H Kobj gamma delta).fmor B Cc g)
      ((pw_pb_functor C D G H Kobj gamma delta).fmor A B f)
Proof
  rpt gen_tac >> strip_tac >>
  `is_category C /\ is_functor C D G /\ is_functor C D H`
    by fs[pw_pb_data_def] >>
  `C.comp A B Cc g f IN C.hom A Cc`
    by (irule fagt_A_37_c1_aux_comphom >> simp[]) >>
  drule fagt_A_37_c2_aux_obj >>
  disch_then (fn th => qspec_then `A` mp_tac th >> qspec_then `B` mp_tac th >>
                       qspec_then `Cc` mp_tac th) >>
  simp[] >> rpt strip_tac >>
  drule fagt_A_37_c2_aux_typing >>
  disch_then (fn th => qspecl_then [`A`,`B`,`f`] mp_tac th >>
                       qspecl_then [`B`,`Cc`,`g`] mp_tac th) >>
  simp[] >> rpt strip_tac >>
  drule fagt_A_37_c2_aux_fmor >>
  disch_then (fn th => qspecl_then [`A`,`B`,`f`] mp_tac th >>
                       qspecl_then [`B`,`Cc`,`g`] mp_tac th >>
                       qspecl_then [`A`,`Cc`,`C.comp A B Cc g f`] mp_tac th) >>
  simp[] >> rpt strip_tac >>
  `G.fmor A Cc (C.comp A B Cc g f) =
   D.comp (G.fobj A) (G.fobj B) (G.fobj Cc) (G.fmor B Cc g) (G.fmor A B f) /\
   H.fmor A Cc (C.comp A B Cc g f) =
   D.comp (H.fobj A) (H.fobj B) (H.fobj Cc) (H.fmor B Cc g) (H.fmor A B f)`
    by metis_tac[fagt_A_37_c1_aux_ffun] >>
  qabbrev_tac `kf = (pw_pb_functor C D G H Kobj gamma delta).fmor A B f` >>
  qabbrev_tac `kg = (pw_pb_functor C D G H Kobj gamma delta).fmor B Cc g` >>
  qabbrev_tac `kgf = (pw_pb_functor C D G H Kobj gamma delta).fmor A Cc
                       (C.comp A B Cc g f)` >>
  `D.comp (Kobj A) (Kobj B) (Kobj Cc) kg kf IN D.hom (Kobj A) (Kobj Cc)`
    by (irule fagt_A_37_c1_aux_comphom >> simp[]) >>
  `D.comp (Kobj A) (H.fobj A) (H.fobj Cc)
     (D.comp (H.fobj A) (H.fobj B) (H.fobj Cc) (H.fmor B Cc g) (H.fmor A B f))
     (delta A) =
   D.comp (Kobj A) (Kobj Cc) (H.fobj Cc) (delta Cc)
     (D.comp (Kobj A) (Kobj B) (Kobj Cc) kg kf)`
    by (qspecl_then [`D`,`Kobj A`,`Kobj B`,`Kobj Cc`,`H.fobj A`,`H.fobj B`,
                     `H.fobj Cc`,`delta A`,`delta B`,`delta Cc`,`kf`,`kg`,
                     `H.fmor A B f`,`H.fmor B Cc g`]
          mp_tac fagt_A_37_c1_aux_paste >>
        simp[]) >>
  `D.comp (Kobj A) (G.fobj A) (G.fobj Cc)
     (D.comp (G.fobj A) (G.fobj B) (G.fobj Cc) (G.fmor B Cc g) (G.fmor A B f))
     (gamma A) =
   D.comp (Kobj A) (Kobj Cc) (G.fobj Cc) (gamma Cc)
     (D.comp (Kobj A) (Kobj B) (Kobj Cc) kg kf)`
    by (qspecl_then [`D`,`Kobj A`,`Kobj B`,`Kobj Cc`,`G.fobj A`,`G.fobj B`,
                     `G.fobj Cc`,`gamma A`,`gamma B`,`gamma Cc`,`kf`,`kg`,
                     `G.fmor A B f`,`G.fmor B Cc g`]
          mp_tac fagt_A_37_c1_aux_paste >>
        simp[]) >>
  qspecl_then [`D`,`Kobj Cc`,`H.fobj Cc`,`G.fobj Cc`,`F0.fobj Cc`,`alpha Cc`,
               `beta Cc`,`delta Cc`,`gamma Cc`,`Kobj A`,`kgf`,
               `D.comp (Kobj A) (Kobj B) (Kobj Cc) kg kf`]
    mp_tac fagt_A_37_c2_aux_uniq >>
  simp[]
QED

(* aux for A.37-c2: K preserves identities *)
Theorem fagt_A_37_c2_aux_id:
  !C D F0 G H alpha beta Kobj gamma delta A.
    pw_pb_data C D F0 G H alpha beta Kobj gamma delta /\ A IN C.obj ==>
    (pw_pb_functor C D G H Kobj gamma delta).fmor A A (C.id A) =
    D.id (Kobj A)
Proof
  rpt gen_tac >> strip_tac >>
  `is_category C /\ is_functor C D G /\ is_functor C D H`
    by fs[pw_pb_data_def] >>
  `C.id A IN C.hom A A` by fs[fagt_2_10_def] >>
  drule_all fagt_A_37_c2_aux_obj >> strip_tac >>
  drule fagt_A_37_c2_aux_fmor >>
  disch_then (qspecl_then [`A`,`A`,`C.id A`] mp_tac) >>
  simp[] >> strip_tac >>
  `G.fmor A A (C.id A) = D.id (G.fobj A) /\
   H.fmor A A (C.id A) = D.id (H.fobj A)`
    by metis_tac[fagt_A_37_c1_aux_ffun] >>
  fs[] >>
  qabbrev_tac `ki = (pw_pb_functor C D G H Kobj gamma delta).fmor A A (C.id A)` >>
  `D.comp (Kobj A) (Kobj A) (H.fobj A) (delta A) (D.id (Kobj A)) = delta A /\
   D.comp (Kobj A) (H.fobj A) (H.fobj A) (D.id (H.fobj A)) (delta A) = delta A /\
   D.comp (Kobj A) (Kobj A) (G.fobj A) (gamma A) (D.id (Kobj A)) = gamma A /\
   D.comp (Kobj A) (G.fobj A) (G.fobj A) (D.id (G.fobj A)) (gamma A) = gamma A /\
   D.id (Kobj A) IN D.hom (Kobj A) (Kobj A)`
    by metis_tac[fagt_A_37_c1_aux_idlr] >>
  qspecl_then [`D`,`Kobj A`,`H.fobj A`,`G.fobj A`,`F0.fobj A`,`alpha A`,
               `beta A`,`delta A`,`gamma A`,`Kobj A`,`ki`,`D.id (Kobj A)`]
    mp_tac fagt_A_37_c2_aux_uniq >>
  simp[]
QED

(* aux for A.37-c2 *)
Theorem fagt_A_37_c2_aux_isfun:
  !C D F0 G H alpha beta Kobj gamma delta.
    pw_pb_data C D F0 G H alpha beta Kobj gamma delta ==>
    is_functor C D (pw_pb_functor C D G H Kobj gamma delta)
Proof
  rpt gen_tac >> strip_tac >>
  simp[fagt_A_33_def, fagt_A_37_c2_aux_fobj] >> rpt conj_tac >>
  rpt strip_tac >> fs[]
  >- metis_tac[fagt_A_37_c2_aux_obj]
  >- (drule_all fagt_A_37_c2_aux_fmor >> simp[])
  >- simp[pw_pb_functor_def]
  >- simp[pw_pb_functor_def]
  >- simp[pw_pb_functor_def]
  >- metis_tac[fagt_A_37_c2_aux_comp]
  >> metis_tac[fagt_A_37_c2_aux_id]
QED

(* aux for A.37-c2 *)
Theorem fagt_A_37_c2_aux_nat:
  !C D F0 G H alpha beta Kobj gamma delta.
    pw_pb_data C D F0 G H alpha beta Kobj gamma delta ==>
    is_nat_trans C D (pw_pb_functor C D G H Kobj gamma delta) H
      (on_obj C delta) /\
    is_nat_trans C D (pw_pb_functor C D G H Kobj gamma delta) G
      (on_obj C gamma)
Proof
  rpt gen_tac >> strip_tac >>
  simp[fagt_A_35_def, fagt_A_37_c2_aux_fobj, on_obj_def] >>
  rpt strip_tac >> fs[] >>
  FIRST [drule_all fagt_A_37_c2_aux_fmor >> simp[] >> NO_TAC,
         metis_tac[fagt_A_37_c2_aux_obj]]
QED

(* aux for A.37-c2: the mediating transformation, pointwise *)
Definition pw_pb_med_def:
  pw_pb_med (C : ('m1,'o1) cat) (D : ('m2,'o2) cat)
            (G : ('m1,'m2,'o1,'o2) functor) H Kobj gamma delta
            (X : ('m1,'m2,'o1,'o2) functor) h k =
    \A. if A IN C.obj then
          pb_med D (Kobj A, H.fobj A, G.fobj A) (delta A, gamma A)
            (X.fobj A) (h A) (k A)
        else ARB
End

(* aux for A.37-c2: one side of the naturality square of the mediator *)
Theorem fagt_A_37_c2_aux_natside:
  !(D : ('o,'m) cat) XA XB KA KB HA HB dA dB Xu Ku Hu mA mB hA hB.
    is_category D /\ XA IN D.obj /\ XB IN D.obj /\ KA IN D.obj /\
    KB IN D.obj /\ HA IN D.obj /\ HB IN D.obj /\
    dA IN D.hom KA HA /\ dB IN D.hom KB HB /\ Xu IN D.hom XA XB /\
    Ku IN D.hom KA KB /\ Hu IN D.hom HA HB /\ mA IN D.hom XA KA /\
    mB IN D.hom XB KB /\ hA IN D.hom XA HA /\ hB IN D.hom XB HB /\
    D.comp KA KB HB dB Ku = D.comp KA HA HB Hu dA /\
    D.comp XB KB HB dB mB = hB /\ D.comp XA KA HA dA mA = hA /\
    D.comp XA XB HB hB Xu = D.comp XA HA HB Hu hA ==>
    D.comp XA KB HB dB (D.comp XA XB KB mB Xu) =
    D.comp XA KB HB dB (D.comp XA KA KB Ku mA)
Proof
  rpt strip_tac >>
  `D.comp XA XB HB (D.comp XB KB HB dB mB) Xu =
   D.comp XA KB HB dB (D.comp XA XB KB mB Xu)`
    by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
  `D.comp XA KA HB (D.comp KA KB HB dB Ku) mA =
   D.comp XA KB HB dB (D.comp XA KA KB Ku mA)`
    by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
  `D.comp XA KA HB (D.comp KA HA HB Hu dA) mA =
   D.comp XA HA HB Hu (D.comp XA KA HA dA mA)`
    by (irule fagt_A_37_c1_aux_assoc >> simp[]) >>
  metis_tac[]
QED

(* aux for A.37-c2: the mediator is natural and splits the cone *)
Theorem fagt_A_37_c2_aux_univ:
  !C D F0 G H alpha beta Kobj gamma delta X h k.
    pw_pb_data C D F0 G H alpha beta Kobj gamma delta /\
    is_functor C D X /\ is_nat_trans C D X H h /\ is_nat_trans C D X G k /\
    (!A. A IN C.obj ==>
       D.comp (X.fobj A) (G.fobj A) (F0.fobj A) (alpha A) (k A) =
       D.comp (X.fobj A) (H.fobj A) (F0.fobj A) (beta A) (h A)) ==>
    is_nat_trans C D X (pw_pb_functor C D G H Kobj gamma delta)
      (pw_pb_med C D G H Kobj gamma delta X h k) /\
    !A. A IN C.obj ==>
      D.comp (X.fobj A) (Kobj A) (H.fobj A) (delta A)
        (pw_pb_med C D G H Kobj gamma delta X h k A) = h A /\
      D.comp (X.fobj A) (Kobj A) (G.fobj A) (gamma A)
        (pw_pb_med C D G H Kobj gamma delta X h k A) = k A
Proof
  rpt gen_tac >> strip_tac >>
  `!A. A IN C.obj ==>
     pw_pb_med C D G H Kobj gamma delta X h k A IN
       D.hom (X.fobj A) (Kobj A) /\
     D.comp (X.fobj A) (Kobj A) (H.fobj A) (delta A)
       (pw_pb_med C D G H Kobj gamma delta X h k A) = h A /\
     D.comp (X.fobj A) (Kobj A) (G.fobj A) (gamma A)
       (pw_pb_med C D G H Kobj gamma delta X h k A) = k A`
    by (rpt gen_tac >> strip_tac >> simp[pw_pb_med_def] >>
        drule_all fagt_A_37_c2_aux_obj >> strip_tac >>
        irule fagt_A_37_c2_aux_med >> fs[fagt_A_35_def, fagt_A_33_def] >>
        metis_tac[]) >>
  simp[] >>
  simp[fagt_A_35_def, fagt_A_37_c2_aux_fobj] >>
  rpt conj_tac
  >- simp[pw_pb_med_def]
  >> rpt strip_tac >> simp[] >>
  qabbrev_tac `m = pw_pb_med C D G H Kobj gamma delta X h k` >>
  drule fagt_A_37_c2_aux_obj >>
  disch_then (fn th => qspec_then `A` mp_tac th >> qspec_then `B` mp_tac th) >>
  simp[] >> rpt strip_tac >>
  drule_all fagt_A_37_c2_aux_fmor >> simp[] >> strip_tac >>
  qabbrev_tac `Ku = (pw_pb_functor C D G H Kobj gamma delta).fmor A B f` >>
  `X.fobj A IN D.obj /\ X.fobj B IN D.obj /\
   X.fmor A B f IN D.hom (X.fobj A) (X.fobj B) /\
   G.fmor A B f IN D.hom (G.fobj A) (G.fobj B) /\
   H.fmor A B f IN D.hom (H.fobj A) (H.fobj B)`
    by fs[pw_pb_data_def, fagt_A_33_def] >>
  `h A IN D.hom (X.fobj A) (H.fobj A) /\ h B IN D.hom (X.fobj B) (H.fobj B) /\
   k A IN D.hom (X.fobj A) (G.fobj A) /\ k B IN D.hom (X.fobj B) (G.fobj B) /\
   D.comp (X.fobj A) (X.fobj B) (H.fobj B) (h B) (X.fmor A B f) =
   D.comp (X.fobj A) (H.fobj A) (H.fobj B) (H.fmor A B f) (h A) /\
   D.comp (X.fobj A) (X.fobj B) (G.fobj B) (k B) (X.fmor A B f) =
   D.comp (X.fobj A) (G.fobj A) (G.fobj B) (G.fmor A B f) (k A)`
    by fs[fagt_A_35_def] >>
  `m A IN D.hom (X.fobj A) (Kobj A) /\ m B IN D.hom (X.fobj B) (Kobj B)`
    by metis_tac[] >>
  qspecl_then [`D`,`X.fobj A`,`X.fobj B`,`Kobj A`,`Kobj B`,
               `H.fobj A`,`H.fobj B`,`delta A`,`delta B`,`X.fmor A B f`,
               `Ku`,`H.fmor A B f`,`m A`,`m B`,`h A`,`h B`]
    mp_tac fagt_A_37_c2_aux_natside >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  qspecl_then [`D`,`X.fobj A`,`X.fobj B`,`Kobj A`,`Kobj B`,
               `G.fobj A`,`G.fobj B`,`gamma A`,`gamma B`,`X.fmor A B f`,
               `Ku`,`G.fmor A B f`,`m A`,`m B`,`k A`,`k B`]
    mp_tac fagt_A_37_c2_aux_natside >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  qspecl_then [`D`,`Kobj B`,`H.fobj B`,`G.fobj B`,`F0.fobj B`,`alpha B`,
               `beta B`,`delta B`,`gamma B`,`X.fobj A`,
               `D.comp (X.fobj A) (X.fobj B) (Kobj B) (m B) (X.fmor A B f)`,
               `D.comp (X.fobj A) (Kobj A) (Kobj B) Ku (m A)`]
    mp_tac fagt_A_37_c2_aux_uniq >>
  simp[fagt_A_37_c1_aux_comphom]
QED

(* aux for A.37-c2: (K, delta, gamma) is a pullback in [C,D] *)
Theorem fagt_A_37_c2_aux_pb:
  !C D F0 G H alpha beta Kobj gamma delta.
    pw_pb_data C D F0 G H alpha beta Kobj gamma delta ==>
    is_pullback (functor_cat C D)
      (pw_pb_functor C D G H Kobj gamma delta, H, G, F0) (alpha, beta)
      (on_obj C delta, on_obj C gamma)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_A_37_c2_aux_isfun >> drule fagt_A_37_c2_aux_nat >>
  rpt strip_tac >>
  `is_functor C D F0 /\ is_functor C D G /\ is_functor C D H /\
   is_nat_trans C D G F0 alpha /\ is_nat_trans C D H F0 beta`
    by fs[pw_pb_data_def] >>
  simp[fagt_A_22_def, fagt_A_36_def, IN_DEF] >>
  `!A. A IN C.obj ==>
     (pw_pb_functor C D G H Kobj gamma delta).fobj A = Kobj A`
    by simp[fagt_A_37_c2_aux_fobj] >>
  conj_tac
  >- (simp[FUN_EQ_THM, on_obj_def] >> rw[] >>
      drule fagt_A_37_c2_aux_obj >> disch_then (qspec_then `A` mp_tac) >>
      fs[IN_DEF, fagt_A_22_def]) >>
  rpt strip_tac >>
  `!A. A IN C.obj ==>
     D.comp (X.fobj A) (G.fobj A) (F0.fobj A) (alpha A) (k A) =
     D.comp (X.fobj A) (H.fobj A) (F0.fobj A) (beta A) (h A)`
    by (rpt strip_tac >> fs[FUN_EQ_THM] >>
        first_x_assum (qspec_then `A` mp_tac) >> fs[IN_DEF]) >>
  `is_functor C D X` by fs[IN_DEF] >>
  `is_nat_trans C D X H h /\ is_nat_trans C D X G k` by fs[IN_DEF] >>
  drule_all fagt_A_37_c2_aux_univ >> strip_tac >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `pw_pb_med C D G H Kobj gamma delta X h k` >>
      fs[IN_DEF] >> simp[FUN_EQ_THM, on_obj_def] >> rw[] >>
      fs[IN_DEF] >> metis_tac[fagt_A_37_c1_aux_natarb, IN_DEF]) >>
  rpt strip_tac >> fs[IN_DEF] >> simp[FUN_EQ_THM] >> qx_gen_tac `A` >>
  reverse (Cases_on `A IN C.obj`)
  >- metis_tac[fagt_A_37_c1_aux_natarb, IN_DEF] >>
  drule_all fagt_A_37_c2_aux_obj >> strip_tac >>
  `X.fobj A IN D.obj` by fs[fagt_A_33_def] >>
  `x A IN D.hom (X.fobj A) (Kobj A) /\ x' A IN D.hom (X.fobj A) (Kobj A)`
    by (fs[fagt_A_35_def] >> metis_tac[IN_DEF]) >>
  qspecl_then [`D`,`Kobj A`,`H.fobj A`,`G.fobj A`,`F0.fobj A`,`alpha A`,
               `beta A`,`delta A`,`gamma A`,`X.fobj A`,`x A`,`x' A`]
    mp_tac fagt_A_37_c2_aux_uniq >>
  simp[] >> disch_then irule >>
  qpat_x_assum `_ = h` (mp_tac o GSYM) >>
  qpat_x_assum `_ = k` (mp_tac o GSYM) >>
  qpat_x_assum `_ = h` (mp_tac o GSYM) >>
  qpat_x_assum `_ = k` (mp_tac o GSYM) >>
  simp[FUN_EQ_THM, on_obj_def] >> rpt strip_tac >>
  rpt (first_x_assum (qspec_then `A` mp_tac)) >> fs[IN_DEF]
QED

(* Claim A.37-c2 p345 l24 | deps: Def A.36, Def A.35, Def A.33, Def A.22, A.8-u1, Claim A.37-c1 | proof: book *)
Theorem fagt_A_37_c2:
  (!(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) F0 G H alpha beta.
     is_category C /\ is_category D /\
     (!A B Cc f g. A IN D.obj /\ B IN D.obj /\ Cc IN D.obj /\
        f IN D.hom Cc A /\ g IN D.hom B A ==>
        ?P f' g'. is_pullback D (P,B,Cc,A) (f,g) (f',g')) /\
     is_functor C D F0 /\ is_functor C D G /\ is_functor C D H /\
     is_nat_trans C D G F0 alpha /\ is_nat_trans C D H F0 beta ==>
     ?Kobj gamma delta.
       !A. A IN C.obj ==>
         is_pullback D (Kobj A, H.fobj A, G.fobj A, F0.fobj A)
           (alpha A, beta A) (delta A, gamma A)) /\
  (!(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) F0 G H alpha beta Kobj gamma delta.
     is_category C /\ is_category D /\
     is_functor C D F0 /\ is_functor C D G /\ is_functor C D H /\
     is_nat_trans C D G F0 alpha /\ is_nat_trans C D H F0 beta /\
     (!A. A IN C.obj ==>
        is_pullback D (Kobj A, H.fobj A, G.fobj A, F0.fobj A)
          (alpha A, beta A) (delta A, gamma A)) ==>
     let K = pw_pb_functor C D G H Kobj gamma delta in
     is_functor C D K /\
     is_nat_trans C D K H (on_obj C delta) /\
     is_nat_trans C D K G (on_obj C gamma) /\
     is_pullback (functor_cat C D) (K, H, G, F0) (alpha, beta)
       (on_obj C delta, on_obj C gamma))
Proof
  conj_tac
  >- (rpt strip_tac >>
      `!A. ?P d g'. A IN C.obj ==>
         is_pullback D (P, H.fobj A, G.fobj A, F0.fobj A)
           (alpha A, beta A) (d, g')`
        by (rpt strip_tac >> Cases_on `A IN C.obj` >> simp[] >>
            first_x_assum irule >> fs[fagt_A_35_def, fagt_A_33_def]) >>
      fs[SKOLEM_THM] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `pw_pb_data C D F0 G H alpha beta Kobj gamma delta`
    by simp[pw_pb_data_def] >>
  simp[] >>
  metis_tac[fagt_A_37_c2_aux_isfun, fagt_A_37_c2_aux_nat, fagt_A_37_c2_aux_pb]
QED
