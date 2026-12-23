Theory hlr4_15c3

Ancestors hlr4_8c1 hlr4_13 hlr4_4 hlr4_1 catA_37 catA_37c1 catA_37c2 catA_4 catA_1b catA_1 graph2_2 graph2_2b pred_set

(* aux for 4.15(3): the class of M-functor transformations *)
Definition fagt_4_15_c3_aux_mft_def:
  m_fun_trans (X : ('m1,'o1) cat) (M : 'm2 set) =
    {eta : 'o1 -> 'm2 | !x. x IN X.obj ==> eta x IN M}
End

(* aux for 4.15(3) *)
Theorem fagt_4_15_c3_aux_mem:
  eta IN m_fun_trans X M <=> !x. x IN X.obj ==> eta x IN M
Proof
  simp[fagt_4_15_c3_aux_mft_def]
QED

(* aux for 4.15(3): the components of [X,C] *)
Theorem fagt_4_15_c3_aux_fc:
  (A IN (functor_cat X C).obj <=> is_functor X C A) /\
  (a IN (functor_cat X C).hom A B <=> is_nat_trans X C A B a) /\
  (functor_cat X C).id A = (\x. if x IN X.obj then C.id (A.fobj x) else ARB) /\
  (functor_cat X C).comp A B D b a =
    (\x. if x IN X.obj then
           C.comp (A.fobj x) (B.fobj x) (D.fobj x) (b x) (a x)
         else ARB)
Proof
  simp[fagt_A_36_def, IN_DEF]
QED

(* aux for 4.15(3) *)
Theorem fagt_4_15_c3_aux_fo:
  !X C A x. is_functor X C A /\ x IN X.obj ==> A.fobj x IN C.obj
Proof
  rw[fagt_A_33_def]
QED

(* aux for 4.15(3) *)
Theorem fagt_4_15_c3_aux_nt:
  !X C A B a x.
    is_nat_trans X C A B a /\ x IN X.obj ==>
    a x IN C.hom (A.fobj x) (B.fobj x)
Proof
  rw[fagt_A_35_def]
QED

(* aux for 4.15(3): an equation of composites in [X,C] holds objectwise *)
Theorem fagt_4_15_c3_aux_ev:
  !X C A B B' D b a b' a' x.
    (functor_cat X C).comp A B D b a = (functor_cat X C).comp A B' D b' a' /\
    x IN X.obj ==>
    C.comp (A.fobj x) (B.fobj x) (D.fobj x) (b x) (a x) =
    C.comp (A.fobj x) (B'.fobj x) (D.fobj x) (b' x) (a' x)
Proof
  rw[fagt_4_15_c3_aux_fc, FUN_EQ_THM] >>
  first_x_assum (qspec_then `x` mp_tac) >> simp[]
QED

(* aux for 4.15(3): [X,C] is a category *)
Theorem fagt_4_15_c3_aux_cat:
  !X C. is_category C ==> is_category (functor_cat X C)
Proof
  rpt strip_tac >>
  simp[fagt_2_10_def, fagt_4_15_c3_aux_fc] >> rpt conj_tac
  >- (rpt strip_tac >> simp[fagt_A_35_def] >> rpt strip_tac
      >- (fs[fagt_A_33_def, fagt_2_10_def]) >>
      rename1 `u IN X.hom x y` >>
      `A.fobj x IN C.obj /\ A.fobj y IN C.obj /\
       A.fmor x y u IN C.hom (A.fobj x) (A.fobj y)`
        by fs[fagt_A_33_def] >>
      metis_tac[fagt_A_37_c1_aux_idlr])
  >- (rpt strip_tac >> simp[fagt_A_35_def] >> rpt strip_tac
      >- (irule fagt_A_37_c1_aux_comphom >>
          fs[fagt_A_33_def, fagt_A_35_def]) >>
      rename1 `u IN X.hom x y` >>
      qspecl_then [`C`,`A.fobj x`,`B.fobj x`,`Cc.fobj x`,
                   `A.fobj y`,`B.fobj y`,`Cc.fobj y`,
                   `A.fmor x y u`,`B.fmor x y u`,`Cc.fmor x y u`,
                   `f x`,`g x`,`f y`,`g y`]
        mp_tac fagt_A_37_c1_aux_paste >>
      impl_tac >- fs[fagt_A_33_def, fagt_A_35_def] >> simp[])
  >- (rpt strip_tac >> simp[FUN_EQ_THM] >> rw[] >>
      irule fagt_A_37_c1_aux_assoc >>
      fs[fagt_A_33_def, fagt_A_35_def]) >>
  rpt gen_tac >> strip_tac >> simp[FUN_EQ_THM] >> conj_tac >>
  qx_gen_tac `x` >> reverse (Cases_on `x IN X.obj`) >> simp[]
  >- metis_tac[fagt_A_37_c1_aux_natarb]
  >- (irule (cj 1 fagt_A_37_c1_aux_idlr) >>
      fs[fagt_A_33_def, fagt_A_35_def])
  >- metis_tac[fagt_A_37_c1_aux_natarb] >>
  irule (cj 2 fagt_A_37_c1_aux_idlr) >>
  fs[fagt_A_33_def, fagt_A_35_def] >> metis_tac[]
QED

(* aux for 4.15(3): an isomorphism of [X,C] is one objectwise *)
Theorem fagt_4_15_c3_aux_iso:
  !X C A B i x.
    iso (functor_cat X C) A B i /\ x IN X.obj ==>
    iso C (A.fobj x) (B.fobj x) (i x)
Proof
  rw[fagt_A_9_def, fagt_4_15_c3_aux_fc]
  >- fs[fagt_A_33_def]
  >- fs[fagt_A_33_def]
  >- fs[fagt_A_35_def] >>
  qexists_tac `j x` >> fs[FUN_EQ_THM, fagt_A_35_def] >>
  rpt (first_x_assum (qspec_then `x` mp_tac)) >> simp[]
QED

(* aux for 4.15(3): a pullback stays one after an isomorphism at its tip *)
Theorem fagt_4_15_c3_aux_pbiso:
  !C A A2 B Cc D f g f' g' d.
    is_category C /\ is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
    iso C A2 A d ==>
    is_pullback C (A2,B,Cc,D) (f,g)
      (C.comp A2 A B f' d, C.comp A2 A Cc g' d)
Proof
  rpt strip_tac >> fs[fagt_2_27_aux_2] >>
  qspecl_then [`op_cat C`,`D`,`B`,`Cc`,`A`,`A2`,`g`,`f`,`g'`,`f'`,`d`]
    mp_tac (cj 2 fagt_A_18_c1) >>
  simp[fagt_2_27_aux_1, fagt_2_27_aux_3, fagt_2_27_aux_4]
QED

(* aux for 4.15(3) *)
Theorem fagt_4_15_c3_aux_po_typ:
  !X C A B Cc D f g f' g'.
    is_pushout (functor_cat X C) (A,B,Cc,D) (f,g) (f',g') ==>
    is_functor X C A /\ is_functor X C B /\ is_functor X C Cc /\
    is_functor X C D /\ is_nat_trans X C A B f /\ is_nat_trans X C A Cc g /\
    is_nat_trans X C Cc D f' /\ is_nat_trans X C B D g'
Proof
  rw[fagt_A_17_def, fagt_4_15_c3_aux_fc]
QED

(* aux for 4.15(3) *)
Theorem fagt_4_15_c3_aux_pb_typ:
  !X C A B Cc D f g f' g'.
    is_pullback (functor_cat X C) (A,B,Cc,D) (f,g) (f',g') ==>
    is_functor X C A /\ is_functor X C B /\ is_functor X C Cc /\
    is_functor X C D /\ is_nat_trans X C Cc D f /\ is_nat_trans X C B D g /\
    is_nat_trans X C A B f' /\ is_nat_trans X C A Cc g'
Proof
  rw[fagt_A_22_def, fagt_4_15_c3_aux_fc]
QED

(* aux for 4.15(3): a pushout of [X,C] is objectwise, if objectwise ones exist *)
Theorem fagt_4_15_c3_aux_po_pw:
  !X C F0 G H Kf alpha beta gamma delta.
    is_category X /\ is_category C /\
    is_pushout (functor_cat X C) (F0,H,G,Kf) (beta,alpha) (delta,gamma) /\
    (!x. x IN X.obj ==>
       ?P d g. is_pushout C (F0.fobj x, H.fobj x, G.fobj x, P)
                 (beta x, alpha x) (d,g)) ==>
    !x. x IN X.obj ==>
      is_pushout C (F0.fobj x, H.fobj x, G.fobj x, Kf.fobj x)
        (beta x, alpha x) (delta x, gamma x)
Proof
  rpt gen_tac >> strip_tac >>
  `?Kp dl gm. !x. x IN X.obj ==>
       is_pushout C (F0.fobj x, H.fobj x, G.fobj x, Kp x)
         (beta x, alpha x) (dl x, gm x)`
    by (simp[GSYM SKOLEM_THM] >> metis_tac[]) >>
  qpat_x_assum `!x. x IN X.obj ==> ?P d g. _` kall_tac >>
  drule_then strip_assume_tac fagt_4_15_c3_aux_po_typ >>
  qspecl_then [`X`,`C`,`F0`,`G`,`H`,`alpha`,`beta`,`Kp`,`gm`,`dl`]
    mp_tac (cj 2 fagt_A_37_c1) >>
  impl_tac >- simp[] >>
  simp[] >> strip_tac >>
  qabbrev_tac `K1 = pw_po_functor X C G H Kp gm dl` >>
  `is_category (functor_cat X C)` by simp[fagt_4_15_c3_aux_cat] >>
  qspecl_then [`functor_cat X C`,`F0`,`H`,`G`,`K1`,`Kf`,`beta`,`alpha`,
               `on_obj X dl`,`on_obj X gm`,`delta`,`gamma`]
    mp_tac (cj 1 fagt_2_20) >>
  impl_tac >- simp[] >> strip_tac >>
  rpt strip_tac >>
  drule_all fagt_4_15_c3_aux_iso >> strip_tac >>
  `K1.fobj x = Kp x` by simp[Abbr `K1`, fagt_A_37_c1_aux_fobj] >>
  qspecl_then [`C`,`F0.fobj x`,`H.fobj x`,`G.fobj x`,`Kp x`,`Kf.fobj x`,
               `beta x`,`alpha x`,`dl x`,`gm x`,`d x`]
    mp_tac (cj 2 fagt_A_18_c1) >>
  impl_tac >- fs[] >>
  `delta x = C.comp (G.fobj x) (Kp x) (Kf.fobj x) (d x) (dl x) /\
   gamma x = C.comp (H.fobj x) (Kp x) (Kf.fobj x) (d x) (gm x)`
    by (qpat_x_assum `_ = delta` (SUBST1_TAC o SYM) >>
        qpat_x_assum `_ = gamma` (SUBST1_TAC o SYM) >>
        simp[fagt_4_15_c3_aux_fc, on_obj_def]) >>
  simp[]
QED

(* aux for 4.15(3): a pullback of [X,C] is objectwise, if objectwise ones exist *)
Theorem fagt_4_15_c3_aux_pb_pw:
  !X C F0 G H Kf alpha beta gamma delta.
    is_category X /\ is_category C /\
    is_pullback (functor_cat X C) (Kf,H,G,F0) (alpha,beta) (delta,gamma) /\
    (!x. x IN X.obj ==>
       ?P d g. is_pullback C (P, H.fobj x, G.fobj x, F0.fobj x)
                 (alpha x, beta x) (d,g)) ==>
    !x. x IN X.obj ==>
      is_pullback C (Kf.fobj x, H.fobj x, G.fobj x, F0.fobj x)
        (alpha x, beta x) (delta x, gamma x)
Proof
  rpt gen_tac >> strip_tac >>
  `?Kp dl gm. !x. x IN X.obj ==>
       is_pullback C (Kp x, H.fobj x, G.fobj x, F0.fobj x)
         (alpha x, beta x) (dl x, gm x)`
    by (simp[GSYM SKOLEM_THM] >> metis_tac[]) >>
  qpat_x_assum `!x. x IN X.obj ==> ?P d g. _` kall_tac >>
  drule_then strip_assume_tac fagt_4_15_c3_aux_pb_typ >>
  qspecl_then [`X`,`C`,`F0`,`G`,`H`,`alpha`,`beta`,`Kp`,`gm`,`dl`]
    mp_tac (cj 2 fagt_A_37_c2) >>
  impl_tac >- simp[] >>
  simp[] >> strip_tac >>
  qabbrev_tac `K1 = pw_pb_functor X C G H Kp gm dl` >>
  `is_category (functor_cat X C)` by simp[fagt_4_15_c3_aux_cat] >>
  qspecl_then [`functor_cat X C`,`K1`,`Kf`,`H`,`G`,`F0`,`alpha`,`beta`,
               `on_obj X dl`,`on_obj X gm`,`delta`,`gamma`]
    mp_tac (cj 1 fagt_2_27) >>
  impl_tac >- simp[] >> strip_tac >>
  rpt strip_tac >>
  drule_all fagt_4_15_c3_aux_iso >> strip_tac >>
  `K1.fobj x = Kp x` by simp[Abbr `K1`, fagt_A_37_c2_aux_fobj] >>
  qspecl_then [`C`,`Kp x`,`Kf.fobj x`,`H.fobj x`,`G.fobj x`,`F0.fobj x`,
               `alpha x`,`beta x`,`dl x`,`gm x`,`d x`]
    mp_tac fagt_4_15_c3_aux_pbiso >>
  impl_tac >- fs[] >>
  `delta x = C.comp (Kf.fobj x) (Kp x) (H.fobj x) (dl x) (d x) /\
   gamma x = C.comp (Kf.fobj x) (Kp x) (G.fobj x) (gm x) (d x)`
    by (qpat_x_assum `_ = delta` (SUBST1_TAC o SYM) >>
        qpat_x_assum `_ = gamma` (SUBST1_TAC o SYM) >>
        simp[fagt_4_15_c3_aux_fc, on_obj_def]) >>
  simp[]
QED

(* aux for 4.15(3): the functor of chosen objectwise pushouts is the given one *)
Theorem fagt_4_15_c3_aux_po_eq:
  !X C F0 G H Kf alpha beta gamma delta.
    pw_po_data X C F0 G H alpha beta Kf.fobj gamma delta /\
    is_functor X C Kf /\ is_nat_trans X C H Kf gamma /\
    is_nat_trans X C G Kf delta ==>
    pw_po_functor X C G H Kf.fobj gamma delta = Kf
Proof
  rpt strip_tac >>
  simp[catA_4Theory.functor_component_equality] >> conj_tac
  >- (simp[pw_po_functor_def, FUN_EQ_THM] >> rw[] >> fs[fagt_A_33_def]) >>
  simp[FUN_EQ_THM] >> qx_genl_tac [`A`,`B`,`u`] >>
  reverse (Cases_on `A IN X.obj /\ B IN X.obj /\ u IN X.hom A B`)
  >- (simp[pw_po_functor_def] >> fs[fagt_A_33_def] >> metis_tac[]) >>
  fs[] >>
  drule_all fagt_A_37_c1_aux_fmor >> simp[] >> strip_tac >>
  `is_category C /\
   is_pushout C (F0.fobj A, H.fobj A, G.fobj A, Kf.fobj A)
     (beta A, alpha A) (delta A, gamma A)` by fs[pw_po_data_def] >>
  `Kf.fobj B IN C.obj /\ Kf.fmor A B u IN C.hom (Kf.fobj A) (Kf.fobj B)`
    by fs[fagt_A_33_def] >>
  `C.comp (H.fobj A) (H.fobj B) (Kf.fobj B) (gamma B) (H.fmor A B u) =
   C.comp (H.fobj A) (Kf.fobj A) (Kf.fobj B) (Kf.fmor A B u) (gamma A) /\
   C.comp (G.fobj A) (G.fobj B) (Kf.fobj B) (delta B) (G.fmor A B u) =
   C.comp (G.fobj A) (Kf.fobj A) (Kf.fobj B) (Kf.fmor A B u) (delta A)`
    by fs[fagt_A_35_def] >>
  qspecl_then [`C`,`F0.fobj A`,`H.fobj A`,`G.fobj A`,`Kf.fobj A`,
               `beta A`,`alpha A`,`delta A`,`gamma A`,`Kf.fobj B`,
               `(pw_po_functor X C G H Kf.fobj gamma delta).fmor A B u`,
               `Kf.fmor A B u`]
    mp_tac fagt_A_37_c1_aux_uniq >>
  impl_tac >- (rpt conj_tac >> fs[]) >> simp[]
QED

(* aux for 4.15(3): objectwise pushouts form a pushout of [X,C] *)
Theorem fagt_4_15_c3_aux_po_fc:
  !X C F0 G H Kf alpha beta gamma delta.
    is_category X /\ is_category C /\
    is_functor X C F0 /\ is_functor X C G /\ is_functor X C H /\
    is_functor X C Kf /\
    is_nat_trans X C F0 G alpha /\ is_nat_trans X C F0 H beta /\
    is_nat_trans X C H Kf gamma /\ is_nat_trans X C G Kf delta /\
    (!x. x IN X.obj ==>
       is_pushout C (F0.fobj x, H.fobj x, G.fobj x, Kf.fobj x)
         (beta x, alpha x) (delta x, gamma x)) ==>
    is_pushout (functor_cat X C) (F0,H,G,Kf) (beta,alpha) (delta,gamma)
Proof
  rpt strip_tac >>
  `pw_po_data X C F0 G H alpha beta Kf.fobj gamma delta`
    by simp[pw_po_data_def] >>
  drule fagt_A_37_c1_aux_po >>
  drule_all fagt_4_15_c3_aux_po_eq >>
  `on_obj X delta = delta /\ on_obj X gamma = gamma`
    by (simp[on_obj_def, FUN_EQ_THM] >> rw[] >>
        metis_tac[fagt_A_37_c1_aux_natarb]) >>
  simp[]
QED

(* aux for 4.15(3): the functor of chosen objectwise pullbacks is the given one *)
Theorem fagt_4_15_c3_aux_pb_eq:
  !X C F0 G H Kf alpha beta gamma delta.
    pw_pb_data X C F0 G H alpha beta Kf.fobj gamma delta /\
    is_functor X C Kf /\ is_nat_trans X C Kf H delta /\
    is_nat_trans X C Kf G gamma ==>
    pw_pb_functor X C G H Kf.fobj gamma delta = Kf
Proof
  rpt strip_tac >>
  simp[catA_4Theory.functor_component_equality] >> conj_tac
  >- (simp[pw_pb_functor_def, FUN_EQ_THM] >> rw[] >> fs[fagt_A_33_def]) >>
  simp[FUN_EQ_THM] >> qx_genl_tac [`A`,`B`,`u`] >>
  reverse (Cases_on `A IN X.obj /\ B IN X.obj /\ u IN X.hom A B`)
  >- (simp[pw_pb_functor_def] >> fs[fagt_A_33_def] >> metis_tac[]) >>
  fs[] >>
  drule_all fagt_A_37_c2_aux_fmor >> simp[] >> strip_tac >>
  `is_category C /\
   is_pullback C (Kf.fobj B, H.fobj B, G.fobj B, F0.fobj B)
     (alpha B, beta B) (delta B, gamma B)` by fs[pw_pb_data_def] >>
  `Kf.fobj A IN C.obj /\ Kf.fmor A B u IN C.hom (Kf.fobj A) (Kf.fobj B)`
    by fs[fagt_A_33_def] >>
  `C.comp (Kf.fobj A) (Kf.fobj B) (H.fobj B) (delta B) (Kf.fmor A B u) =
   C.comp (Kf.fobj A) (H.fobj A) (H.fobj B) (H.fmor A B u) (delta A) /\
   C.comp (Kf.fobj A) (Kf.fobj B) (G.fobj B) (gamma B) (Kf.fmor A B u) =
   C.comp (Kf.fobj A) (G.fobj A) (G.fobj B) (G.fmor A B u) (gamma A)`
    by fs[fagt_A_35_def] >>
  qspecl_then [`C`,`Kf.fobj B`,`H.fobj B`,`G.fobj B`,`F0.fobj B`,
               `alpha B`,`beta B`,`delta B`,`gamma B`,`Kf.fobj A`,
               `(pw_pb_functor X C G H Kf.fobj gamma delta).fmor A B u`,
               `Kf.fmor A B u`]
    mp_tac fagt_A_37_c2_aux_uniq >>
  impl_tac >- (rpt conj_tac >> fs[]) >> simp[]
QED

(* aux for 4.15(3): objectwise pullbacks form a pullback of [X,C] *)
Theorem fagt_4_15_c3_aux_pb_fc:
  !X C F0 G H Kf alpha beta gamma delta.
    is_category X /\ is_category C /\
    is_functor X C F0 /\ is_functor X C G /\ is_functor X C H /\
    is_functor X C Kf /\
    is_nat_trans X C G F0 alpha /\ is_nat_trans X C H F0 beta /\
    is_nat_trans X C Kf H delta /\ is_nat_trans X C Kf G gamma /\
    (!x. x IN X.obj ==>
       is_pullback C (Kf.fobj x, H.fobj x, G.fobj x, F0.fobj x)
         (alpha x, beta x) (delta x, gamma x)) ==>
    is_pullback (functor_cat X C) (Kf,H,G,F0) (alpha,beta) (delta,gamma)
Proof
  rpt strip_tac >>
  `pw_pb_data X C F0 G H alpha beta Kf.fobj gamma delta`
    by simp[pw_pb_data_def] >>
  drule fagt_A_37_c2_aux_pb >>
  drule_all fagt_4_15_c3_aux_pb_eq >>
  `on_obj X delta = delta /\ on_obj X gamma = gamma`
    by (simp[on_obj_def, FUN_EQ_THM] >> rw[] >>
        metis_tac[fagt_A_37_c1_aux_natarb]) >>
  simp[]
QED

(* aux for 4.15(3): objectwise pushouts along M exist *)
Theorem fagt_4_15_c3_aux_ex_po:
  !X C M A B Cc m f x.
    is_weak_adhesive_hlr_category C M /\
    is_functor X C A /\ is_functor X C B /\ is_functor X C Cc /\
    is_nat_trans X C A B m /\ is_nat_trans X C A Cc f /\
    (m IN m_fun_trans X M \/ f IN m_fun_trans X M) /\ x IN X.obj ==>
    ?P p q. is_pushout C (A.fobj x, B.fobj x, Cc.fobj x, P) (m x, f x) (p,q)
Proof
  rpt strip_tac >>
  imp_res_tac fagt_4_15_c3_aux_fo >> imp_res_tac fagt_4_15_c3_aux_nt >>
  drule_then irule (cj 5 (iffLR fagt_4_13_def)) >>
  fs[fagt_4_15_c3_aux_mem]
QED

(* aux for 4.15(3): objectwise pullbacks along M exist *)
Theorem fagt_4_15_c3_aux_ex_pb:
  !X C M B Cc D f g x.
    is_weak_adhesive_hlr_category C M /\
    is_functor X C B /\ is_functor X C Cc /\ is_functor X C D /\
    is_nat_trans X C Cc D f /\ is_nat_trans X C B D g /\
    (f IN m_fun_trans X M \/ g IN m_fun_trans X M) /\ x IN X.obj ==>
    ?P p q. is_pullback C (P, B.fobj x, Cc.fobj x, D.fobj x) (f x, g x) (p,q)
Proof
  rpt strip_tac >>
  imp_res_tac fagt_4_15_c3_aux_fo >> imp_res_tac fagt_4_15_c3_aux_nt >>
  drule_then irule (cj 6 (iffLR fagt_4_13_def)) >>
  fs[fagt_4_15_c3_aux_mem]
QED

(* aux for 4.15(3): objectwise pullbacks exist when C has all pullbacks *)
Theorem fagt_4_15_c3_aux_ex_pb_all:
  !X C B Cc D f g x.
    (!B Cc D f g.
       B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom Cc D /\ g IN C.hom B D ==>
       ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) /\
    is_functor X C B /\ is_functor X C Cc /\ is_functor X C D /\
    is_nat_trans X C Cc D f /\ is_nat_trans X C B D g /\ x IN X.obj ==>
    ?P p q. is_pullback C (P, B.fobj x, Cc.fobj x, D.fobj x) (f x, g x) (p,q)
Proof
  rpt strip_tac >>
  imp_res_tac fagt_4_15_c3_aux_fo >> imp_res_tac fagt_4_15_c3_aux_nt >>
  first_x_assum irule >> simp[]
QED

(* aux for 4.15(3): a pushout of [X,C] along M is objectwise *)
Theorem fagt_4_15_c3_aux_po_M:
  !X C M A B Cc D m f n g.
    is_category X /\ is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_pushout (functor_cat X C) (A,B,Cc,D) (m,f) (n,g) /\
    (m IN m_fun_trans X M \/ f IN m_fun_trans X M) ==>
    !x. x IN X.obj ==>
      is_pushout C (A.fobj x, B.fobj x, Cc.fobj x, D.fobj x)
        (m x, f x) (n x, g x)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fagt_4_15_c3_aux_po_typ >>
  qspecl_then [`X`,`C`,`A`,`Cc`,`B`,`D`,`f`,`m`,`g`,`n`]
    mp_tac fagt_4_15_c3_aux_po_pw >>
  (impl_tac
   >- (simp[] >> rpt strip_tac >>
       qspecl_then [`X`,`C`,`M`,`A`,`B`,`Cc`,`m`,`f`,`x`]
         mp_tac fagt_4_15_c3_aux_ex_po >> simp[])) >>
  simp[]
QED

(* aux for 4.15(3): a pullback of [X,C] along M is objectwise *)
Theorem fagt_4_15_c3_aux_pb_M:
  !X C M A B Cc D f g f' g'.
    is_category X /\ is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_pullback (functor_cat X C) (A,B,Cc,D) (f,g) (f',g') /\
    (f IN m_fun_trans X M \/ g IN m_fun_trans X M) ==>
    !x. x IN X.obj ==>
      is_pullback C (A.fobj x, B.fobj x, Cc.fobj x, D.fobj x)
        (f x, g x) (f' x, g' x)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fagt_4_15_c3_aux_pb_typ >>
  qspecl_then [`X`,`C`,`D`,`Cc`,`B`,`A`,`f`,`g`,`g'`,`f'`]
    mp_tac fagt_4_15_c3_aux_pb_pw >>
  (impl_tac
   >- (simp[] >> rpt strip_tac >>
       qspecl_then [`X`,`C`,`M`,`B`,`Cc`,`D`,`f`,`g`,`x`]
         mp_tac fagt_4_15_c3_aux_ex_pb >> simp[])) >>
  simp[]
QED

(* aux for 4.15(3), step 6: M-functor transformations are monomorphisms *)
Theorem fagt_4_15_c3_aux_m1:
  !X C M A B f.
    is_weak_adhesive_hlr_category C M /\
    is_functor X C A /\ is_functor X C B /\ is_nat_trans X C A B f /\
    f IN m_fun_trans X M ==>
    mono (functor_cat X C) A B f
Proof
  rpt strip_tac >> irule fagt_A_37_aux_1 >> simp[] >> rpt strip_tac >>
  imp_res_tac fagt_4_15_c3_aux_fo >> imp_res_tac fagt_4_15_c3_aux_nt >>
  drule_then irule (cj 1 (iffLR fagt_4_13_def)) >>
  fs[fagt_4_15_c3_aux_mem]
QED

(* aux for 4.15(3), step 6: closure under isomorphisms *)
Theorem fagt_4_15_c3_aux_m2:
  !X C M A B A' B' f i j.
    is_weak_adhesive_hlr_category C M /\
    is_functor X C A /\ is_functor X C B /\ is_nat_trans X C A B f /\
    f IN m_fun_trans X M /\
    iso (functor_cat X C) A' A i /\ iso (functor_cat X C) B B' j ==>
    (functor_cat X C).comp A' B B' j ((functor_cat X C).comp A' A B f i) IN
    m_fun_trans X M
Proof
  rpt strip_tac >>
  simp[fagt_4_15_c3_aux_mem, fagt_4_15_c3_aux_fc] >> rpt strip_tac >>
  imp_res_tac fagt_4_15_c3_aux_iso >>
  imp_res_tac fagt_4_15_c3_aux_fo >> imp_res_tac fagt_4_15_c3_aux_nt >>
  drule_then irule (cj 2 (iffLR fagt_4_13_def)) >>
  fs[fagt_4_15_c3_aux_mem, fagt_A_9_def] >> metis_tac[]
QED

(* aux for 4.15(3), step 6: closure under composition *)
Theorem fagt_4_15_c3_aux_m3:
  !X C M A B Cc f g.
    is_weak_adhesive_hlr_category C M /\
    is_functor X C A /\ is_functor X C B /\ is_functor X C Cc /\
    is_nat_trans X C A B f /\ is_nat_trans X C B Cc g /\
    f IN m_fun_trans X M /\ g IN m_fun_trans X M ==>
    (functor_cat X C).comp A B Cc g f IN m_fun_trans X M
Proof
  rpt strip_tac >>
  simp[fagt_4_15_c3_aux_mem, fagt_4_15_c3_aux_fc] >> rpt strip_tac >>
  imp_res_tac fagt_4_15_c3_aux_fo >> imp_res_tac fagt_4_15_c3_aux_nt >>
  drule_then irule (cj 3 (iffLR fagt_4_13_def)) >>
  fs[fagt_4_15_c3_aux_mem]
QED

(* aux for 4.15(3), step 6: closure under decomposition *)
Theorem fagt_4_15_c3_aux_m4:
  !X C M A B Cc f g.
    is_weak_adhesive_hlr_category C M /\
    is_functor X C A /\ is_functor X C B /\ is_functor X C Cc /\
    is_nat_trans X C A B f /\ is_nat_trans X C B Cc g /\
    (functor_cat X C).comp A B Cc g f IN m_fun_trans X M /\
    g IN m_fun_trans X M ==>
    f IN m_fun_trans X M
Proof
  rpt strip_tac >>
  fs[fagt_4_15_c3_aux_mem, fagt_4_15_c3_aux_fc] >> rpt strip_tac >>
  imp_res_tac fagt_4_15_c3_aux_fo >> imp_res_tac fagt_4_15_c3_aux_nt >>
  drule_then (qspecl_then [`A.fobj x`,`B.fobj x`,`Cc.fobj x`,`f x`,`g x`]
    mp_tac) (cj 4 (iffLR fagt_4_13_def)) >>
  simp[]
QED

(* aux for 4.15(3), step 7: pushouts along M-functor transformations exist *)
Theorem fagt_4_15_c3_aux_m5:
  !X C M A B Cc m f.
    is_category X /\ is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_functor X C A /\ is_functor X C B /\ is_functor X C Cc /\
    is_nat_trans X C A B m /\ is_nat_trans X C A Cc f /\
    (m IN m_fun_trans X M \/ f IN m_fun_trans X M) ==>
    ?D f' g'. is_pushout (functor_cat X C) (A,B,Cc,D) (m,f) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  `?Kp dl gm. !x. x IN X.obj ==>
     is_pushout C (A.fobj x, B.fobj x, Cc.fobj x, Kp x)
       (m x, f x) (dl x, gm x)`
    by (simp[GSYM SKOLEM_THM] >> rpt strip_tac >>
        Cases_on `x IN X.obj` >> simp[] >>
        qspecl_then [`X`,`C`,`M`,`A`,`B`,`Cc`,`m`,`f`,`x`]
          mp_tac fagt_4_15_c3_aux_ex_po >> simp[]) >>
  qspecl_then [`X`,`C`,`A`,`Cc`,`B`,`f`,`m`,`Kp`,`gm`,`dl`]
    mp_tac (cj 2 fagt_A_37_c1) >>
  (impl_tac >- simp[]) >> simp[] >> metis_tac[]
QED

(* aux for 4.15(3), step 7: pullbacks along M-functor transformations exist *)
Theorem fagt_4_15_c3_aux_m6:
  !X C M B Cc D f g.
    is_category X /\ is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_functor X C B /\ is_functor X C Cc /\ is_functor X C D /\
    is_nat_trans X C Cc D f /\ is_nat_trans X C B D g /\
    (f IN m_fun_trans X M \/ g IN m_fun_trans X M) ==>
    ?A f' g'. is_pullback (functor_cat X C) (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  `?Kp dl gm. !x. x IN X.obj ==>
     is_pullback C (Kp x, B.fobj x, Cc.fobj x, D.fobj x)
       (f x, g x) (dl x, gm x)`
    by (simp[GSYM SKOLEM_THM] >> rpt strip_tac >>
        Cases_on `x IN X.obj` >> simp[] >>
        qspecl_then [`X`,`C`,`M`,`B`,`Cc`,`D`,`f`,`g`,`x`]
          mp_tac fagt_4_15_c3_aux_ex_pb >> simp[]) >>
  qspecl_then [`X`,`C`,`D`,`Cc`,`B`,`f`,`g`,`Kp`,`gm`,`dl`]
    mp_tac (cj 2 fagt_A_37_c2) >>
  (impl_tac >- simp[]) >> simp[] >> metis_tac[]
QED

(* aux for 4.15(3), step 7: M-functor transformations are closed under pushouts *)
Theorem fagt_4_15_c3_aux_m7:
  !X C M A B Cc D m f n g.
    is_category X /\ is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_pushout (functor_cat X C) (A,B,Cc,D) (m,f) (n,g) /\
    (m IN m_fun_trans X M \/ f IN m_fun_trans X M) ==>
    (m IN m_fun_trans X M ==> n IN m_fun_trans X M) /\
    (f IN m_fun_trans X M ==> g IN m_fun_trans X M)
Proof
  rpt gen_tac >> strip_tac >>
  `!x. x IN X.obj ==>
     is_pushout C (A.fobj x, B.fobj x, Cc.fobj x, D.fobj x)
       (m x, f x) (n x, g x)`
    by (qspecl_then [`X`,`C`,`M`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`]
          mp_tac fagt_4_15_c3_aux_po_M >> simp[]) >>
  simp[fagt_4_15_c3_aux_mem] >> rpt strip_tac >>
  drule_then (qspecl_then [`A.fobj x`,`B.fobj x`,`Cc.fobj x`,`D.fobj x`,
                           `m x`,`f x`,`n x`,`g x`] mp_tac)
    (cj 7 (iffLR fagt_4_13_def)) >>
  fs[fagt_4_15_c3_aux_mem]
QED

(* aux for 4.15(3), step 7: M-functor transformations are closed under pullbacks *)
Theorem fagt_4_15_c3_aux_m8:
  !X C M A B Cc D f g f' g'.
    is_category X /\ is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_pullback (functor_cat X C) (A,B,Cc,D) (f,g) (f',g') /\
    (f IN m_fun_trans X M \/ g IN m_fun_trans X M) ==>
    (f IN m_fun_trans X M ==> f' IN m_fun_trans X M) /\
    (g IN m_fun_trans X M ==> g' IN m_fun_trans X M)
Proof
  rpt gen_tac >> strip_tac >>
  `!x. x IN X.obj ==>
     is_pullback C (A.fobj x, B.fobj x, Cc.fobj x, D.fobj x)
       (f x, g x) (f' x, g' x)`
    by (qspecl_then [`X`,`C`,`M`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`]
          mp_tac fagt_4_15_c3_aux_pb_M >> simp[]) >>
  simp[fagt_4_15_c3_aux_mem] >> rpt strip_tac >>
  drule_then (qspecl_then [`A.fobj x`,`B.fobj x`,`Cc.fobj x`,`D.fobj x`,
                           `f x`,`g x`,`f' x`,`g' x`] mp_tac)
    (cj 8 (iffLR fagt_4_13_def)) >>
  fs[fagt_4_15_c3_aux_mem]
QED

(* aux for 4.15(3): a van Kampen square is a weak one, for every class *)
Theorem fagt_4_15_c3_aux_vk_wvk:
  !C M A B Cc D m f g n.
    is_van_kampen_square C A B Cc D m f g n ==>
    is_weak_vk_square C M A B Cc D m f g n
Proof
  rpt gen_tac >> rewrite_tac[fagt_4_1_def, fagt_4_13_wvk_def] >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`A'`,`B'`,`Cc'`,`D'`,`a`,`b`,`c`,`d`,
                              `m'`,`f'`,`g'`,`n'`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

(* aux for 4.15(3), step 7 GAP: the cube property transfers objectwise *)
Theorem fagt_4_15_c3_aux_cube:
  !X C M0 A B Cc D A' B' Cc' D' m f g n a b c d m' f' g' n'.
    is_category X /\ is_category C /\
    is_functor X C A /\ is_functor X C B /\ is_functor X C Cc /\
    is_functor X C D /\ is_functor X C A' /\ is_functor X C B' /\
    is_functor X C Cc' /\ is_functor X C D' /\
    is_nat_trans X C A B m /\ is_nat_trans X C A Cc f /\
    is_nat_trans X C B D g /\ is_nat_trans X C Cc D n /\
    is_nat_trans X C A' A a /\ is_nat_trans X C B' B b /\
    is_nat_trans X C Cc' Cc c /\ is_nat_trans X C D' D d /\
    is_nat_trans X C A' B' m' /\ is_nat_trans X C A' Cc' f' /\
    is_nat_trans X C B' D' g' /\ is_nat_trans X C Cc' D' n' /\
    (functor_cat X C).comp A' A Cc f a = (functor_cat X C).comp A' Cc' Cc c f' /\
    (functor_cat X C).comp A' A B m a = (functor_cat X C).comp A' B' B b m' /\
    (functor_cat X C).comp A' B' D' g' m' =
      (functor_cat X C).comp A' Cc' D' n' f' /\
    (functor_cat X C).comp Cc' D' D d n' = (functor_cat X C).comp Cc' Cc D n c /\
    (functor_cat X C).comp B' D' D d g' = (functor_cat X C).comp B' B D g b /\
    (functor_cat X C).comp A B D g m = (functor_cat X C).comp A Cc D n f /\
    (!x. x IN X.obj ==>
       is_weak_vk_square C M0 (A.fobj x) (B.fobj x) (Cc.fobj x) (D.fobj x)
         (m x) (f x) (g x) (n x)) /\
    (!x. x IN X.obj ==>
       is_pullback C (A'.fobj x, Cc'.fobj x, A.fobj x, Cc.fobj x)
         (f x, c x) (f' x, a x)) /\
    (!x. x IN X.obj ==>
       is_pullback C (A'.fobj x, B'.fobj x, A.fobj x, B.fobj x)
         (m x, b x) (m' x, a x)) /\
    (!x. x IN X.obj ==>
       m x IN M0 /\ (f x IN M0 \/ b x IN M0 /\ c x IN M0 /\ d x IN M0)) /\
    (!x. x IN X.obj ==>
       ?P p q. is_pushout C (A'.fobj x, B'.fobj x, Cc'.fobj x, P)
                 (m' x, f' x) (p,q)) /\
    (!x. x IN X.obj ==>
       ?P p q. is_pullback C (P, D'.fobj x, Cc.fobj x, D.fobj x)
                 (n x, d x) (p,q)) /\
    (!x. x IN X.obj ==>
       ?P p q. is_pullback C (P, D'.fobj x, B.fobj x, D.fobj x)
                 (g x, d x) (p,q)) ==>
    (is_pushout (functor_cat X C) (A',B',Cc',D') (m',f') (n',g') <=>
     is_pullback (functor_cat X C) (Cc',D',Cc,D) (n,d) (n',c) /\
     is_pullback (functor_cat X C) (B',D',B,D) (g,d) (g',b))
Proof
  rpt gen_tac >> strip_tac >>
  `!x. x IN X.obj ==>
     (is_pushout C (A'.fobj x, B'.fobj x, Cc'.fobj x, D'.fobj x)
        (m' x, f' x) (n' x, g' x) <=>
      is_pullback C (Cc'.fobj x, D'.fobj x, Cc.fobj x, D.fobj x)
        (n x, d x) (n' x, c x) /\
      is_pullback C (B'.fobj x, D'.fobj x, B.fobj x, D.fobj x)
        (g x, d x) (g' x, b x))`
    by (rpt strip_tac >>
        qpat_x_assum `!x. x IN X.obj ==> is_weak_vk_square _ _ _ _ _ _ _ _ _ _`
          (qspec_then `x` mp_tac) >>
        simp[fagt_4_13_wvk_def] >> strip_tac >>
        first_x_assum (qspecl_then
          [`A'.fobj x`,`B'.fobj x`,`Cc'.fobj x`,`D'.fobj x`,
           `a x`,`b x`,`c x`,`d x`,`m' x`,`f' x`,`g' x`,`n' x`] mp_tac) >>
        (impl_tac
         >- (imp_res_tac fagt_4_15_c3_aux_ev >>
             imp_res_tac fagt_4_15_c3_aux_fo >>
             imp_res_tac fagt_4_15_c3_aux_nt >> simp[])) >>
        simp[]) >>
  eq_tac >> strip_tac
  >- (qspecl_then [`X`,`C`,`A'`,`Cc'`,`B'`,`D'`,`f'`,`m'`,`g'`,`n'`]
        mp_tac fagt_4_15_c3_aux_po_pw >>
      (impl_tac >- simp[]) >> strip_tac >>
      conj_tac >> irule fagt_4_15_c3_aux_pb_fc >> simp[] >> metis_tac[]) >>
  qspecl_then [`X`,`C`,`D`,`Cc`,`D'`,`Cc'`,`n`,`d`,`c`,`n'`]
    mp_tac fagt_4_15_c3_aux_pb_pw >>
  (impl_tac >- simp[]) >> strip_tac >>
  qspecl_then [`X`,`C`,`D`,`B`,`D'`,`B'`,`g`,`d`,`b`,`g'`]
    mp_tac fagt_4_15_c3_aux_pb_pw >>
  (impl_tac >- simp[]) >> strip_tac >>
  irule fagt_4_15_c3_aux_po_fc >> simp[]
QED

(* aux for 4.15(3), step 7 GAP: pushouts along M-functor transformations are weak VK squares *)
Theorem fagt_4_15_c3_aux_m9:
  !X C M A B Cc D m f g n.
    is_category X /\ is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_pushout (functor_cat X C) (A,B,Cc,D) (m,f) (n,g) /\
    m IN m_fun_trans X M ==>
    is_weak_vk_square (functor_cat X C) (m_fun_trans X M) A B Cc D m f g n
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[fagt_4_13_wvk_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> disch_then (strip_assume_tac o
    REWRITE_RULE [cj 1 fagt_4_15_c3_aux_fc, cj 2 fagt_4_15_c3_aux_fc]) >>
  drule_then strip_assume_tac fagt_4_15_c3_aux_po_typ >>
  `!x. x IN X.obj ==>
     is_pushout C (A.fobj x, B.fobj x, Cc.fobj x, D.fobj x)
       (m x, f x) (n x, g x)`
    by (qspecl_then [`X`,`C`,`M`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`]
          mp_tac fagt_4_15_c3_aux_po_M >> simp[]) >>
  `!x. x IN X.obj ==>
     is_weak_vk_square C M (A.fobj x) (B.fobj x) (Cc.fobj x) (D.fobj x)
       (m x) (f x) (g x) (n x)`
    by (rpt strip_tac >>
        drule_then irule (cj 9 (iffLR fagt_4_13_def)) >>
        fs[fagt_4_15_c3_aux_mem]) >>
  `!x. x IN X.obj ==>
     is_pullback C (A'.fobj x, B'.fobj x, A.fobj x, B.fobj x)
       (m x, b x) (m' x, a x)`
    by (qspecl_then [`X`,`C`,`M`,`A'`,`B'`,`A`,`B`,`m`,`b`,`m'`,`a`]
          mp_tac fagt_4_15_c3_aux_pb_M >> simp[]) >>
  `m' IN m_fun_trans X M /\ n IN m_fun_trans X M`
    by metis_tac[fagt_4_15_c3_aux_m7, fagt_4_15_c3_aux_m8] >>
  `!x. x IN X.obj ==>
     ?P p q. is_pushout C (A'.fobj x, B'.fobj x, Cc'.fobj x, P)
               (m' x, f' x) (p,q)`
    by (rpt strip_tac >>
        qspecl_then [`X`,`C`,`M`,`A'`,`B'`,`Cc'`,`m'`,`f'`,`x`]
          mp_tac fagt_4_15_c3_aux_ex_po >> simp[]) >>
  `!x. x IN X.obj ==>
     ?P p q. is_pullback C (P, D'.fobj x, Cc.fobj x, D.fobj x)
               (n x, d x) (p,q)`
    by (rpt strip_tac >>
        qspecl_then [`X`,`C`,`M`,`D'`,`Cc`,`D`,`n`,`d`,`x`]
          mp_tac fagt_4_15_c3_aux_ex_pb >> simp[]) >>
  `f IN m_fun_trans X M \/ c IN m_fun_trans X M` by simp[] >>
  `!x. x IN X.obj ==>
     is_pullback C (A'.fobj x, Cc'.fobj x, A.fobj x, Cc.fobj x)
       (f x, c x) (f' x, a x)`
    by (qspecl_then [`X`,`C`,`M`,`A'`,`Cc'`,`A`,`Cc`,`f`,`c`,`f'`,`a`]
          mp_tac fagt_4_15_c3_aux_pb_M >> simp[]) >>
  `g IN m_fun_trans X M \/ d IN m_fun_trans X M`
    by metis_tac[fagt_4_15_c3_aux_m7] >>
  `!x. x IN X.obj ==>
     ?P p q. is_pullback C (P, D'.fobj x, B.fobj x, D.fobj x)
               (g x, d x) (p,q)`
    by (rpt strip_tac >>
        qspecl_then [`X`,`C`,`M`,`D'`,`B`,`D`,`g`,`d`,`x`]
          mp_tac fagt_4_15_c3_aux_ex_pb >> simp[]) >>
  `!x. x IN X.obj ==>
     m x IN M /\ (f x IN M \/ b x IN M /\ c x IN M /\ d x IN M)`
    by (fs[fagt_4_15_c3_aux_mem]) >>
  qspecl_then [`X`,`C`,`M`,`A`,`B`,`Cc`,`D`,`A'`,`B'`,`Cc'`,`D'`,
               `m`,`f`,`g`,`n`,`a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`]
    mp_tac fagt_4_15_c3_aux_cube >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

(* aux for 4.15(3), step 7 GAP: pushouts along M-functor transformations are VK squares *)
Theorem fagt_4_15_c3_aux_m10:
  !(X : ('m1,'o1) cat) (C : ('m2,'o2) cat) M A B Cc D m f g n.
    is_category X /\ is_category C /\ is_adhesive_hlr_category C M /\
    (!B Cc D f g.
       B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom Cc D /\ g IN C.hom B D ==>
       ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) /\
    is_pushout (functor_cat X C) (A,B,Cc,D) (m,f) (n,g) /\
    (m IN m_fun_trans X M \/ f IN m_fun_trans X M) ==>
    is_van_kampen_square (functor_cat X C) A B Cc D m f g n
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[fagt_4_1_def] >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  rpt gen_tac >> disch_then (strip_assume_tac o
    REWRITE_RULE [cj 1 fagt_4_15_c3_aux_fc, cj 2 fagt_4_15_c3_aux_fc]) >>
  drule_then strip_assume_tac fagt_4_8_c1_aux_13 >>
  drule_then strip_assume_tac fagt_4_15_c3_aux_po_typ >>
  `!x. x IN X.obj ==>
     is_pushout C (A.fobj x, B.fobj x, Cc.fobj x, D.fobj x)
       (m x, f x) (n x, g x)`
    by (qspecl_then [`X`,`C`,`M`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`]
          mp_tac fagt_4_15_c3_aux_po_M >> simp[]) >>
  `!x. x IN X.obj ==>
     is_weak_vk_square C UNIV (A.fobj x) (B.fobj x) (Cc.fobj x) (D.fobj x)
       (m x) (f x) (g x) (n x)`
    by (rpt strip_tac >> irule fagt_4_15_c3_aux_vk_wvk >>
        qpat_x_assum `is_adhesive_hlr_category C M`
          (irule o cj 9 o REWRITE_RULE [fagt_4_9_def]) >>
        fs[fagt_4_15_c3_aux_mem]) >>
  `!F1 F2 F3 u v x.
     is_functor X C F1 /\ is_functor X C F2 /\ is_functor X C F3 /\
     is_nat_trans X C F2 F3 u /\ is_nat_trans X C F1 F3 v /\ x IN X.obj ==>
     ?P p q. is_pullback C (P, F1.fobj x, F2.fobj x, F3.fobj x)
               (u x, v x) (p,q)`
    by (rpt strip_tac >> irule fagt_4_15_c3_aux_ex_pb_all >>
        simp[] >> metis_tac[]) >>
  `!x. x IN X.obj ==>
     is_pullback C (A'.fobj x, B'.fobj x, A.fobj x, B.fobj x)
       (m x, b x) (m' x, a x)`
    by (qspecl_then [`X`,`C`,`B`,`A`,`B'`,`A'`,`m`,`b`,`a`,`m'`]
          mp_tac fagt_4_15_c3_aux_pb_pw >> simp[]) >>
  `!x. x IN X.obj ==>
     is_pullback C (A'.fobj x, Cc'.fobj x, A.fobj x, Cc.fobj x)
       (f x, c x) (f' x, a x)`
    by (qspecl_then [`X`,`C`,`Cc`,`A`,`Cc'`,`A'`,`f`,`c`,`a`,`f'`]
          mp_tac fagt_4_15_c3_aux_pb_pw >> simp[]) >>
  `m' IN m_fun_trans X M \/ f' IN m_fun_trans X M`
    by metis_tac[fagt_4_15_c3_aux_m8] >>
  `!x. x IN X.obj ==>
     ?P p q. is_pushout C (A'.fobj x, B'.fobj x, Cc'.fobj x, P)
               (m' x, f' x) (p,q)`
    by (rpt strip_tac >>
        qspecl_then [`X`,`C`,`M`,`A'`,`B'`,`Cc'`,`m'`,`f'`,`x`]
          mp_tac fagt_4_15_c3_aux_ex_po >> simp[]) >>
  qspecl_then [`X`,`C`,`UNIV : 'm2 set`,`A`,`B`,`Cc`,`D`,`A'`,`B'`,`Cc'`,`D'`,
               `m`,`f`,`g`,`n`,`a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`]
    mp_tac fagt_4_15_c3_aux_cube >>
  (impl_tac >- (simp[])) >>
  disch_then ACCEPT_TAC
QED

(* Thm 4.15(3) p88 l34 | deps: Def 4.9, Def 4.13, Def 4.1, Def A.36, Def A.35, Def A.33, Fact A.37, Claim A.37-c1, Claim A.37-c2, Def A.17, Def A.22 | proof: book *)
Theorem fagt_4_15_c3:
  (!(X : ('m1,'o1) cat) (C : ('m2,'o2) cat) M.
     is_category X /\ is_category C /\ is_weak_adhesive_hlr_category C M ==>
     is_weak_adhesive_hlr_category (functor_cat X C) (m_fun_trans X M)) /\
  (!(X : ('m1,'o1) cat) (C : ('m2,'o2) cat) M.
     is_category X /\ is_category C /\ is_adhesive_hlr_category C M /\
     (!B Cc D f g.
        B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
        f IN C.hom Cc D /\ g IN C.hom B D ==>
        ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) ==>
     is_adhesive_hlr_category (functor_cat X C) (m_fun_trans X M))
Proof
  conj_tac >> rpt gen_tac >> strip_tac
  >- (rewrite_tac[fagt_4_13_def, cj 1 fagt_4_15_c3_aux_fc, cj 2 fagt_4_15_c3_aux_fc] >> rpt conj_tac
      (* 6 *)
      >- metis_tac[fagt_4_15_c3_aux_m1]
      >- metis_tac[fagt_4_15_c3_aux_m2]
      >- metis_tac[fagt_4_15_c3_aux_m3]
      >- metis_tac[fagt_4_15_c3_aux_m4]
      (* 7 *)
      >- metis_tac[fagt_4_15_c3_aux_m5]
      >- metis_tac[fagt_4_15_c3_aux_m6]
      >- metis_tac[fagt_4_15_c3_aux_m7]
      >- metis_tac[fagt_4_15_c3_aux_m8]
      >- metis_tac[fagt_4_15_c3_aux_m9]) >>
  drule_then strip_assume_tac fagt_4_8_c1_aux_13 >>
  rewrite_tac[fagt_4_9_def, cj 1 fagt_4_15_c3_aux_fc, cj 2 fagt_4_15_c3_aux_fc] >> rpt conj_tac
  (* 6 *)
  >- metis_tac[fagt_4_15_c3_aux_m1]
  >- metis_tac[fagt_4_15_c3_aux_m2]
  >- metis_tac[fagt_4_15_c3_aux_m3]
  >- metis_tac[fagt_4_15_c3_aux_m4]
  (* 7 *)
  >- metis_tac[fagt_4_15_c3_aux_m5]
  >- metis_tac[fagt_4_15_c3_aux_m6]
  >- metis_tac[fagt_4_15_c3_aux_m7]
  >- metis_tac[fagt_4_15_c3_aux_m8] >>
  rpt strip_tac >> irule fagt_4_15_c3_aux_m10 >> simp[] >>
  qexists_tac `M` >> simp[]
QED
