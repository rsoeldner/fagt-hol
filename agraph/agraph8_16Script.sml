Theory agraph8_16

Ancestors agraph4_11c9 agraph4_11c8 agraph8_14 agraph8_14Aux agraph8_12 agraph8_11c2 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 catA_23 catA_1b catA_1 graph2_3 graph2_2b graph2_2 pred_set

(* aux for 8.16: a pullback stays a pullback when its corner is replaced along an isomorphism *)
Theorem fagt_8_16_aux_1:
  !(C : ('o,'m) cat) A A' B Cc D f g f0 g0 u.
    is_category C /\ is_pullback C (A',B,Cc,D) (f,g) (f0,g0) /\ iso C A A' u ==>
    is_pullback C (A,B,Cc,D) (f,g) (C.comp A A' B f0 u, C.comp A A' Cc g0 u)
Proof
  rpt strip_tac >>
  qspecl_then [`op_cat C`,`D`,`B`,`Cc`,`A'`,`A`,`g`,`f`,`g0`,`f0`,`u`]
    mp_tac (cj 2 fagt_A_18_c1) >>
  impl_tac
  >- (simp[fagt_2_27_aux_1, fagt_2_27_aux_3, GSYM fagt_2_27_aux_2] >>
      fs[fagt_2_13_def, fagt_A_9_def] >> metis_tac[]) >>
  simp[fagt_2_27_aux_4, GSYM fagt_2_27_aux_2]
QED

(* aux for 8.16: a pushout is a pullback as soon as one pushout of the same span is *)
Theorem fagt_8_16_aux_2:
  !(C : ('o,'m) cat) A B Cc D0 D m f n0 g0 n g.
    is_category C /\
    is_pushout C (A,B,Cc,D0) (m,f) (n0,g0) /\
    is_pullback C (A,B,Cc,D0) (n0,g0) (m,f) /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) ==>
    is_pullback C (A,B,Cc,D) (n,g) (m,f)
Proof
  rpt strip_tac >>
  qspecl_then [`C`,`A`,`B`,`Cc`,`D0`,`D`,`m`,`f`,`n0`,`g0`,`n`,`g`]
    mp_tac (cj 1 fagt_A_18_c1) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `x` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `mono C D0 D x` by metis_tac[fagt_2_14_c2_aux_1] >>
  qpat_x_assum `is_pushout C (A,B,Cc,D) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `is_pullback C _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  REWRITE_TAC [fagt_A_22_def] >> ASM_REWRITE_TAC [] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum irule >> ASM_REWRITE_TAC [] >>
  `C.comp X Cc D0 n0 k IN C.hom X D0 /\ C.comp X B D0 g0 h IN C.hom X D0` by
    metis_tac[fagt_8_14_aux_cat_comp] >>
  `C.comp X D0 D x (C.comp X Cc D0 n0 k) = C.comp X D0 D x (C.comp X B D0 g0 h)` by
    (`C.comp X D0 D x (C.comp X Cc D0 n0 k) =
      C.comp X Cc D (C.comp Cc D0 D x n0) k` by
       metis_tac[fagt_8_14_aux_cat_assoc] >>
     `C.comp X D0 D x (C.comp X B D0 g0 h) =
      C.comp X B D (C.comp B D0 D x g0) h` by
       metis_tac[fagt_8_14_aux_cat_assoc] >>
     ASM_REWRITE_TAC []) >>
  qpat_x_assum `mono C D0 D x`
    (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  first_x_assum irule >> ASM_REWRITE_TAC [] >> metis_tac[]
QED

(* aux for 8.16: a comparison map into an injective map that covers it is bijective *)
Theorem fagt_8_16_aux_3:
  !u p f A P B.
    INJ u A P /\ INJ p P B /\ (!a. a IN A ==> p (u a) = f a) /\
    (!z. z IN P ==> ?a. a IN A /\ f a = p z) ==>
    BIJ u A P
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 8.16: the covering condition of aux_3 from a pushout of sets *)
Theorem fagt_8_16_aux_4:
  !(A : 'a set) B C f g D f' g' P p q.
    spo A B C f g D f' g' /\ INJ f A B /\
    (!z. z IN P ==> p z IN B /\ q z IN C /\ g' (p z) = f' (q z)) ==>
    !z. z IN P ==> ?a. a IN A /\ f a = p z
Proof
  rpt strip_tac >>
  `!a1 a2. a1 IN A /\ a2 IN A /\ f a1 = f a2 ==> a1 = a2` by
    (fs[INJ_DEF] >> metis_tac[]) >>
  drule spo_props_3 >>
  disch_then (qspecl_then [`p z`,`q z`] mp_tac) >>
  simp[EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 8.16: the comparison map into the pullback of a set pushout is bijective *)
Theorem fagt_8_16_aux_5:
  !(A : 'a set) B C f g D f' g' P u p q.
    spo A B C f g D f' g' /\ INJ f A B /\ INJ u A P /\ INJ p P B /\
    (!a. a IN A ==> p (u a) = f a) /\
    (!z. z IN P ==> p z IN B /\ q z IN C /\ g' (p z) = f' (q z)) ==>
    BIJ u A P
Proof
  rpt strip_tac >>
  `!z. z IN P ==> ?a. a IN A /\ f a = p z` by
    (match_mp_tac fagt_8_16_aux_4 >> metis_tac[]) >>
  qspecl_then [`u`,`p`,`f`,`A`,`P`,`B`] mp_tac fagt_8_16_aux_3 >>
  ASM_REWRITE_TAC []
QED

(* aux for 8.16: a composite, pointwise on the graph parts *)
Theorem fagt_8_16_aux_6:
  !SIG Sd P Q R a b h.
    (AGraphs SIG Sd).comp P Q R a b = h ==>
    (!v. v IN (FST P).VG ==> (FST a).fVG ((FST b).fVG v) = (FST h).fVG v) /\
    (!v. v IN (FST P).EG ==> (FST a).fEG ((FST b).fEG v) = (FST h).fEG v) /\
    (!v. v IN (FST P).ENA ==> (FST a).fENA ((FST b).fENA v) = (FST h).fENA v) /\
    (!v. v IN (FST P).EEA ==> (FST a).fEEA ((FST b).fEEA v) = (FST h).fEEA v)
Proof
  rw[fagt_8_6_def] >> simp[egmor_comp_def]
QED

(* aux for 8.16: a morphism maps the graph parts into the graph parts *)
Theorem fagt_8_16_aux_7:
  !SIG Sd P Q h.
    h IN (AGraphs SIG Sd).hom P Q ==>
    (!v. v IN (FST P).VG ==> (FST h).fVG v IN (FST Q).VG) /\
    (!v. v IN (FST P).EG ==> (FST h).fEG v IN (FST Q).EG) /\
    (!v. v IN (FST P).ENA ==> (FST h).fENA v IN (FST Q).ENA) /\
    (!v. v IN (FST P).EEA ==> (FST h).fEEA v IN (FST Q).EEA)
Proof
  rw[fagt_8_6_def] >> fs[fagt_8_4_mor_def, fagt_8_1_egmor_def]
QED

(* aux for 8.16: the constructed pushout of Fact 8.12 is a pullback *)
Theorem fagt_8_16_aux_8:
  !(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     B Cc m f D0 n0 g0.
    is_M_attr_mor SIG Sd A B m /\ f IN (AGraphs SIG Sd).hom A Cc /\
    apo A B Cc m f D0 n0 g0 ==>
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D0) (n0,g0) (m,f)
Proof
  rpt strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`,`D0`,`n0`,`g0`] mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qspecl_then [`SIG`,`Sd`,`B`,`Cc`,`D0`,`n0`,`g0`] mp_tac (cj 1 fagt_8_14) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`P`,`p`,`q`] strip_assume_tac) >>
  qpat_assum `is_pullback _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  first_x_assum (qspecl_then [`A`,`m`,`f`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `u` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `is_M_attr_mor SIG Sd A P u` by
    (qspecl_then [`SIG`,`Sd`,`A`,`P`,`B`,`u`,`p`] mp_tac fagt_4_11_c8_aux_decomp >>
     ASM_REWRITE_TAC []) >>
  `iso (AGraphs SIG Sd) A P u` suffices_by
    (strip_tac >>
     qspecl_then [`AGraphs SIG Sd`,`A`,`P`,`B`,`Cc`,`D0`,`n0`,`g0`,`p`,`q`,`u`]
       mp_tac fagt_8_16_aux_1 >>
     impl_tac >- ASM_REWRITE_TAC [fagt_8_12_aux_cat] >>
     ASM_REWRITE_TAC []) >>
  irule (cj 1 fagt_8_11_c2) >>
  qspecl_then [`SIG`,`Sd`,`A`,`P`,`u`] mp_tac fagt_8_12_aux_vd >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  ASM_REWRITE_TAC [] >>
  qspecl_then [`SIG`,`Sd`,`A`,`P`,`B`,`p`,`u`,`m`] mp_tac fagt_8_16_aux_6 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`P`,`B`,`Cc`,`D0`,`g0`,`p`,`n0`,`q`] mp_tac fagt_8_12_aux_commpt >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`P`,`B`,`p`] mp_tac fagt_8_16_aux_7 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`P`,`Cc`,`q`] mp_tac fagt_8_16_aux_7 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  rpt (qpat_x_assum `is_M_attr_mor _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_8_10_def])) >>
  qpat_x_assum `apo _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [apo_def]) >>
  rpt conj_tac >>
  FIRST [
    (qspecl_then [`(FST A).VG`,`(FST B).VG`,`(FST Cc).VG`,`(FST m).fVG`,`(FST f).fVG`,
                    `(FST D0).VG`,`(FST n0).fVG`,`(FST g0).fVG`,`(FST P).VG`,
                    `(FST u).fVG`,`(FST p).fVG`,`(FST q).fVG`] mp_tac fagt_8_16_aux_5 >>
      impl_tac >- (ASM_REWRITE_TAC [] >> rpt strip_tac >> res_tac) >>
      disch_then ACCEPT_TAC),
    (qspecl_then [`(FST A).EG`,`(FST B).EG`,`(FST Cc).EG`,`(FST m).fEG`,`(FST f).fEG`,
                    `(FST D0).EG`,`(FST n0).fEG`,`(FST g0).fEG`,`(FST P).EG`,
                    `(FST u).fEG`,`(FST p).fEG`,`(FST q).fEG`] mp_tac fagt_8_16_aux_5 >>
      impl_tac >- (ASM_REWRITE_TAC [] >> rpt strip_tac >> res_tac) >>
      disch_then ACCEPT_TAC),
    (qspecl_then [`(FST A).ENA`,`(FST B).ENA`,`(FST Cc).ENA`,`(FST m).fENA`,`(FST f).fENA`,
                    `(FST D0).ENA`,`(FST n0).fENA`,`(FST g0).fENA`,`(FST P).ENA`,
                    `(FST u).fENA`,`(FST p).fENA`,`(FST q).fENA`] mp_tac fagt_8_16_aux_5 >>
      impl_tac >- (ASM_REWRITE_TAC [] >> rpt strip_tac >> res_tac) >>
      disch_then ACCEPT_TAC),
    (qspecl_then [`(FST A).EEA`,`(FST B).EEA`,`(FST Cc).EEA`,`(FST m).fEEA`,`(FST f).fEEA`,
                    `(FST D0).EEA`,`(FST n0).fEEA`,`(FST g0).fEEA`,`(FST P).EEA`,
                    `(FST u).fEEA`,`(FST p).fEEA`,`(FST q).fEEA`] mp_tac fagt_8_16_aux_5 >>
      impl_tac >- (ASM_REWRITE_TAC [] >> rpt strip_tac >> res_tac) >>
      disch_then ACCEPT_TAC)]
QED
