Theory agraph8_16

Ancestors agraph11_5 agraph9_19u1 agraph4_11c9 agraph4_11c8 agraph8_14 agraph8_14Aux agraph8_12 agraph8_11c2 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 catA_23 catA_1b catA_1 graph2_3 graph2_2b graph2_2 pred_set pair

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

(* aux for 8.16: the untyped case *)
Theorem fagt_8_16_aux_9:
  !(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     B Cc D m f n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) /\
    is_M_attr_mor SIG Sd A B m ==>
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (n,g) (m,f)
Proof
  rpt strip_tac >>
  `f IN (AGraphs SIG Sd).hom A Cc` by
    (qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def])) >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`D0`,`n0`,`g0`] strip_assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`,`D0`,`n0`,`g0`] mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`,`D0`,`n0`,`g0`] mp_tac fagt_8_16_aux_8 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`AGraphs SIG Sd`,`A`,`B`,`Cc`,`D0`,`D`,`m`,`f`,`n0`,`g0`,`n`,`g`]
    mp_tac fagt_8_16_aux_2 >>
  ASM_REWRITE_TAC [fagt_8_12_aux_cat]
QED

(* aux for 8.16: the class M of Def 11.5 is the class M of 4.11-c8 *)
Theorem fagt_8_16_aux_10:
  !SIG Sd zc TG. agraphs_atg_M SIG Sd zc TG = atg_M SIG Sd zc TG
Proof
  simp[fagt_11_5_ag_def, ag919_M_def, atg_M_def, EXTENSION, EXISTS_PROD] >>
  metis_tac[]
QED

(* aux for 8.16: the typed case, by the slice constructions *)
Theorem fagt_8_16_aux_11:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) A B Cc D m f n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (m,f) (n,g) /\
    m IN atg_M SIG Sd zc TG ==>
    is_pullback (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (n,g) (m,f)
Proof
  rpt strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    (qpat_x_assum `m IN atg_M _ _ _ _` mp_tac >> simp[atg_M_def] >> strip_tac >>
     fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def]) >>
  `A IN (AGraphs_ATG SIG Sd zc TG).obj /\
   m IN (AGraphs_ATG SIG Sd zc TG).hom A B /\ f IN (AGraphs_ATG SIG Sd zc TG).hom A Cc` by
    (qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> ASM_REWRITE_TAC []) >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `?AG0 t0. A = (AG0,t0)` by metis_tac[pair_CASES] >>
  `?AG1 t1. B = (AG1,t1)` by metis_tac[pair_CASES] >>
  `?AG2 t2. Cc = (AG2,t2)` by metis_tac[pair_CASES] >> gvs[] >>
  `?mm. m = ((AG0,t0),(mm,(AG1,t1))) /\
        is_M_typed_mor SIG Sd zc TG AG0 t0 AG1 t1 mm` by
    metis_tac[fagt_4_11_c8_aux_M] >>
  `?ff. f = ((AG0,t0),(ff,(AG2,t2))) /\
        is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 ff` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  gvs[] >>
  `is_M_attr_mor SIG Sd AG0 AG1 mm /\ ff IN (AGraphs SIG Sd).hom AG0 AG2 /\
   is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG1 t1 mm` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def] >>
  qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`mm`,`ff`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`AG3`,`n0`,`g0`] strip_assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`AG0`,`t0`,`AG1`,`t1`,`AG2`,`t2`,`mm`,`ff`,`AG3`,`n0`,`g0`]
    mp_tac (cj 5 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `t3` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`AG0`,`t0`,`AG1`,`t1`,`AG2`,`t2`,`mm`,`ff`,`AG3`,`n0`,`g0`,`t3`]
    mp_tac (cj 6 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`mm`,`ff`,`AG3`,`n0`,`g0`] mp_tac fagt_8_16_aux_8 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj /\
   t1 IN (AGraphs SIG Sd).hom AG1 (TG, final_alg_on zc SIG) /\
   t2 IN (AGraphs SIG Sd).hom AG2 (TG, final_alg_on zc SIG) /\
   (AGraphs SIG Sd).comp AG0 AG1 (TG, final_alg_on zc SIG) t1 mm = t0` by
    (fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >> fs[fagt_8_6_def]) >>
  qspecl_then [`AGraphs SIG Sd`,`(TG, final_alg_on zc SIG)`,`AG0`,`AG1`,`AG2`,`AG3`,
               `n0`,`g0`,`mm`,`ff`,`t1`,`t2`,`t3`] mp_tac fagt_A_23_aux_slice >>
  impl_tac >- ASM_REWRITE_TAC [fagt_8_12_aux_cat] >>
  ASM_REWRITE_TAC [GSYM fagt_8_8_def] >> strip_tac >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AG0,t0)`,`(AG1,t1)`,`(AG2,t2)`,`(AG3,t3)`,`D`,
               `((AG0,t0),(mm,(AG1,t1)))`,`((AG0,t0),(ff,(AG2,t2)))`,
               `((AG2,t2),(n0,(AG3,t3)))`,`((AG1,t1),(g0,(AG3,t3)))`,`n`,`g`]
    mp_tac fagt_8_16_aux_2 >>
  ASM_REWRITE_TAC []
QED

(* Fact 8.16 p180 l48 | deps: Def 8.10, Fact 8.12, Fact 8.14, Fact 2.17, Fact 2.23, Fact A.19, Fact A.23, Def 8.6, Def 8.8, Claim A.19-c1, Claim A.18-c1, Claim 2.14-c2, Claim 4.11-c8, Def 11.5, Def 2.16, Def 2.22 | proof: own *)
Theorem fagt_8_16:
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      B Cc D m f n g.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) /\
     is_M_attr_mor SIG Sd A B m ==>
     is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (n,g) (m,f)) /\
  (!(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) A B Cc D m f n g.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (m,f) (n,g) /\
     m IN agraphs_atg_M SIG Sd zc TG ==>
     is_pullback (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (n,g) (m,f))
Proof
  conj_tac
  >- (rpt strip_tac >> irule fagt_8_16_aux_9 >> ASM_REWRITE_TAC [])
  >> rpt strip_tac >> irule fagt_8_16_aux_11 >>
  ASM_REWRITE_TAC [GSYM fagt_8_16_aux_10]
QED
