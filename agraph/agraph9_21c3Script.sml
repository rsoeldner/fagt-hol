Theory agraph9_21c3

Ancestors agraph9_21c2 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_8 algB_7 algB_1 catA_1 pred_set list

(* aux for 9.21-c3: an attributed graph morphism surjective in every component and carrier *)
Definition surj_amor_def:
  surj_amor (P : ('vg1,'eg1,'vd1,'ena1,'eea1) egraph # ('a,'o,'s) alg)
            (Q : ('vg2,'eg2,'vd2,'ena2,'eea2) egraph # ('b,'o,'s) alg) f <=>
    SURJ (FST f).fVG (FST P).VG (FST Q).VG /\
    SURJ (FST f).fVD (FST P).VD (FST Q).VD /\
    SURJ (FST f).fEG (FST P).EG (FST Q).EG /\
    SURJ (FST f).fENA (FST P).ENA (FST Q).ENA /\
    SURJ (FST f).fEEA (FST P).EEA (FST Q).EEA /\
    (!s. SURJ (SND f s) ((SND P).carrier s) ((SND Q).carrier s))
End

(* aux for 9.21-c3: an attributed graph morphism injective in every component and carrier *)
Definition inj_amor_def:
  inj_amor (P : ('vg1,'eg1,'vd1,'ena1,'eea1) egraph # ('a,'o,'s) alg)
           (Q : ('vg2,'eg2,'vd2,'ena2,'eea2) egraph # ('b,'o,'s) alg) f <=>
    INJ (FST f).fVG (FST P).VG (FST Q).VG /\
    INJ (FST f).fVD (FST P).VD (FST Q).VD /\
    INJ (FST f).fEG (FST P).EG (FST Q).EG /\
    INJ (FST f).fENA (FST P).ENA (FST Q).ENA /\
    INJ (FST f).fEEA (FST P).EEA (FST Q).EEA /\
    (!s. INJ (SND f s) ((SND P).carrier s) ((SND Q).carrier s))
End

(* aux for 9.21-c3: the class E_0 of AGraphs_ATG *)
Definition agE0_def:
  agE0 SIG Sd zc TG =
    {M | M IN (AGraphs_ATG SIG Sd zc TG).hom (FST M) (SND (SND M)) /\
         surj_amor (FST (FST M)) (FST (SND (SND M))) (FST (SND M))}
End

(* aux for 9.21-c3: the class M_0 of AGraphs_ATG *)
Definition agM0_def:
  agM0 SIG Sd zc TG =
    {M | M IN (AGraphs_ATG SIG Sd zc TG).hom (FST M) (SND (SND M)) /\
         inj_amor (FST (FST M)) (FST (SND (SND M))) (FST (SND M))}
End

(* aux for 9.21-c3: surjective morphisms are right-cancellable in AGraphs *)
Theorem fagt_9_21_c3_aux_epi:
  !SIG Sd A B C h f g.
    h IN (AGraphs SIG Sd).hom A B /\ surj_amor A B h /\
    f IN (AGraphs SIG Sd).hom B C /\ g IN (AGraphs SIG Sd).hom B C /\
    (AGraphs SIG Sd).comp A B C f h = (AGraphs SIG Sd).comp A B C g h ==>
    f = g
Proof
  rpt gen_tac >>
  PairCases_on `f` >> PairCases_on `g` >> PairCases_on `h` >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def,
       egmor_comp_def, surj_amor_def, SURJ_DEF, egmor_component_equality,
       FUN_EQ_THM] >>
  strip_tac >> rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 9.21-c3: injective morphisms are left-cancellable in AGraphs *)
Theorem fagt_9_21_c3_aux_mono:
  !SIG Sd A B C m f g.
    m IN (AGraphs SIG Sd).hom B C /\ inj_amor B C m /\
    f IN (AGraphs SIG Sd).hom A B /\ g IN (AGraphs SIG Sd).hom A B /\
    (AGraphs SIG Sd).comp A B C m f = (AGraphs SIG Sd).comp A B C m g ==>
    f = g
Proof
  rpt gen_tac >>
  PairCases_on `f` >> PairCases_on `g` >> PairCases_on `m` >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def,
       egmor_comp_def, inj_amor_def, INJ_DEF, egmor_component_equality,
       FUN_EQ_THM] >>
  strip_tac >> rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 9.21-c3: members of E_0 are epimorphisms of AGraphs_ATG *)
Theorem fagt_9_21_c3_aux_sepi:
  !SIG Sd zc TG P Q M.
    M IN agE0 SIG Sd zc TG /\ M IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
    epi (AGraphs_ATG SIG Sd zc TG) P Q M
Proof
  rw[agE0_def, fagt_A_12_epi_def, fagt_8_8_def, fagt_A_5_def] >>
  gvs[] >> metis_tac[fagt_9_21_c3_aux_epi]
QED

(* aux for 9.21-c3: members of M_0 are monomorphisms of AGraphs_ATG *)
Theorem fagt_9_21_c3_aux_smono:
  !SIG Sd zc TG P Q M.
    M IN agM0 SIG Sd zc TG /\ M IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
    mono (AGraphs_ATG SIG Sd zc TG) P Q M
Proof
  rw[agM0_def, fagt_A_12_def, fagt_8_8_def, fagt_A_5_def] >>
  gvs[] >> metis_tac[fagt_9_21_c3_aux_mono]
QED

(* aux for 9.21-c3: the e-part is surjective onto the image *)
Theorem fagt_9_21_c3_aux_surj:
  !SIG Sd A C f.
    f IN (AGraphs SIG Sd).hom A C ==>
    surj_amor A (img_K SIG Sd A C f) f
Proof
  rpt gen_tac >> PairCases_on `f` >> PairCases_on `A` >>
  simp[surj_amor_def, img_K_def, img_egraph_def, img_alg_def, SURJ_DEF,
       fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def, fagt_8_1_egmor_def,
       fagt_B_8_def] >>
  strip_tac >> rw[PULL_EXISTS] >> gvs[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]
QED

(* aux for 9.21-c3: the identity of the image is injective *)
Theorem fagt_9_21_c3_aux_inj:
  !SIG Sd A C f.
    f IN (AGraphs SIG Sd).hom A C ==>
    inj_amor (img_K SIG Sd A C f) C ((AGraphs SIG Sd).id (img_K SIG Sd A C f))
Proof
  rpt gen_tac >> PairCases_on `f` >> PairCases_on `A` >>
  simp[inj_amor_def, img_K_def, img_egraph_def, img_alg_def, INJ_DEF,
       fagt_8_6_def, egmor_id_def, fagt_8_4_mor_def, fagt_8_4_def,
       fagt_8_1_egmor_def, fagt_B_8_def] >>
  strip_tac >> rw[PULL_EXISTS] >> gvs[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]
QED

(* Claim 9.21-c3 p196 l1 | deps: Def 8.7, Def 8.8, Constr 9.21-c2 | proof: own *)
Theorem fagt_9_21_c3:
  !SIG Sd zc TG A tA C tC f KT e m.
    ((A, tA), (f, (C, tC))) IN (AGraphs_ATG SIG Sd zc TG).hom (A, tA) (C, tC) /\
    img_fact SIG Sd zc TG A tA C tC f = (KT, e, m) ==>
    e IN agE0 SIG Sd zc TG /\ m IN agM0 SIG Sd zc TG /\
    (!P Q M. M IN agE0 SIG Sd zc TG /\ M IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
             epi (AGraphs_ATG SIG Sd zc TG) P Q M) /\
    (!P Q M. M IN agM0 SIG Sd zc TG /\ M IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
             mono (AGraphs_ATG SIG Sd zc TG) P Q M)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_9_21_c2 >> strip_tac >>
  rpt conj_tac
  >- (fs[fagt_9_21_c2_def] >> gvs[agE0_def, fagt_8_8_def, fagt_A_5_def] >>
      metis_tac[fagt_9_21_c3_aux_surj, fagt_9_21_c2_aux_e])
  >- (fs[fagt_9_21_c2_def] >> gvs[agM0_def, fagt_8_8_def, fagt_A_5_def] >>
      metis_tac[fagt_9_21_c3_aux_inj, fagt_9_21_c2_aux_e])
  >- metis_tac[fagt_9_21_c3_aux_sepi]
  >- metis_tac[fagt_9_21_c3_aux_smono]
QED
