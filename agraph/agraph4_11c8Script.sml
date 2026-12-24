Theory agraph4_11c8

Ancestors agraph8_11c2 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_8 algB_7 algB_1 catA_1 hlr4_4 pred_set

(* the class M of Def 8.10 in AGraphs_ATG *)
Definition atg_M_def:
  atg_M SIG Sd zc TG =
    {m | ?AG1 t1 AG2 t2 f. m = ((AG1,t1),(f,(AG2,t2))) /\
                           is_M_typed_mor SIG Sd zc TG AG1 t1 AG2 t2 f}
End

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_inj:
  !f g A B. (!x. x IN A ==> f x IN B) /\ (!x. x IN A ==> g (f x) = x) ==> INJ f A B
Proof
  rw[INJ_DEF] >> metis_tac[]
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_bij:
  !f g A B. (!x. x IN A ==> f x IN B) /\ (!x. x IN A ==> g (f x) = x) /\
  (!y. y IN B ==> g y IN A) /\ (!y. y IN B ==> f (g y) = y) ==> BIJ f A B
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_inv_M:
  !SIG Sd P Q f g.
    f IN (AGraphs SIG Sd).hom P Q /\ g IN (AGraphs SIG Sd).hom Q P /\
    (AGraphs SIG Sd).comp P Q P g f = (AGraphs SIG Sd).id P /\
    (AGraphs SIG Sd).comp Q P Q f g = (AGraphs SIG Sd).id Q ==>
    is_M_attr_mor SIG Sd P Q f
Proof
  rpt strip_tac >> simp[fagt_8_10_def] >>
  `is_egmor (FST P) (FST Q) (FST f) /\ is_hom SIG (SND P) (SND Q) (SND f) /\
   is_egmor (FST Q) (FST P) (FST g) /\ is_hom SIG (SND Q) (SND P) (SND g) /\
   is_attr_graph SIG Sd (FST P) (SND P) /\ is_attr_graph SIG Sd (FST Q) (SND Q)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  fs[fagt_8_6_def, egmor_comp_def, egmor_id_def, pairTheory.PAIR_EQ,
     egmor_component_equality, FUN_EQ_THM] >>
  `!v. v IN (FST P).VG ==> (FST g).fVG ((FST f).fVG v) = v` by
    (rpt strip_tac >>
     qpat_x_assum `!v. (if v IN (FST P).VG then _ else _) = _`
       (qspec_then `v` mp_tac) >> simp[]) >>
  `!v. v IN (FST P).EG ==> (FST g).fEG ((FST f).fEG v) = v` by
    (rpt strip_tac >>
     qpat_x_assum `!v. (if v IN (FST P).EG then _ else _) = _`
       (qspec_then `v` mp_tac) >> simp[]) >>
  `!v. v IN (FST P).ENA ==> (FST g).fENA ((FST f).fENA v) = v` by
    (rpt strip_tac >>
     qpat_x_assum `!v. (if v IN (FST P).ENA then _ else _) = _`
       (qspec_then `v` mp_tac) >> simp[]) >>
  `!v. v IN (FST P).EEA ==> (FST g).fEEA ((FST f).fEEA v) = v` by
    (rpt strip_tac >>
     qpat_x_assum `!v. (if v IN (FST P).EEA then _ else _) = _`
       (qspec_then `v` mp_tac) >> simp[]) >>
  `!s x. x IN (SND P).carrier s ==> SND g s (SND f s x) = x` by
    (rpt strip_tac >>
     qpat_x_assum `!s x. (if x IN (SND P).carrier s then _ else _) = _`
       (qspecl_then [`s`,`x`] mp_tac) >> simp[]) >>
  `!s x. x IN (SND Q).carrier s ==> SND f s (SND g s x) = x` by
    (rpt strip_tac >>
     qpat_x_assum `!s x. (if x IN (SND Q).carrier s then _ else _) = _`
       (qspecl_then [`s`,`x`] mp_tac) >> simp[]) >>
  `!s x. x IN (SND P).carrier s ==> SND f s x IN (SND Q).carrier s` by
    fs[fagt_B_8_def] >>
  `!s x. x IN (SND Q).carrier s ==> SND g s x IN (SND P).carrier s` by
    fs[fagt_B_8_def] >>
  rpt conj_tac
  >- (qspecl_then [`(FST f).fVG`,`(FST g).fVG`,`(FST P).VG`,`(FST Q).VG`] match_mp_tac fagt_4_11_c8_aux_inj >>
      conj_tac >- (rpt strip_tac >> fs[fagt_8_1_egmor_def]) >> first_assum ACCEPT_TAC)
  >- (qspecl_then [`(FST f).fEG`,`(FST g).fEG`,`(FST P).EG`,`(FST Q).EG`] match_mp_tac fagt_4_11_c8_aux_inj >>
      conj_tac >- (rpt strip_tac >> fs[fagt_8_1_egmor_def]) >> first_assum ACCEPT_TAC)
  >- (qspecl_then [`(FST f).fENA`,`(FST g).fENA`,`(FST P).ENA`,`(FST Q).ENA`] match_mp_tac fagt_4_11_c8_aux_inj >>
      conj_tac >- (rpt strip_tac >> fs[fagt_8_1_egmor_def]) >> first_assum ACCEPT_TAC)
  >- (qspecl_then [`(FST f).fEEA`,`(FST g).fEEA`,`(FST P).EEA`,`(FST Q).EEA`] match_mp_tac fagt_4_11_c8_aux_inj >>
      conj_tac >- (rpt strip_tac >> fs[fagt_8_1_egmor_def]) >> first_assum ACCEPT_TAC)
  >- (rpt strip_tac >>
      qspecl_then [`SND f s`,`SND g s`,`(SND P).carrier s`,`(SND Q).carrier s`]
        match_mp_tac fagt_4_11_c8_aux_bij >> metis_tac[])
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_inj_dec:
  !f g h A B C.
    INJ h A C /\ INJ g B C /\ (!x. x IN A ==> f x IN B) /\
    (!x. x IN A ==> h x = g (f x)) ==> INJ f A B
Proof
  rw[INJ_DEF] >> metis_tac[]
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_bij_dec:
  !f g h A B C.
    BIJ h A C /\ INJ g B C /\ (!x. x IN A ==> f x IN B) /\
    (!x. x IN A ==> h x = g (f x)) /\ (!y. y IN B ==> g y IN C) ==>
    BIJ f A B
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_decomp:
  !SIG Sd P Q R f g.
    f IN (AGraphs SIG Sd).hom P Q /\
    is_M_attr_mor SIG Sd P R ((AGraphs SIG Sd).comp P Q R g f) /\
    is_M_attr_mor SIG Sd Q R g ==>
    is_M_attr_mor SIG Sd P Q f
Proof
  rpt strip_tac >>
  `is_egmor (FST P) (FST Q) (FST f) /\ is_hom SIG (SND P) (SND Q) (SND f)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `is_hom SIG (SND Q) (SND R) (SND g)` by
    fs[fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  `!s x. x IN (SND P).carrier s ==> SND f s x IN (SND Q).carrier s` by
    fs[fagt_B_8_def] >>
  `!s y. y IN (SND Q).carrier s ==> SND g s y IN (SND R).carrier s` by
    fs[fagt_B_8_def] >>
  `INJ (FST g).fVG (FST Q).VG (FST R).VG /\ INJ (FST g).fEG (FST Q).EG (FST R).EG /\
   INJ (FST g).fENA (FST Q).ENA (FST R).ENA /\
   INJ (FST g).fEEA (FST Q).EEA (FST R).EEA /\
   (!s. s IN SIG.sorts ==> BIJ (SND g s) ((SND Q).carrier s) ((SND R).carrier s))` by
    fs[fagt_8_10_def] >>
  `INJ (FST ((AGraphs SIG Sd).comp P Q R g f)).fVG (FST P).VG (FST R).VG /\
   INJ (FST ((AGraphs SIG Sd).comp P Q R g f)).fEG (FST P).EG (FST R).EG /\
   INJ (FST ((AGraphs SIG Sd).comp P Q R g f)).fENA (FST P).ENA (FST R).ENA /\
   INJ (FST ((AGraphs SIG Sd).comp P Q R g f)).fEEA (FST P).EEA (FST R).EEA /\
   (!s. s IN SIG.sorts ==>
      BIJ (SND ((AGraphs SIG Sd).comp P Q R g f) s) ((SND P).carrier s) ((SND R).carrier s))` by
    fs[fagt_8_10_def] >>
  `(!v. v IN (FST P).VG ==> (FST ((AGraphs SIG Sd).comp P Q R g f)).fVG v = (FST g).fVG ((FST f).fVG v)) /\
   (!v. v IN (FST P).EG ==> (FST ((AGraphs SIG Sd).comp P Q R g f)).fEG v = (FST g).fEG ((FST f).fEG v)) /\
   (!v. v IN (FST P).ENA ==> (FST ((AGraphs SIG Sd).comp P Q R g f)).fENA v = (FST g).fENA ((FST f).fENA v)) /\
   (!v. v IN (FST P).EEA ==> (FST ((AGraphs SIG Sd).comp P Q R g f)).fEEA v = (FST g).fEEA ((FST f).fEEA v)) /\
   (!s x. x IN (SND P).carrier s ==> SND ((AGraphs SIG Sd).comp P Q R g f) s x = SND g s (SND f s x))` by
    simp[fagt_8_6_def, egmor_comp_def] >>
  `!v. v IN (FST P).VG ==> (FST f).fVG v IN (FST Q).VG` by fs[fagt_8_1_egmor_def] >>
  `!v. v IN (FST P).EG ==> (FST f).fEG v IN (FST Q).EG` by fs[fagt_8_1_egmor_def] >>
  `!v. v IN (FST P).ENA ==> (FST f).fENA v IN (FST Q).ENA` by fs[fagt_8_1_egmor_def] >>
  `!v. v IN (FST P).EEA ==> (FST f).fEEA v IN (FST Q).EEA` by fs[fagt_8_1_egmor_def] >>
  simp[fagt_8_10_def] >> rpt conj_tac
  >- metis_tac[fagt_4_11_c8_aux_inj_dec]
  >- metis_tac[fagt_4_11_c8_aux_inj_dec]
  >- metis_tac[fagt_4_11_c8_aux_inj_dec]
  >- metis_tac[fagt_4_11_c8_aux_inj_dec]
  >- (rpt strip_tac >> metis_tac[fagt_4_11_c8_aux_bij_dec, BIJ_DEF])
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_hom:
  INJ zc SIG.sorts UNIV ==>
  (f IN (AGraphs_ATG SIG Sd zc TG).hom (AG1,t1) (AG2,t2) <=>
  ?m. f = ((AG1,t1),(m,(AG2,t2))) /\
      is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG2 t2 m)
Proof
  strip_tac >> simp[fagt_8_8_def, fagt_A_5_def, fagt_8_7_mor_def, fagt_8_7_def,
       fagt_8_7_atg_def] >>
  eq_tac >> rpt strip_tac >> gvs[] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >> metis_tac[]
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_memM:
  ((AG1,t1),(f,(AG2,t2))) IN atg_M SIG Sd zc TG <=>
  is_M_typed_mor SIG Sd zc TG AG1 t1 AG2 t2 f
Proof
  simp[atg_M_def] >> eq_tac >> rpt strip_tac >> gvs[]
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_comp:
  (AGraphs_ATG SIG Sd zc TG).comp (A,t1) (B,t2) (C,t3) ((B,t2),(n,(C,t3))) ((A,t1),(m,(B,t2))) =
  ((A,t1),((AGraphs SIG Sd).comp A B C n m,(C,t3)))
Proof
  simp[fagt_8_8_def, fagt_A_5_def]
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_memM_comp:
  (AGraphs_ATG SIG Sd zc TG).comp (A,t1) (B,t2) (C,t3) ((B,t2),(n,(C,t3))) ((A,t1),(m,(B,t2)))
    IN atg_M SIG Sd zc TG <=>
  is_M_typed_mor SIG Sd zc TG A t1 C t3 ((AGraphs SIG Sd).comp A B C n m)
Proof
  REWRITE_TAC [fagt_4_11_c8_aux_comp, fagt_4_11_c8_aux_memM]
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_M:
  INJ zc SIG.sorts UNIV /\ f IN atg_M SIG Sd zc TG /\ f IN (AGraphs_ATG SIG Sd zc TG).hom (AG1,t1) (AG2,t2) ==>
  ?m. f = ((AG1,t1),(m,(AG2,t2))) /\ is_M_typed_mor SIG Sd zc TG AG1 t1 AG2 t2 m
Proof
  simp[atg_M_def] >> rpt strip_tac >> gvs[] >>
  imp_res_tac fagt_4_11_c8_aux_hom >> gvs[] >> metis_tac[]
QED

(* aux for 4.11-c8 *)
Theorem fagt_4_11_c8_aux_slice_iso:
  INJ zc SIG.sorts UNIV /\ iso (AGraphs_ATG SIG Sd zc TG) (AG1,t1) (AG2,t2) i ==>
  ?m. i = ((AG1,t1),(m,(AG2,t2))) /\ is_M_typed_mor SIG Sd zc TG AG1 t1 AG2 t2 m
Proof
  simp[fagt_A_9_def] >> strip_tac >>
  `?m. i = ((AG1,t1),(m,(AG2,t2))) /\
       is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG2 t2 m` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  `?m'. j = ((AG2,t2),(m',(AG1,t1))) /\
        is_typed_attr_gmor SIG Sd zc TG AG2 t2 AG1 t1 m'` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  qexists_tac `m` >> simp[fagt_8_10_typed_def] >>
  `m IN (AGraphs SIG Sd).hom AG1 AG2` by
    fs[fagt_8_7_mor_def] >>
  `m' IN (AGraphs SIG Sd).hom AG2 AG1` by
    fs[fagt_8_7_mor_def] >>
  `(AGraphs SIG Sd).comp AG2 AG1 AG2 m m' = (AGraphs SIG Sd).id AG2 /\
   (AGraphs SIG Sd).comp AG1 AG2 AG1 m' m = (AGraphs SIG Sd).id AG1` by
    (gvs[fagt_8_8_def, fagt_A_5_def]) >>
  metis_tac[fagt_4_11_c8_aux_inv_M]
QED

(* Claim 4.11-c8 p87 l31 | deps: Def 4.9, Def 8.4, Def 8.7, Def 8.8, Def 8.10, Claim 8.11-c1, Claim 8.11-c2 | proof: own *)
Theorem fagt_4_11_c8:
  !(SIG : ('s,'o) alg_sig) Sd zc TG. INJ zc SIG.sorts UNIV ==>
    (!A B f. A IN (AGraphs_ATG SIG Sd zc TG).obj /\ B IN (AGraphs_ATG SIG Sd zc TG).obj /\
       f IN (AGraphs_ATG SIG Sd zc TG).hom A B /\ f IN atg_M SIG Sd zc TG ==>
       mono (AGraphs_ATG SIG Sd zc TG) A B f) /\
    (!A B A' B' f i j.
       A IN (AGraphs_ATG SIG Sd zc TG).obj /\ B IN (AGraphs_ATG SIG Sd zc TG).obj /\
       A' IN (AGraphs_ATG SIG Sd zc TG).obj /\ B' IN (AGraphs_ATG SIG Sd zc TG).obj /\
       f IN (AGraphs_ATG SIG Sd zc TG).hom A B /\ f IN atg_M SIG Sd zc TG /\
       iso (AGraphs_ATG SIG Sd zc TG) A' A i /\ iso (AGraphs_ATG SIG Sd zc TG) B B' j ==>
       (AGraphs_ATG SIG Sd zc TG).comp A' B B' j
         ((AGraphs_ATG SIG Sd zc TG).comp A' A B f i) IN atg_M SIG Sd zc TG) /\
    (!A B Cc f g.
       A IN (AGraphs_ATG SIG Sd zc TG).obj /\ B IN (AGraphs_ATG SIG Sd zc TG).obj /\
       Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\
       f IN (AGraphs_ATG SIG Sd zc TG).hom A B /\ g IN (AGraphs_ATG SIG Sd zc TG).hom B Cc /\
       f IN atg_M SIG Sd zc TG /\ g IN atg_M SIG Sd zc TG ==>
       (AGraphs_ATG SIG Sd zc TG).comp A B Cc g f IN atg_M SIG Sd zc TG) /\
    (!A B Cc f g.
       A IN (AGraphs_ATG SIG Sd zc TG).obj /\ B IN (AGraphs_ATG SIG Sd zc TG).obj /\
       Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\
       f IN (AGraphs_ATG SIG Sd zc TG).hom A B /\ g IN (AGraphs_ATG SIG Sd zc TG).hom B Cc /\
       (AGraphs_ATG SIG Sd zc TG).comp A B Cc g f IN atg_M SIG Sd zc TG /\
       g IN atg_M SIG Sd zc TG ==>
       f IN atg_M SIG Sd zc TG)
Proof
  rpt gen_tac >> strip_tac >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> `?Ag At. A = (Ag,At)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >> `?Bg Bt. B = (Bg,Bt)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >>
      `?m. f = ((Ag,At),(m,(Bg,Bt))) /\ is_M_typed_mor SIG Sd zc TG Ag At Bg Bt m` by
        metis_tac[fagt_4_11_c8_aux_M] >>
      gvs[] >> metis_tac[fagt_8_11_c1])
  >- (rpt gen_tac >> strip_tac >>
      `?Ag At. A = (Ag,At)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >> `?Bg Bt. B = (Bg,Bt)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >> `?Apg Apt. A' = (Apg,Apt)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >> `?Bpg Bpt. B' = (Bpg,Bpt)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >>
      `?m. f = ((Ag,At),(m,(Bg,Bt))) /\ is_M_typed_mor SIG Sd zc TG Ag At Bg Bt m` by
        metis_tac[fagt_4_11_c8_aux_M] >>
      `?m1. i = ((Apg,Apt),(m1,(Ag,At))) /\ is_M_typed_mor SIG Sd zc TG Apg Apt Ag At m1` by
        metis_tac[fagt_4_11_c8_aux_slice_iso] >>
      `?m2. j = ((Bg,Bt),(m2,(Bpg,Bpt))) /\ is_M_typed_mor SIG Sd zc TG Bg Bt Bpg Bpt m2` by
        metis_tac[fagt_4_11_c8_aux_slice_iso] >>
      gvs[] >>
      `is_M_typed_mor SIG Sd zc TG Apg Apt Bg Bt ((AGraphs SIG Sd).comp Apg Ag Bg m m1)` by
        metis_tac[fagt_8_11_c1] >>
      `is_M_typed_mor SIG Sd zc TG Apg Apt Bpg Bpt
         ((AGraphs SIG Sd).comp Apg Bg Bpg m2 ((AGraphs SIG Sd).comp Apg Ag Bg m m1))` by
        metis_tac[fagt_8_11_c1] >>
      simp[fagt_8_8_def, fagt_A_5_def, atg_M_def] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      `?Ag At. A = (Ag,At)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >> `?Bg Bt. B = (Bg,Bt)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >> `?Ccg Cct. Cc = (Ccg,Cct)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >>
      `?m. f = ((Ag,At),(m,(Bg,Bt))) /\ is_M_typed_mor SIG Sd zc TG Ag At Bg Bt m` by
        metis_tac[fagt_4_11_c8_aux_M] >>
      `?n. g = ((Bg,Bt),(n,(Ccg,Cct))) /\ is_M_typed_mor SIG Sd zc TG Bg Bt Ccg Cct n` by
        metis_tac[fagt_4_11_c8_aux_M] >>
      gvs[] >>
      `is_M_typed_mor SIG Sd zc TG Ag At Ccg Cct ((AGraphs SIG Sd).comp Ag Bg Ccg n m)` by
        metis_tac[fagt_8_11_c1] >>
      simp[fagt_8_8_def, fagt_A_5_def, atg_M_def] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      `?Ag At. A = (Ag,At)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >> `?Bg Bt. B = (Bg,Bt)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >> `?Ccg Cct. Cc = (Ccg,Cct)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >>
      `?m. f = ((Ag,At),(m,(Bg,Bt))) /\ is_typed_attr_gmor SIG Sd zc TG Ag At Bg Bt m` by
        metis_tac[fagt_4_11_c8_aux_hom] >>
      `?n. g = ((Bg,Bt),(n,(Ccg,Cct))) /\ is_M_typed_mor SIG Sd zc TG Bg Bt Ccg Cct n` by
        metis_tac[fagt_4_11_c8_aux_M] >>
      gvs[] >>
      `is_M_attr_mor SIG Sd Ag Ccg ((AGraphs SIG Sd).comp Ag Bg Ccg n m)` by
        (qpat_x_assum `(AGraphs_ATG _ _ _ _).comp _ _ _ _ _ IN _`
           (assume_tac o REWRITE_RULE [fagt_4_11_c8_aux_memM_comp]) >>
         fs[fagt_8_10_typed_def]) >>
      `is_M_attr_mor SIG Sd Bg Ccg n` by fs[fagt_8_10_typed_def] >>
      `m IN (AGraphs SIG Sd).hom Ag Bg` by fs[fagt_8_7_mor_def] >>
      `is_M_attr_mor SIG Sd Ag Bg m` by metis_tac[fagt_4_11_c8_aux_decomp] >>
      simp[atg_M_def, fagt_8_10_typed_def] >> metis_tac[])
QED
