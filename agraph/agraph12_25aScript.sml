Theory agraph12_25a

Ancestors catA_1 agraph8_12 agraph12_22a agraph12_15 agraph11_17 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_8 algB_7 pred_set

(* aux for 12.25: the lift of m along an injective d whose image covers that of m *)
Definition f1225_lift_def:
  f1225_lift A B d m = \x. if x IN A then @w. w IN B /\ d w = m x else ARB
End

(* aux for 12.25: the lift lands in B and d after it is m *)
Theorem fagt_12_25_aux_2:
  !A B d m.
    (!x. x IN A ==> ?w. w IN B /\ d w = m x) ==>
    (!x. x IN A ==> f1225_lift A B d m x IN B /\ d (f1225_lift A B d m x) = m x) /\
    (!x. x NOTIN A ==> f1225_lift A B d m x = ARB)
Proof
  rpt gen_tac >> strip_tac >> simp[f1225_lift_def] >> rpt strip_tac >>
  SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for 12.25: lifts commute with the structure maps *)
Theorem fagt_12_25_aux_3:
  !A1 B1 A2 B2 C2 sP sQ sR d1 d2 m1 m2 e1 e2.
    (!x. x IN A1 ==> sP x IN A2) /\ (!y. y IN B1 ==> sQ y IN B2) /\
    INJ d2 B2 C2 /\
    (!y. y IN B1 ==> d2 (sQ y) = sR (d1 y)) /\
    (!x. x IN A1 ==> m2 (sP x) = sR (m1 x)) /\
    (!x. x IN A1 ==> e1 x IN B1 /\ d1 (e1 x) = m1 x) /\
    (!x. x IN A2 ==> e2 x IN B2 /\ d2 (e2 x) = m2 x) ==>
    !x. x IN A1 ==> e2 (sP x) = sQ (e1 x)
Proof
  rw[INJ_DEF] >> first_x_assum irule >> metis_tac[]
QED

(* aux for 12.25: a sortwise bijective homomorphism part is onto and one-to-one on carriers *)
Theorem fagt_12_25_aux_bij:
  !SIG QA RA dD.
    is_alg SIG RA /\ is_alg SIG QA /\
    (!s. s IN SIG.sorts ==> BIJ (dD s) (QA.carrier s) (RA.carrier s)) ==>
    (!s y. y IN RA.carrier s ==> ?z. z IN QA.carrier s /\ dD s z = y) /\
    (!s z z'. z IN QA.carrier s /\ z' IN QA.carrier s /\ dD s z = dD s z' ==> z = z')
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF, fagt_B_7_def] >> metis_tac[NOT_IN_EMPTY]
QED

(* aux for 12.25: a morphism of AGraphs whose items lie in the image of a morphism of M factors through it *)
Theorem fagt_12_25_aux_4:
  !SIG Sd P Q R d m.
    is_M_attr_mor SIG Sd Q R d /\ m IN (AGraphs SIG Sd).hom P R /\
    (!x. x IN f1215_items (FST P) ==>
         ?y. y IN f1215_items (FST Q) /\ f1215_img (FST d) y = f1215_img (FST m) x) ==>
    ?e. e IN (AGraphs SIG Sd).hom P Q /\ (AGraphs SIG Sd).comp P Q R d e = m
Proof
  rpt gen_tac >> strip_tac >>
  `?mG mD. m = (mG,mD)` by metis_tac[pairTheory.PAIR] >>
  `?dG dD. d = (dG,dD)` by metis_tac[pairTheory.PAIR] >>
  `?PG PA. P = (PG,PA)` by metis_tac[pairTheory.PAIR] >>
  `?QG QA. Q = (QG,QA)` by metis_tac[pairTheory.PAIR] >>
  `?RG RA. R = (RG,RA)` by metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  drule fagt_8_11_c1_aux_inj_vd >> strip_tac >>
  qpat_x_assum `is_M_attr_mor _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `is_alg SIG PA /\ is_alg SIG QA /\ is_alg SIG RA` by fs[fagt_B_8_def] >>
  `!s x. x IN PA.carrier s ==> mD s x IN RA.carrier s` by fs[fagt_B_8_def] >>
  `!s x. x IN QA.carrier s ==> dD s x IN RA.carrier s` by fs[fagt_B_8_def] >>
  `!s x. x NOTIN PA.carrier s ==> mD s x = ARB` by fs[fagt_B_8_def] >>
  qspecl_then [`SIG`,`QA`,`RA`,`dD`] mp_tac fagt_12_25_aux_bij >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `!s x. x IN PA.carrier s ==> ?z. z IN QA.carrier s /\ dD s z = mD s x` by metis_tac[] >>
  `wf_egraph PG /\ wf_egraph QG /\ wf_egraph RG` by fs[fagt_8_4_def] >>
  `(!s x. s IN Sd /\ x IN PA.carrier s ==> x IN PG.VD) /\
   (!s x. s IN Sd /\ x IN QA.carrier s ==> x IN QG.VD) /\
   (!v. v IN PG.VD ==> ?s. s IN Sd /\ v IN PA.carrier s)` by
    (fs[fagt_8_4_def] >> simp[PULL_EXISTS] >> metis_tac[]) >>
  rpt (qpat_x_assum `is_attr_graph _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def])) >>
  qpat_x_assum `is_egmor PG RG mG` (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_8_1_egmor_def] th)) >>
  qpat_x_assum `is_egmor QG RG dG` (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_8_1_egmor_def] th)) >>
  `!v. v IN PG.VG ==> ?w. w IN QG.VG /\ dG.fVG w = mG.fVG v` by
    (rpt strip_tac >>
     qpat_x_assum `!x. x IN f1215_items _ ==> _` (qspec_then `TyV v` mp_tac) >>
     simp[fagt_12_22_aux_items] >> strip_tac >> Cases_on `y` >>
     fs[f1215_img_def, fagt_12_22_aux_items] >> metis_tac[]) >>
  `!v. v IN PG.EG ==> ?w. w IN QG.EG /\ dG.fEG w = mG.fEG v` by
    (rpt strip_tac >>
     qpat_x_assum `!x. x IN f1215_items _ ==> _` (qspec_then `TyE v` mp_tac) >>
     simp[fagt_12_22_aux_items] >> strip_tac >> Cases_on `y` >>
     fs[f1215_img_def, fagt_12_22_aux_items] >> metis_tac[]) >>
  `!v. v IN PG.ENA ==> ?w. w IN QG.ENA /\ dG.fENA w = mG.fENA v` by
    (rpt strip_tac >>
     qpat_x_assum `!x. x IN f1215_items _ ==> _` (qspec_then `TyNA v` mp_tac) >>
     simp[fagt_12_22_aux_items] >> strip_tac >> Cases_on `y` >>
     fs[f1215_img_def, fagt_12_22_aux_items] >> metis_tac[]) >>
  `!v. v IN PG.EEA ==> ?w. w IN QG.EEA /\ dG.fEEA w = mG.fEEA v` by
    (rpt strip_tac >>
     qpat_x_assum `!x. x IN f1215_items _ ==> _` (qspec_then `TyEA v` mp_tac) >>
     simp[fagt_12_22_aux_items] >> strip_tac >> Cases_on `y` >>
     fs[f1215_img_def, fagt_12_22_aux_items] >> metis_tac[]) >>
  qpat_x_assum `!x. x IN f1215_items _ ==> _` kall_tac >>
  `!v. v IN PG.VD ==> ?w. w IN QG.VD /\ dG.fVD w = mG.fVD v` by
    (rpt strip_tac >>
     `?s. s IN Sd /\ v IN PA.carrier s` by metis_tac[] >>
     `?z. z IN QA.carrier s /\ dD s z = mD s v` by metis_tac[] >>
     qexists_tac `z` >> metis_tac[]) >>
  qspecl_then [`SIG`,`PA`,`QA`,`RA`,`dD`,`mD`] mp_tac fagt_11_17_aux_lift >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `eD = f1117_lift PA QA dD mD` >> strip_tac >>
  Q.ISPECL_THEN [`PG.VG`,`QG.VG`,`dG.fVG`,`mG.fVG`] mp_tac fagt_12_25_aux_2 >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qabbrev_tac `eVG = f1225_lift PG.VG QG.VG dG.fVG mG.fVG` >> strip_tac >>
  Q.ISPECL_THEN [`PG.EG`,`QG.EG`,`dG.fEG`,`mG.fEG`] mp_tac fagt_12_25_aux_2 >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qabbrev_tac `eEG = f1225_lift PG.EG QG.EG dG.fEG mG.fEG` >> strip_tac >>
  Q.ISPECL_THEN [`PG.ENA`,`QG.ENA`,`dG.fENA`,`mG.fENA`] mp_tac fagt_12_25_aux_2 >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qabbrev_tac `eENA = f1225_lift PG.ENA QG.ENA dG.fENA mG.fENA` >> strip_tac >>
  Q.ISPECL_THEN [`PG.EEA`,`QG.EEA`,`dG.fEEA`,`mG.fEEA`] mp_tac fagt_12_25_aux_2 >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qabbrev_tac `eEEA = f1225_lift PG.EEA QG.EEA dG.fEEA mG.fEEA` >> strip_tac >>
  Q.ISPECL_THEN [`PG.VD`,`QG.VD`,`dG.fVD`,`mG.fVD`] mp_tac fagt_12_25_aux_2 >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qabbrev_tac `eVD = f1225_lift PG.VD QG.VD dG.fVD mG.fVD` >> strip_tac >>
  qexists_tac `(<| fVG := eVG; fVD := eVD; fEG := eEG; fENA := eENA; fEEA := eEEA |>, eD)` >>
  conj_tac
  >- (simp[fagt_8_1_egmor_def] >>
      Q.ISPECL_THEN [`PG.EG`,`QG.EG`,`PG.VG`,`QG.VG`,`RG.VG`,`PG.sourceG`,`QG.sourceG`,`RG.sourceG`,
                   `dG.fEG`,`dG.fVG`,`mG.fEG`,`mG.fVG`,`eEG`,`eVG`] mp_tac fagt_12_25_aux_3 >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
      Q.ISPECL_THEN [`PG.EG`,`QG.EG`,`PG.VG`,`QG.VG`,`RG.VG`,`PG.targetG`,`QG.targetG`,`RG.targetG`,
                   `dG.fEG`,`dG.fVG`,`mG.fEG`,`mG.fVG`,`eEG`,`eVG`] mp_tac fagt_12_25_aux_3 >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
      Q.ISPECL_THEN [`PG.ENA`,`QG.ENA`,`PG.VG`,`QG.VG`,`RG.VG`,`PG.sourceNA`,`QG.sourceNA`,`RG.sourceNA`,
                   `dG.fENA`,`dG.fVG`,`mG.fENA`,`mG.fVG`,`eENA`,`eVG`] mp_tac fagt_12_25_aux_3 >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
      Q.ISPECL_THEN [`PG.ENA`,`QG.ENA`,`PG.VD`,`QG.VD`,`RG.VD`,`PG.targetNA`,`QG.targetNA`,`RG.targetNA`,
                   `dG.fENA`,`dG.fVD`,`mG.fENA`,`mG.fVD`,`eENA`,`eVD`] mp_tac fagt_12_25_aux_3 >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
      Q.ISPECL_THEN [`PG.EEA`,`QG.EEA`,`PG.EG`,`QG.EG`,`RG.EG`,`PG.sourceEA`,`QG.sourceEA`,`RG.sourceEA`,
                   `dG.fEEA`,`dG.fEG`,`mG.fEEA`,`mG.fEG`,`eEEA`,`eEG`] mp_tac fagt_12_25_aux_3 >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
      Q.ISPECL_THEN [`PG.EEA`,`QG.EEA`,`PG.VD`,`QG.VD`,`RG.VD`,`PG.targetEA`,`QG.targetEA`,`RG.targetEA`,
                   `dG.fEEA`,`dG.fVD`,`mG.fEEA`,`mG.fVD`,`eEEA`,`eVD`] mp_tac fagt_12_25_aux_3 >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
      asm_simp_tac bool_ss [] >>
      rpt strip_tac >>
      `x IN PG.VD` by metis_tac[] >>
      `eD s x IN QA.carrier s /\ dD s (eD s x) = mD s x` by metis_tac[] >>
      `eD s x IN QG.VD` by metis_tac[] >>
      `eVD x IN QG.VD /\ dG.fVD (eVD x) = mG.fVD x` by metis_tac[] >>
      `dG.fVD (eD s x) = dD s (eD s x) /\ mG.fVD x = mD s x` by metis_tac[] >>
      qpat_x_assum `INJ dG.fVD _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >>
      first_x_assum irule >> asm_rewrite_tac[])
  >> simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  rpt conj_tac >> rpt gen_tac >> IF_CASES_TAC >> asm_simp_tac bool_ss []
QED

(* aux for 12.25: the typed version, the factor is a typed attributed graph morphism *)
Theorem fagt_12_25_aux_5:
  !SIG Sd zc TG P tP Q tQ R tR d m.
    is_M_typed_mor SIG Sd zc TG Q tQ R tR d /\
    is_typed_attr_gmor SIG Sd zc TG P tP R tR m /\
    (!x. x IN f1215_items (FST P) ==>
         ?y. y IN f1215_items (FST Q) /\ f1215_img (FST d) y = f1215_img (FST m) x) ==>
    ?e. is_typed_attr_gmor SIG Sd zc TG P tP Q tQ e /\
        (AGraphs SIG Sd).comp P Q R d e = m
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_8_10_typed_def] >>
  rpt (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def])) >>
  drule_all fagt_12_25_aux_4 >> strip_tac >>
  qexists_tac `e` >> asm_rewrite_tac[fagt_8_7_mor_def] >>
  `tR IN (AGraphs SIG Sd).hom R (TG,final_alg_on zc SIG) /\ d IN (AGraphs SIG Sd).hom Q R` by
    fs[fagt_8_7_def] >>
  qspecl_then [`SIG`,`Sd`,`P`,`Q`,`R`,`(TG,final_alg_on zc SIG)`,`e`,`d`,`tR`]
    mp_tac fagt_8_11_c1_aux_comp_assoc >>
  asm_rewrite_tac[]
QED

(* aux for 12.25: the sub-graph of XG spanned by the images of two morphisms, data nodes unchanged *)
Definition f1225_span_def:
  f1225_span XG h k BG CG =
    XG with <| VG := IMAGE h.fVG BG.VG UNION IMAGE k.fVG CG.VG;
               EG := IMAGE h.fEG BG.EG UNION IMAGE k.fEG CG.EG;
               ENA := IMAGE h.fENA BG.ENA UNION IMAGE k.fENA CG.ENA;
               EEA := IMAGE h.fEEA BG.EEA UNION IMAGE k.fEEA CG.EEA |>
End

(* aux for 12.25: a structure map sends the union of two images into the union of two images *)
Theorem fagt_12_25_aux_span0:
  !A1 A2 B1 B2 sA sB sX (f1 : 'a -> 'x) (f2 : 'b -> 'y) (g1 : 'c -> 'x) (g2 : 'd -> 'y).
    (!e. e IN A1 ==> sA e IN A2 /\ f2 (sA e) = sX (f1 e)) /\
    (!e. e IN B1 ==> sB e IN B2 /\ g2 (sB e) = sX (g1 e)) ==>
    !e. e IN IMAGE f1 A1 UNION IMAGE g1 B1 ==> sX e IN IMAGE f2 A2 UNION IMAGE g2 B2
Proof
  rw[] >> metis_tac[]
QED

(* aux for 12.25: the span of two E-graph morphisms is an E-graph *)
Theorem fagt_12_25_aux_span1w:
  !BG CG XG hG kG.
    wf_egraph BG /\ wf_egraph CG /\ wf_egraph XG /\
    is_egmor BG XG hG /\ is_egmor CG XG kG ==>
    wf_egraph (f1225_span XG hG kG BG CG)
Proof
  rpt strip_tac >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
  rpt (qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def])) >>
  simp[fagt_8_1_def, f1225_span_def, Excl "IN_UNION", Excl "IN_IMAGE"] >> rpt conj_tac
  >- (Q.ISPECL_THEN [`BG.EG`,`BG.VG`,`CG.EG`,`CG.VG`,`BG.sourceG`,`CG.sourceG`,`XG.sourceG`,`hG.fEG`,`hG.fVG`,`kG.fEG`,`kG.fVG`] mp_tac fagt_12_25_aux_span0 >>
      (impl_tac >- asm_simp_tac bool_ss []) >> disch_then ACCEPT_TAC)
  >- (Q.ISPECL_THEN [`BG.EG`,`BG.VG`,`CG.EG`,`CG.VG`,`BG.targetG`,`CG.targetG`,`XG.targetG`,`hG.fEG`,`hG.fVG`,`kG.fEG`,`kG.fVG`] mp_tac fagt_12_25_aux_span0 >>
      (impl_tac >- asm_simp_tac bool_ss []) >> disch_then ACCEPT_TAC)
  >- (Q.ISPECL_THEN [`BG.ENA`,`BG.VG`,`CG.ENA`,`CG.VG`,`BG.sourceNA`,`CG.sourceNA`,`XG.sourceNA`,`hG.fENA`,`hG.fVG`,`kG.fENA`,`kG.fVG`] mp_tac fagt_12_25_aux_span0 >>
      (impl_tac >- asm_simp_tac bool_ss []) >> disch_then ACCEPT_TAC)
  >- (simp[] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> metis_tac[])
  >- (Q.ISPECL_THEN [`BG.EEA`,`BG.EG`,`CG.EEA`,`CG.EG`,`BG.sourceEA`,`CG.sourceEA`,`XG.sourceEA`,`hG.fEEA`,`hG.fEG`,`kG.fEEA`,`kG.fEG`] mp_tac fagt_12_25_aux_span0 >>
      (impl_tac >- asm_simp_tac bool_ss []) >> disch_then ACCEPT_TAC)
  >> simp[] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> metis_tac[]
QED

(* aux for 12.25: the span of two attributed graph morphisms is an attributed graph *)
Theorem fagt_12_25_aux_span1:
  !SIG Sd BG BA CG CA XG XA hG hD kG kD.
    is_attr_gmor SIG Sd BG BA XG XA hG hD /\ is_attr_gmor SIG Sd CG CA XG XA kG kD ==>
    is_attr_graph SIG Sd (f1225_span XG hG kG BG CG) XA
Proof
  rw[fagt_8_4_mor_def] >>
  `wf_egraph (f1225_span XG hG kG BG CG)` by
    (irule fagt_12_25_aux_span1w >> fs[fagt_8_4_def]) >>
  fs[fagt_8_4_def] >> simp[f1225_span_def]
QED

(* aux for 12.25: the inclusion of the span, both morphisms into the span, and their composites *)
Theorem fagt_12_25_aux_span2:
  !SIG Sd B C X h k Z0.
    h IN (AGraphs SIG Sd).hom B X /\ k IN (AGraphs SIG Sd).hom C X /\
    Z0 = (f1225_span (FST X) (FST h) (FST k) (FST B) (FST C), SND X) ==>
    Z0 IN (AGraphs SIG Sd).obj /\
    (AGraphs SIG Sd).id Z0 IN (AGraphs SIG Sd).hom Z0 X /\
    h IN (AGraphs SIG Sd).hom B Z0 /\ k IN (AGraphs SIG Sd).hom C Z0 /\
    (AGraphs SIG Sd).comp B Z0 X ((AGraphs SIG Sd).id Z0) h = h /\
    (AGraphs SIG Sd).comp C Z0 X ((AGraphs SIG Sd).id Z0) k = k
Proof
  rpt gen_tac >> strip_tac >>
  `?hG hD. h = (hG,hD)` by metis_tac[pairTheory.PAIR] >>
  `?kG kD. k = (kG,kD)` by metis_tac[pairTheory.PAIR] >>
  `?BG BA. B = (BG,BA)` by metis_tac[pairTheory.PAIR] >>
  `?CG CA. C = (CG,CA)` by metis_tac[pairTheory.PAIR] >>
  `?XG XA. X = (XG,XA)` by metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  fs[fagt_8_6_def] >>
  qspecl_then [`SIG`,`Sd`,`BG`,`BA`,`CG`,`CA`,`XG`,`XA`,`hG`,`hD`,`kG`,`kD`] mp_tac fagt_12_25_aux_span1 >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `(AGraphs SIG Sd).id (XG,XA) IN (AGraphs SIG Sd).hom (XG,XA) (XG,XA)` by
    (irule (cj 1 (REWRITE_RULE [fagt_2_10_def] fagt_8_12_aux_cat)) >>
     fs[fagt_8_6_def, fagt_8_4_mor_def]) >>
  `is_hom SIG XA XA (\s x. if x IN XA.carrier s then x else ARB)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  pop_assum mp_tac >> pop_assum kall_tac >> strip_tac >>
  fs[fagt_8_4_mor_def] >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
  `!s x. x IN BA.carrier s ==> hD s x IN XA.carrier s` by fs[fagt_B_8_def] >>
  `!s x. x IN CA.carrier s ==> kD s x IN XA.carrier s` by fs[fagt_B_8_def] >>
  `!s x. x NOTIN BA.carrier s ==> hD s x = ARB` by fs[fagt_B_8_def] >>
  `!s x. x NOTIN CA.carrier s ==> kD s x = ARB` by fs[fagt_B_8_def] >>
  `!s x. s IN Sd /\ x IN XA.carrier s ==> x IN XG.VD` by
    (qpat_x_assum `is_attr_graph SIG Sd XG XA` mp_tac >>
     simp[fagt_8_4_def, PULL_EXISTS] >> metis_tac[]) >>
  fs[f1225_span_def] >> rpt conj_tac >>
  simp[fagt_8_1_egmor_def, egmor_id_def, egmor_comp_def, f1225_span_def,
       egmor_component_equality, FUN_EQ_THM] >>
  rpt strip_tac >> rw[] >> metis_tac[]
QED
