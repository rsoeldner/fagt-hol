Theory agraph11_3c2

Ancestors agraph11_3c1 agraph11_3c0 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11_2 algB_11_1 algB_11 algB_9 algB_8 algB_7 algB_1 catA_1 pred_set list

(* aux for 11.3-c2: F(f) on one element, by the sort of the element *)
Definition fmap_def:
  fmap (TG : ('s,'s,'s,'s,'s) egraph)
       (fG : ('s,'s,'s,'s,'s,'s,'s,'s,'s,'s) egmor)
       (fD : 's -> 's -> 's) s x =
    if s IN TG.VG then fG.fVG x
    else if s IN TG.EG then fG.fEG x
    else if s IN TG.ENA then fG.fENA x
    else if s IN TG.EEA then fG.fEEA x
    else fD s x
End

(* aux for 11.3-c2: F on an object of AGraphs_ATG *)
Definition fobj_def:
  fobj DSIG TG P = falg DSIG TG (FST (FST P)) (SND (FST P)) (FST (SND P))
End

(* aux for 11.3-c2: F(f), restricted to the fibres of the source *)
Definition fmor_def:
  fmor TG M =
    \s x. if x IN fcar TG (FST (FST (FST M))) (SND (FST (FST M)))
                     (FST (SND (FST M))) s
          then fmap TG (FST (FST (SND M))) (SND (FST (SND M))) s x else ARB
End

(* aux for 11.3-c2: what a morphism of AGraphs_ATG gives *)
Theorem fagt_11_3_c2_aux_mor:
  !DSIG Sd TG P Q M.
    is_attr_type_graph DSIG Sd TG /\ M IN (AGraphs_ATG DSIG Sd TG).hom P Q ==>
    ?G1 D1 t1 G2 D2 t2 fG fD.
      P = ((G1,D1),t1) /\ Q = ((G2,D2),t2) /\ M = (P,((fG,fD),Q)) /\
      is_typed_attr_graph DSIG Sd TG (G1,D1) t1 /\
      is_typed_attr_graph DSIG Sd TG (G2,D2) t2 /\
      is_egmor G1 G2 fG /\ is_hom DSIG D1 D2 fD /\
      (!s x. s IN Sd /\ x IN D1.carrier s ==> fG.fVD x = fD s x) /\
      (!v. v IN G1.VG ==> (FST t2).fVG (fG.fVG v) = (FST t1).fVG v) /\
      (!v. v IN G1.EG ==> (FST t2).fEG (fG.fEG v) = (FST t1).fEG v) /\
      (!v. v IN G1.ENA ==> (FST t2).fENA (fG.fENA v) = (FST t1).fENA v) /\
      (!v. v IN G1.EEA ==> (FST t2).fEEA (fG.fEEA v) = (FST t1).fEEA v)
Proof
  rpt gen_tac >>
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_7_def, fagt_8_6_def] >>
  strip_tac >> gvs[] >>
  PairCases_on `P` >> PairCases_on `Q` >> PairCases_on `m` >> gvs[] >>
  fs[fagt_8_4_mor_def] >>
  simp[egmor_comp_def]
QED

(* aux for 11.3-c2: F(f) maps fibres into fibres *)
Theorem fagt_11_3_c2_aux_car:
  !DSIG TG G1 D1 t1 G2 D2 t2 (fG : ('s,'s,'s,'s,'s,'s,'s,'s,'s,'s) egmor) fD s x.
    is_egmor G1 G2 fG /\ is_hom DSIG D1 D2 fD /\
    (!v. v IN G1.VG ==> (FST t2).fVG (fG.fVG v) = (FST t1).fVG v) /\
    (!v. v IN G1.EG ==> (FST t2).fEG (fG.fEG v) = (FST t1).fEG v) /\
    (!v. v IN G1.ENA ==> (FST t2).fENA (fG.fENA v) = (FST t1).fENA v) /\
    (!v. v IN G1.EEA ==> (FST t2).fEEA (fG.fEEA v) = (FST t1).fEEA v) /\
    x IN fcar TG G1 D1 (FST t1) s ==>
    fmap TG fG fD s x IN fcar TG G2 D2 (FST t2) s
Proof
  rpt gen_tac >> strip_tac >> pop_assum mp_tac >>
  simp[fcar_def] >> rw[] >> fs[fmap_def, fagt_8_1_egmor_def] >>
  fs[fagt_B_8_def]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_fmap_VG:
  !TG fG fD s x. s IN TG.VG ==> fmap TG fG fD s x = fG.fVG x
Proof
  rw[fmap_def]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_fmap_EG:
  !TG fG fD s x.
    s NOTIN TG.VG /\ s IN TG.EG ==> fmap TG fG fD s x = fG.fEG x
Proof
  rw[fmap_def]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_fmap_NA:
  !TG fG fD s x.
    s NOTIN TG.VG /\ s NOTIN TG.EG /\ s IN TG.ENA ==>
    fmap TG fG fD s x = fG.fENA x
Proof
  rw[fmap_def]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_fmap_EA:
  !TG fG fD s x.
    s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA /\ s IN TG.EEA ==>
    fmap TG fG fD s x = fG.fEEA x
Proof
  rw[fmap_def]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_fmap_D:
  !TG fG fD s x.
    s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA /\ s NOTIN TG.EEA ==>
    fmap TG fG fD s x = fD s x
Proof
  rw[fmap_def]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_data_eq:
  !DSIG TG G1 D1 t1 fG fD s x y.
    is_typed_attr_graph DSIG TG.VD TG (G1,D1) t1 /\
    (!s x. s IN TG.VD /\ x IN D1.carrier s ==> fG.fVD x = fD s x) /\
    x IN G1.VD /\ (FST t1).fVD x = s /\ s IN TG.VD /\
    fG.fVD x = y ==> fD s x = y
Proof
  rpt strip_tac >>
  `!x s. x IN G1.VD /\ (FST t1).fVD x = s ==> x IN D1.carrier s` by
    (qpat_x_assum `is_typed_attr_graph DSIG TG.VD TG (G1,D1) t1`
       (strip_assume_tac o MATCH_MP fagt_11_3_c1_aux_typ) >> metis_tac[]) >>
  `x IN D1.carrier s` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_neg_EG_VG:
  !DSIG TG x. tgdisj DSIG TG /\ x IN TG.EG ==> x NOTIN TG.VG
Proof
  rw[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_neg_EG_NA:
  !DSIG TG x. tgdisj DSIG TG /\ x IN TG.EG ==> x NOTIN TG.ENA
Proof
  rw[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_neg_EG_EA:
  !DSIG TG x. tgdisj DSIG TG /\ x IN TG.EG ==> x NOTIN TG.EEA
Proof
  rw[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_neg_ENA_VG:
  !DSIG TG x. tgdisj DSIG TG /\ x IN TG.ENA ==> x NOTIN TG.VG
Proof
  rw[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_neg_ENA_EG:
  !DSIG TG x. tgdisj DSIG TG /\ x IN TG.ENA ==> x NOTIN TG.EG
Proof
  rw[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_neg_ENA_EA:
  !DSIG TG x. tgdisj DSIG TG /\ x IN TG.ENA ==> x NOTIN TG.EEA
Proof
  rw[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_neg_EEA_VG:
  !DSIG TG x. tgdisj DSIG TG /\ x IN TG.EEA ==> x NOTIN TG.VG
Proof
  rw[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_neg_EEA_EG:
  !DSIG TG x. tgdisj DSIG TG /\ x IN TG.EEA ==> x NOTIN TG.EG
Proof
  rw[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.3-c2 *)
Theorem fagt_11_3_c2_aux_neg_EEA_NA:
  !DSIG TG x. tgdisj DSIG TG /\ x IN TG.EEA ==> x NOTIN TG.ENA
Proof
  rw[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.3-c2: F(f) commutes with the operations *)
Theorem fagt_11_3_c2_aux_op:
  !DSIG Sd TG G1 D1 t1 G2 D2 t2 fG fD op w s args.
    wf_sig DSIG /\ tgdisj DSIG TG /\ TG.VD = Sd /\
    is_typed_attr_graph DSIG Sd TG (G1,D1) t1 /\
    is_typed_attr_graph DSIG Sd TG (G2,D2) t2 /\
    is_egmor G1 G2 fG /\ is_hom DSIG D1 D2 fD /\
    (!s x. s IN Sd /\ x IN D1.carrier s ==> fG.fVD x = fD s x) /\
    (!v. v IN G1.VG ==> (FST t2).fVG (fG.fVG v) = (FST t1).fVG v) /\
    (!v. v IN G1.EG ==> (FST t2).fEG (fG.fEG v) = (FST t1).fEG v) /\
    (!v. v IN G1.ENA ==> (FST t2).fENA (fG.fENA v) = (FST t1).fENA v) /\
    (!v. v IN G1.EEA ==> (FST t2).fEEA (fG.fEEA v) = (FST t1).fEEA v) /\
    op IN (agsig_union (agsig_G TG) (dsig_lift DSIG)).ops (w, s) /\
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN fcar TG G1 D1 (FST t1) (EL i w)) ==>
    fmap TG fG fD s (fraw G1 D1 op args) =
    fraw G2 D2 op (GENLIST (\i. fmap TG fG fD (EL i w) (EL i args)) (LENGTH w))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_typed_attr_graph _ _ _ (G1,D1) _`
    (fn th => strip_assume_tac (MATCH_MP fagt_11_3_c1_aux_typ th) >>
              assume_tac th) >>
  qpat_x_assum `is_typed_attr_graph _ _ _ (G2,D2) _`
    (fn th => strip_assume_tac (MATCH_MP fagt_11_3_c1_aux_typ th) >>
              assume_tac th) >>
  fs[fagt_11_2_def]
  >- (qpat_x_assum `op IN _`
        (strip_assume_tac o SIMP_RULE std_ss [fagt_11_3_c0_aux_ops]) >>
      gvs[LENGTH_EQ_NUM_compute] >>
      TRY (drule_all fagt_11_3_c2_aux_neg_EG_VG) >>
      TRY (drule_all fagt_11_3_c2_aux_neg_EG_NA) >>
      TRY (drule_all fagt_11_3_c2_aux_neg_EG_EA) >>
      TRY (drule_all fagt_11_3_c2_aux_neg_ENA_VG) >>
      TRY (drule_all fagt_11_3_c2_aux_neg_ENA_EG) >>
      TRY (drule_all fagt_11_3_c2_aux_neg_ENA_EA) >>
      TRY (drule_all fagt_11_3_c2_aux_neg_EEA_VG) >>
      TRY (drule_all fagt_11_3_c2_aux_neg_EEA_EG) >>
      TRY (drule_all fagt_11_3_c2_aux_neg_EEA_NA) >>
      `(!e. e IN TG.EG ==> TG.sourceG e IN TG.VG /\ TG.targetG e IN TG.VG) /\
       (!e. e IN TG.ENA ==> TG.sourceNA e IN TG.VG /\ TG.targetNA e IN TG.VD) /\
       (!e. e IN TG.EEA ==> TG.sourceEA e IN TG.EG /\ TG.targetEA e IN TG.VD)` by
        (qpat_x_assum `wf_egraph TG`
          (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >> metis_tac[]) >>
      `(!e. e IN G1.ENA ==> G1.targetNA e IN G1.VD) /\
       (!e. e IN G1.EEA ==> G1.targetEA e IN G1.VD)` by
        (qpat_x_assum `wf_egraph G1`
          (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >> metis_tac[]) >>
      `(!e. e IN G1.EG ==> fG.fVG (G1.sourceG e) = G2.sourceG (fG.fEG e)) /\
       (!e. e IN G1.EG ==> fG.fVG (G1.targetG e) = G2.targetG (fG.fEG e)) /\
       (!e. e IN G1.ENA ==> fG.fVG (G1.sourceNA e) = G2.sourceNA (fG.fENA e)) /\
       (!e. e IN G1.ENA ==> fG.fVD (G1.targetNA e) = G2.targetNA (fG.fENA e)) /\
       (!e. e IN G1.EEA ==> fG.fEG (G1.sourceEA e) = G2.sourceEA (fG.fEEA e)) /\
       (!e. e IN G1.EEA ==> fG.fVD (G1.targetEA e) = G2.targetEA (fG.fEEA e))` by
        (qpat_x_assum `is_egmor G1 G2 fG`
          (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >> metis_tac[]) >>
      `(!e. e IN G1.ENA ==> (FST t1).fVD (G1.targetNA e) = TG.targetNA ((FST t1).fENA e)) /\
       (!e. e IN G1.EEA ==> (FST t1).fVD (G1.targetEA e) = TG.targetEA ((FST t1).fEEA e))` by
        (qpat_x_assum `is_egmor G1 TG (FST t1)`
          (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >> metis_tac[]) >>
      `(!x. x IN TG.VD ==> x NOTIN TG.VG /\ x NOTIN TG.EG /\
                          x NOTIN TG.ENA /\ x NOTIN TG.EEA)` by
        (fs[DISJOINT_DEF, EXTENSION, tgdisj_def] >> metis_tac[]) >>
      TRY (`TG.sourceG e IN TG.VG` by metis_tac[]) >>
      TRY (`TG.targetG e IN TG.VG` by metis_tac[]) >>
      TRY (`TG.sourceNA e IN TG.VG` by metis_tac[]) >>
      TRY (`TG.sourceEA e IN TG.EG` by metis_tac[]) >>
      TRY (`TG.sourceEA e NOTIN TG.VG` by
             metis_tac[fagt_11_3_c2_aux_neg_EG_VG]) >>
      TRY (`TG.sourceEA e NOTIN TG.ENA` by
             metis_tac[fagt_11_3_c2_aux_neg_EG_NA]) >>
      TRY (`TG.sourceEA e NOTIN TG.EEA` by
             metis_tac[fagt_11_3_c2_aux_neg_EG_EA]) >>
      TRY (`TG.targetNA e IN TG.VD /\ TG.targetNA e NOTIN TG.VG /\
            TG.targetNA e NOTIN TG.EG /\ TG.targetNA e NOTIN TG.ENA /\
            TG.targetNA e NOTIN TG.EEA` by metis_tac[]) >>
      TRY (`TG.targetEA e IN TG.VD /\ TG.targetEA e NOTIN TG.VG /\
            TG.targetEA e NOTIN TG.EG /\ TG.targetEA e NOTIN TG.ENA /\
            TG.targetEA e NOTIN TG.EEA` by metis_tac[]) >>
      qpat_x_assum `_ IN fcar _ _ _ _ _` mp_tac >>
      asm_simp_tac (srw_ss()) [fcar_def] >> rpt strip_tac >>
      asm_simp_tac (srw_ss()) [fraw_def, fmap_def] >>
      qpat_x_assum `h IN _` mp_tac >>
      asm_simp_tac (srw_ss()) [] >> rpt strip_tac >>
      TRY (`G1.targetNA h IN G1.VD` by metis_tac[]) >>
      TRY (`(FST t1).fVD (G1.targetNA h) = TG.targetNA e` by metis_tac[]) >>
      TRY (`TG.targetNA e IN TG.VD` by metis_tac[]) >>
      TRY (`fG.fVD (G1.targetNA h) = G2.targetNA (fG.fENA h)` by metis_tac[]) >>
      TRY (`G1.targetNA h IN D1.carrier (TG.targetNA e)` by metis_tac[]) >>
      TRY (`G1.targetEA h IN G1.VD` by metis_tac[]) >>
      TRY (`(FST t1).fVD (G1.targetEA h) = TG.targetEA e` by metis_tac[]) >>
      TRY (`TG.targetEA e IN TG.VD` by metis_tac[]) >>
      TRY (`fG.fVD (G1.targetEA h) = G2.targetEA (fG.fEEA h)` by metis_tac[]) >>
      TRY (`G1.targetEA h IN D1.carrier (TG.targetEA e)` by metis_tac[]) >>
      TRY (`fG.fVG (G1.sourceG h) = G2.sourceG (fG.fEG h)` by metis_tac[]) >>
      TRY (`fG.fVG (G1.targetG h) = G2.targetG (fG.fEG h)` by metis_tac[]) >>
      TRY (`fG.fVG (G1.sourceNA h) = G2.sourceNA (fG.fENA h)` by metis_tac[]) >>
      TRY (`fD (TG.targetNA e) (G1.targetNA h) = G2.targetNA (fG.fENA h)` by metis_tac[]) >>
      TRY (`fG.fEG (G1.sourceEA h) = G2.sourceEA (fG.fEEA h)` by metis_tac[]) >>
      TRY (`fD (TG.targetEA e) (G1.targetEA h) = G2.targetEA (fG.fEEA h)` by metis_tac[]) >>
      TRY (qpat_x_assum `fG.fVG (G1.sourceG h) = G2.sourceG (fG.fEG h)` (fn th => ACCEPT_TAC th)) >>
      TRY (qpat_x_assum `fG.fVG (G1.targetG h) = G2.targetG (fG.fEG h)` (fn th => ACCEPT_TAC th)) >>
      TRY (qpat_x_assum `fG.fVG (G1.sourceNA h) = G2.sourceNA (fG.fENA h)` (fn th => ACCEPT_TAC th)) >>
      TRY (qpat_x_assum `fD (TG.targetNA e) (G1.targetNA h) = G2.targetNA (fG.fENA h)` (fn th => ACCEPT_TAC th)) >>
      TRY (qpat_x_assum `fG.fEG (G1.sourceEA h) = G2.sourceEA (fG.fEEA h)` (fn th => ACCEPT_TAC th)) >>
      TRY (qpat_x_assum `fD (TG.targetEA e) (G1.targetEA h) = G2.targetEA (fG.fEEA h)` (fn th => ACCEPT_TAC th)))
  >> fs[dsig_lift_def] >> gvs[] >>
  `s IN DSIG.sorts /\ set w SUBSET DSIG.sorts` by
    (fs[fagt_B_1_def] >> CCONTR_TAC >> fs[] >> metis_tac[NOT_IN_EMPTY]) >>
  `!i. i < LENGTH w ==> EL i w IN DSIG.sorts` by
    (fs[SUBSET_DEF] >> metis_tac[MEM_EL]) >>
  `!i. i < LENGTH w ==> EL i args IN D1.carrier (EL i w)` by
    (rpt strip_tac >>
     `EL i w IN DSIG.sorts /\ EL i args IN fcar TG G1 D1 (FST t1) (EL i w)` by
       simp[] >>
     `EL i w NOTIN TG.VG /\ EL i w NOTIN TG.EG /\ EL i w NOTIN TG.ENA /\
      EL i w NOTIN TG.EEA` by
       (fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
     qpat_x_assum `EL i args IN fcar _ _ _ _ _` mp_tac >>
     qpat_x_assum `!i. i < LENGTH w ==> EL i args IN _` kall_tac >>
     simp[fcar_def]) >>
  `s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA /\ s NOTIN TG.EEA` by
    (fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  `fD s (D1.opfn x args) =
   D2.opfn x (GENLIST (\i. fD (EL i w) (EL i args)) (LENGTH w))` by
    (fs[fagt_B_8_def] >> first_x_assum irule >> simp[]) >>
  `!i. i < LENGTH w ==>
       fmap TG fG fD (EL i w) (EL i args) = fD (EL i w) (EL i args)` by
    (rpt strip_tac >>
     `EL i w NOTIN TG.VG /\ EL i w NOTIN TG.EG /\ EL i w NOTIN TG.ENA /\
      EL i w NOTIN TG.EEA` by
       (fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
     simp[fmap_def]) >>
  simp[fraw_def, fmap_def] >>
  AP_TERM_TAC >> simp[LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
  first_x_assum drule >> simp[fmap_def]
QED

(* aux for 11.3-c2: the operations of F(AG) on fitting arguments *)
Theorem fagt_11_3_c2_aux_fop:
  !DSIG TG G D fG op w s args.
    op IN (agsig_union (agsig_G TG) (dsig_lift DSIG)).ops (w, s) /\
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN fcar TG G D fG (EL i w)) ==>
    (falg DSIG TG G D fG).opfn op args = fraw G D op args
Proof
  rpt strip_tac >> simp[falg_def] >> IF_CASES_TAC >> simp[] >>
  `F` suffices_by simp[] >>
  qpat_x_assum `~_` mp_tac >> simp[] >>
  qexistsl_tac [`w`, `s`] >> simp[]
QED

(* aux for 11.3-c2: F(f) is a homomorphism *)
Theorem fagt_11_3_c2_aux_hom:
  !DSIG Sd TG G1 D1 t1 G2 D2 t2 fG fD.
    wf_sig DSIG /\ tgdisj DSIG TG /\ TG.VD = Sd /\
    is_typed_attr_graph DSIG Sd TG (G1,D1) t1 /\
    is_typed_attr_graph DSIG Sd TG (G2,D2) t2 /\
    is_egmor G1 G2 fG /\ is_hom DSIG D1 D2 fD /\
    (!s x. s IN Sd /\ x IN D1.carrier s ==> fG.fVD x = fD s x) /\
    (!v. v IN G1.VG ==> (FST t2).fVG (fG.fVG v) = (FST t1).fVG v) /\
    (!v. v IN G1.EG ==> (FST t2).fEG (fG.fEG v) = (FST t1).fEG v) /\
    (!v. v IN G1.ENA ==> (FST t2).fENA (fG.fENA v) = (FST t1).fENA v) /\
    (!v. v IN G1.EEA ==> (FST t2).fEEA (fG.fEEA v) = (FST t1).fEEA v) ==>
    is_hom (agsig_union (agsig_G TG) (dsig_lift DSIG))
      (falg DSIG TG G1 D1 (FST t1)) (falg DSIG TG G2 D2 (FST t2))
      (\s x. if x IN fcar TG G1 D1 (FST t1) s
             then fmap TG fG fD s x else ARB)
Proof
  rpt gen_tac >> strip_tac >>
  `Sd SUBSET DSIG.sorts` by
    (fs[fagt_8_7_def, fagt_8_7_atg_def, fagt_8_4_def]) >>
  `DISJOINT Sd (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA)` by
    (fs[tgdisj_def, DISJOINT_DEF, EXTENSION, SUBSET_DEF] >> metis_tac[]) >>
  `!G D t. is_typed_attr_graph DSIG Sd TG (G,D) t ==>
           is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG))
                  (falg DSIG TG G D (FST t))` by
    (rpt strip_tac >>
     irule fagt_11_3_c1 >> fs[tgdisj_def] >> metis_tac[]) >>
  `is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) (falg DSIG TG G1 D1 (FST t1)) /\
   is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) (falg DSIG TG G2 D2 (FST t2))` by
    metis_tac[] >>
  `!s x. x IN fcar TG G1 D1 (FST t1) s ==>
         fmap TG fG fD s x IN fcar TG G2 D2 (FST t2) s` by
    (rpt strip_tac >> pop_assum mp_tac >>
     simp[fcar_def] >> rw[] >> fs[fmap_def, fagt_8_1_egmor_def] >>
     fs[fagt_B_8_def]) >>
  simp[fagt_B_8_def] >> rpt conj_tac
  >- (simp[falg_def] >> rpt strip_tac >> simp[] >> metis_tac[])
  >- simp[falg_def]
  >> rpt strip_tac >>
  `!i. i < LENGTH w ==> EL i args IN fcar TG G1 D1 (FST t1) (EL i w)` by
    fs[falg_def] >>
  `!i. i < LENGTH w ==>
       fmap TG fG fD (EL i w) (EL i args) IN fcar TG G2 D2 (FST t2) (EL i w)` by
    metis_tac[] >>
  `!i. i < LENGTH w ==>
       (if EL i args IN fcar TG G1 D1 (FST t1) (EL i w)
        then fmap TG fG fD (EL i w) (EL i args) else ARB) =
       fmap TG fG fD (EL i w) (EL i args)` by
    (rpt strip_tac >> simp[]) >>
  `(falg DSIG TG G1 D1 (FST t1)).opfn op args = fraw G1 D1 op args` by
    (qspecl_then [`DSIG`, `TG`, `G1`, `D1`, `FST t1`, `op`, `w`, `s`, `args`]
       mp_tac fagt_11_3_c2_aux_fop >> simp[]) >>
  `(falg DSIG TG G2 D2 (FST t2)).opfn op
     (GENLIST (\i. fmap TG fG fD (EL i w) (EL i args)) (LENGTH w)) =
   fraw G2 D2 op (GENLIST (\i. fmap TG fG fD (EL i w) (EL i args)) (LENGTH w))` by
    (qspecl_then [`DSIG`, `TG`, `G2`, `D2`, `FST t2`, `op`, `w`, `s`,
                  `GENLIST (\i. fmap TG fG fD (EL i w) (EL i args)) (LENGTH w)`]
       mp_tac fagt_11_3_c2_aux_fop >> simp[EL_GENLIST]) >>
  `GENLIST (\i. if EL i args IN fcar TG G1 D1 (FST t1) (EL i w)
                then fmap TG fG fD (EL i w) (EL i args) else ARB) (LENGTH w) =
   GENLIST (\i. fmap TG fG fD (EL i w) (EL i args)) (LENGTH w)` by
    simp[GENLIST_FUN_EQ] >>
  `fraw G1 D1 op args IN fcar TG G1 D1 (FST t1) s` by
    (irule fagt_11_3_c1_aux_raw >> metis_tac[]) >>
  `fmap TG fG fD s (fraw G1 D1 op args) =
   fraw G2 D2 op (GENLIST (\i. fmap TG fG fD (EL i w) (EL i args)) (LENGTH w))` by
    (qspecl_then [`DSIG`, `Sd`, `TG`, `G1`, `D1`, `t1`, `G2`, `D2`, `t2`,
                  `fG`, `fD`, `op`, `w`, `s`, `args`] mp_tac
       fagt_11_3_c2_aux_op >> simp[]) >>
  simp[]
QED

(* aux for 11.3-c2: Def 8.8 morphisms between objects given as tuples *)
Theorem fagt_11_3_c2_aux_mor2:
  !DSIG Sd TG G1 D1 t1 G2 D2 t2 M.
    is_attr_type_graph DSIG Sd TG /\
    M IN (AGraphs_ATG DSIG Sd TG).hom ((G1,D1),t1) ((G2,D2),t2) ==>
    ?fG fD.
      M = (((G1,D1),t1),((fG,fD),((G2,D2),t2))) /\
      is_typed_attr_graph DSIG Sd TG (G1,D1) t1 /\
      is_typed_attr_graph DSIG Sd TG (G2,D2) t2 /\
      is_egmor G1 G2 fG /\ is_hom DSIG D1 D2 fD /\
      (!s x. s IN Sd /\ x IN D1.carrier s ==> fG.fVD x = fD s x) /\
      (!v. v IN G1.VG ==> (FST t2).fVG (fG.fVG v) = (FST t1).fVG v) /\
      (!v. v IN G1.EG ==> (FST t2).fEG (fG.fEG v) = (FST t1).fEG v) /\
      (!v. v IN G1.ENA ==> (FST t2).fENA (fG.fENA v) = (FST t1).fENA v) /\
      (!v. v IN G1.EEA ==> (FST t2).fEEA (fG.fEEA v) = (FST t1).fEEA v)
Proof
  rpt strip_tac >> drule_all fagt_11_3_c2_aux_mor >> strip_tac >> gvs[]
QED

(* aux for 11.3-c2: F(g o f) agrees with F(g) o F(f) on one element *)
Theorem fagt_11_3_c2_aux_comp:
  !TG G1 D1 fT fG fD gG gD s x.
    x IN fcar TG G1 D1 fT s ==>
    fmap TG (egmor_comp G1 gG fG)
         (\s x. if x IN D1.carrier s then gD s (fD s x) else ARB) s x =
    fmap TG gG gD s (fmap TG fG fD s x)
Proof
  rpt gen_tac >> strip_tac >> pop_assum mp_tac >>
  simp[fcar_def] >> rw[] >> simp[fmap_def, egmor_comp_def]
QED

(* Claim 11.3-c2 p223 l3 | deps: Def 8.8, Def B.9, Claim 11.3-c1 | proof: book *)
Theorem fagt_11_3_c2:
  !(DSIG : ('o, 's) alg_sig) Sd (TG : ('s, 's, 's, 's, 's) egraph).
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd TG /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    (!P Q M. M IN (AGraphs_ATG DSIG Sd TG).hom P Q ==>
       fmor TG M IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom
                      (fobj DSIG TG P) (fobj DSIG TG Q)) /\
    (!P. P IN (AGraphs_ATG DSIG Sd TG).obj ==>
       fmor TG ((AGraphs_ATG DSIG Sd TG).id P) =
       (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).id (fobj DSIG TG P)) /\
    (!P Q R M N.
       M IN (AGraphs_ATG DSIG Sd TG).hom P Q /\
       N IN (AGraphs_ATG DSIG Sd TG).hom Q R ==>
       fmor TG ((AGraphs_ATG DSIG Sd TG).comp P Q R N M) =
       (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).comp
         (fobj DSIG TG P) (fobj DSIG TG Q) (fobj DSIG TG R)
         (fmor TG N) (fmor TG M))
Proof
  rpt gen_tac >> strip_tac >>
  `tgdisj DSIG TG` by simp[tgdisj_def] >>
  `TG.VD = Sd` by
    (fs[fagt_8_7_atg_def, fagt_8_4_def] >>
     simp[EXTENSION, IN_BIGUNION, fagt_B_11_def, PULL_EXISTS] >>
     fs[SUBSET_DEF] >> metis_tac[IN_SING]) >>
  rpt conj_tac
  >- (rpt strip_tac >> drule_all fagt_11_3_c2_aux_mor >> strip_tac >>
      gvs[fagt_11_2_cat_def, fagt_B_9_def, fobj_def, fmor_def] >>
      irule fagt_11_3_c2_aux_hom >> metis_tac[])
  >- (rpt strip_tac >> PairCases_on `P` >>
      simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fmor_def, fobj_def,
           fagt_11_2_cat_def, fagt_B_9_def, falg_def, FUN_EQ_THM] >>
      rpt gen_tac >> IF_CASES_TAC >> simp[] >>
      pop_assum mp_tac >> simp[fcar_def] >> rw[] >>
      simp[fmap_def, egmor_id_def])
  >> rpt strip_tac >>
  PairCases_on `P` >> PairCases_on `Q` >> PairCases_on `R` >>
  qspecl_then [`DSIG`, `Sd`, `TG`, `P0`, `P1`, `(P2,P3)`, `Q0`, `Q1`, `(Q2,Q3)`, `M`]
    mp_tac fagt_11_3_c2_aux_mor2 >> simp[] >>
  disch_then (qx_choosel_then [`fG`, `fD`] strip_assume_tac) >>
  qspecl_then [`DSIG`, `Sd`, `TG`, `Q0`, `Q1`, `(Q2,Q3)`, `R0`, `R1`, `(R2,R3)`, `N`]
    mp_tac fagt_11_3_c2_aux_mor2 >> simp[] >>
  disch_then (qx_choosel_then [`gG`, `gD`] strip_assume_tac) >>
  `!s x. x IN fcar TG P0 P1 P2 s ==>
         fmap TG fG fD s x IN fcar TG Q0 Q1 Q2 s` by
    (rpt strip_tac >> pop_assum mp_tac >> simp[fcar_def] >> rw[] >>
     fs[fmap_def, fagt_8_1_egmor_def, fagt_B_8_def] >> metis_tac[]) >>
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fmor_def, fobj_def,
       fagt_11_2_cat_def, fagt_B_9_def, falg_def, FUN_EQ_THM] >>
  rpt gen_tac >> rw[] >> fs[] >>
  metis_tac[fagt_11_3_c2_aux_comp]
QED
