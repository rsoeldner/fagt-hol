Theory case13_22

Ancestors case13_20 case13_18 case13_17 case13_16 case13_14 case13_8 agraph9_8 agraph8_6 agraph8_4 agraph8_1 catA_1 pred_set

(* aux for 13.22: two typings of H for the same abstract step agree, H being covered by r'(D) and m'(R) *)
Theorem fagt_13_22_aux_eq:
  !SIG Sd zc TG Ig A Mp L K Rg DR l r tyL tyR NAC G tyG m AD AH d l' r' m' tyD tyH1 tyH2.
    fagt_13_18_trans SIG Sd zc TG Ig A Mp L K (Rg,DR) l r tyL tyR NAC G tyG m AD AH
      d l' r' m' tyD tyH1 /\
    fagt_13_18_trans SIG Sd zc TG Ig A Mp L K (Rg,DR) l r tyL tyR NAC G tyG m AD AH
      d l' r' m' tyD tyH2 /\
    (!v. v NOTIN (FST AH).VG ==> tyH1.fVG v = ARB) /\
    (!v. v NOTIN (FST AH).VD ==> tyH1.fVD v = ARB) /\
    (!e. e NOTIN (FST AH).EG ==> tyH1.fEG e = ARB) /\
    (!e. e NOTIN (FST AH).ENA ==> tyH1.fENA e = ARB) /\
    (!e. e NOTIN (FST AH).EEA ==> tyH1.fEEA e = ARB) /\
    (!v. v NOTIN (FST AH).VG ==> tyH2.fVG v = ARB) /\
    (!v. v NOTIN (FST AH).VD ==> tyH2.fVD v = ARB) /\
    (!e. e NOTIN (FST AH).EG ==> tyH2.fEG e = ARB) /\
    (!e. e NOTIN (FST AH).ENA ==> tyH2.fENA e = ARB) /\
    (!e. e NOTIN (FST AH).EEA ==> tyH2.fEEA e = ARB) /\
    (!x. x IN (FST AH).VG ==> x IN IMAGE (FST r').fVG (FST AD).VG \/ x IN IMAGE (FST m').fVG Rg.VG) /\
    (!x. x IN (FST AH).EG ==> x IN IMAGE (FST r').fEG (FST AD).EG \/ x IN IMAGE (FST m').fEG Rg.EG) /\
    (!x. x IN (FST AH).ENA ==> x IN IMAGE (FST r').fENA (FST AD).ENA \/ x IN IMAGE (FST m').fENA Rg.ENA) /\
    (!x. x IN (FST AH).EEA ==> x IN IMAGE (FST r').fEEA (FST AD).EEA \/ x IN IMAGE (FST m').fEEA Rg.EEA) ==>
    tyH1 = tyH2
Proof
  rw[fagt_13_18_trans_def] >>
  simp[egmor_component_equality, FUN_EQ_THM] >> rpt conj_tac >> gen_tac
  >- (Cases_on `x IN (FST AH).VG` >- (Cases_on `?y. y IN (FST AD).VG /\ x = (FST r').fVG y` >- (fs[] >> metis_tac[]) >>
      `?z. z IN Rg.VG /\ x = (FST m').fVG z` by metis_tac[] >> gvs[] >>
      qpat_x_assum `!x''. x'' IN Rg.VG /\ _ ==> tyH1.fVG _ = _` (qspec_then `z` mp_tac) >>
      qpat_x_assum `!x''. x'' IN Rg.VG /\ _ ==> tyH2.fVG _ = _` (qspec_then `z` mp_tac) >>
      simp[] >> metis_tac[]) >> metis_tac[])
  >- (Cases_on `x IN (FST AH).VD` >- (
        fs[fagt_13_8_concrete_def, fagt_13_8_def, fagt_8_4_def] >>
        gvs[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]) >>
      metis_tac[])
  >- (Cases_on `x IN (FST AH).EG` >- (Cases_on `?y. y IN (FST AD).EG /\ x = (FST r').fEG y` >- (fs[] >> metis_tac[]) >>
      `?z. z IN Rg.EG /\ x = (FST m').fEG z` by metis_tac[] >> gvs[] >>
      qpat_x_assum `!x''. x'' IN Rg.EG /\ _ ==> tyH1.fEG _ = _` (qspec_then `z` mp_tac) >>
      qpat_x_assum `!x''. x'' IN Rg.EG /\ _ ==> tyH2.fEG _ = _` (qspec_then `z` mp_tac) >>
      simp[] >> metis_tac[]) >> metis_tac[])
  >- (Cases_on `x IN (FST AH).ENA` >- (Cases_on `?y. y IN (FST AD).ENA /\ x = (FST r').fENA y` >- (fs[] >> metis_tac[]) >>
      `?z. z IN Rg.ENA /\ x = (FST m').fENA z` by metis_tac[] >> gvs[] >>
      qpat_x_assum `!x''. x'' IN Rg.ENA /\ _ ==> tyH1.fENA _ = _` (qspec_then `z` mp_tac) >>
      qpat_x_assum `!x''. x'' IN Rg.ENA /\ _ ==> tyH2.fENA _ = _` (qspec_then `z` mp_tac) >>
      simp[] >> metis_tac[]) >> metis_tac[])
  >- (Cases_on `x IN (FST AH).EEA` >- (Cases_on `?y. y IN (FST AD).EEA /\ x = (FST r').fEEA y` >- (fs[] >> metis_tac[]) >>
      `?z. z IN Rg.EEA /\ x = (FST m').fEEA z` by metis_tac[] >> gvs[] >>
      qpat_x_assum `!x''. x'' IN Rg.EEA /\ _ ==> tyH1.fEEA _ = _` (qspec_then `z` mp_tac) >>
      qpat_x_assum `!x''. x'' IN Rg.EEA /\ _ ==> tyH2.fEEA _ = _` (qspec_then `z` mp_tac) >>
      simp[] >> metis_tac[]) >> metis_tac[])
QED

(* aux for 13.22: 2 => 1 on matches, a consistent match for p_t is a consistent match for p *)
Theorem fagt_13_22_aux_match:
  !SIG Sd zc TG Ig A Mp (L : ('eea,'eg,'ena,'vd,'vg) egraph) (DL : ('vd,'o,'s) alg)
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK
     (R : ('eea,'eg,'ena,'vd,'vg) egraph) DR lG lD rG rD tyL tyK tyR NAC
     (G : ('eea,'eg,'ena,'vd,'vg) egraph) DG tyG mG mD tL tK tR NACbar.
    fagt_13_16_concrete SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC (tL,tK,tR) NACbar /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A G DG tyG /\
    tL = egmor_comp L tyG mG /\
    fagt_13_17 SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD) tL
      (fagt_13_20_nacs NACbar) (G,DG) tyG (mG,mD) ==>
    fagt_13_18 SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD) tyL
      (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD)
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_13_17_def, fagt_13_18_def] >> rpt conj_tac
  >- fs[fagt_13_16_concrete]
  >- (rpt strip_tac >>
      `egmor_comp Kg tL lG = egmor_comp Kg tR rG` by fs[fagt_13_16_concrete] >>
      pop_assum SUBST1_TAC >> simp[egmor_comp_def])
  >- (rpt gen_tac >> strip_tac >>
      PairCases_on `N` >> PairCases_on `n` >> PairCases_on `o'` >>
      gvs[fagt_13_20_nacs_def] >>
      spose_not_then strip_assume_tac >>
      first_x_assum (qspecl_then [`(N0,N1)`,`(n0,n1)`,`(o'0,o'1)`] mp_tac) >>
      simp[] >> fs[fagt_13_16_concrete] >> qexists_tac `tyN` >> simp[] >>
      conj_tac >- metis_tac[fagt_13_20_aux_tL, pairTheory.FST, pairTheory.SND] >>
      `is_attr_gmor SIG Sd L DL N0 N1 n0 n1` by (fs[fagt_13_16] >> metis_tac[]) >>
      fs[fagt_8_6_def, fagt_8_4_mor_def] >>
      qpat_x_assum `egmor_comp L o'0 n0 = mG` (SUBST1_TAC o SYM) >>
      fs[fagt_8_1_egmor_def] >>
      simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >> rw[])
QED

(* Thm 13.22 p278 l22 | deps: Lem 13.20, Def 13.16, Def 13.17, Def 13.18, Def 13.14, Fact 13.11, Def 9.8 | proof: book *)
Theorem fagt_13_22:
  !SIG Sd zc TG Ig A Mp (L : ('eea,'eg,'ena,'vd,'vg) egraph) (DL : ('vd,'o,'s) alg)
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK
     (R : ('eea,'eg,'ena,'vd,'vg) egraph) DR lG lD rG rD tyL tyK tyR NAC
     (G : ('eea,'eg,'ena,'vd,'vg) egraph) DG tyG mG mD AD AH d l' r' m' tyH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    fagt_13_16 SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A G DG tyG /\
    gluing_condition_AGraphs SIG Sd (L,DL) (Kg,DK) (R,DR) (G,DG) (lG,lD) (rG,rD)
      (mG,mD) /\
    is_pushout (AGraphs SIG Sd) ((Kg,DK),(L,DL),AD,(G,DG)) ((lG,lD),d) (l',(mG,mD)) /\
    is_pushout (AGraphs SIG Sd) ((Kg,DK),(R,DR),AD,AH) ((rG,rD),d) (r',m') /\
    (!v. v NOTIN (FST AH).VG ==> tyH.fVG v = ARB) /\
    (!v. v NOTIN (FST AH).VD ==> tyH.fVD v = ARB) /\
    (!e. e NOTIN (FST AH).EG ==> tyH.fEG e = ARB) /\
    (!e. e NOTIN (FST AH).ENA ==> tyH.fENA e = ARB) /\
    (!e. e NOTIN (FST AH).EEA ==> tyH.fEEA e = ARB) ==>
    ((* 1 *)
     fagt_13_18_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
       tyL tyR (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD) AD AH d l' r' m'
       (egmor_comp (FST AD) tyG (FST l')) tyH <=>
     (* 2 *)
     ?tK tR NACbar.
       fagt_13_16_concrete SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
         (tyL,tyK,tyR) NAC (egmor_comp L tyG mG,tK,tR) NACbar /\
       (!v. v NOTIN R.VG ==> tR.fVG v = ARB) /\ (!v. v NOTIN R.VD ==> tR.fVD v = ARB) /\
       (!e. e NOTIN R.EG ==> tR.fEG e = ARB) /\ (!e. e NOTIN R.ENA ==> tR.fENA e = ARB) /\
       (!e. e NOTIN R.EEA ==> tR.fEEA e = ARB) /\
       fagt_13_17_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
         (egmor_comp L tyG mG) tK tR (fagt_13_20_nacs NACbar) (G,DG) tyG (mG,mD)
         AD AH d l' r' m' (egmor_comp (FST AD) tyG (FST l')) tyH)
Proof
  rpt gen_tac >> strip_tac >> eq_tac
  >- (strip_tac >>
      `fagt_13_18 SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD) tyL
         (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD)` by fs[fagt_13_18_trans_def] >>
      drule_all fagt_13_20 >> strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      `tyH' = tyH` by (qpat_x_assum `fagt_13_18_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tyH` assume_tac >>
                       drule fagt_13_22_aux_eq >> disch_then (qspec_then `tyH'` mp_tac) >>
                       impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
                       disch_then (ACCEPT_TAC o SYM)) >>
      pop_assum SUBST_ALL_TAC >>
      qexistsl_tac [`egmor_comp Kg (egmor_comp L tyG mG) lG`,
        `fagt_13_20_tR Kg R rG (egmor_comp Kg (egmor_comp L tyG mG) lG) tyR`,
        `fagt_13_20_NACbar SIG Sd zc TG Ig A L (egmor_comp L tyG mG) NAC`] >>
      asm_rewrite_tac[fagt_13_20_aux_7])
  >- (strip_tac >>
      `fagt_13_18 SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD) tyL
         (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD)` by
        (irule fagt_13_22_aux_match >> fs[fagt_13_17_trans_def] >> metis_tac[]) >>
      drule_all fagt_13_20 >> strip_tac >>
      first_x_assum (qspecl_then [`tK`,`tR`,`NACbar`] mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      `tyH = tyH'` suffices_by
        (disch_then SUBST_ALL_TAC >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `!x. is_concrete_clan_morphism _ _ _ _ _ _ (FST AH) (SND AH) x /\ _ ==> _`
        irule >>
      qpat_x_assum `fagt_13_17_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tyH`
        (strip_assume_tac o REWRITE_RULE [fagt_13_17_trans_def]) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qpat_x_assum `tR = _` (SUBST_ALL_TAC o SYM) >> first_assum ACCEPT_TAC)
QED
