Theory case13_24c

Ancestors case13_24b case13_24a case13_24u1 case13_23 case13_20 case13_17 case13_16 case13_13 case13_11 case13_8 agraph9_8 agraph8_6 agraph8_4 agraph8_1 graph2_3 graph2_2 relation pred_set

(* aux for 13.24: u_ATG turns a direct transformation of GG-bar into one of GG-hat, and the result is concretely typed *)
Theorem fagt_13_24_aux_25:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tG H tH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) (f1324_U zc SIG (FST G) tG) /\
    atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P) (G,tG) (H,tH) ==>
    atgi_hat_step SIG Sd zc TG Ig A Mp (atgi_phat SIG Sd zc TG Ig A P)
      (G,f1324_U zc SIG (FST G) tG) (H,f1324_U zc SIG (FST H) tH) /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) (f1324_U zc SIG (FST H) tH)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `atgi_bar_step _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_13_24_aux_bstep_def]) >>
  drule fagt_13_24_aux_21 >>
  disch_then (qx_choosel_then [`tys`,`NAC`,`cL`,`cK`,`cR`,`NACbar`] strip_assume_tac) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `l' IN (AGraphs SIG Sd).hom D G /\ m IN (AGraphs SIG Sd).hom L G /\
   k IN (AGraphs SIG Sd).hom Kg D /\ r' IN (AGraphs SIG Sd).hom D H /\
   m' IN (AGraphs SIG Sd).hom R H` by fs[fagt_2_16_def] >>
  drule fagt_13_24_aux_22 >> strip_tac >>
  `is_atgi SIG Sd zc TG Ig A` by fs[fagt_13_8_concrete_def, fagt_13_8_def] >>
  `is_clan_morphism SIG Sd zc TG Ig A (FST L) (SND L) cL /\
   is_clan_morphism SIG Sd zc TG Ig A (FST Kg) (SND Kg) cK /\
   is_clan_morphism SIG Sd zc TG Ig A (FST R) (SND R) cR` by fs[fagt_13_8_concrete_def] >>
  `f1324_U zc SIG (FST L) (atgi_lift SIG Sd zc TG Ig A (FST L) (SND L) cL) = cL /\
   f1324_U zc SIG (FST Kg) (atgi_lift SIG Sd zc TG Ig A (FST Kg) (SND Kg) cK) = cK /\
   f1324_U zc SIG (FST R) (atgi_lift SIG Sd zc TG Ig A (FST R) (SND R) cR) = cR` by
    metis_tac[fagt_13_24_aux_15] >>
  `f1324_bty SIG Sd zc TG Ig D (f1324_comp D tG l')` by
    (irule fagt_13_24_aux_17 >> metis_tac[]) >>
  qabbrev_tac `tyG = f1324_U zc SIG (FST G) tG` >>
  qabbrev_tac `tyH = f1324_U zc SIG (FST H) tH` >>
  `egmor_comp (FST L) tyG (FST m) = cL` by metis_tac[fagt_13_24_aux_18] >>
  `f1324_U zc SIG (FST D) (f1324_comp D tG l') = egmor_comp (FST D) tyG (FST l')` by
    metis_tac[fagt_13_24_aux_18] >>
  `egmor_comp (FST Kg) (egmor_comp (FST D) tyG (FST l')) (FST k) = cK` by
    metis_tac[fagt_13_24_aux_18] >>
  `egmor_comp (FST D) tyH (FST r') = egmor_comp (FST D) tyG (FST l')` by
    metis_tac[fagt_13_24_aux_18] >>
  `egmor_comp (FST R) tyH (FST m') = cR` by metis_tac[fagt_13_24_aux_18] >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST D) (SND D)
     (egmor_comp (FST D) tyG (FST l'))` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`FST D`,`SND D`,`FST G`,`SND G`,`l'`,`tyG`]
       mp_tac fagt_13_11 >> fs[fagt_13_8_concrete_def]) >>
  `is_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) tyH` by
    metis_tac[fagt_13_24_aux_13] >>
  (* Rem 13.25: H is covered by D and R *)
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) tyH` by
    (`!z. z IN (FST H).VG ==>
          (?b. b IN (FST R).VG /\ (FST m').fVG b = z) \/
          (?c. c IN (FST D).VG /\ (FST r').fVG c = z)` by
       (qspecl_then [`SIG`,`Sd`,`Kg`,`R`,`D`,`H`,`r`,`k`,`m'`,`r'`] mp_tac fagt_13_13_aux_spo >>
        impl_tac >- asm_rewrite_tac[] >>
        simp[spo_def]) >>
     `!n. n IN (FST D).VG ==> tyH.fVG ((FST r').fVG n) NOTIN A` by
       (qpat_x_assum `is_concrete_clan_morphism _ _ _ _ _ _ (FST D) _ _` mp_tac >>
        qpat_x_assum `egmor_comp (FST D) tyH (FST r') = _` (SUBST1_TAC o SYM) >>
        simp[fagt_13_8_concrete_def, egmor_comp_def]) >>
     `!n. n IN (FST R).VG ==> tyH.fVG ((FST m').fVG n) NOTIN A` by
       (qpat_x_assum `is_concrete_clan_morphism _ _ _ _ _ _ (FST R) _ cR` mp_tac >>
        qpat_x_assum `egmor_comp (FST R) tyH (FST m') = _` (SUBST1_TAC o SYM) >>
        simp[fagt_13_8_concrete_def, egmor_comp_def]) >>
     simp[fagt_13_8_concrete_def] >> metis_tac[]) >>
  (* NAC-bar *)
  `!N0 N1 n o'.
     (N0,N1,n,egmor_comp N0 tyG (FST o')) IN NACbar /\ o' IN Mp /\
     o' IN (AGraphs SIG Sd).hom (N0,N1) G /\
     (AGraphs SIG Sd).comp L (N0,N1) G o' n = m ==> F` by
    (rpt gen_tac >> strip_tac >>
     `f1324_ext N0 (egmor_comp N0 tyG (FST o'))` by simp[fagt_13_24_aux_12] >>
     `f1324_bty SIG Sd zc TG Ig (N0,N1) (f1324_comp (N0,N1) tG o')` by
       (irule fagt_13_24_aux_17 >> metis_tac[]) >>
     `f1324_U zc SIG N0 (f1324_comp (N0,N1) tG o') = egmor_comp N0 tyG (FST o')` by
       metis_tac[fagt_13_24_aux_18, pairTheory.FST] >>
     `atgi_lift SIG Sd zc TG Ig A N0 N1 (egmor_comp N0 tyG (FST o')) =
      f1324_comp (N0,N1) tG o'` by
       (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`(N0,N1)`,`f1324_comp (N0,N1) tG o'`]
          mp_tac fagt_13_24_aux_14 >> simp[]) >>
     qpat_x_assum `!N DN n tN o'. ~_`
       (qspecl_then [`N0`,`N1`,`n`,`f1324_comp (N0,N1) tG o'`,`o'`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `!N n tN o'.
     (N,n,tN) IN fagt_13_20_nacs NACbar /\ o' IN Mp /\
     o' IN (AGraphs SIG Sd).hom N G /\
     (AGraphs SIG Sd).comp L N G o' n = m /\
     egmor_comp (FST N) tyG (FST o') = tN ==> F` by
    (rpt gen_tac >> PairCases_on `N` >>
     simp[fagt_13_20_nacs_def] >> metis_tac[]) >>
  conj_tac >- (
    rewrite_tac[fagt_13_24_aux_hstep_def] >>
    qexistsl_tac [`L`,`Kg`,`R`,`l`,`r`,`tys`,`NAC`,`cL`,`cK`,`cR`,`NACbar`,`m`,`D`,`k`,
                  `l'`,`r'`,`m'`,`egmor_comp (FST D) tyG (FST l')`] >>
    asm_rewrite_tac[fagt_13_17_trans_def, fagt_13_17_def]) >>
  first_assum ACCEPT_TAC
QED

(* aux for 13.24: lifting the typings turns a direct transformation of GG-hat into one of GG-bar *)
Theorem fagt_13_24_aux_26:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tyG H tyH.
    is_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG /\
    atgi_hat_step SIG Sd zc TG Ig A Mp (atgi_phat SIG Sd zc TG Ig A P) (G,tyG) (H,tyH) ==>
    atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P)
      (G,f1324_L SIG Sd zc TG Ig A G tyG) (H,f1324_L SIG Sd zc TG Ig A H tyH) /\
    is_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) tyH
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `atgi_hat_step _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_13_24_aux_hstep_def]) >>
  rename1 `fagt_13_17_trans SIG Sd zc TG Ig A Mp L Kg R` >>
  qpat_x_assum `fagt_13_17_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_13_17_trans_def, fagt_13_17_def]) >>
  `is_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) tyH /\
   is_clan_morphism SIG Sd zc TG Ig A (FST D) (SND D) tyD` by fs[fagt_13_8_concrete_def] >>
  `l' IN (AGraphs SIG Sd).hom D G /\ m IN (AGraphs SIG Sd).hom L G /\
   k IN (AGraphs SIG Sd).hom Kg D /\ r' IN (AGraphs SIG Sd).hom D H /\
   m' IN (AGraphs SIG Sd).hom R H` by fs[fagt_2_16_def] >>
  `f1324_ext (FST L) tL /\ f1324_ext (FST Kg) tK /\ f1324_ext (FST R) tR /\
   f1324_ext (FST D) tyD` by metis_tac[fagt_13_24_aux_12] >>
  drule_all fagt_13_24_aux_20 >> strip_tac >>
  drule fagt_13_24_aux_22 >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`G`,`tyG`] mp_tac fagt_13_24_aux_24 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`H`,`tyH`] mp_tac fagt_13_24_aux_24 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qabbrev_tac `bG = f1324_L SIG Sd zc TG Ig A G tyG` >>
  qabbrev_tac `bH = f1324_L SIG Sd zc TG Ig A H tyH` >>
  `f1324_comp L bG m = atgi_lift SIG Sd zc TG Ig A (FST L) (SND L) tL /\
   f1324_comp D bG l' = atgi_lift SIG Sd zc TG Ig A (FST D) (SND D) tyD /\
   f1324_comp D bH r' = atgi_lift SIG Sd zc TG Ig A (FST D) (SND D) tyD /\
   f1324_comp R bH m' = atgi_lift SIG Sd zc TG Ig A (FST R) (SND R) tR` by metis_tac[] >>
  `f1324_comp Kg (atgi_lift SIG Sd zc TG Ig A (FST D) (SND D) tyD) k =
   atgi_lift SIG Sd zc TG Ig A (FST Kg) (SND Kg) tK` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Kg`,`D`,`k`,`tyD`] mp_tac fagt_13_24_aux_19 >>
     asm_rewrite_tac[]) >>
  `!N DN n tN o'.
     (N,DN,n,tN) IN NACbar /\ f1324_ext N tN /\ o' IN Mp /\
     o' IN (AGraphs SIG Sd).hom (N,DN) G /\
     (AGraphs SIG Sd).comp L (N,DN) G o' n = m /\
     f1324_comp (N,DN) bG o' = atgi_lift SIG Sd zc TG Ig A N DN tN ==> F` by
    (rpt strip_tac >>
     `is_clan_morphism SIG Sd zc TG Ig A N DN tN` by
       (res_tac >> fs[fagt_13_8_concrete_def]) >>
     `is_clan_morphism SIG Sd zc TG Ig A N DN (egmor_comp N tyG (FST o'))` by
       (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`N`,`DN`,`FST G`,`SND G`,`o'`,`tyG`]
          mp_tac fagt_13_11 >> simp[]) >>
     `atgi_lift SIG Sd zc TG Ig A N DN (egmor_comp N tyG (FST o')) =
      atgi_lift SIG Sd zc TG Ig A N DN tN` by
       (qpat_x_assum `!X f. _ ==> f1324_comp X bG f = _` (qspecl_then [`(N,DN)`,`o'`] mp_tac) >>
        simp[]) >>
     `egmor_comp N tyG (FST o') = tN` by
       (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`(N,DN)`,`tN`] mp_tac fagt_13_24_aux_15 >>
        qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`(N,DN)`,`egmor_comp N tyG (FST o')`]
          mp_tac fagt_13_24_aux_15 >>
        simp[fagt_13_24_aux_12] >> metis_tac[]) >>
     qpat_x_assum `!N n tN o'. ~_`
       (qspecl_then [`(N,DN)`,`n`,`tN`,`o'`] mp_tac) >>
     simp[fagt_13_20_nacs_def]) >>
  conj_tac >- (
    rewrite_tac[fagt_13_24_aux_bstep_def] >>
    qexistsl_tac [`L`,`Kg`,`R`,`l`,`r`,
      `atgi_lift SIG Sd zc TG Ig A (FST L) (SND L) tL`,
      `atgi_lift SIG Sd zc TG Ig A (FST Kg) (SND Kg) tK`,
      `atgi_lift SIG Sd zc TG Ig A (FST R) (SND R) tR`,
      `{(N,DN,n,atgi_lift SIG Sd zc TG Ig A N DN tN) | (N,DN,n,tN) IN NACbar /\ f1324_ext N tN}`,
      `m`,`D`,`k`,`l'`,`r'`,`m'`,
      `atgi_lift SIG Sd zc TG Ig A (FST D) (SND D) tyD`] >>
    asm_rewrite_tac[] >>
    rpt gen_tac >> simp[] >> metis_tac[]) >>
  first_assum ACCEPT_TAC
QED
