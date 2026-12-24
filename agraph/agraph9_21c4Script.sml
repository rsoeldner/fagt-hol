Theory agraph9_21c4

Ancestors agraph9_21c3 agraph9_21c2 agraph8_11c2 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_8 algB_7 algB_1 catA_1 pred_set list

(* aux for 9.21-c4: an iso j : K' -> K with m o j = m' makes the factorization unique *)
Theorem fagt_9_21_c4_aux_cat:
  !(C : ('o,'m) cat) A K1 K2 Cc e m e' m' j.
    is_category C /\ A IN C.obj /\ K1 IN C.obj /\ K2 IN C.obj /\ Cc IN C.obj /\
    e IN C.hom A K1 /\ m IN C.hom K1 Cc /\ e' IN C.hom A K2 /\ m' IN C.hom K2 Cc /\
    C.comp A K1 Cc m e = C.comp A K2 Cc m' e' /\
    iso C K2 K1 j /\ C.comp K2 K1 Cc m j = m' /\
    mono C K1 Cc m /\ epi C A K1 e ==>
    ?!i. iso C K1 K2 i /\ C.comp A K1 K2 i e = e' /\ C.comp K1 K2 Cc m' i = m
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `iso C K2 K1 j` (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  rename1 `C.comp K1 K2 K1 j jj = C.id K1` >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.comp A K2 K1 j e' IN C.hom A K1` by metis_tac[] >>
  `C.comp A K2 Cc (C.comp K2 K1 Cc m j) e' = C.comp A K1 Cc m (C.comp A K2 K1 j e')` by
    metis_tac[] >>
  `C.comp A K2 K1 j e' = e` by
    (qpat_x_assum `mono _ _ _ _` (mp_tac o REWRITE_RULE [fagt_A_12_def]) >>
     strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `jj` >> rpt conj_tac
      >- (simp[fagt_A_9_def] >> qexists_tac `j` >> simp[])
      >- (`C.comp A K2 K2 (C.comp K2 K1 K2 jj j) e' = C.comp A K1 K2 jj (C.comp A K2 K1 j e')` by
            metis_tac[] >>
          `C.comp A K2 K2 (C.id K2) e' = e'` by metis_tac[] >>
          metis_tac[])
      >- (`C.comp K1 K2 Cc (C.comp K2 K1 Cc m j) jj = C.comp K1 K1 Cc m (C.comp K1 K2 K1 j jj)` by
            metis_tac[] >>
          `C.comp K1 K1 Cc m (C.id K1) = m` by metis_tac[] >>
          metis_tac[]))
  >- (rpt strip_tac >> fs[fagt_A_9_def] >>
      qpat_x_assum `epi _ _ _ _` (mp_tac o REWRITE_RULE [fagt_A_12_epi_def]) >>
      strip_tac >> first_x_assum irule >> simp[] >> metis_tac[])
QED

(* aux for 9.21-c4: a slice of a category is a category *)
Theorem fagt_9_21_c4_aux_slice:
  !C X. is_category C /\ X IN C.obj ==> is_category (slice_cat C X)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rewrite_tac[fagt_2_10_def] >> simp[fagt_A_5_def] >> rpt conj_tac >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 9.21-c4: the second mono part, corestricted to the image, is a morphism into K *)
Theorem fagt_9_21_c4_aux_j:
  !SIG Sd A C f K' e' m'.
    f IN (AGraphs SIG Sd).hom A C /\
    e' IN (AGraphs SIG Sd).hom A K' /\ m' IN (AGraphs SIG Sd).hom K' C /\
    surj_amor A K' e' /\
    (AGraphs SIG Sd).comp A K' C m' e' = f ==>
    m' IN (AGraphs SIG Sd).hom K' (img_K SIG Sd A C f)
Proof
  rpt gen_tac >> strip_tac >>
  `img_K SIG Sd A C f IN (AGraphs SIG Sd).obj` by metis_tac[fagt_9_21_c2_aux_obj] >>
  qspecl_then [`SIG`,`Sd`,`A`,`C`,`f`] mp_tac fagt_8_12_aux_homarb >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`K'`,`C`,`m'`,`e'`,`f`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_x_assum `(AGraphs SIG Sd).comp _ _ _ _ _ = _` kall_tac >>
  qpat_x_assum `img_K _ _ _ _ _ IN _` mp_tac >>
  qpat_x_assum `surj_amor _ _ _` mp_tac >>
  qpat_x_assum `m' IN _` mp_tac >> qpat_x_assum `e' IN _` mp_tac >>
  qpat_x_assum `f IN _` mp_tac >>
  PairCases_on `A` >> PairCases_on `K'` >> PairCases_on `C` >> PairCases_on `f` >>
  PairCases_on `e'` >> PairCases_on `m'` >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, img_K_def, surj_amor_def, SURJ_DEF] >>
  rpt strip_tac >> fs[]
  >- (`!v. v IN K'0.VD ==> ?s x. s IN Sd /\ x IN A1.carrier s /\ m'0.fVD v = f1 s x` by
        (rpt strip_tac >>
         `?y. y IN A0.VD /\ e'0.fVD y = v` by metis_tac[] >>
         `A0.VD = BIGUNION (IMAGE A1.carrier Sd)` by fs[fagt_8_4_def] >>
         `?s. s IN Sd /\ y IN A1.carrier s` by
           (qpat_x_assum `A0.VD = _` (fn th => fs[th, IN_BIGUNION, IN_IMAGE]) >>
            metis_tac[]) >>
         qexistsl_tac [`s`,`y`] >> metis_tac[]) >>
      fs[fagt_8_1_egmor_def, img_egraph_def] >>
      rpt strip_tac >> simp[IN_IMAGE, IN_BIGUNION, PULL_EXISTS] >>
      metis_tac[])
  >- (`is_alg SIG (img_alg SIG A1 C1 f1)` by metis_tac[fagt_9_21_c2_aux_alg] >>
      `is_alg SIG K'1` by fs[fagt_B_8_def] >>
      simp[fagt_B_8_def] >> rpt conj_tac
      >- (rpt strip_tac >> simp[img_alg_def] >> metis_tac[])
      >- fs[fagt_B_8_def]
      >- (rpt strip_tac >>
          `m'1 s (K'1.opfn op args) =
           C1.opfn op (GENLIST (\i. m'1 (EL i w) (EL i args)) (LENGTH w))` by
            (qpat_x_assum `is_hom SIG K'1 C1 m'1` mp_tac >> simp[fagt_B_8_def]) >>
          simp[img_alg_def] >> IF_CASES_TAC >- simp[] >>
          fs[] >> first_x_assum (qspecl_then [`w`,`s`] mp_tac) >>
          simp[EL_GENLIST] >> rpt strip_tac >>
          `EL i args IN K'1.carrier (EL i w)` by metis_tac[] >>
          `?y. y IN A1.carrier (EL i w) /\ e'1 (EL i w) y = EL i args` by
            metis_tac[] >>
          `m'1 (EL i w) (EL i args) = f1 (EL i w) y` by metis_tac[] >>
          qpat_x_assum `!x. _ = f1 (EL i w) x ==> _` (qspec_then `y` mp_tac) >>
          simp[EL_GENLIST]))
QED

(* aux for 9.21-c4: that corestriction is bijective in every component *)
Theorem fagt_9_21_c4_aux_bij:
  !SIG Sd A C f K' e' m'.
    f IN (AGraphs SIG Sd).hom A C /\
    e' IN (AGraphs SIG Sd).hom A K' /\ m' IN (AGraphs SIG Sd).hom K' C /\
    surj_amor A K' e' /\ inj_amor K' C m' /\
    (AGraphs SIG Sd).comp A K' C m' e' = f ==>
    surj_amor K' (img_K SIG Sd A C f) m' /\ inj_amor K' (img_K SIG Sd A C f) m'
Proof
  rpt gen_tac >> strip_tac >>
  `m' IN (AGraphs SIG Sd).hom K' (img_K SIG Sd A C f)` by
    metis_tac[fagt_9_21_c4_aux_j] >>
  qspecl_then [`SIG`,`Sd`,`A`,`C`,`f`] mp_tac fagt_8_12_aux_homarb >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`K'`,`C`,`m'`,`e'`,`f`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_x_assum `(AGraphs SIG Sd).comp _ _ _ _ _ = _` kall_tac >>
  qpat_x_assum `m' IN (AGraphs SIG Sd).hom K' (img_K _ _ _ _ _)` mp_tac >>
  qpat_x_assum `surj_amor _ _ _` mp_tac >>
  qpat_x_assum `inj_amor _ _ _` mp_tac >>
  qpat_x_assum `m' IN _` mp_tac >> qpat_x_assum `e' IN _` mp_tac >>
  qpat_x_assum `f IN _` mp_tac >>
  PairCases_on `A` >> PairCases_on `K'` >> PairCases_on `C` >> PairCases_on `f` >>
  PairCases_on `e'` >> PairCases_on `m'` >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, img_K_def, surj_amor_def, inj_amor_def] >>
  rpt strip_tac >> fs[] >>
  `!s x. s IN Sd /\ x IN A1.carrier s ==>
         e'1 s x IN K'0.VD /\ m'0.fVD (e'1 s x) = f1 s x` by
    (rpt gen_tac >> strip_tac >>
     `e'1 s x IN K'1.carrier s` by fs[SURJ_DEF] >>
     `K'0.VD = BIGUNION (IMAGE K'1.carrier Sd)` by fs[fagt_8_4_def] >>
     conj_tac >- (simp[IN_BIGUNION, IN_IMAGE] >> metis_tac[]) >>
     metis_tac[]) >>
  qpat_x_assum `is_attr_graph _ _ (img_egraph _ _ _ _ _ _) _` kall_tac >>
  qpat_x_assum `is_egmor K'0 _ m'0`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_8_1_egmor_def, img_egraph_def]) >>
  qpat_x_assum `is_hom SIG K'1 _ m'1`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_B_8_def, img_alg_def]) >>
  RULE_ASSUM_TAC (REWRITE_RULE [SURJ_DEF, INJ_DEF]) >>
  rewrite_tac[SURJ_DEF, INJ_DEF] >>
  qpat_x_assum `!w s op args. _ ==> m'1 s _ = _` kall_tac >>
  rpt (qpat_x_assum `is_alg _ _` kall_tac) >>
  simp_tac (srw_ss()) [img_egraph_def, img_alg_def, PULL_EXISTS] >>
  rpt strip_tac >>
  FIRST [res_tac >> asm_simp_tac (srw_ss()) [] >> NO_TAC,
         (res_tac >> qpat_x_assum `_ = IMAGE _ _` SUBST_ALL_TAC >>
          qpat_x_assum `_ IN IMAGE _ _` mp_tac >>
          qpat_x_assum `s' IN Sd` mp_tac >> rpt (pop_assum kall_tac) >>
          rw[IN_IMAGE] >> metis_tac[] >> NO_TAC),
         res_tac >> metis_tac[]]
QED

(* aux for 9.21-c4: the inclusion of K after the corestriction gives m' back *)
Theorem fagt_9_21_c4_aux_incl:
  !SIG Sd A C f K' m'.
    m' IN (AGraphs SIG Sd).hom K' (img_K SIG Sd A C f) ==>
    (AGraphs SIG Sd).comp K' (img_K SIG Sd A C f) C
      ((AGraphs SIG Sd).id (img_K SIG Sd A C f)) m' = m'
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`K'`,`img_K SIG Sd A C f`,`m'`] mp_tac fagt_8_12_aux_homarb >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`K'`,`img_K SIG Sd A C f`,`C`,
               `(AGraphs SIG Sd).id (img_K SIG Sd A C f)`,`m'`,`m'`]
    mp_tac fagt_8_12_aux_comp >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then SUBST1_TAC >>
  qpat_x_assum `m' IN _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, egmor_id_def] >>
  strip_tac >> fs[fagt_8_1_egmor_def, fagt_B_8_def]
QED

(* Claim 9.21-c4 p196 l1 | deps: Def 8.7, Def 8.8, Constr 9.21-c2, Claim 9.21-c3 | proof: own *)
Theorem fagt_9_21_c4:
  !SIG Sd zc TG A tA C tC f KT e m K' e' m'.
    INJ zc SIG.sorts UNIV /\
    ((A, tA), (f, (C, tC))) IN (AGraphs_ATG SIG Sd zc TG).hom (A, tA) (C, tC) /\
    img_fact SIG Sd zc TG A tA C tC f = (KT, e, m) /\
    e' IN agE0 SIG Sd zc TG /\ m' IN agM0 SIG Sd zc TG /\
    e' IN (AGraphs_ATG SIG Sd zc TG).hom (A, tA) K' /\
    m' IN (AGraphs_ATG SIG Sd zc TG).hom K' (C, tC) /\
    (AGraphs_ATG SIG Sd zc TG).comp (A, tA) K' (C, tC) m' e' =
      ((A, tA), (f, (C, tC))) ==>
    ?!i. iso (AGraphs_ATG SIG Sd zc TG) KT K' i /\
         (AGraphs_ATG SIG Sd zc TG).comp (A, tA) KT K' i e = e' /\
         (AGraphs_ATG SIG Sd zc TG).comp KT K' (C, tC) m' i = m
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_9_21_c2 >> strip_tac >>
  drule_all fagt_9_21_c3 >> strip_tac >>
  `mono (AGraphs_ATG SIG Sd zc TG) KT (C,tC) m /\
   epi (AGraphs_ATG SIG Sd zc TG) (A,tA) KT e` by metis_tac[] >>
  `f IN (AGraphs SIG Sd).hom A C /\ A IN (AGraphs SIG Sd).obj /\
   C IN (AGraphs SIG Sd).obj /\
   tC IN (AGraphs SIG Sd).hom C (TG, final_alg_on zc SIG)` by
    (qpat_x_assum `((A,tA),_) IN _` mp_tac >> simp[fagt_8_8_def, fagt_A_5_def]) >>
  `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
    (qpat_x_assum `tC IN _` mp_tac >> simp[fagt_8_6_def, fagt_8_4_mor_def]) >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by
    (simp[fagt_8_8_def] >> irule fagt_9_21_c4_aux_slice >> simp[fagt_8_12_aux_cat]) >>
  `?K'0 K'1. K' = (K'0,K'1)` by metis_tac[pairTheory.PAIR] >>
  pop_assum SUBST_ALL_TAC >>
  `?e0. e' = ((A,tA),(e0,(K'0,K'1)))` by
    (qpat_x_assum `e' IN (AGraphs_ATG _ _ _ _).hom _ _` mp_tac >>
     simp[fagt_8_8_def, fagt_A_5_def] >> metis_tac[]) >>
  `?m0. m' = ((K'0,K'1),(m0,(C,tC)))` by
    (qpat_x_assum `m' IN (AGraphs_ATG _ _ _ _).hom _ _` mp_tac >>
     simp[fagt_8_8_def, fagt_A_5_def] >> metis_tac[]) >>
  qpat_x_assum `e' = _` SUBST_ALL_TAC >>
  qpat_x_assum `m' = _` SUBST_ALL_TAC >>
  `e0 IN (AGraphs SIG Sd).hom A K'0 /\ K'0 IN (AGraphs SIG Sd).obj /\
   K'1 IN (AGraphs SIG Sd).hom K'0 (TG, final_alg_on zc SIG)` by
    (qpat_x_assum `((A,tA),(e0,_)) IN (AGraphs_ATG _ _ _ _).hom _ _` mp_tac >>
     simp[fagt_8_8_def, fagt_A_5_def]) >>
  `m0 IN (AGraphs SIG Sd).hom K'0 C /\
   (AGraphs SIG Sd).comp K'0 C (TG, final_alg_on zc SIG) tC m0 = K'1` by
    (qpat_x_assum `((K'0,K'1),(m0,_)) IN (AGraphs_ATG _ _ _ _).hom _ _` mp_tac >>
     simp[fagt_8_8_def, fagt_A_5_def]) >>
  `(AGraphs SIG Sd).comp A K'0 C m0 e0 = f` by
    (qpat_x_assum `(AGraphs_ATG _ _ _ _).comp _ (K'0,K'1) _ _ _ = _` mp_tac >>
     simp[fagt_8_8_def, fagt_A_5_def]) >>
  `surj_amor A K'0 e0` by
    (qpat_x_assum `((A,tA),(e0,_)) IN agE0 _ _ _ _` mp_tac >> simp[agE0_def]) >>
  `inj_amor K'0 C m0` by
    (qpat_x_assum `((K'0,K'1),(m0,_)) IN agM0 _ _ _ _` mp_tac >> simp[agM0_def]) >>
  qpat_x_assum `img_fact _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[fagt_9_21_c2_def, LET_THM] >> strip_tac >>
  qpat_x_assum `_ = KT` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = e` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = m` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `K0 = img_K SIG Sd A C f` >>
  qabbrev_tac `T0 = (TG, final_alg_on zc SIG)` >>
  qabbrev_tac `tK = (AGraphs SIG Sd).comp K0 C T0 tC ((AGraphs SIG Sd).id K0)` >>
  `K0 IN (AGraphs SIG Sd).obj` by metis_tac[fagt_9_21_c2_aux_obj] >>
  `(AGraphs SIG Sd).id K0 IN (AGraphs SIG Sd).hom K0 C` by
    metis_tac[fagt_9_21_c2_aux_m] >>
  `m0 IN (AGraphs SIG Sd).hom K'0 K0` by metis_tac[fagt_9_21_c4_aux_j] >>
  `surj_amor K'0 K0 m0 /\ inj_amor K'0 K0 m0` by metis_tac[fagt_9_21_c4_aux_bij] >>
  `(AGraphs SIG Sd).comp K'0 K0 C ((AGraphs SIG Sd).id K0) m0 = m0` by
    metis_tac[fagt_9_21_c4_aux_incl] >>
  `tK IN (AGraphs SIG Sd).hom K0 T0` by
    (simp[Abbr `tK`] >> irule fagt_9_21_c2_aux_cc >> simp[fagt_8_12_aux_cat] >>
     qexists_tac `C` >> simp[]) >>
  `(AGraphs SIG Sd).comp K'0 K0 T0 tK m0 = K'1` by
    (qspecl_then [`AGraphs SIG Sd`,`K'0`,`K0`,`C`,`T0`,`m0`,
                  `(AGraphs SIG Sd).id K0`,`tC`]
       mp_tac fagt_9_21_c2_aux_assoc >>
     simp[fagt_8_12_aux_cat, Abbr `tK`]) >>
  `iso (AGraphs_ATG SIG Sd zc TG) (K'0,K'1) (K0,tK) ((K'0,K'1),(m0,(K0,tK)))` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`K'0`,`K'1`,`K0`,`tK`,`m0`] mp_tac
       (CONJUNCT2 fagt_8_11_c2) >>
     disch_then irule >>
     `is_attr_type_graph SIG Sd zc TG` by
       (qpat_x_assum `T0 IN _` mp_tac >>
        simp[Abbr `T0`, fagt_8_6_def, fagt_8_7_atg_def] >> fs[]) >>
     qpat_x_assum `surj_amor K'0 K0 m0` mp_tac >>
     qpat_x_assum `inj_amor K'0 K0 m0` mp_tac >>
     simp[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_10_def,
          surj_amor_def, inj_amor_def, BIJ_DEF] >>
     rpt strip_tac >> fs[Abbr `T0`]) >>
  match_mp_tac fagt_9_21_c4_aux_cat >>
  qexists_tac `((K'0,K'1),(m0,(K0,tK)))` >>
  simp[fagt_8_8_def, fagt_A_5_def] >>
  fs[fagt_8_8_def, fagt_A_5_def, Abbr `T0`]
QED
