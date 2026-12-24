Theory agraph12_9

Ancestors agraph12_8 algB_8 agraph12_7u2 agraph12_4 agraph12_1 agraph12_1u1 agraph12_25a agraph12_24 agraph9_4 agraph9_21c3 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 hlr7_18c1 hlr7_13 hlr7_11 hlr7_6 hlr7_2 hlr6_29u1 hlr6_4 hlr4_13 hlr4_4 catA_1 pred_set

val laws = MATCH_MP fagt_7_18_c1_aux_laws (SPEC_ALL fagt_8_12_aux_cat);

(* aux for 12.9: an identity that is a morphism into another graph is injective *)
Theorem fagt_12_9_aux_0:
  !SIG Sd G Q.
    (AGraphs SIG Sd).id G IN (AGraphs SIG Sd).hom G Q ==>
    inj_amor G Q ((AGraphs SIG Sd).id G)
Proof
  rpt gen_tac >>
  simp[inj_amor_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def,
       fagt_B_8_def, egmor_id_def, INJ_DEF] >>
  strip_tac >> rpt conj_tac >> rpt strip_tac >> rfs[] >>
  metis_tac[]
QED

(* aux for 12.9: n and p factor through the union of their images, which is jointly surjective, along an inclusion in M' *)
Theorem fagt_12_9_aux_1:
  !DSIG Sd zc TG Mp R P H n p.
    (Mp = {M | M IN (AGraphs_ATG DSIG Sd zc TG).hom (FST M) (SND (SND M)) /\
               inj_amor (FST (FST M)) (FST (SND (SND M))) (FST (SND M))} \/
     Mp = {M | M IN (AGraphs_ATG DSIG Sd zc TG).hom (FST M) (SND (SND M)) /\
               INJ (FST (FST (SND M))).fVG (FST (FST (FST M))).VG (FST (FST (SND (SND M)))).VG /\
               INJ (FST (FST (SND M))).fEG (FST (FST (FST M))).EG (FST (FST (SND (SND M)))).EG /\
               INJ (FST (FST (SND M))).fENA (FST (FST (FST M))).ENA (FST (FST (SND (SND M)))).ENA /\
               INJ (FST (FST (SND M))).fEEA (FST (FST (FST M))).EEA (FST (FST (SND (SND M)))).EEA}) /\
    n IN (AGraphs_ATG DSIG Sd zc TG).hom R H /\
    p IN (AGraphs_ATG DSIG Sd zc TG).hom P H ==>
    ?Sg s p0 m.
      Sg IN (AGraphs_ATG DSIG Sd zc TG).obj /\
      s IN (AGraphs_ATG DSIG Sd zc TG).hom R Sg /\
      p0 IN (AGraphs_ATG DSIG Sd zc TG).hom P Sg /\
      m IN (AGraphs_ATG DSIG Sd zc TG).hom Sg H /\ m IN Mp /\
      (AGraphs_ATG DSIG Sd zc TG).comp R Sg H m s = n /\
      (AGraphs_ATG DSIG Sd zc TG).comp P Sg H m p0 = p /\
      agraph_jsurj R P Sg s p0
Proof
  rpt gen_tac >> disch_then (fn th => let val (a,b) = CONJ_PAIR th in
    assume_tac a >> strip_assume_tac b end) >>
  `?RA tR. R = (RA,tR)` by metis_tac[pairTheory.PAIR] >>
  `?PA tP. P = (PA,tP)` by metis_tac[pairTheory.PAIR] >>
  `?HA tH. H = (HA,tH)` by metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  qpat_x_assum `n IN _` (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_8_8_def, fagt_A_5_def]) >>
  qpat_x_assum `p IN _` (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_8_8_def, fagt_A_5_def]) >>
  qpat_x_assum `n = _` SUBST_ALL_TAC >> qpat_x_assum `p = _` SUBST_ALL_TAC >>
  rename1 `nn IN (AGraphs DSIG Sd).hom RA HA` >>
  rename1 `pp IN (AGraphs DSIG Sd).hom PA HA` >>
  qabbrev_tac `Z0 = (f1225_span (FST HA) (FST nn) (FST pp) (FST RA) (FST PA), SND HA)` >>
  qspecl_then [`DSIG`,`Sd`,`RA`,`PA`,`HA`,`nn`,`pp`,`Z0`] mp_tac fagt_12_25_aux_span2 >>
  (impl_tac >- (qunabbrev_tac `Z0` >> asm_rewrite_tac[])) >> strip_tac >>
  `(TG, final_alg_on zc DSIG) IN (AGraphs DSIG Sd).obj` by
    (qpat_x_assum `tH IN _` mp_tac >> simp[fagt_8_6_def, fagt_8_4_mor_def]) >>
  qabbrev_tac `tZ = (AGraphs DSIG Sd).comp Z0 HA (TG, final_alg_on zc DSIG) tH ((AGraphs DSIG Sd).id Z0)` >>
  `tZ IN (AGraphs DSIG Sd).hom Z0 (TG, final_alg_on zc DSIG)` by
    (qunabbrev_tac `tZ` >> irule (cj 1 laws) >> asm_rewrite_tac[]) >>
  `!XA f. XA IN (AGraphs DSIG Sd).obj /\ f IN (AGraphs DSIG Sd).hom XA Z0 ==>
     (AGraphs DSIG Sd).comp XA Z0 (TG, final_alg_on zc DSIG) tZ f =
     (AGraphs DSIG Sd).comp XA HA (TG, final_alg_on zc DSIG) tH
       ((AGraphs DSIG Sd).comp XA Z0 HA ((AGraphs DSIG Sd).id Z0) f)` by
    (rpt strip_tac >> qunabbrev_tac `tZ` >> irule (cj 2 laws) >> asm_rewrite_tac[]) >>
  qexistsl_tac [`(Z0,tZ)`, `((RA,tR),(nn,(Z0,tZ)))`, `((PA,tP),(pp,(Z0,tZ)))`,
                `((Z0,tZ),((AGraphs DSIG Sd).id Z0,(HA,tH)))`] >>
  `(Z0,tZ) IN (AGraphs_ATG DSIG Sd zc TG).obj` by simp[fagt_8_8_def, fagt_A_5_def] >>
  `((Z0,tZ),((AGraphs DSIG Sd).id Z0,(HA,tH))) IN (AGraphs_ATG DSIG Sd zc TG).hom (Z0,tZ) (HA,tH)` by
    (simp[fagt_8_8_def, fagt_A_5_def] >> qunabbrev_tac `tZ` >> simp[]) >>
  rpt conj_tac
  >- simp[]
  >- (simp[fagt_8_8_def, fagt_A_5_def] >>
      qpat_x_assum `!XA f. _` (qspecl_then [`RA`,`nn`] mp_tac) >> simp[] >> metis_tac[])
  >- (simp[fagt_8_8_def, fagt_A_5_def] >>
      qpat_x_assum `!XA f. _` (qspecl_then [`PA`,`pp`] mp_tac) >> simp[] >> metis_tac[])
  >- simp[]
  >- (`inj_amor Z0 HA ((AGraphs DSIG Sd).id Z0)` by
        (irule fagt_12_9_aux_0 >> asm_rewrite_tac[]) >>
      qpat_x_assum `_ \/ _` strip_assume_tac >> simp[] >> fs[inj_amor_def])
  >- simp[fagt_8_8_def, fagt_A_5_def]
  >- simp[fagt_8_8_def, fagt_A_5_def]
  >> qunabbrev_tac `Z0` >>
  simp[agraph_jsurj_def, f1225_span_def] >> rpt (pop_assum kall_tac) >> metis_tac[]
QED
