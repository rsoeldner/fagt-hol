Theory agraph12_9

Ancestors agraph12_8 algB_8 agraph12_7u2 agraph12_4 agraph12_1 agraph12_1u1 agraph12_25a agraph12_24 agraph9_4 agraph9_21c3 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 hlr7_18c1 hlr7_13 hlr7_11 hlr7_6 hlr7_2 hlr6_29u1 hlr6_4 hlr4_13 hlr4_4 catA_1b catA_1 pred_set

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

(* aux for 12.9: satisfaction of Acc(PC(a)) of Def 12.8 in plain form *)
Theorem fagt_12_9_aux_2:
  !DSIG Sd zc TG M Mp R P Cc a H n.
    is_category (AGraphs_ATG DSIG Sd zc TG) /\
    is_weak_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) M /\
    R IN (AGraphs_ATG DSIG Sd zc TG).obj /\ P IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    Cc IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    a IN (AGraphs_ATG DSIG Sd zc TG).hom P Cc /\ a IN M /\
    H IN (AGraphs_ATG DSIG Sd zc TG).obj /\ n IN (AGraphs_ATG DSIG Sd zc TG).hom R H ==>
    (acon_sat (AGraphs_ATG DSIG Sd zc TG) Mp R H n
       (agraph_acc DSIG Sd zc TG Mp R (con_atom P Cc a)) <=>
     !Sg s p m.
       Sg IN (AGraphs_ATG DSIG Sd zc TG).obj /\ s IN (AGraphs_ATG DSIG Sd zc TG).hom R Sg /\
       p IN (AGraphs_ATG DSIG Sd zc TG).hom P Sg /\ p IN Mp /\
       agraph_jsurj R P Sg s p /\
       m IN (AGraphs_ATG DSIG Sd zc TG).hom Sg H /\ m IN Mp /\
       (AGraphs_ATG DSIG Sd zc TG).comp R Sg H m s = n ==>
       ?U u q.
         U IN (AGraphs_ATG DSIG Sd zc TG).obj /\
         u IN (AGraphs_ATG DSIG Sd zc TG).hom (acc_po_T (AGraphs_ATG DSIG Sd zc TG) P Cc a Sg p) U /\
         epi (AGraphs_ATG DSIG Sd zc TG) (acc_po_T (AGraphs_ATG DSIG Sd zc TG) P Cc a Sg p) U u /\
         (AGraphs_ATG DSIG Sd zc TG).comp Sg (acc_po_T (AGraphs_ATG DSIG Sd zc TG) P Cc a Sg p) U u
           (acc_po_t (AGraphs_ATG DSIG Sd zc TG) P Cc a Sg p) IN Mp /\
         (AGraphs_ATG DSIG Sd zc TG).comp Cc (acc_po_T (AGraphs_ATG DSIG Sd zc TG) P Cc a Sg p) U u
           (acc_po_q (AGraphs_ATG DSIG Sd zc TG) P Cc a Sg p) IN Mp /\
         q IN (AGraphs_ATG DSIG Sd zc TG).hom U H /\ q IN Mp /\
         (AGraphs_ATG DSIG Sd zc TG).comp Sg U H q
           ((AGraphs_ATG DSIG Sd zc TG).comp Sg (acc_po_T (AGraphs_ATG DSIG Sd zc TG) P Cc a Sg p) U u
              (acc_po_t (AGraphs_ATG DSIG Sd zc TG) P Cc a Sg p)) = m)
Proof
  rpt strip_tac >>
  qabbrev_tac `C = AGraphs_ATG DSIG Sd zc TG` >>
  simp[fagt_12_8_def, fagt_7_6_def, PULL_EXISTS, SF CONJ_ss] >>
  simp[agraph_gluings_def, acc_quotients_def, PULL_EXISTS, SF CONJ_ss] >>
  `!Sg p. Sg IN C.obj /\ p IN C.hom P Sg ==>
          acc_po_T C P Cc a Sg p IN C.obj /\
          acc_po_t C P Cc a Sg p IN C.hom Sg (acc_po_T C P Cc a Sg p)`
    by (rpt gen_tac >> strip_tac >>
        drule_all fagt_7_13_aux_3 >> simp[fagt_A_17_def]) >>
  eq_tac >> rpt strip_tac
  >- (first_x_assum (drule_all_then strip_assume_tac) >>
      first_x_assum (drule_all_then strip_assume_tac) >> metis_tac[])
  >- metis_tac[fagt_7_13_aux_1]
  >> first_x_assum (drule_all_then strip_assume_tac) >> metis_tac[]
QED

(* aux for 12.9: if n satisfies Acc(PC(a)) then H satisfies PC(a) *)
Theorem fagt_12_9_aux_3:
  !DSIG Sd zc TG M Mp R P Cc a H n.
    (Mp = {M | M IN (AGraphs_ATG DSIG Sd zc TG).hom (FST M) (SND (SND M)) /\
               inj_amor (FST (FST M)) (FST (SND (SND M))) (FST (SND M))} \/
     Mp = {M | M IN (AGraphs_ATG DSIG Sd zc TG).hom (FST M) (SND (SND M)) /\
               INJ (FST (FST (SND M))).fVG (FST (FST (FST M))).VG (FST (FST (SND (SND M)))).VG /\
               INJ (FST (FST (SND M))).fEG (FST (FST (FST M))).EG (FST (FST (SND (SND M)))).EG /\
               INJ (FST (FST (SND M))).fENA (FST (FST (FST M))).ENA (FST (FST (SND (SND M)))).ENA /\
               INJ (FST (FST (SND M))).fEEA (FST (FST (FST M))).EEA (FST (FST (SND (SND M)))).EEA}) /\
    is_category (AGraphs_ATG DSIG Sd zc TG) /\
    is_weak_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) M /\
    mprime_comp_decomp_closed (AGraphs_ATG DSIG Sd zc TG) Mp /\
    R IN (AGraphs_ATG DSIG Sd zc TG).obj /\ P IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    Cc IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    a IN (AGraphs_ATG DSIG Sd zc TG).hom P Cc /\ a IN M /\
    H IN (AGraphs_ATG DSIG Sd zc TG).obj /\ n IN (AGraphs_ATG DSIG Sd zc TG).hom R H /\
    acon_sat (AGraphs_ATG DSIG Sd zc TG) Mp R H n
      (agraph_acc DSIG Sd zc TG Mp R (con_atom P Cc a)) ==>
    con_sat (AGraphs_ATG DSIG Sd zc TG) Mp H (con_atom P Cc a)
Proof
  rpt gen_tac >> disch_then (fn th => let val (h0,b) = CONJ_PAIR th in
    assume_tac h0 >> strip_assume_tac b end) >>
  pop_assum mp_tac >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`M`,`Mp`,`R`,`P`,`Cc`,`a`,`H`,`n`] mp_tac fagt_12_9_aux_2 >>
  impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >>
  qabbrev_tac `C = AGraphs_ATG DSIG Sd zc TG` >>
  simp[fagt_7_2_def] >> strip_tac >> rpt strip_tac >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`Mp`,`R`,`P`,`H`,`n`,`p`] mp_tac fagt_12_9_aux_1 >>
  impl_tac >- (qunabbrev_tac `C` >> asm_rewrite_tac[]) >>
  qunabbrev_tac `C` >> qabbrev_tac `C = AGraphs_ATG DSIG Sd zc TG` >>
  strip_tac >>
  `p0 IN Mp` by metis_tac[fagt_6_29_u1_comp_def] >>
  first_x_assum (qspecl_then [`Sg`,`s`,`p0`,`m`] mp_tac) >> simp[] >>
  strip_tac >>
  drule_all fagt_7_13_aux_3 >>
  qmatch_goalsub_abbrev_tac `is_pushout C (P,Sg,Cc,T0) (p0,a) (q0,t0)` >>
  strip_tac >>
  `T0 IN C.obj /\ q0 IN C.hom Cc T0 /\ t0 IN C.hom Sg T0 /\
   C.comp P Cc T0 q0 a = C.comp P Sg T0 t0 p0` by fs[fagt_A_17_def] >>
  qexists_tac `C.comp Cc U H q (C.comp Cc T0 U u q0)` >>
  rpt conj_tac
  >- metis_tac[fagt_7_13_aux_1]
  >- metis_tac[fagt_6_29_u1_comp_def, fagt_7_13_aux_1] >>
  metis_tac[fagt_7_13_aux_1, fagt_7_13_aux_2]
QED

(* aux for 12.9: if H satisfies PC(a) then n satisfies Acc(PC(a)) *)
Theorem fagt_12_9_aux_4:
  !DSIG Sd zc TG M Mp R P Cc a H n.
    is_category (AGraphs_ATG DSIG Sd zc TG) /\
    is_weak_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) M /\
    has_weak_epi_mprime_factorization (AGraphs_ATG DSIG Sd zc TG) Mp /\
    mprime_comp_decomp_closed (AGraphs_ATG DSIG Sd zc TG) Mp /\
    R IN (AGraphs_ATG DSIG Sd zc TG).obj /\ P IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    Cc IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    a IN (AGraphs_ATG DSIG Sd zc TG).hom P Cc /\ a IN M /\
    H IN (AGraphs_ATG DSIG Sd zc TG).obj /\ n IN (AGraphs_ATG DSIG Sd zc TG).hom R H /\
    con_sat (AGraphs_ATG DSIG Sd zc TG) Mp H (con_atom P Cc a) ==>
    acon_sat (AGraphs_ATG DSIG Sd zc TG) Mp R H n
      (agraph_acc DSIG Sd zc TG Mp R (con_atom P Cc a))
Proof
  rpt strip_tac >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`M`,`Mp`,`R`,`P`,`Cc`,`a`,`H`,`n`]
    (fn th => SUBGOAL_THEN (rand (rator (concl th))) (fn h => ONCE_REWRITE_TAC [MP th h]))
    (INST_TYPE [gamma |-> ``:'i``] fagt_12_9_aux_2)
  >- asm_rewrite_tac[] >>
  qabbrev_tac `C = AGraphs_ATG DSIG Sd zc TG` >>
  qpat_x_assum `con_sat _ _ _ _` mp_tac >> simp[fagt_7_2_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `C.comp P Sg H m p IN C.hom P H /\ C.comp P Sg H m p IN Mp`
    by metis_tac[fagt_7_13_aux_1, fagt_6_29_u1_comp_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  drule_all fagt_7_13_aux_3 >>
  qmatch_goalsub_abbrev_tac `is_pushout C (P,Sg,Cc,T0) (p,a) (q0,t0)` >>
  strip_tac >>
  `T0 IN C.obj /\ q0 IN C.hom Cc T0 /\ t0 IN C.hom Sg T0` by fs[fagt_A_17_def] >>
  `?h. h IN C.hom T0 H /\ C.comp Sg T0 H h t0 = m /\ C.comp Cc T0 H h q0 = q`
    by (fs[fagt_A_17_def, EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `?U u q2. U IN C.obj /\ u IN C.hom T0 U /\ q2 IN C.hom U H /\
            epi C T0 U u /\ q2 IN Mp /\ C.comp T0 U H q2 u = h`
    by metis_tac[fagt_6_29_u1_epi_def] >>
  qexistsl_tac [`U`,`u`,`q2`] >> simp[] >>
  `C.comp Sg T0 U u t0 IN C.hom Sg U /\ C.comp Cc T0 U u q0 IN C.hom Cc U`
    by metis_tac[fagt_7_13_aux_1] >>
  `C.comp Sg U H q2 (C.comp Sg T0 U u t0) = m /\
   C.comp Cc U H q2 (C.comp Cc T0 U u q0) = q`
    by metis_tac[fagt_7_13_aux_2] >>
  metis_tac[fagt_6_29_u1_comp_def]
QED

(* aux for 12.9: the induction over the constraint *)
Theorem fagt_12_9_aux_5:
  !DSIG Sd zc TG M Mp.
    (Mp = {M | M IN (AGraphs_ATG DSIG Sd zc TG).hom (FST M) (SND (SND M)) /\
               inj_amor (FST (FST M)) (FST (SND (SND M))) (FST (SND M))} \/
     Mp = {M | M IN (AGraphs_ATG DSIG Sd zc TG).hom (FST M) (SND (SND M)) /\
               INJ (FST (FST (SND M))).fVG (FST (FST (FST M))).VG (FST (FST (SND (SND M)))).VG /\
               INJ (FST (FST (SND M))).fEG (FST (FST (FST M))).EG (FST (FST (SND (SND M)))).EG /\
               INJ (FST (FST (SND M))).fENA (FST (FST (FST M))).ENA (FST (FST (SND (SND M)))).ENA /\
               INJ (FST (FST (SND M))).fEEA (FST (FST (FST M))).EEA (FST (FST (SND (SND M)))).EEA}) /\
    is_category (AGraphs_ATG DSIG Sd zc TG) /\
    is_weak_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) M /\
    has_weak_epi_mprime_factorization (AGraphs_ATG DSIG Sd zc TG) Mp /\
    mprime_comp_decomp_closed (AGraphs_ATG DSIG Sd zc TG) Mp ==>
    !c R H n.
      con_in_M (AGraphs_ATG DSIG Sd zc TG) M c /\
      R IN (AGraphs_ATG DSIG Sd zc TG).obj /\
      H IN (AGraphs_ATG DSIG Sd zc TG).obj /\ n IN (AGraphs_ATG DSIG Sd zc TG).hom R H ==>
      (acon_sat (AGraphs_ATG DSIG Sd zc TG) Mp R H n (agraph_acc DSIG Sd zc TG Mp R c) <=>
       con_sat (AGraphs_ATG DSIG Sd zc TG) Mp H c)
Proof
  rpt gen_tac >> disch_then (fn th => let val (h0,b) = CONJ_PAIR th in
    assume_tac h0 >> strip_assume_tac b end) >>
  Induct
  >- simp[fagt_12_8_def, fagt_7_6_def, fagt_7_2_def]
  >- (rpt gen_tac >> simp[con_in_M_def] >> strip_tac >> eq_tac
      >- (strip_tac >> irule fagt_12_9_aux_3 >> asm_rewrite_tac[] >> metis_tac[])
      >> strip_tac >> irule fagt_12_9_aux_4 >> asm_rewrite_tac[] >> metis_tac[])
  >- (simp[con_in_M_def, fagt_12_8_def, fagt_7_6_def, fagt_7_2_def] >> metis_tac[])
  >- (simp[con_in_M_def, fagt_12_8_def, fagt_7_6_def, fagt_7_2_def, PULL_EXISTS] >>
      metis_tac[])
  >> simp[con_in_M_def, fagt_12_8_def, fagt_7_6_def, fagt_7_2_def, PULL_EXISTS] >>
  metis_tac[]
QED

(* Thm 12.9 p244 l19 | deps: Assum 12.7-u2, Assum 6.29-u1, Thm 11.11, Def 12.1, Def 12.4, Def 12.8, Def 7.11, Thm 7.13 | proof: own *)
Theorem fagt_12_9:
  !DSIG Sd zc TG Mp GP pr c R H n.
    agraph_sec122_assum DSIG Sd zc TG Mp GP pr /\
    con_in_M (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) c /\
    R IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    H IN (AGraphs_ATG DSIG Sd zc TG).obj /\ n IN (AGraphs_ATG DSIG Sd zc TG).hom R H ==>
    (agraph_acon_sat DSIG Sd zc TG Mp R H n (agraph_acc DSIG Sd zc TG Mp R c) <=>
     agraph_con_sat DSIG Sd zc TG Mp H c)
Proof
  rpt gen_tac >> simp[fagt_12_7_u2_def, fagt_12_1_u1_def, fagt_12_4_def, fagt_12_1_def] >>
  disch_then (fn th => let val (h0,b) = CONJ_PAIR th in
    assume_tac h0 >> strip_assume_tac b end) >>
  `is_category (AGraphs_ATG DSIG Sd zc TG)` by
    metis_tac[fagt_12_24_aux_cat, fagt_9_4_def] >>
  `is_weak_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG)` by
    metis_tac[fagt_6_4_aux_adh_weak] >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`agraphs_atg_M DSIG Sd zc TG`,`Mp`] mp_tac fagt_12_9_aux_5 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then irule >> asm_rewrite_tac[]
QED
