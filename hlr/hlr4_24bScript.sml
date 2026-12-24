Theory hlr4_24b

Ancestors hlr4_24a hlr4_24u1 hlr5_29 hlr4_4 hlr4_19 hlr4_19b hlr4_17a hlr4_19a hlr4_6 hlr4_13 hlr4_26 hlr4_26c1 hlr4_1 agraph11_11 graph2_2 algB_1 catA_1 pred_set list

(* aux for 4.24: the equations of a pushout and of a pullback of Spec, elementwise *)
Theorem fagt_4_24_aux_28:
  (is_pushout Spec ((S0,E0),(S1,E1),(S2,E2),(S3,E3)) (f1,f2) (g2,g1) ==>
   is_pushout Sig (S0,S1,S2,S3) (f1,f2) (g2,g1) /\
   (!e. e IN E3 ==> e IN IMAGE (eqn_tr g1) E1 \/ e IN IMAGE (eqn_tr g2) E2)) /\
  (is_pullback Spec ((S0,E0),(S1,E1),(S2,E2),(S3,E3)) (g2,g1) (f1,f2) ==>
   is_pullback Sig (S0,S1,S2,S3) (g2,g1) (f1,f2) /\
   (!e. is_eqn S0 e /\ eqn_tr f1 e IN E1 /\ eqn_tr f2 e IN E2 ==> e IN E0))
Proof
  conj_tac >> strip_tac
  >- (drule fagt_4_24_aux_10 >> strip_tac >> gvs[])
  >> drule fagt_4_24_aux_11 >> strip_tac >> gvs[spec_pre_def]
QED

(* aux for 4.24: pushouts and pullbacks of Spec from those of Sig, elementwise *)
Theorem fagt_4_24_aux_29:
  (is_spec (S0,E0) /\ is_spec (S1,E1) /\ is_spec (S2,E2) /\ is_spec (S3,E3) /\
   is_spec_mor (S0,E0) (S1,E1) f1 /\ is_spec_mor (S0,E0) (S2,E2) f2 /\
   is_spec_mor (S2,E2) (S3,E3) g2 /\ is_spec_mor (S1,E1) (S3,E3) g1 /\
   is_pushout Sig (S0,S1,S2,S3) (f1,f2) (g2,g1) /\
   (!e. e IN E3 ==> e IN IMAGE (eqn_tr g1) E1 \/ e IN IMAGE (eqn_tr g2) E2) ==>
   is_pushout Spec ((S0,E0),(S1,E1),(S2,E2),(S3,E3)) (f1,f2) (g2,g1)) /\
  (is_spec (S0,E0) /\ is_spec (S1,E1) /\ is_spec (S2,E2) /\ is_spec (S3,E3) /\
   is_spec_mor (S0,E0) (S1,E1) f1 /\ is_spec_mor (S0,E0) (S2,E2) f2 /\
   is_spec_mor (S2,E2) (S3,E3) g2 /\ is_spec_mor (S1,E1) (S3,E3) g1 /\
   is_pullback Sig (S0,S1,S2,S3) (g2,g1) (f1,f2) /\
   (!e. is_eqn S0 e /\ eqn_tr f1 e IN E1 /\ eqn_tr f2 e IN E2 ==> e IN E0) ==>
   is_pullback Spec ((S0,E0),(S1,E1),(S2,E2),(S3,E3)) (g2,g1) (f1,f2))
Proof
  conj_tac >> strip_tac
  >- (`E3 = IMAGE (eqn_tr g1) E1 UNION IMAGE (eqn_tr g2) E2` by
        (irule SUBSET_ANTISYM >> fs[fagt_4_24_u1_mor_def, SUBSET_DEF] >> metis_tac[]) >>
      pop_assum SUBST1_TAC >> irule fagt_4_24_aux_7 >> asm_rewrite_tac[] >>
      metis_tac[])
  >> `E0 = spec_pre S0 f1 E1 INTER spec_pre S0 f2 E2` by
       (irule SUBSET_ANTISYM >>
        fs[fagt_4_24_u1_mor_def, fagt_4_24_u1_def, SUBSET_DEF, spec_pre_def, PULL_EXISTS]) >>
  pop_assum SUBST1_TAC >> irule fagt_4_24_aux_8 >> asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 4.24: strict morphisms are stable under pushouts *)
Theorem fagt_4_24_aux_30:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
  is_pushout Spec (((S0 : ('o,'s) alg_sig),E0),(S1,E1),(S2,E2),(S3,E3)) (f1,f2) (g2,g1) /\
  strict_spec_mor (S0,E0) (S1,E1) f1 ==>
  strict_spec_mor (S2,E2) (S3,E3) g2
Proof
  strip_tac >> drule (cj 1 fagt_4_24_aux_28) >> strip_tac >>
  `is_spec (S0,E0) /\ is_spec (S1,E1) /\ is_spec (S2,E2) /\ is_spec (S3,E3) /\
   is_spec_mor (S0,E0) (S2,E2) f2 /\ is_spec_mor (S2,E2) (S3,E3) g2` by
    (qpat_x_assum `is_pushout Spec _ _ _` mp_tac >> simp[fagt_2_16_def, fagt_4_24_aux_1]) >>
  `inj_sig_mor S0 S1 f1 /\ spec_pre S0 f1 E1 SUBSET E0` by fs[fagt_4_24_u1_strict_def] >>
  `inj_sig_mor S2 S3 g2 /\ is_pullback Sig (S0,S1,S2,S3) (g2,g1) (f1,f2)` by
    metis_tac[fagt_4_24_aux_23] >>
  asm_rewrite_tac[fagt_4_24_u1_strict_def] >>
  simp[SUBSET_DEF, spec_pre_def] >> rpt strip_tac >>
  first_x_assum drule >> simp[] >> strip_tac
  >- (rename1 `e1 IN E1` >>
      `is_eqn S1 e1` by fs[fagt_4_24_u1_def] >>
      `?e0. is_eqn S0 e0 /\ eqn_tr f1 e0 = e1 /\ eqn_tr f2 e0 = x` by
        (irule fagt_4_24_aux_24 >> asm_rewrite_tac[] >> metis_tac[]) >>
      `e0 IN E0` by (fs[SUBSET_DEF, spec_pre_def] >> metis_tac[]) >>
      fs[fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS] >> metis_tac[])
  >> rename1 `eqn_tr g2 x = eqn_tr g2 e2` >>
  `is_eqn S2 e2 /\ wf_sig S2` by fs[fagt_4_24_u1_def] >>
  `x = e2` by (irule fagt_4_24_aux_25 >> metis_tac[]) >>
  asm_rewrite_tac[]
QED

(* aux for 4.24: the equations of the corner opposite a strict morphism in a cube *)
Theorem fagt_4_24_aux_31:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
  is_pullback Sig ((S0 : ('o,'s) alg_sig),S1,S2,S3) (g2,g1) (f1,f2) /\
  inj_sig_mor S2 S3 g2 /\
  is_spec (S0,E0) /\ is_spec (S1,E1) /\ is_spec (S2,E2) /\ is_spec (T1,F1) /\
  is_spec (T0,F0) /\
  (!e. e IN E3 ==> e IN IMAGE (eqn_tr g1) E1 \/ e IN IMAGE (eqn_tr g2) E2) /\
  (!e. is_eqn S0 e /\ eqn_tr f1 e IN E1 /\ eqn_tr a e IN F0 ==> e IN E0) /\
  strict_spec_mor (T0,F0) (T1,F1) m /\ is_sig_mor S0 T0 a /\
  is_spec_mor (S1,E1) (T1,F1) b /\ is_spec_mor (S0,E0) (S2,E2) f2 /\
  Sig.comp S0 T0 T1 m a = Sig.comp S0 S1 T1 b f1 ==>
  spec_pre S2 g2 E3 SUBSET E2
Proof
  strip_tac >> simp[SUBSET_DEF, spec_pre_def] >> rpt strip_tac >>
  first_x_assum drule >> simp[] >> strip_tac
  >- (rename1 `e1 IN E1` >>
      `is_eqn S1 e1` by fs[fagt_4_24_u1_def] >>
      `?e0. is_eqn S0 e0 /\ eqn_tr f1 e0 = e1 /\ eqn_tr f2 e0 = x` by
        (irule fagt_4_24_aux_24 >> asm_rewrite_tac[] >> metis_tac[]) >>
      `eqn_tr a e0 IN F0` by
        (`eqn_tr a e0 IN spec_pre T0 m F1` suffices_by
           (fs[fagt_4_24_u1_strict_def, SUBSET_DEF]) >>
         simp[spec_pre_def] >> conj_tac >- metis_tac[fagt_4_24_u1_aux_2] >>
         `eqn_tr m (eqn_tr a e0) = eqn_tr b (eqn_tr f1 e0)` by
           metis_tac[fagt_4_24_aux_26] >>
         fs[fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS]) >>
      `e0 IN E0` by metis_tac[] >>
      fs[fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS] >> metis_tac[])
  >> rename1 `eqn_tr g2 x = eqn_tr g2 e2` >>
  `is_eqn S2 e2 /\ wf_sig S2` by fs[fagt_4_24_u1_def] >>
  `x = e2` by (irule fagt_4_24_aux_25 >> metis_tac[]) >>
  asm_rewrite_tac[]
QED

(* aux for 4.24: an equation over a Sig pullback corner *)
Theorem fagt_4_24_aux_32:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
  is_pullback Sig ((S0 : ('o,'s) alg_sig),S1,S2,S3) (g2,g1) (f1,f2) /\
  (!e. is_eqn S0 e /\ eqn_tr f1 e IN E1 /\ eqn_tr f2 e IN E2 ==> e IN E0) /\
  e1 IN E1 /\ is_eqn S1 e1 /\ e2 IN E2 /\ is_eqn S2 e2 /\
  eqn_tr g1 e1 = eqn_tr g2 e2 ==>
  e1 IN IMAGE (eqn_tr f1) E0
Proof
  strip_tac >>
  `?e0. is_eqn S0 e0 /\ eqn_tr f1 e0 = e1 /\ eqn_tr f2 e0 = e2` by
    (irule fagt_4_24_aux_24 >> asm_rewrite_tac[] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED
