Theory hlr4_24

Ancestors hlr4_24u1 hlr4_19a hlr4_6 hlr4_13 hlr4_26 agraph11_11 graph2_2 algB_1 catA_1 pred_set

(* aux for 4.24: the category Spec of algebraic specifications; objects are pairs (SIG,E), morphisms are the signature morphisms that are specification morphisms *)
Definition Spec_def:
  Spec =
    <| obj := {SP | is_spec SP} ;
       hom := \SP1 SP2. {f | is_spec_mor SP1 SP2 f} ;
       id := \SP. Sig.id (FST SP) ;
       comp := \SP1 SP2 SP3 g f. Sig.comp (FST SP1) (FST SP2) (FST SP3) g f |>
End

(* aux for 4.24: objects and morphisms of Spec *)
Theorem fagt_4_24_aux_1:
  (!SP. SP IN Spec.obj <=> is_spec SP) /\
  (!SP SP' f. f IN Spec.hom SP SP' <=> is_spec_mor SP SP' f)
Proof
  simp[Spec_def]
QED

(* aux for 4.24: Spec is a category *)
Theorem fagt_4_24_aux_2:
  is_category Spec
Proof
  assume_tac fagt_4_19_aux_6 >>
  fs[fagt_2_10_def, fagt_4_24_aux_1, fagt_4_19_aux_1] >>
  simp[Spec_def, pairTheory.FORALL_PROD] >> rpt strip_tac
  >- metis_tac[fagt_4_24_u1_aux_5]
  >- metis_tac[fagt_4_24_u1_aux_8]
  >> gvs[fagt_4_24_u1_mor_def, fagt_4_24_u1_def]
QED

(* aux for 4.24: the class of injective specification morphisms, each with its domain and codomain *)
Definition spec_injM_def:
  spec_injM =
    {h | ?SP1 SP2 f. h = (SP1,(f,SP2)) /\ is_spec SP1 /\ is_spec SP2 /\
                     is_spec_mor SP1 SP2 f /\ inj_sig_mor (FST SP1) (FST SP2) f}
End

(* aux for 4.24: the class of strict specification morphisms, each with its domain and codomain *)
Definition spec_strictM_def:
  spec_strictM =
    {h | ?SP1 SP2 f. h = (SP1,(f,SP2)) /\ is_spec SP1 /\ is_spec SP2 /\
                     strict_spec_mor SP1 SP2 f}
End

(* aux for 4.24: square (2) is a pushout in Spec *)
Theorem fagt_4_24_aux_3:
  is_spec (SIG, E) ==>
  is_pushout Spec ((SIG,EMPTY),(SIG,E),(SIG,E),(SIG,E))
    (Sig.id SIG, Sig.id SIG) (Sig.id SIG, Sig.id SIG)
Proof
  strip_tac >>
  `is_spec (SIG,EMPTY)` by fs[fagt_4_24_u1_def] >>
  `is_spec_mor (SIG,E) (SIG,E) (Sig.id SIG)` by metis_tac[fagt_4_24_u1_aux_5] >>
  `is_spec_mor (SIG,EMPTY) (SIG,E) (Sig.id SIG)` by fs[fagt_4_24_u1_mor_def] >>
  simp[fagt_2_16_def, fagt_4_24_aux_1] >>
  simp[Spec_def, pairTheory.FORALL_PROD] >> rpt strip_tac >>
  assume_tac fagt_4_19_aux_6 >>
  fs[fagt_2_10_def, fagt_4_19_aux_1, fagt_4_24_u1_mor_def, fagt_4_24_u1_def] >>
  simp[EXISTS_UNIQUE_THM] >> gvs[] >>
  conj_tac >- (qexists_tac `h` >> metis_tac[]) >> metis_tac[]
QED

(* aux for 4.24: square (2) is not a pullback in Spec when E is not empty *)
Theorem fagt_4_24_aux_4:
  is_spec (SIG, E) /\ E <> EMPTY ==>
  ~is_pullback Spec ((SIG,EMPTY),(SIG,E),(SIG,E),(SIG,E))
     (Sig.id SIG, Sig.id SIG) (Sig.id SIG, Sig.id SIG)
Proof
  rpt strip_tac >> fs[fagt_2_22_def, fagt_4_24_aux_1] >>
  first_x_assum (qspecl_then [`(SIG,E)`,`Sig.id SIG`,`Sig.id SIG`] mp_tac) >>
  simp[EXISTS_UNIQUE_THM, fagt_4_24_u1_mor_def]
QED

(* aux for 4.24: a specification with an equation *)
Theorem fagt_4_24_aux_5:
  ?(SIG : ('o,'s) alg_sig) (E : (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set).
    is_spec (SIG,E) /\ E <> EMPTY
Proof
  qexistsl_tac [`<| sorts := {ARB} ; ops := (\p. EMPTY) |>`,
                `{((\s. if s = ARB then {ARB} else EMPTY), TVar ARB ARB, TVar ARB ARB)}`] >>
  simp[fagt_4_24_u1_def, fagt_B_1_def, fagt_4_24_u1_eqn_def, fagt_B_13_def,
       wf_term_def, term_sort_def] >> rw[]
QED

(* aux for 4.24: Spec with all injective morphisms is not weak adhesive HLR *)
Theorem fagt_4_24_aux_6:
  ~is_weak_adhesive_hlr_category
     (tag_cat (Spec : (('o,'o,'s,'s) sig_mor,
                       ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) cat))
     spec_injM
Proof
  strip_tac >>
  qspecl_then [] strip_assume_tac fagt_4_24_aux_5 >>
  qabbrev_tac `E0 = (EMPTY : (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set)` >>
  `is_spec (SIG,E0)` by fs[fagt_4_24_u1_def, Abbr `E0`] >>
  `is_spec_mor (SIG,E0) (SIG,E) (Sig.id SIG)` by
     (fs[fagt_4_24_u1_mor_def, fagt_4_24_u1_def, Abbr `E0`] >>
      metis_tac[fagt_4_19_aux_6, fagt_4_19_aux_1, fagt_2_10_def]) >>
  `inj_sig_mor SIG SIG (Sig.id SIG)` by
     (imp_res_tac fagt_4_24_u1_aux_5 >> fs[fagt_4_24_u1_strict_def]) >>
  `is_pushout Spec ((SIG,E0),(SIG,E),(SIG,E),(SIG,E))
     (Sig.id SIG, Sig.id SIG) (Sig.id SIG, Sig.id SIG)` by metis_tac[fagt_4_24_aux_3] >>
  `~is_pullback Spec ((SIG,E0),(SIG,E),(SIG,E),(SIG,E))
     (Sig.id SIG, Sig.id SIG) (Sig.id SIG, Sig.id SIG)` by metis_tac[fagt_4_24_aux_4] >>
  `((SIG,E0),(Sig.id SIG,(SIG,E))) IN spec_injM` by (simp[spec_injM_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_pushout (tag_cat Spec) ((SIG,E0),(SIG,E),(SIG,E),(SIG,E))
     (((SIG,E0),(Sig.id SIG,(SIG,E))),((SIG,E0),(Sig.id SIG,(SIG,E))))
     (((SIG,E),(Sig.id SIG,(SIG,E))),((SIG,E),(Sig.id SIG,(SIG,E))))` by
    simp[fagt_11_11_aux_6] >>
  `is_pullback (tag_cat Spec) ((SIG,E0),(SIG,E),(SIG,E),(SIG,E))
     (((SIG,E),(Sig.id SIG,(SIG,E))),((SIG,E),(Sig.id SIG,(SIG,E))))
     (((SIG,E0),(Sig.id SIG,(SIG,E))),((SIG,E0),(Sig.id SIG,(SIG,E))))` by
    (irule (cj 1 fagt_4_26) >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- simp[fagt_11_11_aux_3, fagt_4_24_aux_2] >>
     qexists_tac `spec_injM` >> asm_rewrite_tac[]) >>
  metis_tac[fagt_11_11_aux_7]
QED
