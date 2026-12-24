Theory hlr4_24a

Ancestors hlr4_24u1 hlr5_29 hlr4_4 hlr4_19 hlr4_19b hlr4_17a hlr4_19a hlr4_6 hlr4_13 hlr4_26 agraph11_11 graph2_2 algB_1 catA_1 pred_set list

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

(* aux for 4.24: a Sig pushout with the union of the translated equations is a pushout in Spec *)
Theorem fagt_4_24_aux_7:
  is_spec (S0,E0) /\ is_spec (S1,E1) /\ is_spec (S2,E2) /\
  is_spec_mor (S0,E0) (S1,E1) f1 /\ is_spec_mor (S0,E0) (S2,E2) f2 /\
  is_pushout Sig (S0,S1,S2,S3) (f1,f2) (g2,g1) ==>
  is_pushout Spec ((S0,E0),(S1,E1),(S2,E2),
                   (S3, IMAGE (eqn_tr g1) E1 UNION IMAGE (eqn_tr g2) E2))
    (f1,f2) (g2,g1)
Proof
  strip_tac >>
  fs[fagt_2_16_def, fagt_4_24_aux_1, fagt_4_19_aux_1] >>
  `is_spec (S3, IMAGE (eqn_tr g1) E1 UNION IMAGE (eqn_tr g2) E2)` by
    (fs[fagt_4_24_u1_def] >> rw[] >> metis_tac[fagt_4_24_u1_aux_2]) >>
  asm_rewrite_tac[] >>
  simp[Spec_def, pairTheory.FORALL_PROD] >>
  rpt conj_tac
  >- simp[fagt_4_24_u1_mor_def, SUBSET_DEF]
  >- simp[fagt_4_24_u1_mor_def, SUBSET_DEF]
  >> rpt strip_tac >>
  rename1 `is_spec (SX,EX)` >>
  `wf_sig SX /\ is_sig_mor S1 SX h /\ is_sig_mor S2 SX k` by
    fs[fagt_4_24_u1_def, fagt_4_24_u1_mor_def] >>
  first_x_assum (qspecl_then [`SX`,`h`,`k`] mp_tac) >> asm_rewrite_tac[] >>
  Ho_Rewrite.PURE_REWRITE_TAC [EXISTS_UNIQUE_THM] >> strip_tac >>
  reverse conj_tac
  >- (rpt strip_tac >> first_x_assum irule >> fs[fagt_4_24_u1_mor_def]) >>
  qexists_tac `x` >> asm_rewrite_tac[] >>
  qpat_x_assum `!x y. _` kall_tac >>
  fs[fagt_4_24_u1_mor_def, fagt_4_24_u1_def, SUBSET_DEF, PULL_EXISTS] >>
  rw[] >> metis_tac[fagt_4_24_u1_aux_7]
QED

(* aux for 4.24: a Sig pullback with the common preimage of the equations is a pullback in Spec *)
Theorem fagt_4_24_aux_8:
  is_spec (S1,E1) /\ is_spec (S2,E2) /\ is_spec (S3,E3) /\
  is_spec_mor (S2,E2) (S3,E3) g2 /\ is_spec_mor (S1,E1) (S3,E3) g1 /\
  is_pullback Sig (S0,S1,S2,S3) (g2,g1) (f1,f2) ==>
  is_pullback Spec ((S0, spec_pre S0 f1 E1 INTER spec_pre S0 f2 E2),
                    (S1,E1),(S2,E2),(S3,E3))
    (g2,g1) (f1,f2)
Proof
  strip_tac >>
  fs[fagt_2_22_def, fagt_4_24_aux_1, fagt_4_19_aux_1] >>
  `is_spec (S0, spec_pre S0 f1 E1 INTER spec_pre S0 f2 E2)` by
    (fs[fagt_4_24_u1_def, spec_pre_def]) >>
  asm_rewrite_tac[] >>
  simp[Spec_def, pairTheory.FORALL_PROD] >>
  rpt conj_tac
  >- simp[fagt_4_24_u1_mor_def, SUBSET_DEF, spec_pre_def, PULL_EXISTS]
  >- simp[fagt_4_24_u1_mor_def, SUBSET_DEF, spec_pre_def, PULL_EXISTS]
  >> rpt strip_tac >>
  rename1 `is_spec (SX,EX)` >>
  `wf_sig SX /\ is_sig_mor SX S1 h /\ is_sig_mor SX S2 k` by
    fs[fagt_4_24_u1_def, fagt_4_24_u1_mor_def] >>
  first_x_assum (qspecl_then [`SX`,`h`,`k`] mp_tac) >> asm_rewrite_tac[] >>
  Ho_Rewrite.PURE_REWRITE_TAC [EXISTS_UNIQUE_THM] >> strip_tac >>
  reverse conj_tac
  >- (rpt strip_tac >> first_x_assum irule >> fs[fagt_4_24_u1_mor_def]) >>
  qexists_tac `x` >> asm_rewrite_tac[] >>
  qpat_x_assum `!x y. _` kall_tac >>
  fs[fagt_4_24_u1_mor_def, fagt_4_24_u1_def, SUBSET_DEF, PULL_EXISTS, spec_pre_def] >>
  rw[] >> metis_tac[fagt_4_24_u1_aux_7, fagt_4_24_u1_aux_2]
QED

(* aux for 4.24: composition of Spec; morphisms into all equations and out of no equations *)
Theorem fagt_4_24_aux_9:
  (!A B Cc g f. Spec.comp A B Cc g f = Sig.comp (FST A) (FST B) (FST Cc) g f) /\
  (!SIG E X x. is_spec (SIG,E) /\ wf_sig X ==>
     is_spec (X,{e | is_eqn X e}) /\
     (is_spec_mor (SIG,E) (X,{e | is_eqn X e}) x <=> is_sig_mor SIG X x)) /\
  (!SIG E X x. is_spec (SIG,E) /\ wf_sig X ==>
     is_spec (X,EMPTY) /\
     (is_spec_mor (X,EMPTY) (SIG,E) x <=> is_sig_mor X SIG x))
Proof
  simp[Spec_def, fagt_4_24_u1_def, fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS] >>
  metis_tac[fagt_4_24_u1_aux_2]
QED

(* aux for 4.24: a pushout in Spec is a pushout in Sig with the union of the translated equations *)
Theorem fagt_4_24_aux_10:
  is_pushout Spec ((S0,E0),(S1,E1),(S2,E2),(S3,E3)) (f1,f2) (g2,g1) ==>
  is_pushout Sig (S0,S1,S2,S3) (f1,f2) (g2,g1) /\
  E3 = IMAGE (eqn_tr g1) E1 UNION IMAGE (eqn_tr g2) E2
Proof
  strip_tac >>
  `is_pushout Sig (S0,S1,S2,S3) (f1,f2) (g2,g1)` by
    (fs[fagt_2_16_def, fagt_4_24_aux_1, fagt_4_19_aux_1, cj 1 fagt_4_24_aux_9] >>
     rpt conj_tac >> TRY (fs[fagt_4_24_u1_def, fagt_4_24_u1_mor_def] >> NO_TAC) >>
     rpt strip_tac >>
     first_x_assum (qspecl_then [`(X,{e | is_eqn X e})`,`h`,`k`] mp_tac) >>
     simp[cj 2 fagt_4_24_aux_9, SF SFY_ss] >> disch_then irule >>
     metis_tac[fagt_4_24_aux_9]) >>
  asm_rewrite_tac[] >>
  `is_spec (S0,E0) /\ is_spec (S1,E1) /\ is_spec (S2,E2) /\ is_spec (S3,E3) /\
   is_spec_mor (S0,E0) (S1,E1) f1 /\ is_spec_mor (S0,E0) (S2,E2) f2 /\
   is_spec_mor (S2,E2) (S3,E3) g2 /\ is_spec_mor (S1,E1) (S3,E3) g1` by
    fs[fagt_2_16_def, fagt_4_24_aux_1] >>
  drule_all fagt_4_24_aux_7 >> strip_tac >>
  qabbrev_tac `U = IMAGE (eqn_tr g1) E1 UNION IMAGE (eqn_tr g2) E2` >>
  irule SUBSET_ANTISYM >> reverse conj_tac
  >- fs[fagt_4_24_u1_mor_def, Abbr `U`] >>
  `is_spec_mor (S3,E3) (S3,U) (Sig.id S3)` suffices_by
    (rw[fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS] >>
     metis_tac[fagt_4_24_u1_aux_4, fagt_4_24_u1_def]) >>
  `is_spec (S3,U) /\ is_spec_mor (S1,E1) (S3,U) g1 /\ is_spec_mor (S2,E2) (S3,U) g2` by
    fs[fagt_2_16_def, fagt_4_24_aux_1] >>
  qpat_x_assum `is_pushout Spec (_,_,_,(S3,E3)) _ _` mp_tac >>
  simp[fagt_2_16_def, fagt_4_24_aux_1, cj 1 fagt_4_24_aux_9] >> strip_tac >>
  first_x_assum (qspecl_then [`(S3,U)`,`g1`,`g2`] mp_tac) >> asm_rewrite_tac[] >>
  simp[] >> Ho_Rewrite.PURE_REWRITE_TAC [EXISTS_UNIQUE_THM] >> strip_tac >>
  qpat_x_assum `!x y. _` kall_tac >>
  `x = Sig.id S3` suffices_by (strip_tac >> gvs[]) >>
  qpat_x_assum `is_pushout Sig _ _ _` mp_tac >>
  simp[fagt_2_16_def, fagt_4_19_aux_1] >> strip_tac >>
  first_x_assum (qspecl_then [`S3`,`g1`,`g2`] mp_tac) >> asm_rewrite_tac[] >>
  Ho_Rewrite.PURE_REWRITE_TAC [EXISTS_UNIQUE_THM] >> strip_tac >>
  first_x_assum irule >>
  assume_tac fagt_4_19_aux_6 >>
  fs[fagt_2_10_def, fagt_4_19_aux_1, fagt_4_24_u1_mor_def]
QED

(* aux for 4.24: a pullback in Spec is a pullback in Sig with the common preimage of the equations *)
Theorem fagt_4_24_aux_11:
  is_pullback Spec ((S0,E0),(S1,E1),(S2,E2),(S3,E3)) (g2,g1) (f1,f2) ==>
  is_pullback Sig (S0,S1,S2,S3) (g2,g1) (f1,f2) /\
  E0 = spec_pre S0 f1 E1 INTER spec_pre S0 f2 E2
Proof
  strip_tac >>
  `is_pullback Sig (S0,S1,S2,S3) (g2,g1) (f1,f2)` by
    (fs[fagt_2_22_def, fagt_4_24_aux_1, fagt_4_19_aux_1, cj 1 fagt_4_24_aux_9] >>
     rpt conj_tac >> TRY (fs[fagt_4_24_u1_def, fagt_4_24_u1_mor_def] >> NO_TAC) >>
     rpt strip_tac >>
     first_x_assum (qspecl_then [`(X,EMPTY)`,`h`,`k`] mp_tac) >>
     simp[cj 3 fagt_4_24_aux_9, SF SFY_ss] >> disch_then irule >>
     metis_tac[fagt_4_24_aux_9]) >>
  asm_rewrite_tac[] >>
  `is_spec (S0,E0) /\ is_spec (S1,E1) /\ is_spec (S2,E2) /\ is_spec (S3,E3) /\
   is_spec_mor (S0,E0) (S1,E1) f1 /\ is_spec_mor (S0,E0) (S2,E2) f2 /\
   is_spec_mor (S2,E2) (S3,E3) g2 /\ is_spec_mor (S1,E1) (S3,E3) g1` by
    fs[fagt_2_22_def, fagt_4_24_aux_1] >>
  drule_all fagt_4_24_aux_8 >> strip_tac >>
  qabbrev_tac `U = spec_pre S0 f1 E1 INTER spec_pre S0 f2 E2` >>
  irule SUBSET_ANTISYM >> conj_tac
  >- (fs[fagt_4_24_u1_mor_def, Abbr `U`, spec_pre_def, SUBSET_DEF, PULL_EXISTS,
         fagt_4_24_u1_def]) >>
  `is_spec_mor (S0,U) (S0,E0) (Sig.id S0)` suffices_by
    (rw[fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS] >>
     `is_eqn S0 x` by fs[Abbr `U`, spec_pre_def] >>
     metis_tac[fagt_4_24_u1_aux_4]) >>
  `is_spec (S0,U) /\ is_spec_mor (S0,U) (S1,E1) f1 /\ is_spec_mor (S0,U) (S2,E2) f2` by
    fs[fagt_2_22_def, fagt_4_24_aux_1] >>
  qpat_x_assum `is_pullback Spec ((S0,E0),_,_,_) _ _` mp_tac >>
  simp[fagt_2_22_def, fagt_4_24_aux_1, cj 1 fagt_4_24_aux_9] >> strip_tac >>
  first_x_assum (qspecl_then [`(S0,U)`,`f1`,`f2`] mp_tac) >> asm_rewrite_tac[] >>
  simp[] >> Ho_Rewrite.PURE_REWRITE_TAC [EXISTS_UNIQUE_THM] >> strip_tac >>
  qpat_x_assum `!x y. _` kall_tac >>
  `x = Sig.id S0` suffices_by (strip_tac >> gvs[]) >>
  qpat_x_assum `is_pullback Sig _ _ _` mp_tac >>
  simp[fagt_2_22_def, fagt_4_19_aux_1] >> strip_tac >>
  first_x_assum (qspecl_then [`S0`,`f1`,`f2`] mp_tac) >> asm_rewrite_tac[] >>
  Ho_Rewrite.PURE_REWRITE_TAC [EXISTS_UNIQUE_THM] >> strip_tac >>
  first_x_assum irule >>
  assume_tac fagt_4_19_aux_6 >>
  fs[fagt_2_10_def, fagt_4_19_aux_1, fagt_4_24_u1_mor_def]
QED

(* aux for 4.24: a list of common preimages *)
Theorem fagt_4_24_aux_12:
  !l1 l2. LENGTH l1 = LENGTH l2 /\
          (!i. i < LENGTH l1 ==> ?x. P x /\ h1 x = EL i l1 /\ h2 x = EL i l2) ==>
          ?l. EVERY P l /\ MAP h1 l = l1 /\ MAP h2 l = l2
Proof
  Induct >> rw[] >> Cases_on `l2` >> fs[] >>
  first_x_assum (qspec_then `t` mp_tac) >> simp[] >> impl_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `SUC i` mp_tac) >> simp[]) >>
  strip_tac >> first_x_assum (qspec_then `0` mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `x::l` >> simp[]
QED

(* aux for 4.24: the elementwise pullback property of a square of signature morphisms *)
Definition sig_pb_elem_def:
  sig_pb_elem A B Cc D p q g f <=>
    wf_sig A /\ wf_sig B /\ wf_sig Cc /\
    is_sig_mor A B p /\ is_sig_mor A Cc q /\ is_sig_mor B D g /\ is_sig_mor Cc D f /\
    (!b c. b IN B.sorts /\ c IN Cc.sorts /\ g.fS b = f.fS c ==>
           ?a. a IN A.sorts /\ p.fS a = b /\ q.fS a = c) /\
    (!a1 a2. a1 IN A.sorts /\ a2 IN A.sorts /\ p.fS a1 = p.fS a2 /\ q.fS a1 = q.fS a2 ==>
             a1 = a2) /\
    (!b c. b IN sig_ops B /\ c IN sig_ops Cc /\ g.fOP b = f.fOP c ==>
           ?a. a IN sig_ops A /\ p.fOP a = b /\ q.fOP a = c)
End

(* aux for 4.24: sorts of terms *)
Theorem fagt_4_24_aux_13:
  (!t. wf_term SIG X t ==> term_sort t IN SIG.sorts) /\
  (!t. term_sort (term_tr f t) = f.fS (term_sort t))
Proof
  conj_tac >> Cases >> simp[wf_term_def, term_sort_def, term_tr_def]
QED

(* aux for 4.24: injective signature morphisms compose and decompose *)
Theorem fagt_4_24_aux_15:
  wf_sig A /\ wf_sig B /\ wf_sig Cc /\ is_sig_mor A B f /\ is_sig_mor B Cc g ==>
  (inj_sig_mor A B f /\ inj_sig_mor B Cc g ==> inj_sig_mor A Cc (Sig.comp A B Cc g f)) /\
  (inj_sig_mor A Cc (Sig.comp A B Cc g f) ==> inj_sig_mor A B f)
Proof
  strip_tac >>
  `is_sig_mor A Cc (Sig.comp A B Cc g f)` by
    metis_tac[fagt_4_19_aux_6, fagt_4_19_aux_1, fagt_2_10_def] >>
  `(!s. s IN A.sorts ==> f.fS s IN B.sorts) /\
   (!op. op IN sig_ops A ==> f.fOP op IN sig_ops B)` by
    (fs[fagt_4_19_u1_def, cj 1 fagt_4_19_aux_2] >> metis_tac[]) >>
  `(!s. s IN A.sorts ==> (Sig.comp A B Cc g f).fS s = g.fS (f.fS s)) /\
   (!op. op IN sig_ops A ==> (Sig.comp A B Cc g f).fOP op = g.fOP (f.fOP op))` by
    simp[Sig_def] >>
  rewrite_tac[fagt_4_19_u1_inj_def] >> asm_rewrite_tac[] >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 4.24: strict morphisms compose and decompose *)
Theorem fagt_4_24_aux_16:
  is_spec (SIG,E) /\ is_spec (SIG',E') /\ is_spec (SIG'',E'') /\
  is_spec_mor (SIG,E) (SIG',E') f /\ is_spec_mor (SIG',E') (SIG'',E'') g ==>
  (strict_spec_mor (SIG,E) (SIG',E') f /\ strict_spec_mor (SIG',E') (SIG'',E'') g ==>
   strict_spec_mor (SIG,E) (SIG'',E'') (Sig.comp SIG SIG' SIG'' g f)) /\
  (strict_spec_mor (SIG,E) (SIG'',E'') (Sig.comp SIG SIG' SIG'' g f) ==>
   strict_spec_mor (SIG,E) (SIG',E') f)
Proof
  strip_tac >>
  `is_spec_mor (SIG,E) (SIG'',E'') (Sig.comp SIG SIG' SIG'' g f)` by
    metis_tac[fagt_4_24_u1_aux_8] >>
  `wf_sig SIG /\ wf_sig SIG' /\ wf_sig SIG'' /\ is_sig_mor SIG SIG' f /\
   is_sig_mor SIG' SIG'' g` by fs[fagt_4_24_u1_def, fagt_4_24_u1_mor_def] >>
  drule_all fagt_4_24_aux_15 >> strip_tac >>
  asm_simp_tac bool_ss [fagt_4_24_u1_strict_def] >>
  simp[spec_pre_def, SUBSET_DEF] >> rw[] >> fs[fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS] >>
  metis_tac[fagt_4_24_u1_aux_7, fagt_4_24_u1_aux_2]
QED

(* aux for 4.24: isomorphisms of Spec are strict *)
Theorem fagt_4_24_aux_17:
  iso Spec (SIG,E) (SIG',E') i ==> strict_spec_mor (SIG,E) (SIG',E') i
Proof
  simp[fagt_A_9_def, fagt_4_24_aux_1, cj 1 fagt_4_24_aux_9] >> strip_tac >>
  `strict_spec_mor (SIG,E) (SIG,E) (Sig.comp SIG SIG' SIG j i)` by
    (asm_rewrite_tac[] >> simp[Spec_def] >> metis_tac[fagt_4_24_u1_aux_5]) >>
  metis_tac[fagt_4_24_aux_16]
QED

(* aux for 4.24: strict morphisms are stable under pullbacks *)
Theorem fagt_4_24_aux_18:
  is_pullback Spec ((S0,E0),(S1,E1),(S2,E2),(S3,E3)) (g2,g1) (f1,f2) /\
  inj_sig_mor S0 S1 f1 /\ strict_spec_mor (S2,E2) (S3,E3) g2 ==>
  strict_spec_mor (S0,E0) (S1,E1) f1
Proof
  strip_tac >> drule fagt_4_24_aux_11 >> strip_tac >>
  fs[fagt_2_22_def, fagt_4_24_aux_1, cj 1 fagt_4_24_aux_9] >>
  asm_simp_tac bool_ss [fagt_4_24_u1_strict_def] >>
  simp[SUBSET_DEF] >> rw[] >> fs[spec_pre_def] >>
  fs[fagt_4_24_u1_strict_def, fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS, spec_pre_def] >>
  first_x_assum irule >>
  `is_eqn S2 (eqn_tr f2 x)` by metis_tac[fagt_4_24_u1_aux_2] >>
  metis_tac[fagt_4_24_u1_aux_7]
QED

(* aux for 4.24: operation symbols with a common image over an elementwise pullback *)
Theorem fagt_4_24_aux_19:
  sig_pb_elem A B Cc D p q g f /\ ob IN B.ops (wB,sb) /\ oc IN Cc.ops (wC,sc) /\
  g.fOP ob = f.fOP oc ==>
  ?a w s. a IN A.ops (w,s) /\ p.fOP a = ob /\ q.fOP a = oc /\
          MAP p.fS w = wB /\ p.fS s = sb /\ MAP q.fS w = wC /\ q.fS s = sc /\
          s IN A.sorts /\ set w SUBSET A.sorts
Proof
  rw[sig_pb_elem_def] >>
  `ob IN sig_ops B /\ oc IN sig_ops Cc` by metis_tac[cj 1 fagt_4_19_aux_2] >>
  `?a. a IN sig_ops A /\ p.fOP a = ob /\ q.fOP a = oc` by metis_tac[] >>
  `?w s. a IN A.ops (w,s)` by metis_tac[cj 1 fagt_4_19_aux_2] >>
  qexistsl_tac [`a`,`w`,`s`] >> asm_rewrite_tac[] >>
  `p.fOP a IN B.ops (MAP p.fS w, p.fS s) /\ q.fOP a IN Cc.ops (MAP q.fS w, q.fS s)` by
    fs[fagt_4_19_u1_def] >>
  `sig_typ B ob = (wB,sb) /\ sig_typ B ob = (MAP p.fS w, p.fS s) /\
   sig_typ Cc oc = (wC,sc) /\ sig_typ Cc oc = (MAP q.fS w, q.fS s)` by
    metis_tac[cj 2 fagt_4_19_aux_2] >>
  `s IN A.sorts /\ set w SUBSET A.sorts` by metis_tac[cj 2 fagt_4_19_aux_2] >>
  gvs[]
QED

(* aux for 4.24: terms with a common translation over an elementwise pullback have a common preimage *)
Theorem fagt_4_24_aux_14:
  !(B : ('o,'s) alg_sig) XB tB. wf_term B XB tB ==>
    !(A : ('o,'s) alg_sig) (Cc : ('o,'s) alg_sig) (D : ('o,'s) alg_sig) p q g f XC tC.
         sig_pb_elem A B Cc D p q g f /\ wf_term Cc XC tC /\ term_tr g tB = term_tr f tC ==>
         ?tA. wf_term A (\a. if a IN A.sorts then XB (p.fS a) INTER XC (q.fS a) else EMPTY) tA /\
              term_tr p tA = tB /\ term_tr q tA = tC
Proof
  ho_match_mp_tac wf_term_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> ntac 8 gen_tac >> Cases >> simp[term_tr_def] >> strip_tac >>
      fs[wf_term_def] >>
      rename1 `g.fS sb = f.fS sc` >>
      `?a. a IN A.sorts /\ p.fS a = sb /\ q.fS a = sc` by
        (fs[sig_pb_elem_def] >> metis_tac[]) >>
      rename1 `vv IN XC sc` >>
      qexists_tac `TVar a vv` >> gvs[term_tr_def, wf_term_def])
  >- (rpt gen_tac >> strip_tac >> ntac 8 gen_tac >> Cases >> simp[term_tr_def] >> strip_tac >>
      fs[wf_term_def] >>
      drule fagt_4_24_aux_19 >>
      disch_then (drule_then drule) >> simp[] >> strip_tac >>
      rename1 `a IN A.ops ([],sa)` >>
      qexists_tac `TConst sa a` >> gvs[term_tr_def, wf_term_def])
  >> rpt gen_tac >> strip_tac >> strip_tac >> ntac 8 gen_tac >> Cases >> simp[term_tr_def] >> strip_tac >>
  fs[wf_term_def] >>
  drule fagt_4_24_aux_19 >>
  disch_then (drule_then drule) >> simp[] >> strip_tac >>
  rename1 `MAP (term_tr g) lB = MAP (term_tr f) lC` >>
  `LENGTH lC = LENGTH lB` by metis_tac[LENGTH_MAP] >>
  qabbrev_tac `XA = (\a. if a IN A.sorts then XB (p.fS a) INTER XC (q.fS a) else EMPTY)` >>
  `?l. EVERY (wf_term A XA) l /\ MAP (term_tr p) l = lB /\ MAP (term_tr q) l = lC` by
    (irule fagt_4_24_aux_12 >> simp[] >> rpt strip_tac >> fs[EVERY_EL] >>
     first_x_assum (qspec_then `EL i lB` mp_tac) >>
     impl_tac >- metis_tac[MEM_EL] >> simp[] >>
     disch_then (qspecl_then [`A`,`Cc`,`D`,`p`,`q`,`g`,`f`,`XC`,`EL i lC`] mp_tac) >>
     simp[] >> disch_then irule >>
     qpat_x_assum `MAP _ _ = MAP _ _` (mp_tac o Q.AP_TERM `EL i`) >>
     simp[EL_MAP]) >>
  rename1 `a IN A.ops (wa,sa)` >>
  qexists_tac `TOp sa a l` >> gvs[term_tr_def, wf_term_def] >>
  qexists_tac `wa` >> simp[] >>
  rpt strip_tac >>
  `term_sort (EL i l) IN A.sorts /\ EL i wa IN A.sorts` by
    (conj_tac >- (irule (cj 1 fagt_4_24_aux_13) >> fs[EVERY_EL] >> metis_tac[]) >>
     fs[SUBSET_DEF, MEM_EL] >> metis_tac[]) >>
  `p.fS (term_sort (EL i l)) = p.fS (EL i wa) /\ q.fS (term_sort (EL i l)) = q.fS (EL i wa)` by
    (rpt (first_x_assum (qspec_then `i` mp_tac)) >> simp[EL_MAP, cj 2 fagt_4_24_aux_13]) >>
  fs[sig_pb_elem_def]
QED

(* aux for 4.24: a pullback of Sig is an elementwise pullback *)
Theorem fagt_4_24_aux_20:
  !(A : ('o,'s) alg_sig) B Cc D f g p q.
    INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
    is_pullback Sig (A,B,Cc,D) (f,g) (p,q) ==> sig_pb_elem A B Cc D p q g f
Proof
  rpt strip_tac >>
  `wf_sig A /\ wf_sig B /\ wf_sig Cc /\ is_sig_mor A B p /\ is_sig_mor A Cc q /\
   is_sig_mor B D g /\ is_sig_mor Cc D f` by fs[fagt_2_22_def, fagt_4_19_aux_1] >>
  drule_all fagt_4_19_aux_17 >> strip_tac >>
  drule_at (Pos last) fagt_4_17_aux_18 >> simp[] >> strip_tac >>
  drule (INST_TYPE [alpha |-> ``:'s``] fagt_4_17_aux_11) >>
  qpat_x_assum `is_pullback Sets _ _ _` kall_tac >>
  drule (INST_TYPE [alpha |-> ``:'o``] fagt_4_17_aux_11) >>
  simp_tac (srw_ss()) [sig_hg_def, sig_hm_def] >> rpt strip_tac >>
  asm_rewrite_tac[sig_pb_elem_def] >> metis_tac[]
QED

(* aux for 4.24: the variables of a common preimage over an elementwise pullback *)
Theorem fagt_4_24_aux_21:
  sig_pb_elem A B Cc D p q g f /\
  (!s. s NOTIN B.sorts ==> XB s = EMPTY) /\ (!s. s NOTIN Cc.sorts ==> XC s = EMPTY) /\
  var_tr g XB = var_tr f XC ==>
  var_tr p (\a. if a IN A.sorts then XB (p.fS a) INTER XC (q.fS a) else EMPTY) = XB /\
  var_tr q (\a. if a IN A.sorts then XB (p.fS a) INTER XC (q.fS a) else EMPTY) = XC
Proof
  strip_tac >>
  `!d v. (?b. g.fS b = d /\ v IN XB b) <=> (?c. f.fS c = d /\ v IN XC c)` by
    (qpat_x_assum `var_tr _ _ = _` mp_tac >>
     simp[var_tr_def, FUN_EQ_THM, EXTENSION]) >>
  `!b v. v IN XB b ==> ?a. a IN A.sorts /\ p.fS a = b /\ v IN XC (q.fS a)` by
    (rpt strip_tac >>
     `?c. f.fS c = g.fS b /\ v IN XC c` by metis_tac[] >>
     `b IN B.sorts /\ c IN Cc.sorts` by metis_tac[NOT_IN_EMPTY] >>
     fs[sig_pb_elem_def] >> metis_tac[]) >>
  `!c v. v IN XC c ==> ?a. a IN A.sorts /\ q.fS a = c /\ v IN XB (p.fS a)` by
    (rpt strip_tac >>
     `?b. g.fS b = f.fS c /\ v IN XB b` by metis_tac[] >>
     `b IN B.sorts /\ c IN Cc.sorts` by metis_tac[NOT_IN_EMPTY] >>
     fs[sig_pb_elem_def] >> metis_tac[]) >>
  simp[var_tr_def] >> conj_tac >> simp[Once FUN_EQ_THM] >> gen_tac >>
  simp[EXTENSION] >> gen_tac >> eq_tac >> strip_tac
  >- (pop_assum mp_tac >> rw[] >> gvs[])
  >- (first_x_assum drule >> strip_tac >> qexists_tac `a` >> gvs[])
  >- (pop_assum mp_tac >> rw[] >> gvs[])
  >> last_x_assum drule >> strip_tac >> qexists_tac `a` >> gvs[]
QED

(* aux for 4.24: equations with a common translation over an elementwise pullback have a common preimage *)
Theorem fagt_4_24_aux_22:
  sig_pb_elem (A : ('o,'s) alg_sig) (B : ('o,'s) alg_sig) (Cc : ('o,'s) alg_sig) (D : ('o,'s) alg_sig) p q g f /\
  is_eqn B eB /\ is_eqn Cc eC /\
  eqn_tr g eB = eqn_tr f eC ==>
  ?eA. is_eqn A eA /\ eqn_tr p eA = eB /\ eqn_tr q eA = eC
Proof
  PairCases_on `eB` >> PairCases_on `eC` >>
  rw[eqn_tr_def, fagt_4_24_u1_eqn_def, fagt_B_13_def] >>
  qabbrev_tac `XA = (\a. if a IN A.sorts then eB0 (p.fS a) INTER eC0 (q.fS a) else EMPTY)` >>
  `?tL. wf_term A XA tL /\ term_tr p tL = eB1 /\ term_tr q tL = eC1` by
    (simp[Abbr `XA`] >> irule (SIMP_RULE bool_ss [PULL_FORALL, AND_IMP_INTRO] fagt_4_24_aux_14) >>
     rpt (first_assum (irule_at Any)) >> qexistsl_tac [`g`,`f`,`D`] >> asm_rewrite_tac[]) >>
  `?tR. wf_term A XA tR /\ term_tr p tR = eB2 /\ term_tr q tR = eC2` by
    (simp[Abbr `XA`] >> irule (SIMP_RULE bool_ss [PULL_FORALL, AND_IMP_INTRO] fagt_4_24_aux_14) >>
     rpt (first_assum (irule_at Any)) >> qexistsl_tac [`g`,`f`,`D`] >> asm_rewrite_tac[]) >>
  qexists_tac `(XA,tL,tR)` >>
  drule_all fagt_4_24_aux_21 >> simp[eqn_tr_def] >> strip_tac >>
  simp[fagt_4_24_u1_eqn_def, fagt_B_13_def] >>
  `term_sort tL IN A.sorts /\ term_sort tR IN A.sorts` by metis_tac[fagt_4_24_aux_13] >>
  `p.fS (term_sort tL) = p.fS (term_sort tR) /\ q.fS (term_sort tL) = q.fS (term_sort tR)` by
    metis_tac[fagt_4_24_aux_13] >>
  rpt conj_tac
  >- simp[Abbr `XA`]
  >- (rw[Abbr `XA`, DISJOINT_ALT] >> CCONTR_TAC >> fs[] >>
      `p.fS s1 = p.fS s2 /\ q.fS s1 = q.fS s2` by
        (fs[DISJOINT_ALT] >> metis_tac[]) >>
      fs[sig_pb_elem_def] >> metis_tac[])
  >> fs[sig_pb_elem_def] >> metis_tac[]
QED

(* aux for 4.24: membership in the tagged injective signature morphisms *)
Theorem fagt_4_24_aux_27:
  wf_sig A /\ wf_sig B ==> ((A,(m,B)) IN sig_M <=> inj_sig_mor A B m)
Proof
  simp[sig_M_def]
QED

(* aux for 4.24: injective morphisms of Sig under pushouts and pullbacks *)
Theorem fagt_4_24_aux_23:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) ==>
  (!(A : ('o,'s) alg_sig) B Cc D m f n g.
     is_pushout Sig (A,B,Cc,D) (m,f) (n,g) /\ inj_sig_mor A B m ==>
     inj_sig_mor Cc D n /\ is_pullback Sig (A,B,Cc,D) (n,g) (m,f)) /\
  (!(A : ('o,'s) alg_sig) B Cc D f g f' g'.
     is_pullback Sig (A,B,Cc,D) (f,g) (f',g') /\ inj_sig_mor Cc D f ==>
     inj_sig_mor A B f')
Proof
  strip_tac >>
  `is_adhesive_hlr_category (tag_cat (Sig : (('o,'o,'s,'s) sig_mor, ('o,'s) alg_sig) cat)) sig_M` by
    simp[fagt_4_19] >>
  drule fagt_5_29_aux_adh_weak >> strip_tac >>
  `is_category (tag_cat (Sig : (('o,'o,'s,'s) sig_mor, ('o,'s) alg_sig) cat))` by
    simp[fagt_11_11_aux_3, fagt_4_19_aux_6] >>
  qpat_x_assum `is_adhesive_hlr_category _ _`
    (fn th => assume_tac (cj 7 (REWRITE_RULE [fagt_4_9_def] th)) >>
              assume_tac (cj 8 (REWRITE_RULE [fagt_4_9_def] th))) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (`wf_sig A /\ wf_sig B /\ wf_sig Cc /\ wf_sig D` by
        (qpat_x_assum `is_pushout Sig _ _ _` mp_tac >>
         simp[fagt_2_16_def, fagt_4_19_aux_1]) >>
      `is_pushout (tag_cat Sig) (A,B,Cc,D) ((A,(m,B)),(A,(f,Cc))) ((Cc,(n,D)),(B,(g,D)))` by
        asm_rewrite_tac[fagt_11_11_aux_6] >>
      `(A,(m,B)) IN sig_M` by metis_tac[fagt_4_24_aux_27] >>
      conj_tac
      >- (`(Cc,(n,D)) IN sig_M` by
            (qpat_x_assum `!A B Cc D m f n g. is_pushout _ _ _ _ /\ _ ==> _` drule >>
             asm_rewrite_tac[] >> strip_tac) >>
          metis_tac[fagt_4_24_aux_27])
      >> `is_pullback (tag_cat Sig) (A,B,Cc,D) ((Cc,(n,D)),(B,(g,D))) ((A,(m,B)),(A,(f,Cc)))` by
           (irule (cj 1 fagt_4_26) >> asm_rewrite_tac[] >> qexists_tac `sig_M` >>
            asm_rewrite_tac[]) >>
      metis_tac[fagt_11_11_aux_7])
  >> `wf_sig A /\ wf_sig B /\ wf_sig Cc /\ wf_sig D` by
       (qpat_x_assum `is_pullback Sig _ _ _` mp_tac >>
        simp[fagt_2_22_def, fagt_4_19_aux_1]) >>
  `is_pullback (tag_cat Sig) (A,B,Cc,D) ((Cc,(f,D)),(B,(g,D))) ((A,(f',B)),(A,(g',Cc)))` by
    asm_rewrite_tac[fagt_11_11_aux_7] >>
  `(Cc,(f,D)) IN sig_M` by metis_tac[fagt_4_24_aux_27] >>
  `(A,(f',B)) IN sig_M` by
    (qpat_x_assum `!A B Cc D f g f' g'. is_pullback _ _ _ _ /\ _ ==> _` drule >>
     asm_rewrite_tac[] >> strip_tac) >>
  metis_tac[fagt_4_24_aux_27]
QED

(* aux for 4.24: equations with a common translation over a pullback of Sig have a common preimage *)
Theorem fagt_4_24_aux_24:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
  is_pullback Sig ((S0 : ('o,'s) alg_sig),S1,S2,S3) (g2,g1) (f1,f2) /\
  is_eqn S1 e1 /\ is_eqn S2 e2 /\ eqn_tr g1 e1 = eqn_tr g2 e2 ==>
  ?e0. is_eqn S0 e0 /\ eqn_tr f1 e0 = e1 /\ eqn_tr f2 e0 = e2
Proof
  strip_tac >> irule fagt_4_24_aux_22 >> asm_rewrite_tac[] >>
  qexistsl_tac [`S1`,`S2`,`S3`,`g2`,`g1`] >> asm_rewrite_tac[] >>
  irule fagt_4_24_aux_20 >> asm_rewrite_tac[]
QED

(* aux for 4.24: translation along an injective morphism is injective on equations *)
Theorem fagt_4_24_aux_25:
  wf_sig (S1 : ('o,'s) alg_sig) /\ inj_sig_mor S1 (S2 : ('o,'s) alg_sig) g /\
  is_eqn S1 e /\ is_eqn S1 e' /\ eqn_tr g e = eqn_tr g e' ==> e = e'
Proof
  strip_tac >>
  `is_sig_mor S1 S1 (Sig.id S1)` by
    metis_tac[fagt_4_19_aux_6, fagt_4_19_aux_1, fagt_2_10_def] >>
  `(!s. s IN S1.sorts ==> (Sig.id S1).fS s = s) /\
   (!op. op IN sig_ops S1 ==> (Sig.id S1).fOP op = op)` by simp[Sig_def] >>
  `sig_pb_elem S1 S1 S1 S2 (Sig.id S1) (Sig.id S1) g g` by
    (fs[sig_pb_elem_def, fagt_4_19_u1_inj_def] >> metis_tac[]) >>
  drule_all fagt_4_24_aux_22 >> strip_tac >>
  metis_tac[fagt_4_24_u1_aux_4]
QED

(* aux for 4.24: translation along the two paths of a commuting square *)
Theorem fagt_4_24_aux_26:
  is_eqn X e /\ Sig.comp X Y Z g f = Sig.comp X Y' Z g' f' ==>
  eqn_tr g (eqn_tr f e) = eqn_tr g' (eqn_tr f' e)
Proof
  metis_tac[fagt_4_24_u1_aux_7]
QED
