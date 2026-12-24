Theory hlr4_24u1

Ancestors hlr4_19a hlr4_6 catA_1 algB_1 pred_set list

(* aux for 4.24-u1: an equation (X,L,R) over SIG; X is empty off the sorts and sortwise disjoint *)
Definition fagt_4_24_u1_eqn_def:
  is_eqn SIG (X, L, R) <=>
    (!s. s NOTIN SIG.sorts ==> X s = EMPTY) /\
    (!s1 s2. s1 <> s2 ==> DISJOINT (X s1) (X s2)) /\
    (?s. s IN SIG.sorts /\ L IN fagt_B_13 SIG X s /\ R IN fagt_B_13 SIG X s)
End

(* aux for 4.24-u1: translation of a term along a signature morphism *)
Definition term_tr_def:
  (term_tr f (TVar s v) = TVar (f.fS s) v) /\
  (term_tr f (TConst s op) = TConst (f.fS s) (f.fOP op)) /\
  (term_tr f (TOp s op args) = TOp (f.fS s) (f.fOP op) (MAP (term_tr f) args))
Termination
  WF_REL_TAC `measure (sigma_term_size (K 0) (K 0) (K 0) o SND)` >> rw[] >>
  Induct_on `args` >> rw[] >> fs[fetch "algB_1" "sigma_term_size_def"] >> res_tac >> simp[]
End

(* aux for 4.24-u1: translated variables: X s over the fibre of f_S, a disjoint union as is_eqn has X sortwise disjoint *)
Definition var_tr_def:
  var_tr f X = \s'. {v | ?s. f.fS s = s' /\ v IN X s}
End

(* aux for 4.24-u1: the translated equation f#(e) *)
Definition eqn_tr_def:
  eqn_tr f (X, L, R) = (var_tr f X, term_tr f L, term_tr f R)
End

(* aux for 4.24-u1: the equations over SIG whose translation lies in E' *)
Definition spec_pre_def:
  spec_pre SIG f E' = {e | is_eqn SIG e /\ eqn_tr f e IN E'}
End

(* Def 4.24-u1 p94 l47 | deps: Def 4.19-u1, Fact 4.19, Def B.1 | proof: book *)
Definition fagt_4_24_u1_def:
  is_spec (SIG, E) <=> wf_sig SIG /\ (!e. e IN E ==> is_eqn SIG e)
End

Definition fagt_4_24_u1_mor_def:
  is_spec_mor (SIG, E) (SIG', E') f <=>
    is_sig_mor SIG SIG' f /\ IMAGE (eqn_tr f) E SUBSET E'
End

Definition fagt_4_24_u1_strict_def:
  strict_spec_mor (SIG, E) (SIG', E') f <=>
    is_spec_mor (SIG, E) (SIG', E') f /\ inj_sig_mor SIG SIG' f /\
    spec_pre SIG f E' SUBSET E
End

(* aux for 4.24-u1: translation along a signature morphism keeps well-formedness and translates the sort *)
Theorem fagt_4_24_u1_aux_1:
  !SIG X t. wf_term SIG X t ==>
    is_sig_mor SIG SIG' f /\ (!s. s NOTIN SIG.sorts ==> X s = EMPTY) ==>
    wf_term SIG' (var_tr f X) (term_tr f t) /\
    term_sort (term_tr f t) = f.fS (term_sort t)
Proof
  ho_match_mp_tac wf_term_ind >> rw[wf_term_def, term_tr_def, term_sort_def] >>
  gvs[fagt_4_19_u1_def, var_tr_def]
  >- metis_tac[]
  >- (res_tac >> fs[])
  >- (qexists_tac `MAP f.fS w` >> gvs[EVERY_MEM, MEM_MAP, EL_MAP, PULL_EXISTS] >>
      rw[] >> metis_tac[MEM_EL])
QED

(* aux for 4.24-u1: the translation of an equation over SIG is an equation over SIG' *)
Theorem fagt_4_24_u1_aux_2:
  is_sig_mor SIG SIG' f /\ is_eqn SIG e ==> is_eqn SIG' (eqn_tr f e)
Proof
  PairCases_on `e` >> rw[fagt_4_24_u1_eqn_def, eqn_tr_def, fagt_B_13_def]
  >- (rw[var_tr_def, EXTENSION] >> CCONTR_TAC >> gvs[fagt_4_19_u1_def] >>
      metis_tac[MEMBER_NOT_EMPTY, NOT_IN_EMPTY])
  >- (gvs[var_tr_def, DISJOINT_ALT] >> rw[] >> metis_tac[])
  >> `!t. wf_term SIG e0 t ==> wf_term SIG' (var_tr f e0) (term_tr f t) /\
                              term_sort (term_tr f t) = f.fS (term_sort t)` by
       metis_tac[fagt_4_24_u1_aux_1] >>
  gvs[fagt_4_19_u1_def]
QED

(* aux for 4.24-u1: the identity of Sig translates a well-formed term to itself *)
Theorem fagt_4_24_u1_aux_3:
  !SIG X t. wf_term SIG X t ==> term_tr (Sig.id SIG) t = t
Proof
  ho_match_mp_tac wf_term_ind >> rw[wf_term_def, term_tr_def, Sig_def]
  >> gvs[fagt_B_1_ops_def, EVERY_MEM] >> TRY (metis_tac[]) >>
  irule LIST_EQ >> rw[EL_MAP] >> metis_tac[MEM_EL]
QED

(* aux for 4.24-u1: the identity of Sig translates an equation to itself *)
Theorem fagt_4_24_u1_aux_4:
  is_eqn SIG e ==> eqn_tr (Sig.id SIG) e = e
Proof
  PairCases_on `e` >> rw[fagt_4_24_u1_eqn_def, eqn_tr_def, fagt_B_13_def]
  >- (simp[var_tr_def, Sig_def] >> simp[Once FUN_EQ_THM] >> rw[EXTENSION] >>
      eq_tac >> rw[]
      >- (rw[] >> metis_tac[NOT_IN_EMPTY])
      >- (first_assum (irule_at Any) >> rw[] >> metis_tac[NOT_IN_EMPTY]))
  >> metis_tac[fagt_4_24_u1_aux_3]
QED

(* aux for 4.24-u1: the identity is a specification morphism and strict *)
Theorem fagt_4_24_u1_aux_5:
  is_spec (SIG, E) ==>
  is_spec_mor (SIG, E) (SIG, E) (Sig.id SIG) /\
  strict_spec_mor (SIG, E) (SIG, E) (Sig.id SIG)
Proof
  strip_tac >> gvs[fagt_4_24_u1_def] >>
  `is_sig_mor SIG SIG (Sig.id SIG)` by
    metis_tac[fagt_4_19_aux_6, fagt_4_19_aux_1, fagt_2_10_def] >>
  rw[fagt_4_24_u1_mor_def, fagt_4_24_u1_strict_def, SUBSET_DEF, spec_pre_def,
     fagt_4_19_u1_inj_def]
  >- metis_tac[fagt_4_24_u1_aux_4]
  >- metis_tac[fagt_4_24_u1_aux_4]
  >- gvs[Sig_def]
  >- gvs[Sig_def]
  >- metis_tac[fagt_4_24_u1_aux_4]
QED

(* aux for 4.24-u1: translation of terms along a composite in Sig *)
Theorem fagt_4_24_u1_aux_6:
  !SIG X t. wf_term SIG X t ==>
    term_tr (Sig.comp SIG SIG' SIG'' g f) t = term_tr g (term_tr f t)
Proof
  ho_match_mp_tac wf_term_ind >> rw[wf_term_def, term_tr_def, Sig_def]
  >> gvs[fagt_B_1_ops_def, EVERY_MEM] >> TRY (metis_tac[]) >>
  irule LIST_EQ >> rw[EL_MAP] >> metis_tac[MEM_EL]
QED

(* aux for 4.24-u1: translation of equations along a composite in Sig *)
Theorem fagt_4_24_u1_aux_7:
  is_eqn SIG e ==>
  eqn_tr (Sig.comp SIG SIG' SIG'' g f) e = eqn_tr g (eqn_tr f e)
Proof
  PairCases_on `e` >> rw[fagt_4_24_u1_eqn_def, eqn_tr_def, fagt_B_13_def]
  >- (simp[var_tr_def, Sig_def] >> simp[Once FUN_EQ_THM] >> rw[EXTENSION] >>
      eq_tac >> rw[] >> metis_tac[NOT_IN_EMPTY])
  >> metis_tac[fagt_4_24_u1_aux_6]
QED

(* aux for 4.24-u1: specification morphisms are closed under the composition of Sig *)
Theorem fagt_4_24_u1_aux_8:
  is_spec (SIG, E) /\ is_spec (SIG', E') /\ is_spec (SIG'', E'') /\
  is_spec_mor (SIG, E) (SIG', E') f /\
  is_spec_mor (SIG', E') (SIG'', E'') g ==>
  is_spec_mor (SIG, E) (SIG'', E'') (Sig.comp SIG SIG' SIG'' g f)
Proof
  rw[fagt_4_24_u1_def, fagt_4_24_u1_mor_def, SUBSET_DEF]
  >- (assume_tac fagt_4_19_aux_6 >> gvs[fagt_2_10_def, fagt_4_19_aux_1])
  >> metis_tac[fagt_4_24_u1_aux_7, fagt_4_24_u1_aux_2]
QED
