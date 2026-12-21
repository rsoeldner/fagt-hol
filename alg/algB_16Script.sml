Theory algB_16

Ancestors algB_15 algB_14 algB_9 algB_8 algB_7 algB_1 catA_4 catA_1 pred_set list

(* aux for B.16: operation symbols determine their profile *)
Theorem fagt_B_16_aux_prof:
  !SIG op w s w' s'.
    wf_sig SIG /\ op IN SIG.ops (w,s) /\ op IN SIG.ops (w',s') ==>
    w = w' /\ s = s'
Proof
  rpt strip_tac >> CCONTR_TAC >>
  `(w,s) <> (w',s')` by (CCONTR_TAC >> fs[]) >>
  fs[fagt_B_1_def] >>
  last_x_assum (qspecl_then [`w`,`s`,`w'`,`s'`] mp_tac) >>
  simp[] >> rw[pred_setTheory.DISJOINT_ALT] >> metis_tac[]
QED

(* aux for B.16: the term algebra's operation builds the term constructor *)
Theorem fagt_B_16_aux_opfn:
  !SIG X op w s args.
    wf_sig SIG /\ op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN fagt_B_13 SIG X (EL i w)) ==>
    (term_alg SIG X).opfn op args =
      (if args = [] then TConst s op else TOp s op args)
Proof
  rpt strip_tac >>
  `?w1 s1. op IN SIG.ops (w1,s1) /\ LENGTH args = LENGTH w1 /\
           (!i. i < LENGTH w1 ==> EL i args IN fagt_B_13 SIG X (EL i w1))`
    by metis_tac[] >>
  `(@s'. ?w'. op IN SIG.ops (w',s') /\ LENGTH args = LENGTH w' /\
              (!i. i < LENGTH w' ==> EL i args IN fagt_B_13 SIG X (EL i w'))) = s` by
    (match_mp_tac boolTheory.SELECT_UNIQUE >> rw[] >> eq_tac >> rw[]
     >- (imp_res_tac fagt_B_16_aux_prof >> fs[])
     >- (qexists_tac `w` >> simp[])) >>
  `args = [] ==> (@s'. op IN SIG.ops ([],s')) = s` by
    (strip_tac >> `w = []` by (Cases_on `w` >> fs[]) >> gvs[] >>
     match_mp_tac boolTheory.SELECT_UNIQUE >> rw[] >> eq_tac >> rw[] >>
     imp_res_tac fagt_B_16_aux_prof >> fs[]) >>
  REWRITE_TAC[fagt_B_15_def] >> BETA_TAC >> simp_tac bool_ss [] >>
  `?w2 s2. op IN SIG.ops (w2,s2) /\ LENGTH args = LENGTH w2 /\
           (!i. i < LENGTH w2 ==> EL i args IN fagt_B_13 SIG X (EL i w2))`
    by metis_tac[] >>
  rw[] >> metis_tac[]
QED

(* aux for B.16: extension of an assignment stays in the carrier *)
Theorem fagt_B_16_aux_ext_in:
  !SIG X A asg t.
    is_alg SIG A /\ (!s x. x IN X s ==> asg s x IN A.carrier s) /\
    wf_term SIG X t ==> ext_asg A asg t IN A.carrier (term_sort t)
Proof
  rpt gen_tac >> strip_tac >> pop_assum mp_tac >>
  Induct_on `t` >> rw[wf_term_def, fagt_B_14_def, term_sort_def]
  >- (fs[fagt_B_7_def] >>
      first_x_assum (qspecl_then [`[]`,`s`,`o'`,`[]`] mp_tac) >> simp[])
  >- (fs[fagt_B_7_def] >>
      first_x_assum (qspecl_then [`w`,`s`,`o'`,`MAP (ext_asg A asg) l`]
                       mp_tac) >>
      simp[listTheory.EL_MAP] >> disch_then match_mp_tac >> rw[] >>
      `wf_term SIG X (EL i l)` by
        (fs[listTheory.EVERY_EL]) >>
      first_x_assum (qspec_then `EL i l` mp_tac) >>
      impl_tac >- (simp[listTheory.MEM_EL] >> metis_tac[]) >>
      simp[] >> `term_sort (EL i l) = EL i w` by simp[] >> simp[])
QED

(* aux for B.16: the unique extension, padded with ARB off the carrier *)
Definition b16_bar_def:
  b16_bar SIG X A asg =
    (\s t. if t IN fagt_B_13 SIG X s then ext_asg A asg t else ARB)
End

(* aux for B.16: well-formed terms have a declared sort *)
Theorem fagt_B_16_aux_sort:
  !SIG X t. wf_term SIG X t ==> term_sort t IN SIG.sorts
Proof
  rpt gen_tac >> Cases_on `t` >> rw[wf_term_def, term_sort_def]
QED

(* aux for B.16: an operation applied to carrier terms is a term *)
Theorem fagt_B_16_aux_top:
  !SIG X op w s args.
    s IN SIG.sorts /\ args <> [] /\ op IN SIG.ops (w,s) /\
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN fagt_B_13 SIG X (EL i w)) ==>
    TOp s op args IN fagt_B_13 SIG X s
Proof
  rw[fagt_B_13_def, wf_term_def, term_sort_def] >>
  qexists_tac `w` >> simp[] >> rpt conj_tac >>
  TRY (rw[] >> res_tac >> fs[] >> NO_TAC) >>
  simp[listTheory.EVERY_EL] >> rw[] >> `n < LENGTH w` by fs[] >>
  res_tac >> fs[]
QED

(* aux for B.16: the term algebra is an algebra *)
Theorem fagt_B_16_aux_alg:
  !SIG X. wf_sig SIG ==> is_alg SIG (term_alg SIG X)
Proof
  rpt strip_tac >> simp[fagt_B_7_def] >> rpt conj_tac
  >- (rw[fagt_B_15_def, fagt_B_13_def, pred_setTheory.EXTENSION] >>
      CCONTR_TAC >> fs[] >> imp_res_tac fagt_B_16_aux_sort >> fs[])
  >- (rpt strip_tac >>
      `(term_alg SIG X).opfn op args =
         (if args = [] then TConst s op else TOp s op args)` by
        (match_mp_tac fagt_B_16_aux_opfn >> fs[fagt_B_15_def] >>
         metis_tac[]) >>
      pop_assum SUBST1_TAC >>
      `s IN SIG.sorts` by
        (CCONTR_TAC >> fs[fagt_B_1_def] >>
         first_x_assum (qspecl_then [`w`,`s`] mp_tac) >> simp[] >>
         metis_tac[pred_setTheory.NOT_IN_EMPTY]) >>
      Cases_on `args = []`
      >- (simp[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >>
          gvs[])
      >- (simp[fagt_B_15_def] >> match_mp_tac fagt_B_16_aux_top >>
          qexists_tac `w` >> fs[fagt_B_15_def]))
  >- (rw[fagt_B_15_def] >> metis_tac[])
QED

(* aux for B.16: carrier of the term algebra *)
Theorem fagt_B_16_aux_car:
  !SIG X s. (term_alg SIG X).carrier s = fagt_B_13 SIG X s
Proof
  simp[fagt_B_15_def]
QED

(* aux for B.16: the extension is a homomorphism *)
Theorem fagt_B_16_aux_hom:
  !SIG X A asg.
    wf_sig SIG /\ is_alg SIG A /\
    (!s x. x IN X s ==> asg s x IN A.carrier s) ==>
    is_hom SIG (term_alg SIG X) A (b16_bar SIG X A asg)
Proof
  rpt strip_tac >> simp[fagt_B_8_def] >>
  `is_alg SIG (term_alg SIG X)` by metis_tac[fagt_B_16_aux_alg] >>
  simp[] >> rpt conj_tac
  >- (rw[b16_bar_def, fagt_B_16_aux_car] >>
      fs[fagt_B_13_def] >>
      qspecl_then [`SIG`,`X`,`A`,`asg`,`x`] mp_tac fagt_B_16_aux_ext_in >>
      simp[])
  >- rw[b16_bar_def, fagt_B_16_aux_car]
  >- (rpt strip_tac >>
      fs[fagt_B_16_aux_car] >>
      `(term_alg SIG X).opfn op args =
         (if args = [] then TConst s op else TOp s op args)` by
        metis_tac[fagt_B_16_aux_opfn] >>
      `(term_alg SIG X).opfn op args IN fagt_B_13 SIG X s` by
        (qpat_x_assum `is_alg SIG (term_alg SIG X)`
           (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
         first_x_assum (qspecl_then [`w`,`s`,`op`,`args`] mp_tac) >>
         simp[fagt_B_16_aux_car]) >>
      `GENLIST (\i. b16_bar SIG X A asg (EL i w) (EL i args)) (LENGTH w) =
       MAP (ext_asg A asg) args` by
        (irule listTheory.LIST_EQ >>
         rw[listTheory.EL_MAP, listTheory.EL_GENLIST] >>
         simp[b16_bar_def]) >>
      pop_assum SUBST1_TAC >>
      simp[b16_bar_def] >>
      Cases_on `args` >> gvs[fagt_B_14_def])
QED

(* aux for B.16: a homomorphism agreeing on variables is the extension *)
Theorem fagt_B_16_aux_uniq_term:
  !SIG X A asg h.
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) A h /\
    (!s x. x IN X s ==> h s (TVar s x) = asg s x) ==>
    !t. wf_term SIG X t ==> h (term_sort t) t = ext_asg A asg t
Proof
  rpt gen_tac >> strip_tac >> Induct_on `t` >>
  rw[wf_term_def, term_sort_def, fagt_B_14_def]
  >- (qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
      first_x_assum (qspecl_then [`[]`,`s`,`o'`,`[]`] mp_tac) >> simp[] >>
      `(term_alg SIG X).opfn o' [] = TConst s o'` by
        (assume_tac (Q.SPECL [`SIG`,`X`,`o'`,`[]`,`s`,`[]`] fagt_B_16_aux_opfn) >>
         fs[]) >>
      simp[])
  >- (qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
      first_x_assum (qspecl_then [`w`,`s`,`o'`,`l`] mp_tac) >>
      `!i. i < LENGTH w ==> EL i l IN (term_alg SIG X).carrier (EL i w)` by
        (rw[fagt_B_16_aux_car, fagt_B_13_def] >>
         fs[listTheory.EVERY_EL] >> `i < LENGTH l` by fs[] >> metis_tac[]) >>
      `(term_alg SIG X).opfn o' l = TOp s o' l` by
        (`!i. i < LENGTH w ==> EL i l IN fagt_B_13 SIG X (EL i w)` by
           fs[fagt_B_16_aux_car] >>
         `l <> []` by simp[] >>
         assume_tac (Q.SPECL [`SIG`,`X`,`o'`,`w`,`s`,`l`] fagt_B_16_aux_opfn) >>
         fs[]) >>
      simp[] >> disch_then SUBST1_TAC >>
      AP_TERM_TAC >> irule listTheory.LIST_EQ >>
      rw[listTheory.EL_MAP, listTheory.EL_GENLIST] >>
      first_x_assum (qspec_then `EL x l` mp_tac) >>
      impl_tac >- (simp[listTheory.MEM_EL] >> metis_tac[]) >>
      `wf_term SIG X (EL x l)` by fs[listTheory.EVERY_EL] >>
      simp[] >> `term_sort (EL x l) = EL x w` by simp[] >> simp[])
QED

(* aux for B.16: homomorphisms commute with extended assignments *)
Theorem fagt_B_16_aux_transport:
  !SIG X A B asgA asgB f.
    wf_sig SIG /\ is_alg SIG A /\ is_hom SIG A B f /\
    (!s x. x IN X s ==> asgA s x IN A.carrier s) /\
    (!s x. x IN X s ==> f s (asgA s x) = asgB s x) ==>
    !t. wf_term SIG X t ==>
        f (term_sort t) (ext_asg A asgA t) = ext_asg B asgB t
Proof
  rpt gen_tac >> strip_tac >> Induct_on `t` >>
  rw[wf_term_def, term_sort_def, fagt_B_14_def]
  >- (qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
      first_x_assum (qspecl_then [`[]`,`s`,`o'`,`[]`] mp_tac) >> simp[])
  >- (qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
      first_x_assum (qspecl_then [`w`,`s`,`o'`,`MAP (ext_asg A asgA) l`] mp_tac) >>
      simp[listTheory.EL_MAP] >> impl_tac
      >- (rw[] >>
          `wf_term SIG X (EL i l)` by fs[listTheory.EVERY_EL] >>
          mp_tac (Q.SPECL [`SIG`,`X`,`A`,`asgA`,`EL i l`] fagt_B_16_aux_ext_in) >>
          simp[] >> `term_sort (EL i l) = EL i w` by simp[] >> simp[])
      >- (disch_then SUBST1_TAC >> AP_TERM_TAC >>
          irule listTheory.LIST_EQ >>
          rw[listTheory.EL_MAP, listTheory.EL_GENLIST] >>
          first_x_assum (qspec_then `EL x l` mp_tac) >>
          impl_tac >- (simp[listTheory.MEM_EL] >> metis_tac[]) >>
          `wf_term SIG X (EL x l)` by fs[listTheory.EVERY_EL] >>
          simp[] >> `term_sort (EL x l) = EL x w` by simp[] >> simp[]))
QED

(* aux for B.16: uniqueness of the extension as a padded family *)
Theorem fagt_B_16_aux_uniq:
  !SIG X A asg h.
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) A h /\
    (!s x. x IN X s ==> h s (TVar s x) = asg s x) ==>
    h = b16_bar SIG X A asg
Proof
  rpt strip_tac >> simp[FUN_EQ_THM] >> rpt gen_tac >>
  simp[b16_bar_def] >> rw[]
  >- (`wf_term SIG X x' /\ term_sort x' = x` by fs[fagt_B_13_def] >>
      drule_all fagt_B_16_aux_uniq_term >> simp[])
  >- (fs[fagt_B_8_def, fagt_B_16_aux_car])
QED

(* aux for B.16: compatibility of homomorphisms with extensions *)
Theorem fagt_B_16_aux_compat:
  !SIG X A B asgA asgB f.
    wf_sig SIG /\ is_alg SIG A /\ is_hom SIG A B f /\
    (!s x. x IN X s ==> asgA s x IN A.carrier s) /\
    (!s x. x IN X s ==> f s (asgA s x) = asgB s x) ==>
    !s t. t IN fagt_B_13 SIG X s ==>
          f s (b16_bar SIG X A asgA s t) = b16_bar SIG X B asgB s t
Proof
  rpt strip_tac >> simp[b16_bar_def] >>
  `wf_term SIG X t /\ term_sort t = s` by fs[fagt_B_13_def] >>
  drule_all fagt_B_16_aux_transport >> simp[]
QED

(* aux for B.16: evaluation of ground terms *)
Definition b16_eval_def:
  eval_hom SIG A = b16_bar SIG (\s. EMPTY) A (\s x. ARB)
End

(* aux for B.16: evaluation is a homomorphism *)
Theorem fagt_B_16_aux_evh:
  !SIG A. wf_sig SIG /\ is_alg SIG A ==>
    is_hom SIG (term_alg SIG (\s. EMPTY)) A (eval_hom SIG A)
Proof
  rw[b16_eval_def] >> match_mp_tac fagt_B_16_aux_hom >> simp[]
QED

(* aux for B.16: evaluation is the only homomorphism *)
Theorem fagt_B_16_aux_evu:
  !SIG A h. wf_sig SIG /\ is_alg SIG A /\
    is_hom SIG (term_alg SIG (\s. EMPTY)) A h ==> h = eval_hom SIG A
Proof
  rw[b16_eval_def] >> match_mp_tac fagt_B_16_aux_uniq >> simp[]
QED

(* Fact B.16 p358 l23 | deps: Def B.14, Def B.15, Def B.13, Def B.7, Def B.8, Def A.30 | proof: elsewhere *)
Theorem fagt_B_16:
  !SIG. wf_sig SIG ==>
    (* item 1 *)
    (!X A asg.
       is_alg SIG A /\
       (!s x. x IN X s ==> asg s x IN A.carrier s) ==>
       is_hom SIG (term_alg SIG X) A (b16_bar SIG X A asg) /\
       (!s x. x IN X s ==> b16_bar SIG X A asg s (TVar s x) = asg s x) /\
       (!h. is_hom SIG (term_alg SIG X) A h /\
            (!s x. x IN X s ==> h s (TVar s x) = asg s x) ==>
            h = b16_bar SIG X A asg)) /\
    (* item 2 *)
    (!A. is_alg SIG A ==>
         is_hom SIG (term_alg SIG (\s. EMPTY)) A (eval_hom SIG A) /\
         (!h. is_hom SIG (term_alg SIG (\s. EMPTY)) A h ==> h = eval_hom SIG A)) /\
    is_initial (Alg SIG) (term_alg SIG (\s. EMPTY)) /\
    (* item 3 *)
    (!A B f. is_alg SIG A /\ is_hom SIG A B f ==>
       !s t. t IN fagt_B_13 SIG (\s. EMPTY) s ==>
             f s (eval_hom SIG A s t) = eval_hom SIG B s t) /\
    (* item 4 *)
    (!X A B f asgA asgB.
       is_alg SIG A /\ is_hom SIG A B f /\
       (!s x. x IN X s ==> asgA s x IN A.carrier s) /\
       (!s x. x IN X s ==> f s (asgA s x) = asgB s x) ==>
       !s t. t IN fagt_B_13 SIG X s ==>
             f s (b16_bar SIG X A asgA s t) = b16_bar SIG X B asgB s t)
Proof
  rpt strip_tac >>
  rpt conj_tac
  >- (rpt strip_tac >> match_mp_tac fagt_B_16_aux_hom >> simp[])
  >- (rw[b16_bar_def, fagt_B_13_def, wf_term_def, term_sort_def, fagt_B_14_def] >>
      `A.carrier s = EMPTY` by fs[fagt_B_7_def] >>
      `asg s x IN A.carrier s` by metis_tac[] >>
      metis_tac[pred_setTheory.NOT_IN_EMPTY])
  >- (rpt strip_tac >> match_mp_tac fagt_B_16_aux_uniq >> simp[])
  >- metis_tac[fagt_B_16_aux_evh]
  >- metis_tac[fagt_B_16_aux_evu]
  >- (simp[fagt_A_30_def, fagt_B_9_def] >> conj_tac
      >- (simp[] >> metis_tac[fagt_B_16_aux_alg])
      >- (rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >>
          metis_tac[fagt_B_16_aux_evh, fagt_B_16_aux_evu]))
  >- (rpt strip_tac >> simp[b16_eval_def] >> irule fagt_B_16_aux_compat >>
      simp[] >> metis_tac[])
  >- (rpt strip_tac >> irule fagt_B_16_aux_compat >> simp[] >> metis_tac[])
QED
