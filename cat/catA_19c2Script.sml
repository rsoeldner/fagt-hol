Theory catA_19c2

Ancestors algB_16 algB_15 algB_14 algB_9 algB_8 algB_7 algB_1 catA_19c2cex graph2_3 graph2_2 catA_1 pred_set list cardinal listCardinality

(* aux for A.19-c2: variables B + C, sorted *)
Definition apo_X_def:
  apo_X (B : ('a,'o,'s) alg) (C : ('a,'o,'s) alg) =
    \s. IMAGE INL (B.carrier s) UNION IMAGE INR (C.carrier s)
End

(* aux for A.19-c2: the assignment given by u on B and v on C *)
Definition apo_asg_def:
  apo_asg (u : 's -> 'a -> 'b) (v : 's -> 'a -> 'b) =
    \s x. case x of INL b => u s b | INR c => v s c
End

(* aux for A.19-c2: an operation applied to terms *)
Definition apo_mk_def:
  apo_mk s op ts = if ts = [] then TConst s op else TOp s op ts
End

(* aux for A.19-c2: terms equal under every compatible pair of homomorphisms *)
Definition apo_eq_def:
  apo_eq SIG (A : ('a,'o,'s) alg) (B : ('a,'o,'s) alg) (C : ('a,'o,'s) alg) f g t t' <=>
    !(Y : ('a,'o,'s) alg) u v.
      is_hom SIG B Y u /\ is_hom SIG C Y v /\
      (!s a. a IN A.carrier s ==> u s (f s a) = v s (g s a)) ==>
      ext_asg Y (apo_asg u v) t = ext_asg Y (apo_asg u v) t'
End

(* aux for A.19-c2: the code of the chosen representative of the class of t *)
Definition apo_cl_def:
  apo_cl SIG A B C f g (enc : ('o,'s,'a + 'a) sigma_term -> 'a) s t =
    enc (@t'. t' IN fagt_B_13 SIG (apo_X B C) s /\ apo_eq SIG A B C f g t t')
End

(* aux for A.19-c2: a term whose class has code x *)
Definition apo_dec_def:
  apo_dec SIG A B C f g enc s x =
    @t. t IN fagt_B_13 SIG (apo_X B C) s /\ apo_cl SIG A B C f g enc s t = x
End

(* aux for A.19-c2: enc is injective on the terms of each sort *)
Definition apo_inj_def:
  apo_inj SIG B C (enc : ('o,'s,'a + 'a) sigma_term -> 'a) <=>
    !s t t'. t IN fagt_B_13 SIG (apo_X B C) s /\
             t' IN fagt_B_13 SIG (apo_X B C) s /\ enc t = enc t' ==> t = t'
End

(* aux for A.19-c2: the pushout object, terms over B + C modulo apo_eq *)
Definition apo_alg_def:
  apo_alg SIG A B C f g enc =
    <| carrier := \s. IMAGE (apo_cl SIG A B C f g enc s) (fagt_B_13 SIG (apo_X B C) s) ;
       opfn := \op args.
         if ?w s. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
                  !i. i < LENGTH w ==>
                      EL i args IN IMAGE (apo_cl SIG A B C f g enc (EL i w))
                                         (fagt_B_13 SIG (apo_X B C) (EL i w))
         then apo_cl SIG A B C f g enc (SND (@p. op IN SIG.ops p))
                (apo_mk (SND (@p. op IN SIG.ops p)) op
                   (GENLIST (\i. apo_dec SIG A B C f g enc
                                   (EL i (FST (@p. op IN SIG.ops p))) (EL i args))
                            (LENGTH args)))
         else ARB |>
End

(* aux for A.19-c2: g' : B -> D *)
Definition apo_inl_def:
  apo_inl SIG A B C f g enc =
    \s b. if b IN B.carrier s
          then apo_cl SIG A B C f g enc s (TVar s (INL b)) else ARB
End

(* aux for A.19-c2: f' : C -> D *)
Definition apo_inr_def:
  apo_inr SIG A B C f g enc =
    \s c. if c IN C.carrier s
          then apo_cl SIG A B C f g enc s (TVar s (INR c)) else ARB
End

(* aux for A.19-c2: the mediating morphism D -> Y *)
Definition apo_med_def:
  apo_med SIG A B C f g enc (Y : ('a,'o,'s) alg) h k =
    \s y. if y IN (apo_alg SIG A B C f g enc).carrier s
          then ext_asg Y (apo_asg h k) (apo_dec SIG A B C f g enc s y) else ARB
End

(* aux for A.19-c2: a code of terms into 'a *)
Definition apo_code_def:
  (apo_code (i2 : 'a + 'a -> 'a) (l : 'a list -> 'a) (io : 'o -> 'a)
            (TVar (s : 's) v) = i2 (INL (i2 v))) /\
  (apo_code i2 l io (TConst s op) = i2 (INR (l [io op]))) /\
  (apo_code i2 l io (TOp s op args) =
     i2 (INR (l (io op :: MAP (apo_code i2 l io) args))))
End

(* aux for A.19-c2 *)
Theorem fagt_A_19_c2_aux_eq_refl:
  apo_eq SIG A B C f g t t
Proof
  rw[apo_eq_def]
QED

(* aux for A.19-c2 *)
Theorem fagt_A_19_c2_aux_eq_sym:
  apo_eq SIG A B C f g t t' ==> apo_eq SIG A B C f g t' t
Proof
  rw[apo_eq_def] >> metis_tac[]
QED

(* aux for A.19-c2 *)
Theorem fagt_A_19_c2_aux_eq_trans:
  apo_eq SIG A B C f g t t' /\ apo_eq SIG A B C f g t' t'' ==>
  apo_eq SIG A B C f g t t''
Proof
  rw[apo_eq_def] >> metis_tac[]
QED

(* aux for A.19-c2: evaluation of an operation term *)
Theorem fagt_A_19_c2_aux_ev_mk:
  ext_asg Y a (apo_mk s op ts) = Y.opfn op (MAP (ext_asg Y a) ts)
Proof
  rw[apo_mk_def, fagt_B_14_def]
QED

(* aux for A.19-c2: apo_eq is a congruence *)
Theorem fagt_A_19_c2_aux_eq_mk:
  LENGTH ts = LENGTH ts' /\
  (!i. i < LENGTH ts ==> apo_eq SIG A B C f g (EL i ts) (EL i ts')) ==>
  apo_eq SIG A B C f g (apo_mk s op ts) (apo_mk s op ts')
Proof
  rw[apo_eq_def, fagt_A_19_c2_aux_ev_mk] >> AP_TERM_TAC >>
  irule LIST_EQ >> rw[EL_MAP]
QED

(* aux for A.19-c2: the chosen representative *)
Theorem fagt_A_19_c2_aux_rep:
  t IN fagt_B_13 SIG (apo_X B C) s ==>
  ?r. r IN fagt_B_13 SIG (apo_X B C) s /\ apo_eq SIG A B C f g t r /\
      apo_cl SIG A B C f g enc s t = enc r
Proof
  rw[apo_cl_def] >> SELECT_ELIM_TAC >> rw[] >>
  metis_tac[fagt_A_19_c2_aux_eq_refl]
QED

(* aux for A.19-c2: equal codes are exactly apo_eq classes *)
Theorem fagt_A_19_c2_aux_cl_eq:
  apo_inj SIG B C enc /\
  t IN fagt_B_13 SIG (apo_X B C) s /\ t' IN fagt_B_13 SIG (apo_X B C) s ==>
  (apo_cl SIG A B C f g enc s t = apo_cl SIG A B C f g enc s t' <=>
   apo_eq SIG A B C f g t t')
Proof
  rw[EQ_IMP_THM]
  >- (`?r. r IN fagt_B_13 SIG (apo_X B C) s /\ apo_eq SIG A B C f g t r /\
          apo_cl SIG A B C f g enc s t = enc r` by (MATCH_MP_TAC fagt_A_19_c2_aux_rep >> simp[]) >>
      `?r'. r' IN fagt_B_13 SIG (apo_X B C) s /\ apo_eq SIG A B C f g t' r' /\
          apo_cl SIG A B C f g enc s t' = enc r'` by (MATCH_MP_TAC fagt_A_19_c2_aux_rep >> simp[]) >>
      `r = r'` by (fs[apo_inj_def] >> metis_tac[]) >>
      metis_tac[fagt_A_19_c2_aux_eq_sym, fagt_A_19_c2_aux_eq_trans])
  >> rw[apo_cl_def] >> AP_TERM_TAC >> AP_TERM_TAC >> rw[FUN_EQ_THM] >>
  metis_tac[fagt_A_19_c2_aux_eq_sym, fagt_A_19_c2_aux_eq_trans]
QED

(* aux for A.19-c2: a code has a term in its class *)
Theorem fagt_A_19_c2_aux_cl_dec:
  y IN IMAGE (apo_cl SIG A B C f g enc s) (fagt_B_13 SIG (apo_X B C) s) ==>
  apo_dec SIG A B C f g enc s y IN fagt_B_13 SIG (apo_X B C) s /\
  apo_cl SIG A B C f g enc s (apo_dec SIG A B C f g enc s y) = y
Proof
  rw[apo_dec_def] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for A.19-c2 *)
Theorem fagt_A_19_c2_aux_dec_cl:
  apo_inj SIG B C enc /\ t IN fagt_B_13 SIG (apo_X B C) s ==>
  apo_dec SIG A B C f g enc s (apo_cl SIG A B C f g enc s t) IN
    fagt_B_13 SIG (apo_X B C) s /\
  apo_eq SIG A B C f g (apo_dec SIG A B C f g enc s (apo_cl SIG A B C f g enc s t)) t
Proof
  strip_tac >>
  `apo_cl SIG A B C f g enc s t IN
     IMAGE (apo_cl SIG A B C f g enc s) (fagt_B_13 SIG (apo_X B C) s)` by
    (simp[] >> metis_tac[]) >>
  drule fagt_A_19_c2_aux_cl_dec >> metis_tac[fagt_A_19_c2_aux_cl_eq]
QED

(* aux for A.19-c2: an operation applied to terms is a term *)
Theorem fagt_A_19_c2_aux_mk_in:
  wf_sig SIG /\ op IN SIG.ops (w,s) /\ LENGTH ts = LENGTH w /\
  (!i. i < LENGTH w ==> EL i ts IN fagt_B_13 SIG X (EL i w)) ==>
  apo_mk s op ts IN fagt_B_13 SIG X s
Proof
  strip_tac >>
  `(term_alg SIG X).opfn op ts = apo_mk s op ts` by
    (simp[apo_mk_def] >> irule fagt_B_16_aux_opfn >> metis_tac[]) >>
  `is_alg SIG (term_alg SIG X)` by metis_tac[fagt_B_16_aux_alg] >>
  fs[fagt_B_7_def, fagt_B_16_aux_car] >> metis_tac[]
QED

(* aux for A.19-c2: the profile of an operation *)
Theorem fagt_A_19_c2_aux_prof:
  wf_sig SIG /\ op IN SIG.ops (w,s) ==> (@p. op IN SIG.ops p) = (w,s)
Proof
  strip_tac >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  Cases >> metis_tac[fagt_B_16_aux_prof]
QED

(* aux for A.19-c2: the class map commutes with the operations *)
Theorem fagt_A_19_c2_aux_cl_op:
  wf_sig SIG /\ apo_inj SIG B C enc /\ op IN SIG.ops (w,s) /\
  LENGTH ts = LENGTH w /\
  (!i. i < LENGTH w ==> EL i ts IN fagt_B_13 SIG (apo_X B C) (EL i w)) ==>
  (apo_alg SIG A B C f g enc).opfn op
     (GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)) =
  apo_cl SIG A B C f g enc s (apo_mk s op ts)
Proof
  strip_tac >> drule_all fagt_A_19_c2_aux_prof >> strip_tac >>
  `?w' s'. op IN SIG.ops (w',s') /\
     LENGTH (GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)) = LENGTH w' /\
     !i. i < LENGTH w' ==>
       EL i (GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)) IN
       IMAGE (apo_cl SIG A B C f g enc (EL i w')) (fagt_B_13 SIG (apo_X B C) (EL i w'))` by
    (qexistsl_tac [`w`,`s`] >> simp[EL_GENLIST] >> metis_tac[]) >>
  REWRITE_TAC [apo_alg_def] >> simp_tac (srw_ss()) [] >>
  IF_CASES_TAC >- (pop_assum kall_tac >> ASM_REWRITE_TAC [] >>
  `!i. i < LENGTH w ==>
     apo_dec SIG A B C f g enc (EL i w) (apo_cl SIG A B C f g enc (EL i w) (EL i ts)) IN
       fagt_B_13 SIG (apo_X B C) (EL i w) /\
     apo_eq SIG A B C f g
       (apo_dec SIG A B C f g enc (EL i w) (apo_cl SIG A B C f g enc (EL i w) (EL i ts)))
       (EL i ts)` by metis_tac[fagt_A_19_c2_aux_dec_cl] >>
  qmatch_goalsub_abbrev_tac `apo_mk s op ds` >>
  `LENGTH ds = LENGTH w /\ !i. i < LENGTH w ==>
     EL i ds = apo_dec SIG A B C f g enc (EL i w) (apo_cl SIG A B C f g enc (EL i w) (EL i ts))` by
    simp[Abbr `ds`, EL_GENLIST] >>
  `apo_mk s op ds IN fagt_B_13 SIG (apo_X B C) s /\
   apo_mk s op ts IN fagt_B_13 SIG (apo_X B C) s` by
    (conj_tac >> irule fagt_A_19_c2_aux_mk_in >> metis_tac[]) >>
  `apo_cl SIG A B C f g enc s (apo_mk s op ds) = apo_cl SIG A B C f g enc s (apo_mk s op ts) <=>
   apo_eq SIG A B C f g (apo_mk s op ds) (apo_mk s op ts)` by
    (MATCH_MP_TAC fagt_A_19_c2_aux_cl_eq >> ASM_REWRITE_TAC []) >>
  pop_assum SUBST1_TAC >>
  irule fagt_A_19_c2_aux_eq_mk >> metis_tac[]) >>
  fs[IN_IMAGE] >> metis_tac[]
QED

(* aux for A.19-c2 *)
Theorem fagt_A_19_c2_aux_X_in:
  x IN apo_X B C s <=>
  (?b. x = INL b /\ b IN B.carrier s) \/ (?c. x = INR c /\ c IN C.carrier s)
Proof
  rw[apo_X_def] >> metis_tac[]
QED

(* aux for A.19-c2: arguments in the quotient carriers are classes of terms *)
Theorem fagt_A_19_c2_aux_args:
  LENGTH args = LENGTH w /\
  (!i. i < LENGTH w ==>
       EL i args IN IMAGE (apo_cl SIG A B C f g enc (EL i w))
                          (fagt_B_13 SIG (apo_X B C) (EL i w))) ==>
  ?ts. LENGTH ts = LENGTH w /\
       (!i. i < LENGTH w ==> EL i ts IN fagt_B_13 SIG (apo_X B C) (EL i w)) /\
       args = GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)
Proof
  strip_tac >>
  qexists_tac `GENLIST (\i. apo_dec SIG A B C f g enc (EL i w) (EL i args)) (LENGTH w)` >>
  simp[EL_GENLIST] >> conj_tac
  >- metis_tac[fagt_A_19_c2_aux_cl_dec]
  >> irule LIST_EQ >> simp[EL_GENLIST] >> metis_tac[fagt_A_19_c2_aux_cl_dec]
QED

(* aux for A.19-c2: evaluation lands in the carrier *)
Theorem fagt_A_19_c2_aux_ext_in:
  is_hom SIG B Y u /\ is_hom SIG C Y v /\ t IN fagt_B_13 SIG (apo_X B C) s ==>
  ext_asg Y (apo_asg u v) t IN Y.carrier s
Proof
  strip_tac >> fs[fagt_B_13_def] >> rpt BasicProvers.VAR_EQ_TAC >>
  irule fagt_B_16_aux_ext_in >> qexistsl_tac [`SIG`,`apo_X B C`] >>
  fs[fagt_B_8_def, fagt_A_19_c2_aux_X_in] >> rw[apo_asg_def] >> rw[]
QED

(* aux for A.19-c2: the mediating morphism on a class *)
Theorem fagt_A_19_c2_aux_med_cl:
  apo_inj SIG B C enc /\ is_hom SIG (B : ('a,'o,'s) alg) (Y : ('a,'o,'s) alg) h /\ is_hom SIG C Y k /\
  (!s a. a IN A.carrier s ==> h s (f s a) = k s (g s a)) /\
  t IN fagt_B_13 SIG (apo_X B (C : ('a,'o,'s) alg)) s ==>
  apo_med SIG A B C f g enc Y h k s (apo_cl SIG A B C f g enc s t) =
  ext_asg Y (apo_asg h k) t
Proof
  strip_tac >>
  `apo_cl SIG A B C f g enc s t IN (apo_alg SIG A B C f g enc).carrier s` by
    (simp[apo_alg_def] >> metis_tac[]) >>
  simp[apo_med_def] >>
  drule_all fagt_A_19_c2_aux_dec_cl >>
  disch_then (qspecl_then [`g`,`f`,`A`] strip_assume_tac) >>
  fs[apo_eq_def]
QED

(* aux for A.19-c2: the quotient is an algebra *)
Theorem fagt_A_19_c2_aux_alg:
  wf_sig SIG /\ apo_inj SIG B C enc ==> is_alg SIG (apo_alg SIG A B C f g enc)
Proof
  strip_tac >> simp[fagt_B_7_def] >> rpt conj_tac
  >- (rw[apo_alg_def, EXTENSION, fagt_B_13_def] >>
      CCONTR_TAC >> fs[] >> metis_tac[fagt_B_16_aux_sort])
  >- (rpt strip_tac >>
      `!i. i < LENGTH w ==>
         EL i args IN IMAGE (apo_cl SIG A B C f g enc (EL i w))
                            (fagt_B_13 SIG (apo_X B C) (EL i w))` by
        fs[apo_alg_def] >>
      `?ts. LENGTH ts = LENGTH w /\
         (!i. i < LENGTH w ==> EL i ts IN fagt_B_13 SIG (apo_X B C) (EL i w)) /\
         args = GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)` by
        (MATCH_MP_TAC fagt_A_19_c2_aux_args >> ASM_REWRITE_TAC []) >>
      pop_assum SUBST1_TAC >>
      `(apo_alg SIG A B C f g enc).opfn op
         (GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)) =
       apo_cl SIG A B C f g enc s (apo_mk s op ts)` by
        (MATCH_MP_TAC fagt_A_19_c2_aux_cl_op >> ASM_REWRITE_TAC []) >>
      pop_assum SUBST1_TAC >>
      simp[apo_alg_def] >> qexists_tac `apo_mk s op ts` >> simp[] >>
      irule fagt_A_19_c2_aux_mk_in >> metis_tac[])
  >> rw[apo_alg_def] >> metis_tac[]
QED

(* aux for A.19-c2: carriers lie over declared sorts *)
Theorem fagt_A_19_c2_aux_sort_in:
  is_alg SIG B /\ x IN B.carrier s ==> s IN SIG.sorts
Proof
  rw[fagt_B_7_def] >> metis_tac[NOT_IN_EMPTY]
QED

(* aux for A.19-c2: a variable is a term *)
Theorem fagt_A_19_c2_aux_var_in:
  s IN SIG.sorts /\ x IN apo_X B C s ==> TVar s x IN fagt_B_13 SIG (apo_X B C) s
Proof
  rw[fagt_B_13_def, wf_term_def, term_sort_def]
QED

(* aux for A.19-c2: evaluation of a list of variables *)
Theorem fagt_A_19_c2_aux_map_var:
  MAP (ext_asg Y a) (GENLIST (\i. TVar (EL i w) (j (EL i args))) n) =
  GENLIST (\i. a (EL i w) (j (EL i args))) n
Proof
  irule LIST_EQ >> simp[EL_MAP, EL_GENLIST, fagt_B_14_def]
QED

(* aux for A.19-c2: g' : B -> D is a homomorphism *)
Theorem fagt_A_19_c2_aux_inl_hom:
  wf_sig (SIG : ('o,'s) alg_sig) /\ apo_inj SIG (B : ('a,'o,'s) alg) C enc /\ is_alg SIG B ==>
  is_hom SIG B (apo_alg SIG A B C f g enc) (apo_inl SIG A B C f g enc)
Proof
  strip_tac >> simp[fagt_B_8_def, fagt_A_19_c2_aux_alg] >> rpt conj_tac
  >- (rw[apo_inl_def, apo_alg_def] >> qexists_tac `TVar s (INL x)` >> simp[] >>
      irule fagt_A_19_c2_aux_var_in >> simp[fagt_A_19_c2_aux_X_in] >>
      metis_tac[fagt_A_19_c2_aux_sort_in])
  >- rw[apo_inl_def]
  >> rpt strip_tac >>
  `B.opfn op args IN B.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
  `!i. i < LENGTH w ==> EL i w IN SIG.sorts` by metis_tac[fagt_A_19_c2_aux_sort_in] >>
  `s IN SIG.sorts` by metis_tac[fagt_A_19_c2_aux_sort_in] >>
  qabbrev_tac `ts = GENLIST (\i. TVar (EL i w) (INL (EL i args) : 'a + 'a) : ('o,'s,'a + 'a) sigma_term) (LENGTH w)` >>
  `LENGTH ts = LENGTH w /\
   !i. i < LENGTH w ==> EL i ts IN fagt_B_13 SIG (apo_X B C) (EL i w)` by
    (simp[Abbr `ts`, EL_GENLIST] >> rpt strip_tac >>
     irule fagt_A_19_c2_aux_var_in >> simp[fagt_A_19_c2_aux_X_in]) >>
  `GENLIST (\i. apo_inl SIG A B C f g enc (EL i w) (EL i args)) (LENGTH w) =
   GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)` by
    (irule LIST_EQ >> simp[EL_GENLIST, Abbr `ts`, apo_inl_def]) >>
  pop_assum SUBST1_TAC >>
  `(apo_alg SIG A B C f g enc).opfn op
     (GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)) =
   apo_cl SIG A B C f g enc s (apo_mk s op ts)` by
    (MATCH_MP_TAC fagt_A_19_c2_aux_cl_op >> ASM_REWRITE_TAC []) >>
  pop_assum SUBST1_TAC >> simp[apo_inl_def] >>
  `TVar s (INL (B.opfn op args)) IN fagt_B_13 SIG (apo_X B C) s` by
    (irule fagt_A_19_c2_aux_var_in >> simp[fagt_A_19_c2_aux_X_in]) >>
  `apo_mk s op ts IN fagt_B_13 SIG (apo_X B C) s` by
    (irule fagt_A_19_c2_aux_mk_in >> metis_tac[]) >>
  `apo_cl SIG A B C f g enc s (TVar s (INL (B.opfn op args))) =
   apo_cl SIG A B C f g enc s (apo_mk s op ts) <=>
   apo_eq SIG A B C f g (TVar s (INL (B.opfn op args))) (apo_mk s op ts)` by
    (MATCH_MP_TAC fagt_A_19_c2_aux_cl_eq >> ASM_REWRITE_TAC []) >>
  pop_assum SUBST1_TAC >>
  rw[apo_eq_def, fagt_A_19_c2_aux_ev_mk, Abbr `ts`, fagt_A_19_c2_aux_map_var] >>
  simp[fagt_B_14_def, apo_asg_def] >>
  `GENLIST (\i. apo_asg u v (EL i w) (INL (EL i args))) (LENGTH w) =
   GENLIST (\i. u (EL i w) (EL i args)) (LENGTH w)` by
    (irule LIST_EQ >> simp[EL_GENLIST, apo_asg_def]) >>
  pop_assum SUBST1_TAC >> fs[fagt_B_8_def]
QED

(* aux for A.19-c2: f' : C -> D is a homomorphism *)
Theorem fagt_A_19_c2_aux_inr_hom:
  wf_sig (SIG : ('o,'s) alg_sig) /\ apo_inj SIG B (C : ('a,'o,'s) alg) enc /\ is_alg SIG C ==>
  is_hom SIG C (apo_alg SIG A B C f g enc) (apo_inr SIG A B C f g enc)
Proof
  strip_tac >> simp[fagt_B_8_def, fagt_A_19_c2_aux_alg] >> rpt conj_tac
  >- (rw[apo_inr_def, apo_alg_def] >> qexists_tac `TVar s (INR x)` >> simp[] >>
      irule fagt_A_19_c2_aux_var_in >> simp[fagt_A_19_c2_aux_X_in] >>
      metis_tac[fagt_A_19_c2_aux_sort_in])
  >- rw[apo_inr_def]
  >> rpt strip_tac >>
  `C.opfn op args IN C.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
  `!i. i < LENGTH w ==> EL i w IN SIG.sorts` by metis_tac[fagt_A_19_c2_aux_sort_in] >>
  `s IN SIG.sorts` by metis_tac[fagt_A_19_c2_aux_sort_in] >>
  qabbrev_tac `ts = GENLIST (\i. TVar (EL i w) (INR (EL i args) : 'a + 'a) : ('o,'s,'a + 'a) sigma_term) (LENGTH w)` >>
  `LENGTH ts = LENGTH w /\
   !i. i < LENGTH w ==> EL i ts IN fagt_B_13 SIG (apo_X B C) (EL i w)` by
    (simp[Abbr `ts`, EL_GENLIST] >> rpt strip_tac >>
     irule fagt_A_19_c2_aux_var_in >> simp[fagt_A_19_c2_aux_X_in]) >>
  `GENLIST (\i. apo_inr SIG A B C f g enc (EL i w) (EL i args)) (LENGTH w) =
   GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)` by
    (irule LIST_EQ >> simp[EL_GENLIST, Abbr `ts`, apo_inr_def]) >>
  pop_assum SUBST1_TAC >>
  `(apo_alg SIG A B C f g enc).opfn op
     (GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)) =
   apo_cl SIG A B C f g enc s (apo_mk s op ts)` by
    (MATCH_MP_TAC fagt_A_19_c2_aux_cl_op >> ASM_REWRITE_TAC []) >>
  pop_assum SUBST1_TAC >> simp[apo_inr_def] >>
  `TVar s (INR (C.opfn op args)) IN fagt_B_13 SIG (apo_X B C) s` by
    (irule fagt_A_19_c2_aux_var_in >> simp[fagt_A_19_c2_aux_X_in]) >>
  `apo_mk s op ts IN fagt_B_13 SIG (apo_X B C) s` by
    (irule fagt_A_19_c2_aux_mk_in >> metis_tac[]) >>
  `apo_cl SIG A B C f g enc s (TVar s (INR (C.opfn op args))) =
   apo_cl SIG A B C f g enc s (apo_mk s op ts) <=>
   apo_eq SIG A B C f g (TVar s (INR (C.opfn op args))) (apo_mk s op ts)` by
    (MATCH_MP_TAC fagt_A_19_c2_aux_cl_eq >> ASM_REWRITE_TAC []) >>
  pop_assum SUBST1_TAC >>
  rw[apo_eq_def, fagt_A_19_c2_aux_ev_mk, Abbr `ts`, fagt_A_19_c2_aux_map_var] >>
  simp[fagt_B_14_def, apo_asg_def] >>
  `GENLIST (\i. apo_asg u v (EL i w) (INR (EL i args))) (LENGTH w) =
   GENLIST (\i. v (EL i w) (EL i args)) (LENGTH w)` by
    (irule LIST_EQ >> simp[EL_GENLIST, apo_asg_def]) >>
  pop_assum SUBST1_TAC >> fs[fagt_B_8_def]
QED

(* aux for A.19-c2: the square commutes *)
Theorem fagt_A_19_c2_aux_comm:
  apo_inj SIG B C enc /\ is_hom SIG A B f /\ is_hom SIG A C g /\
  s IN SIG.sorts /\ a IN A.carrier s ==>
  apo_inr SIG A B C f g enc s (g s a) = apo_inl SIG A B C f g enc s (f s a)
Proof
  strip_tac >>
  `f s a IN B.carrier s /\ g s a IN C.carrier s` by fs[fagt_B_8_def] >>
  simp[apo_inl_def, apo_inr_def] >>
  `TVar s (INR (g s a)) IN fagt_B_13 SIG (apo_X B C) s /\
   TVar s (INL (f s a)) IN fagt_B_13 SIG (apo_X B C) s` by
    (conj_tac >> irule fagt_A_19_c2_aux_var_in >> simp[fagt_A_19_c2_aux_X_in]) >>
  `apo_cl SIG A B C f g enc s (TVar s (INR (g s a))) =
   apo_cl SIG A B C f g enc s (TVar s (INL (f s a))) <=>
   apo_eq SIG A B C f g (TVar s (INR (g s a))) (TVar s (INL (f s a)))` by
    (MATCH_MP_TAC fagt_A_19_c2_aux_cl_eq >> ASM_REWRITE_TAC []) >>
  pop_assum SUBST1_TAC >>
  rw[apo_eq_def, fagt_B_14_def, apo_asg_def]
QED

(* aux for A.19-c2: the class of a term lies in the carrier *)
Theorem fagt_A_19_c2_aux_cl_in:
  t IN fagt_B_13 SIG (apo_X B C) s ==>
  apo_cl SIG A B C f g enc s t IN (apo_alg SIG A B C f g enc).carrier s
Proof
  rw[apo_alg_def] >> metis_tac[]
QED

(* aux for A.19-c2: the mediating morphism is a homomorphism *)
Theorem fagt_A_19_c2_aux_med_hom:
  wf_sig SIG /\ apo_inj SIG B C enc /\
  is_hom SIG (B : ('a,'o,'s) alg) (Y : ('a,'o,'s) alg) h /\ is_hom SIG C Y k /\
  (!s a. a IN A.carrier s ==> h s (f s a) = k s (g s a)) ==>
  is_hom SIG (apo_alg SIG A B C f g enc) Y (apo_med SIG A B C f g enc Y h k)
Proof
  strip_tac >> simp[fagt_B_8_def, fagt_A_19_c2_aux_alg] >>
  `is_alg SIG Y` by fs[fagt_B_8_def] >> simp[] >> rpt conj_tac
  >- (rpt strip_tac >>
      `?t. t IN fagt_B_13 SIG (apo_X B C) s /\ x = apo_cl SIG A B C f g enc s t` by
        (fs[apo_alg_def] >> metis_tac[]) >>
      `apo_med SIG A B C f g enc Y h k s x = ext_asg Y (apo_asg h k) t` by
        (BasicProvers.VAR_EQ_TAC >> MATCH_MP_TAC fagt_A_19_c2_aux_med_cl >>
         ASM_REWRITE_TAC []) >>
      pop_assum SUBST1_TAC >> metis_tac[fagt_A_19_c2_aux_ext_in])
  >- rw[apo_med_def]
  >> rpt strip_tac >>
  `!i. i < LENGTH w ==>
     EL i args IN IMAGE (apo_cl SIG A B C f g enc (EL i w))
                        (fagt_B_13 SIG (apo_X B C) (EL i w))` by
    fs[apo_alg_def] >>
  `?ts. LENGTH ts = LENGTH w /\
     (!i. i < LENGTH w ==> EL i ts IN fagt_B_13 SIG (apo_X B C) (EL i w)) /\
     args = GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)` by
    (MATCH_MP_TAC fagt_A_19_c2_aux_args >> ASM_REWRITE_TAC []) >>
  pop_assum SUBST1_TAC >>
  `(apo_alg SIG A B C f g enc).opfn op
     (GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i ts)) (LENGTH w)) =
   apo_cl SIG A B C f g enc s (apo_mk s op ts)` by
    (MATCH_MP_TAC fagt_A_19_c2_aux_cl_op >> ASM_REWRITE_TAC []) >>
  pop_assum SUBST1_TAC >>
  `apo_mk s op ts IN fagt_B_13 SIG (apo_X B C) s` by
    (irule fagt_A_19_c2_aux_mk_in >> metis_tac[]) >>
  `apo_med SIG A B C f g enc Y h k s (apo_cl SIG A B C f g enc s (apo_mk s op ts)) =
   ext_asg Y (apo_asg h k) (apo_mk s op ts)` by
    (MATCH_MP_TAC fagt_A_19_c2_aux_med_cl >> ASM_REWRITE_TAC []) >>
  pop_assum SUBST1_TAC >> simp[fagt_A_19_c2_aux_ev_mk] >>
  AP_TERM_TAC >> irule LIST_EQ >> simp[EL_GENLIST, EL_MAP] >> rpt strip_tac >>
  CONV_TAC SYM_CONV >> MATCH_MP_TAC fagt_A_19_c2_aux_med_cl >> metis_tac[]
QED

(* aux for A.19-c2: the mediating morphism after g' *)
Theorem fagt_A_19_c2_aux_med_inl:
  apo_inj SIG B C enc /\ is_alg SIG B /\
  is_hom SIG (B : ('a,'o,'s) alg) (Y : ('a,'o,'s) alg) h /\ is_hom SIG C Y k /\
  (!s a. a IN A.carrier s ==> h s (f s a) = k s (g s a)) ==>
  (\s x. if x IN B.carrier s
         then apo_med SIG A B C f g enc Y h k s (apo_inl SIG A B C f g enc s x)
         else ARB) = h
Proof
  strip_tac >> simp[FUN_EQ_THM] >> qx_genl_tac [`s`,`x`] >> rw[]
  >- (simp[apo_inl_def] >>
      `TVar s (INL x : 'a + 'a) IN fagt_B_13 SIG (apo_X B C) s` by
        (irule fagt_A_19_c2_aux_var_in >> simp[fagt_A_19_c2_aux_X_in] >>
         metis_tac[fagt_A_19_c2_aux_sort_in]) >>
      `apo_med SIG A B C f g enc Y h k s (apo_cl SIG A B C f g enc s (TVar s (INL x))) =
       ext_asg Y (apo_asg h k) (TVar s (INL x))` by
        (MATCH_MP_TAC fagt_A_19_c2_aux_med_cl >> ASM_REWRITE_TAC []) >>
      simp[fagt_B_14_def, apo_asg_def])
  >> fs[fagt_B_8_def]
QED

(* aux for A.19-c2: the mediating morphism after f' *)
Theorem fagt_A_19_c2_aux_med_inr:
  apo_inj SIG B C enc /\ is_alg SIG C /\
  is_hom SIG (B : ('a,'o,'s) alg) (Y : ('a,'o,'s) alg) h /\ is_hom SIG C Y k /\
  (!s a. a IN A.carrier s ==> h s (f s a) = k s (g s a)) ==>
  (\s x. if x IN C.carrier s
         then apo_med SIG A B C f g enc Y h k s (apo_inr SIG A B C f g enc s x)
         else ARB) = k
Proof
  strip_tac >> simp[FUN_EQ_THM] >> qx_genl_tac [`s`,`x`] >> rw[]
  >- (simp[apo_inr_def] >>
      `TVar s (INR x : 'a + 'a) IN fagt_B_13 SIG (apo_X B C) s` by
        (irule fagt_A_19_c2_aux_var_in >> simp[fagt_A_19_c2_aux_X_in] >>
         metis_tac[fagt_A_19_c2_aux_sort_in]) >>
      `apo_med SIG A B C f g enc Y h k s (apo_cl SIG A B C f g enc s (TVar s (INR x))) =
       ext_asg Y (apo_asg h k) (TVar s (INR x))` by
        (MATCH_MP_TAC fagt_A_19_c2_aux_med_cl >> ASM_REWRITE_TAC []) >>
      simp[fagt_B_14_def, apo_asg_def])
  >> fs[fagt_B_8_def]
QED

(* aux for A.19-c2: a homomorphism out of D is fixed by its values on classes of terms *)
Theorem fagt_A_19_c2_aux_uniq_term:
  wf_sig SIG /\ apo_inj SIG B C enc /\
  is_hom SIG (apo_alg SIG A (B : ('a,'o,'s) alg) C f g enc) (Y : ('a,'o,'s) alg) m /\
  (!s b. b IN B.carrier s ==> m s (apo_inl SIG A B C f g enc s b) = h s b) /\
  (!s c. c IN C.carrier s ==> m s (apo_inr SIG A B C f g enc s c) = k s c) ==>
  !t. wf_term SIG (apo_X B C) t ==>
      m (term_sort t) (apo_cl SIG A B C f g enc (term_sort t) t) =
      ext_asg Y (apo_asg h k) t
Proof
  strip_tac >> ho_match_mp_tac sigma_term_induction >>
  rw[wf_term_def, term_sort_def, fagt_B_14_def]
  >- (fs[fagt_A_19_c2_aux_X_in] >> rw[apo_asg_def] >>
      fs[apo_inl_def, apo_inr_def] >> metis_tac[])
  >- (rename1 `o' IN SIG.ops ([],s)` >>
      `(apo_alg SIG A B C f g enc).opfn o'
         (GENLIST (\i. apo_cl SIG A B C f g enc (EL i []) (EL i [])) (LENGTH ([] : 's list))) =
       apo_cl SIG A B C f g enc s (apo_mk s o' [])` by
        (MATCH_MP_TAC fagt_A_19_c2_aux_cl_op >> simp[]) >>
      fs[apo_mk_def] >> pop_assum (SUBST1_TAC o SYM) >>
      qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
      first_x_assum (qspecl_then [`[]`,`s`,`o'`,`[]`] mp_tac) >> simp[])
  >> rename1 `o' IN SIG.ops (w,s)` >>
  `!i. i < LENGTH w ==> EL i l IN fagt_B_13 SIG (apo_X B C) (EL i w)` by
       (rw[fagt_B_13_def] >> fs[EVERY_EL] >> metis_tac[]) >>
  `(apo_alg SIG A B C f g enc).opfn o'
     (GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i l)) (LENGTH w)) =
   apo_cl SIG A B C f g enc s (TOp s o' l)` by
    (`TOp s o' l = apo_mk s o' l` by simp[apo_mk_def] >> pop_assum SUBST1_TAC >>
     MATCH_MP_TAC fagt_A_19_c2_aux_cl_op >> simp[]) >>
  pop_assum (SUBST1_TAC o SYM) >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  first_x_assum (qspecl_then [`w`,`s`,`o'`,
     `GENLIST (\i. apo_cl SIG A B C f g enc (EL i w) (EL i l)) (LENGTH w)`] mp_tac) >>
  impl_tac >- (simp[EL_GENLIST] >> metis_tac[fagt_A_19_c2_aux_cl_in]) >>
  disch_then SUBST1_TAC >> AP_TERM_TAC >>
  irule LIST_EQ >> simp[EL_GENLIST, EL_MAP] >> rpt strip_tac >>
  `wf_term SIG (apo_X B C) (EL x l) /\ term_sort (EL x l) = EL x w` by
    fs[EVERY_EL] >>
  first_x_assum (qspec_then `EL x l` mp_tac) >>
  impl_tac >- (simp[MEM_EL] >> metis_tac[]) >> simp[]
QED

(* aux for A.19-c2: the mediating morphism is unique *)
Theorem fagt_A_19_c2_aux_uniq:
  wf_sig SIG /\ apo_inj SIG B C enc /\ is_alg SIG B /\ is_alg SIG C /\
  is_hom SIG (B : ('a,'o,'s) alg) (Y : ('a,'o,'s) alg) h /\ is_hom SIG C Y k /\
  (!s a. a IN A.carrier s ==> h s (f s a) = k s (g s a)) /\
  is_hom SIG (apo_alg SIG A B C f g enc) Y m /\
  (\s x. if x IN B.carrier s then m s (apo_inl SIG A B C f g enc s x) else ARB) = h /\
  (\s x. if x IN C.carrier s then m s (apo_inr SIG A B C f g enc s x) else ARB) = k ==>
  m = apo_med SIG A B C f g enc Y h k
Proof
  strip_tac >>
  `(!s b. b IN B.carrier s ==> m s (apo_inl SIG A B C f g enc s b) = h s b) /\
   (!s c. c IN C.carrier s ==> m s (apo_inr SIG A B C f g enc s c) = k s c)` by
    (rpt BasicProvers.VAR_EQ_TAC >> simp[]) >>
  `!t. wf_term SIG (apo_X B C) t ==>
      m (term_sort t) (apo_cl SIG A B C f g enc (term_sort t) t) =
      ext_asg Y (apo_asg h k) t` by
    (MATCH_MP_TAC fagt_A_19_c2_aux_uniq_term >> ASM_REWRITE_TAC []) >>
  simp[FUN_EQ_THM] >> qx_genl_tac [`s`,`y`] >>
  Cases_on `y IN (apo_alg SIG A B C f g enc).carrier s`
  >- (`?t. t IN fagt_B_13 SIG (apo_X B C) s /\ y = apo_cl SIG A B C f g enc s t` by
        (fs[apo_alg_def] >> metis_tac[]) >>
      BasicProvers.VAR_EQ_TAC >>
      `apo_med SIG A B C f g enc Y h k s (apo_cl SIG A B C f g enc s t) =
       ext_asg Y (apo_asg h k) t` by
        (MATCH_MP_TAC fagt_A_19_c2_aux_med_cl >> ASM_REWRITE_TAC []) >>
      pop_assum SUBST1_TAC >> fs[fagt_B_13_def] >> metis_tac[])
  >> fs[fagt_B_8_def, apo_med_def]
QED

(* aux for A.19-c2: an operation lies in sig_ops *)
Theorem fagt_A_19_c2_aux_in_ops:
  op IN SIG.ops (w,s) ==> op IN sig_ops SIG
Proof
  rw[fagt_B_1_ops_def] >> metis_tac[]
QED

(* aux for A.19-c2: the code is injective on well-formed terms of one sort *)
Theorem fagt_A_19_c2_aux_code_inj:
  wf_sig SIG /\ (!x y. i2 x = i2 y ==> x = y) /\ (!x y. l x = l y ==> x = y) /\
  (!x y. x IN sig_ops SIG /\ y IN sig_ops SIG /\ io x = io y ==> x = y) ==>
  !t. wf_term SIG X t ==>
      !t'. wf_term SIG X t' /\ term_sort t' = term_sort t /\
           apo_code i2 l io t = apo_code i2 l io t' ==> t = t'
Proof
  strip_tac >>
  `(!x y. i2 x = i2 y <=> x = y) /\ (!x y. l x = l y <=> x = y)` by metis_tac[] >>
  ho_match_mp_tac sigma_term_induction >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases >>
      rw[apo_code_def, term_sort_def])
  >- (rpt gen_tac >> strip_tac >> Cases >>
      rw[apo_code_def, term_sort_def, wf_term_def] >>
      fs[wf_term_def] >> res_tac >> fs[] >>
      metis_tac[fagt_A_19_c2_aux_in_ops, sumTheory.INR_11])
  >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> Cases >>
  simp[apo_code_def, term_sort_def] >> strip_tac >> fs[wf_term_def] >>
  rename1 `MAP _ l1 = MAP _ l2` >> rename1 `o1 IN SIG.ops (w,t)` >>
  rename1 `o2 IN SIG.ops (w2,t)` >>
  `o1 = o2` by metis_tac[fagt_A_19_c2_aux_in_ops] >> BasicProvers.VAR_EQ_TAC >>
  `w = w2` by metis_tac[fagt_B_16_aux_prof] >> BasicProvers.VAR_EQ_TAC >>
  simp[] >>
  `LENGTH l1 = LENGTH l2` by metis_tac[LENGTH_MAP] >>
  irule LIST_EQ >> rw[] >>
  `EL x (MAP (apo_code i2 l io) l1) = EL x (MAP (apo_code i2 l io) l2)` by
    metis_tac[] >>
  rfs[EL_MAP] >>
  first_x_assum (qspec_then `EL x l1` mp_tac) >>
  impl_tac >- (simp[MEM_EL] >> metis_tac[]) >>
  disch_then irule >> fs[EVERY_EL] >> metis_tac[]
QED

(* aux for A.19-c2: a code of terms exists *)
Theorem fagt_A_19_c2_aux_enc:
  INFINITE univ(:'a) /\ wf_sig (SIG : ('o,'s) alg_sig) /\
  (?io : 'o -> 'a. !x y. x IN sig_ops SIG /\ y IN sig_ops SIG /\ io x = io y ==> x = y) ==>
  ?enc. apo_inj SIG (B : ('a,'o,'s) alg) C enc
Proof
  strip_tac >> drule fagt_2_17_aux_sum >> strip_tac >>
  `?l : 'a list -> 'a. !x y. l x = l y ==> x = y` by
    (`list univ(:'a) =~ univ(:'a)` by metis_tac[INFINITE_A_list_BIJ_A] >>
     fs[cardeq_def, GSYM UNIV_list, BIJ_DEF, INJ_DEF] >> metis_tac[]) >>
  qexists_tac `apo_code i l io` >> rw[apo_inj_def] >>
  fs[fagt_B_13_def] >>
  qpat_x_assum `wf_sig SIG` (fn wf =>
   qpat_x_assum `!x y. i x = i y ==> _` (fn ii =>
   qpat_x_assum `!x y. l x = l y ==> _` (fn ll =>
   qpat_x_assum `!x y. x IN sig_ops SIG /\ _ ==> _` (fn oo =>
     mp_tac (MATCH_MP (GEN_ALL fagt_A_19_c2_aux_code_inj)
                      (LIST_CONJ [wf, ii, ll, oo])))))) >>
  metis_tac[]
QED

(* aux for A.19-c2: the pushout for a given code *)
Theorem fagt_A_19_c2_aux_po:
  wf_sig SIG /\ apo_inj SIG (B : ('a,'o,'s) alg) C enc /\
  f IN (Alg SIG).hom A B /\ g IN (Alg SIG).hom A C ==>
  is_pushout (Alg SIG) (A,B,C,apo_alg SIG A B C f g enc) (f,g)
    (apo_inr SIG A B C f g enc, apo_inl SIG A B C f g enc)
Proof
  rw[fagt_B_9_def] >>
  `is_alg SIG A /\ is_alg SIG B /\ is_alg SIG C` by fs[fagt_B_8_def] >>
  simp[fagt_2_16_def, fagt_B_9_def, fagt_A_19_c2_aux_alg,
       fagt_A_19_c2_aux_inl_hom, fagt_A_19_c2_aux_inr_hom] >> conj_tac
  >- (simp[FUN_EQ_THM] >> rw[] >> irule fagt_A_19_c2_aux_comm >>
      metis_tac[fagt_A_19_c2_aux_sort_in])
  >> rpt strip_tac >>
  `!s a. a IN A.carrier s ==> h s (f s a) = k s (g s a)` by
    (rpt strip_tac >> qpat_x_assum `(\s x. _) = _` mp_tac >>
     simp[FUN_EQ_THM] >> disch_then (qspecl_then [`s`,`a`] mp_tac) >> simp[]) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `apo_med SIG A B C f g enc X h k` >>
      simp[fagt_A_19_c2_aux_med_hom, fagt_A_19_c2_aux_med_inl,
           fagt_A_19_c2_aux_med_inr])
  >> rpt strip_tac >>
  `x = apo_med SIG A B C f g enc X h k /\ x' = apo_med SIG A B C f g enc X h k`
    suffices_by simp[] >>
  conj_tac >> irule fagt_A_19_c2_aux_uniq >> simp[] >> metis_tac[]
QED

(* hypotheses (ENCODING difference 5): INFINITE univ(:'a) and an injection of sig_ops SIG into 'a; needed, see fagt_A_19_c2_aux_cex *)
(* Claim A.19-c2 p335 l8 | deps: Def A.17, Ex A.3, Def B.9, Fact B.16 | proof: own *)
Theorem fagt_A_19_c2:
  !(SIG : ('o,'s) alg_sig) (A : ('a,'o,'s) alg) B C f g.
    INFINITE univ(:'a) /\
    (?io : 'o -> 'a. !x y. x IN sig_ops SIG /\ y IN sig_ops SIG /\ io x = io y ==> x = y) /\
    wf_sig SIG /\ f IN (Alg SIG).hom A B /\ g IN (Alg SIG).hom A C ==>
    ?D f' g'. is_pushout (Alg SIG) (A,B,C,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  `?enc. apo_inj SIG B C enc` by (irule fagt_A_19_c2_aux_enc >> metis_tac[]) >>
  metis_tac[fagt_A_19_c2_aux_po]
QED
