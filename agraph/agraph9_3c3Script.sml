Theory agraph9_3c3

Ancestors agraph9_1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_15 algB_8 algB_7 algB_1 catA_1 pred_set list

(* aux for 9.3-c3: the variables of a term, as sort-variable pairs *)
Definition tvars_def:
  (tvars (TVar s v) = {(s,v)}) /\
  (tvars (TConst s op) = {}) /\
  (tvars (TOp s op args) = BIGUNION (set (MAP tvars args)))
Termination
  WF_REL_TAC `measure (sigma_term_size (K 0) (K 0) (K 0))` >> rw[] >>
  Induct_on `args` >> rw[] >> fs[definition "sigma_term_size_def"] >> res_tac >> simp[]
End

(* aux for 9.3-c3: the variables of a well-formed term over X lie in X *)
Theorem fagt_9_3_c3_aux_wfvars:
  !SIG X t. wf_term SIG X t ==> !s v. (s,v) IN tvars t ==> v IN X s
Proof
  ho_match_mp_tac wf_term_ind >> rw[tvars_def, wf_term_def] >>
  gvs[MEM_MAP, EVERY_MEM] >> metis_tac[]
QED

(* aux for 9.3-c3: values of K's node attribute edges are values of L's node attribute edges *)
Theorem fagt_9_3_c3_aux_na:
  !SIG Sd zc TG A0 GL tL GK tK GR tR l r e.
    is_typed_attr_production SIG Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r /\
    e IN GK.ENA ==>
    ?e'. e' IN GL.ENA /\ GL.targetNA e' = (FST l).fVD (GK.targetNA e)
Proof
  rw[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >>
  qexists_tac `(FST l).fENA e` >> fs[]
QED

(* aux for 9.3-c3: values of K's edge attribute edges are values of L's edge attribute edges *)
Theorem fagt_9_3_c3_aux_ea:
  !SIG Sd zc TG A0 GL tL GK tK GR tR l r e.
    is_typed_attr_production SIG Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r /\
    e IN GK.EEA ==>
    ?e'. e' IN GL.EEA /\ GL.targetEA e' = (FST l).fVD (GK.targetEA e)
Proof
  rw[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_10_def,
     fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >>
  qexists_tac `(FST l).fEEA e` >> fs[]
QED

(* aux for 9.3-c3: l_D, r_D are identities, so l, r fix the data nodes of K *)
Theorem fagt_9_3_c3_aux_vd:
  !SIG Sd zc TG A0 GL tL GK tK GR tR l r x.
    is_typed_attr_production SIG Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r /\
    x IN GK.VD ==> (FST l).fVD x = x /\ (FST r).fVD x = x
Proof
  rw[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_10_def,
     fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  gvs[IN_BIGUNION, PULL_EXISTS] >> res_tac >> gvs[]
QED

(* aux for 9.3-c3: var(Y), the variables of the terms (read through iX) at the targets of Y's attribute edges *)
Definition avars_def:
  avars SIG X iX G =
    {(s',v) | ?s t. t IN (term_alg SIG X).carrier s /\ (s',v) IN tvars t /\
                    ((?e. e IN G.ENA /\ G.targetNA e = iX s t) \/
                     (?e. e IN G.EEA /\ G.targetEA e = iX s t))}
End

(* aux for 9.3-c3: var(K) is contained in var(L) *)
Theorem fagt_9_3_c3_aux_KL:
  !SIG Sd zc TG X iX A0 GL tL GK tK GR tR l r.
    is_typed_attr_production SIG Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r ==>
    avars SIG X iX GK SUBSET avars SIG X iX GL
Proof
  rpt strip_tac >> simp[avars_def, SUBSET_DEF, PULL_EXISTS] >> rpt strip_tac >>
  qexistsl_tac [`s`,`t`] >> simp[]
  >- (drule_all fagt_9_3_c3_aux_na >> strip_tac >>
      `GK.targetNA e IN GK.VD` by
        (fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_6_def,
            fagt_8_4_mor_def, fagt_8_4_def, fagt_8_1_def]) >>
      metis_tac[fagt_9_3_c3_aux_vd])
  >> disj2_tac >> drule_all fagt_9_3_c3_aux_ea >> strip_tac >>
  `GK.targetEA e IN GK.VD` by
    (fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_6_def,
        fagt_8_4_mor_def, fagt_8_4_def, fagt_8_1_def]) >>
  metis_tac[fagt_9_3_c3_aux_vd]
QED

(* aux for 9.3-c3: a production read right to left is a production *)
Theorem fagt_9_3_c3_aux_swap:
  !SIG Sd zc TG A0 GL tL GK tK GR tR l r.
    is_typed_attr_production SIG Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r ==>
    is_typed_attr_production SIG Sd zc TG A0 (GR,tR) (GK,tK) (GL,tL) r l
Proof
  simp[fagt_9_1_def]
QED

(* aux for 9.3-c3: the variables of var(Y) lie in X *)
Theorem fagt_9_3_c3_aux_X:
  !SIG X iX G s v. (s,v) IN avars SIG X iX G ==> v IN X s
Proof
  rw[avars_def, fagt_B_15_def, fagt_B_13_def] >> metis_tac[fagt_9_3_c3_aux_wfvars]
QED

(* aux for 9.3-c3: a match assigns a data value to every variable of X *)
Theorem fagt_9_3_c3_aux_match:
  !SIG Sd zc TG X iX A0 GL tL G m s x.
    is_hom SIG (term_alg SIG X) A0 iX /\
    m IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,A0),tL) G /\
    s IN SIG.sorts /\ x IN X s ==>
    SND (FST (SND m)) s (iX s (TVar s x)) IN (SND (FST G)).carrier s
Proof
  rpt strip_tac >>
  `TVar s x IN (term_alg SIG X).carrier s` by
    simp[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >>
  `iX s (TVar s x) IN A0.carrier s` by fs[fagt_B_8_def] >>
  fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  gvs[] >> fs[fagt_B_8_def]
QED

(* Claim 9.3-c3 p183 l7 | deps: Def 9.1, Def 9.2, Def 8.1 | proof: book *)
Theorem fagt_9_3_c3:
  !SIG Sd zc TG X iX A0 GL tL GK tK GR tR l r.
    is_typed_attr_production SIG Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r /\
    is_hom SIG (term_alg SIG X) A0 iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (A0.carrier s)) ==>
    avars SIG X iX GK SUBSET avars SIG X iX GL /\
    (!s v. (s,v) IN avars SIG X iX GL ==> v IN X s) /\
    avars SIG X iX GK SUBSET avars SIG X iX GR /\
    (!s v. (s,v) IN avars SIG X iX GR ==> v IN X s) /\
    (!G m s x.
       m IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,A0),tL) G /\ s IN SIG.sorts /\ x IN X s ==>
       SND (FST (SND m)) s (iX s (TVar s x)) IN (SND (FST G)).carrier s)
Proof
  rpt gen_tac >> strip_tac >> rpt conj_tac
  >- metis_tac[fagt_9_3_c3_aux_KL]
  >- metis_tac[fagt_9_3_c3_aux_X]
  >- metis_tac[fagt_9_3_c3_aux_KL, fagt_9_3_c3_aux_swap]
  >- metis_tac[fagt_9_3_c3_aux_X]
  >> rpt strip_tac >> irule fagt_9_3_c3_aux_match >> metis_tac[]
QED
