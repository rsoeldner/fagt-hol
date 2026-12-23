Theory agraph9_3c3

Ancestors agraph9_1 agraph8_10 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_8 algB_7 algB_1 pred_set

(* aux for 9.3-c3: values of K's node attribute edges are values of L's node attribute edges *)
Theorem fagt_9_3_c3_aux_na:
  !SIG Sd TG Alg GL tL GK tK GR tR l r e.
    is_typed_attr_production SIG Sd TG Alg (GL,tL) (GK,tK) (GR,tR) l r /\
    e IN GK.ENA ==>
    ?e'. e' IN GL.ENA /\ GL.targetNA e' = (FST l).fVD (GK.targetNA e)
Proof
  rw[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >>
  qexists_tac `(FST l).fENA e` >> fs[]
QED

(* aux for 9.3-c3: values of K's edge attribute edges are values of L's edge attribute edges *)
Theorem fagt_9_3_c3_aux_ea:
  !SIG Sd TG Alg GL tL GK tK GR tR l r e.
    is_typed_attr_production SIG Sd TG Alg (GL,tL) (GK,tK) (GR,tR) l r /\
    e IN GK.EEA ==>
    ?e'. e' IN GL.EEA /\ GL.targetEA e' = (FST l).fVD (GK.targetEA e)
Proof
  rw[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_10_def,
     fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >>
  qexists_tac `(FST l).fEEA e` >> fs[]
QED

(* aux for 9.3-c3: l_D, r_D are identities, so l, r fix the data nodes of K *)
Theorem fagt_9_3_c3_aux_vd:
  !SIG Sd TG Alg GL tL GK tK GR tR l r x.
    is_typed_attr_production SIG Sd TG Alg (GL,tL) (GK,tK) (GR,tR) l r /\
    x IN GK.VD ==> (FST l).fVD x = x /\ (FST r).fVD x = x
Proof
  rw[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_10_def,
     fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  gvs[IN_BIGUNION, PULL_EXISTS] >> res_tac >> gvs[]
QED

(* var(Y): the variables, as given by vars, of the targets of Y's attribute edges *)
Definition attr_vars_def:
  attr_vars (vars : 'd -> 'v set) G =
    BIGUNION (IMAGE (\e. vars (G.targetNA e)) G.ENA) UNION
    BIGUNION (IMAGE (\e. vars (G.targetEA e)) G.EEA)
End

(* the variables of K's attribute values occur in L and in R *)
(* Claim 9.3-c3 p183 l7 | deps: Def 8.1, Def 9.1, Def 9.2 | proof: own *)
Theorem fagt_9_3_c3:
  !SIG Sd TG Alg GL tL GK tK GR tR l r (vars : 's -> 'v set).
    is_typed_attr_production SIG Sd TG Alg (GL,tL) (GK,tK) (GR,tR) l r ==>
    attr_vars vars GK SUBSET attr_vars vars GL /\
    attr_vars vars GK SUBSET attr_vars vars GR
Proof
  rpt gen_tac >> strip_tac >>
  `!x. x IN GK.VD ==> (FST l).fVD x = x /\ (FST r).fVD x = x` by
    metis_tac[fagt_9_3_c3_aux_vd] >>
  `wf_egraph GK` by
    fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_10_def,
       fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_10_def,
     fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_8_1_def] >>
  rw[attr_vars_def, SUBSET_DEF, PULL_EXISTS] >>
  metis_tac[]
QED
