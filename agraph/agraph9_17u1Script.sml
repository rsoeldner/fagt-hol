Theory agraph9_17u1

Ancestors agraph9_1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_14 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 9.17-u1: the variable family X1 + X2, a disjoint union of sorted families *)
Definition varsum_def:
  varsum (X1 : 's -> 'v1 set) (X2 : 's -> 'v2 set) =
    (\s. IMAGE INL (X1 s) UNION IMAGE INR (X2 s))
End

(* aux for 9.17-u1: renaming the variables of a term along a map *)
Definition term_rename_def:
  (term_rename f (TVar s v) = TVar s (f v)) /\
  (term_rename f (TConst s op) = TConst s op) /\
  (term_rename f (TOp s op args) = TOp s op (MAP (term_rename f) args))
End

(* Constr 9.17-u1 p193 l3 | deps: Def 8.1, Def 8.4, Def 8.7, Def 9.1, Def A.26, Def B.15, Fact B.16, Lem 11.15 | proof: book *)
Definition fagt_9_17_u1_def:
  fagt_9_17_u1 SIG Sd (X1 : 's -> 'v1 set) (X2 : 's -> 'v2 set)
      (E1 : ('eea1,'eg1,'ena1,('o,'s,'v1) sigma_term,'vg1) egraph)
      (E2 : ('eea2,'eg2,'ena2,('o,'s,'v2) sigma_term,'vg2) egraph)
      (E3 : ('eea1+'eea2,'eg1+'eg2,'ena1+'ena2,('o,'s,'v1+'v2) sigma_term,'vg1+'vg2) egraph) <=>
    wf_sig SIG /\
    wf_egraph E1 /\ wf_egraph E2 /\ wf_egraph E3 /\
    E1.VD = BIGUNION (IMAGE (term_alg SIG X1).carrier Sd) /\
    E2.VD = BIGUNION (IMAGE (term_alg SIG X2).carrier Sd) /\
    E3.VG = IMAGE INL E1.VG UNION IMAGE INR E2.VG /\
    E3.EG = IMAGE INL E1.EG UNION IMAGE INR E2.EG /\
    E3.ENA = IMAGE INL E1.ENA UNION IMAGE INR E2.ENA /\
    E3.EEA = IMAGE INL E1.EEA UNION IMAGE INR E2.EEA /\
    E3.VD = BIGUNION (IMAGE (term_alg SIG (varsum X1 X2)).carrier Sd) /\
    (!e. e IN E1.EG ==> E3.sourceG (INL e) = INL (E1.sourceG e) /\
                        E3.targetG (INL e) = INL (E1.targetG e)) /\
    (!e. e IN E2.EG ==> E3.sourceG (INR e) = INR (E2.sourceG e) /\
                        E3.targetG (INR e) = INR (E2.targetG e)) /\
    (!e. e IN E1.ENA ==> E3.sourceNA (INL e) = INL (E1.sourceNA e) /\
                         E3.targetNA (INL e) = term_rename INL (E1.targetNA e)) /\
    (!e. e IN E2.ENA ==> E3.sourceNA (INR e) = INR (E2.sourceNA e) /\
                         E3.targetNA (INR e) = term_rename INR (E2.targetNA e)) /\
    (!e. e IN E1.EEA ==> E3.sourceEA (INL e) = INL (E1.sourceEA e) /\
                         E3.targetEA (INL e) = term_rename INL (E1.targetEA e)) /\
    (!e. e IN E2.EEA ==> E3.sourceEA (INR e) = INR (E2.sourceEA e) /\
                         E3.targetEA (INR e) = term_rename INR (E2.targetEA e))
End

(* Constr 9.17-u1 p193 l20 | deps: Constr 9.17-u1, Def 8.7, Def A.26 | proof: book *)
Definition fagt_9_17_u1_typed_def:
  fagt_9_17_u1_typed SIG Sd zc TG P1 t1 P2 t2 P3 t3 i1 i2 <=>
    is_coproduct (AGraphs SIG Sd) (P1,P2,P3) (i1,i2) /\
    t1 IN (AGraphs SIG Sd).hom P1 (TG, final_alg_on zc SIG) /\
    t2 IN (AGraphs SIG Sd).hom P2 (TG, final_alg_on zc SIG) /\
    t3 IN (AGraphs SIG Sd).hom P3 (TG, final_alg_on zc SIG) /\
    (AGraphs SIG Sd).comp P1 P3 (TG, final_alg_on zc SIG) t3 i1 = t1 /\
    (AGraphs SIG Sd).comp P2 P3 (TG, final_alg_on zc SIG) t3 i2 = t2 /\
    is_coproduct (AGraphs_ATG SIG Sd zc TG) ((P1,t1),(P2,t2),(P3,t3))
      (((P1,t1),(i1,(P3,t3))), ((P2,t2),(i2,(P3,t3))))
End
