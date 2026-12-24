Theory agraph11_12t

Ancestors agraph11_12u1 agraph8_6 agraph8_4 pred_set

(* aux for 11.12: the sort of a data value, for pairwise disjoint carriers *)
Definition ag1112_tag_def:
  ag1112_tag (Sd : 's set) (car : 's -> 'a set) x =
    if ?s. s IN Sd /\ x IN car s then ((@s. s IN Sd /\ x IN car s), x) else ARB
End

(* aux for 11.12: tagging is a bijection from the union onto the tagged union *)
Theorem fagt_11_12_aux_tag_bij:
  !(Sd : 's set) (car : 's -> 'a set).
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (car s1) (car s2)) ==>
    BIJ (ag1112_tag Sd car) (BIGUNION (IMAGE car Sd))
        {(s,x) | s IN Sd /\ x IN car s} /\
    (!s x. s IN Sd /\ x IN car s ==> ag1112_tag Sd car x = (s,x))
Proof
  rpt gen_tac >> strip_tac >>
  `!s x. s IN Sd /\ x IN car s ==> ag1112_tag Sd car x = (s,x)` by
    (rw[ag1112_tag_def] >- (SELECT_ELIM_TAC >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
     metis_tac[]) >>
  simp[] >>
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF, PULL_EXISTS] >>
  FIRST [qexistsl_tac [`x'`, `x`] >> simp[] >> NO_TAC,
         qexistsl_tac [`x'`, `s`] >> simp[] >> NO_TAC,
         rfs[] >> metis_tac[pairTheory.PAIR_EQ]]
QED
