Theory catA_31c6

Ancestors catA_4 catA_1 pred_set

(* Claim A.31-c6 p344 l18 | deps: Def A.30, Def A.7 | proof: own *)
Theorem fagt_A_31_c6:
  !(C : ('o,'m) cat) X.
    is_category C /\ X IN C.obj ==>
    is_initial (coslice_cat C X) (X, C.id X) /\
    (!A f M. A IN C.obj /\ f IN C.hom X A ==>
       (M IN (coslice_cat C X).hom (X, C.id X) (A, f) <=>
        M = ((X, C.id X), (f, (A, f)))))
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_2_10_def] >>
  `!A f M. A IN C.obj /\ f IN C.hom X A ==>
     (M IN (coslice_cat C X).hom (X, C.id X) (A, f) <=>
      M = ((X, C.id X), (f, (A, f))))` by
    (rpt strip_tac >> simp[fagt_A_7_def] >> eq_tac >> rw[] >> metis_tac[]) >>
  simp[fagt_A_30_def] >> conj_tac >- simp[fagt_A_7_def] >>
  simp[fagt_A_7_def, EXISTS_UNIQUE_THM, pairTheory.FORALL_PROD] >>
  rpt strip_tac >> rw[] >> metis_tac[]
QED
