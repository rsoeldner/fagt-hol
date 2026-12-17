Theory catA_4

Ancestors catA_1 pred_set

(* Def A.30 p344 l7 | deps: Def A.1 | proof: book *)
Definition fagt_A_30_def:
  is_initial C I <=>
    I IN C.obj /\
    (!A. A IN C.obj ==> ?!f. f IN C.hom I A)
End

(* Claim A.32-c1 p344 l23 | deps: Rem A.32 | proof: book *)
Theorem fagt_A_32_c1:
  !(Z : 'a set) (A : 'a set).
    SING Z ==>
    ?!(f : 'a -> 'a).
      (!x. x IN A ==> f x IN Z) /\
      (!x. x NOTIN A ==> f x = ARB)
Proof
rw[] >> rw[EXISTS_UNIQUE_THM] >> fs[SING_DEF] >> TRY (qexists_tac `\y. if y IN A then x else ARB`) >> rw[FUN_EQ_THM, IN_SING] >> fs[IN_SING] >> Cases_on ‘x' IN A’ >> fs[]
QED
