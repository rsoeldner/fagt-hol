Theory catA_4

Ancestors pred_set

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
