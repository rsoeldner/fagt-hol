Theory catA_4

Ancestors catA_1 pred_set graph2_2

(* Def A.30 p344 l7 | deps: Def A.1 | proof: book *)
Definition fagt_A_30_def:
  is_initial C I <=>
    I IN C.obj /\
    (!A. A IN C.obj ==> ?!f. f IN C.hom I A)
End

(* Claim A.31-c1 p344 l11 | deps: Def A.30 | proof: book *)
Theorem fagt_A_31_c1:
  is_initial Sets (EMPTY : 'a set)
Proof
  rw[fagt_A_30_def, Sets_def, EXISTS_UNIQUE_THM]
  >- (qexists_tac `\x : 'a. ARB` >> rw[])
  >- (rpt strip_tac >> rw[FUN_EQ_THM])
QED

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

Datatype:
  functor = <| fobj : 'o1 -> 'o2 ;
               fmor : 'o1 -> 'o1 -> 'm1 -> 'm2 |>
End

(* Def A.33 p344 l37 | deps: Def A.1 | proof: book *)
Definition fagt_A_33_def:
  is_functor C D Fun <=>
    (!A. A IN C.obj ==> Fun.fobj A IN D.obj) /\
    (!A. A NOTIN C.obj ==> Fun.fobj A = ARB) /\
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       Fun.fmor A B f IN D.hom (Fun.fobj A) (Fun.fobj B)) /\
    (!A B f. (A NOTIN C.obj \/ B NOTIN C.obj \/ f NOTIN C.hom A B) ==>
       Fun.fmor A B f = ARB) /\
    (!A B Cc f g. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc ==>
       Fun.fmor A Cc (C.comp A B Cc g f) =
       D.comp (Fun.fobj A) (Fun.fobj B) (Fun.fobj Cc)
              (Fun.fmor B Cc g) (Fun.fmor A B f)) /\
    (!A. A IN C.obj ==>
       Fun.fmor A A (C.id A) = D.id (Fun.fobj A))
End
