Theory graph2_2

Ancestors catA_1

(* Def 2.11-u1 p25 l48 | deps: Def 2.10 | proof: book *)
Definition fagt_2_11_u1_def:
  is_arrow C A B f <=>
    A IN C.obj /\ B IN C.obj /\ f IN C.hom A B
End

Definition fagt_2_11_u1_dom_def:
  is_dom C A f <=>
    A IN C.obj /\ (?B. B IN C.obj /\ f IN C.hom A B)
End

Definition fagt_2_11_u1_cod_def:
  is_cod C B f <=>
    B IN C.obj /\ (?A. A IN C.obj /\ f IN C.hom A B)
End

(* aux for 2.12-c1 *)
Definition Sets_def:
  Sets =
    <| obj := UNIV ;
       hom := \A B. {f | (!x. x IN A ==> f x IN B) /\
                          (!x. x NOTIN A ==> f x = ARB)} ;
       id := \A. (\x. if x IN A then x else ARB) ;
       comp := \A B Cc g f. (\x. if x IN A then g (f x) else ARB) |>
End

(* Claim 2.12-c1 p26 l3 | deps: Def 2.10 | proof: book *)
Theorem fagt_2_12_c1:
  is_category Sets
Proof
rw[fagt_2_10_def, Sets_def] >> rw[FUN_EQ_THM] >> rw[]
QED
