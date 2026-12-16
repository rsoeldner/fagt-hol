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
