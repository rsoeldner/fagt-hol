Theory hlr5_1

Ancestors catA_1 pred_set

(* Def 5.1 p101 l34 | deps: Def 4.9, Def 4.13, Def 3.1 | proof: book *)
Definition fagt_5_1_def:
  is_production C M L K R l r <=>
    L IN C.obj /\ K IN C.obj /\ R IN C.obj /\
    l IN C.hom K L /\ r IN C.hom K R /\ l IN M /\ r IN M
End

(* Def 5.1 p102 l1 | deps: Def 4.9, Def 4.13, Def 3.1 | proof: book *)
Definition fagt_5_1_inv_def:
  inv_production (L,K,R,l,r) = (R,K,L,r,l)
End
