Theory hlr5_20

Ancestors hlr5_1 graph2_2 catA_1 pred_set

(* Def 5.20 p117 l41 | deps: Def 5.1, Def A.20, Def A.17 | proof: book *)
Definition fagt_5_20_def:
  is_E_dependency C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 <=>
    is_production C M L1 K1 R1 l1 r1 /\ is_production C M L2 K2 R2 l2 r2 /\
    E IN C.obj /\ e1 IN C.hom R1 E /\ e2 IN C.hom L2 E /\
    (e1,e2) IN E' /\
    (?C1 k1 f1. C1 IN C.obj /\ k1 IN C.hom K1 C1 /\ f1 IN C.hom C1 E /\
                is_pushout C (K1,R1,C1,E) (r1,k1) (f1,e1)) /\
    (?C2 k2 f2. C2 IN C.obj /\ k2 IN C.hom K2 C2 /\ f2 IN C.hom C2 E /\
                is_pushout C (K2,L2,C2,E) (l2,k2) (f2,e2))
End
