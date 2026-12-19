Theory hlr5_6

Ancestors hlr5_1 graph2_2 catA_1 pred_set

(* Def 5.6 p104 l27 | deps: Def 5.1, Def A.20, Def A.17 | proof: book *)
Definition fagt_5_6_def:
  is_applicable C M (L,K,R,l,r) G m <=>
    is_production C M L K R l r /\ G IN C.obj /\ m IN C.hom L G /\
    ?D k f. D IN C.obj /\ k IN C.hom K D /\ f IN C.hom D G /\
            is_pushout C (K,L,D,G) (l,k) (f,m)
End
