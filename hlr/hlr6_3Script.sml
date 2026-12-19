Theory hlr6_3

Ancestors hlr6_1 hlr5_1 catA_1b catA_1 pred_set

(* Def 6.3 p126 l55 | deps: Def 6.1, Def 5.1, Def 5.4, Def 4.9, Def 4.13 | proof: book *)
Definition fagt_6_3_def:
  gluing_condition C M (L,K,R,l,r) G m <=>
    is_production C M L K R l r /\ G IN C.obj /\ m IN C.hom L G /\
    ?B Cc b u c. is_initial_pushout C M L G m B Cc b u c /\
      ?bs. bs IN C.hom B K /\ C.comp B K L l bs = b
End
