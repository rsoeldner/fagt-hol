Theory hlr6_12

Ancestors hlr6_9 hlr6_1 hlr5_2 hlr5_1 catA_1b catA_1 pred_set list

(* Def 6.12 p132 l29 | deps: Def 6.1, Def 6.9, Def 5.2, Def 4.9, Def 4.13 | proof: book *)
Definition fagt_6_12_def:
  is_consistent C M ts G0 D Gn d0 dn G0' k0 <=>
    derived_span C M ts G0 D Gn d0 dn /\ G0' IN C.obj /\ k0 IN C.hom G0 G0' /\
    ?B Cc b0 u c b.
      is_initial_pushout C M G0 G0' k0 B Cc b0 u c /\
      b IN C.hom B D /\ b IN M /\ C.comp B D G0 d0 b = b0
End
