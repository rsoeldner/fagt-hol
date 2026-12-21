Theory hlr6_19u1

Ancestors hlr6_6u1 catA_1b catA_1 pred_set

(* Assum 6.19-u1 p140 l28 | deps: Def 6.6-u1, Def 4.9, Def 4.13, Def 5.27, Def A.17, Def A.22 | proof: book *)
Definition fagt_6_19_u1_def:
  mprime_closed_along_M C M M' <=>
    po_closed_along_M C M M' /\ pb_closed_along_M C M M'
End
