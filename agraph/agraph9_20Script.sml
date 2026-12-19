Theory agraph9_20

Ancestors agraph9_19u1 agraph8_8 agraph8_7 agraph8_6 hlr5_25 catA_1 pred_set

(* Def 9.20 p195 l20 | deps: Assum 9.19-u1, Def 5.25, Def 8.7 | proof: book *)
Definition fagt_9_20_def:
  agraphs_atg_pair_factorization SIG Sd TG E' M' <=>
    has_pair_factorization (AGraphs_ATG SIG Sd TG) E' M'
End
