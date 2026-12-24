Theory agraph8_8

Ancestors agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11 catA_1 pred_set

(* Def 8.8 p175 l15 | deps: Def 8.7, Def 8.6, Def A.5 | proof: book *)
Definition fagt_8_8_def:
  AGraphs_ATG SIG Sd zc TG = slice_cat (AGraphs SIG Sd) (TG, final_alg_on zc SIG)
End
