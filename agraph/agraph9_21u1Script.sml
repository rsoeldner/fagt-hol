Theory agraph9_21u1

Ancestors agraph9_20 agraph9_19u1 agraph8_8 hlr5_26u1 hlr5_25 catA_1 pred_set

(* Constr 9.21-u1 p195 l34 | deps: Def 9.20, Def A.16, Def A.15, Def A.26, Def 5.25 | proof: book *)
Definition fagt_9_21_u1_def:
  fagt_9_21_u1 SIG Sd zc TG E0 M0 A1 A2 Cc f1 f2 K e1 e2 m <=>
    is_coprod_pair_fact (AGraphs_ATG SIG Sd zc TG) E0 M0 A1 A2 Cc f1 f2 K e1 e2 m
End
