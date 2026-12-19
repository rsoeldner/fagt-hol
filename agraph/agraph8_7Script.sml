Theory agraph8_7

Ancestors agraph8_6 agraph8_4 agraph8_1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set

(* Def 8.7 p175 l3 | deps: Def 8.4, Def B.11, Def 8.6 | proof: book *)
Definition fagt_8_7_atg_def:
  is_attr_type_graph SIG Sd TG <=>
    is_attr_graph SIG Sd TG (final_alg SIG)
End

(* Def 8.7 p175 l5 | deps: Def 8.4, Def B.11, Def 8.6 | proof: book *)
Definition fagt_8_7_def:
  is_typed_attr_graph SIG Sd TG AG t <=>
    is_attr_type_graph SIG Sd TG /\
    AG IN (AGraphs SIG Sd).obj /\
    t IN (AGraphs SIG Sd).hom AG (TG, final_alg SIG)
End

(* Def 8.7 p175 l8 | deps: Def 8.4, Def B.11, Def 8.6 | proof: book *)
Definition fagt_8_7_mor_def:
  is_typed_attr_gmor SIG Sd TG AG1 t1 AG2 t2 f <=>
    is_typed_attr_graph SIG Sd TG AG1 t1 /\
    is_typed_attr_graph SIG Sd TG AG2 t2 /\
    f IN (AGraphs SIG Sd).hom AG1 AG2 /\
    (AGraphs SIG Sd).comp AG1 AG2 (TG, final_alg SIG) t2 f = t1
End
