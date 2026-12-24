Theory case13_6

Ancestors case13_4 case13_1 case13_1u1 agraph8_7 agraph8_6 agraph8_4 agraph8_1 pred_set

(* Def 13.6 p263 l37 | deps: Def 13.4, Def 13.1, Def 8.7, Def 8.4 | proof: book *)
Definition fagt_13_6_def:
  is_abstract_instance SIG Sd zc TG Ig AG ty <=>
    is_typed_attr_graph SIG Sd zc (abstract_closure Ig TG) AG ty
End

(* Def 13.6 p263 l40 | deps: Def 13.4, Def 13.1, Def 8.7, Def 8.4 | proof: book *)
Definition fagt_13_6_concrete_def:
  is_concrete_instance SIG Sd zc TG Ig A AG ty <=>
    is_typed_attr_graph SIG Sd zc (concrete_closure Ig A TG) AG ty
End
