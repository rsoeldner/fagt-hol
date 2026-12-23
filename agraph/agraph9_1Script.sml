Theory agraph9_1

Ancestors agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_15 algB_14 algB_7 algB_1 pred_set

(* Def 9.1 p182 l3 | deps: Def 8.7, Def 8.8, Def 8.10, Def B.15, Def 3.1 | proof: book *)
Definition fagt_9_1_def:
  is_typed_attr_production SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r <=>
    is_M_typed_mor SIG Sd zc TG (GK,Alg) tK (GL,Alg) tL l /\
    is_M_typed_mor SIG Sd zc TG (GK,Alg) tK (GR,Alg) tR r /\
    SND l = (\s x. if x IN Alg.carrier s then x else ARB) /\
    SND r = (\s x. if x IN Alg.carrier s then x else ARB)
End
