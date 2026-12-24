Theory agraph9_7

Ancestors agraph9_1 agraph8_8 agraph8_7 catA_1 catA_1b graph2_2 pred_set

(* Def 9.7 p188 l10 | deps: Def 9.1, Def 8.7, Def 3.7, Def A.17 | proof: book *)
Definition fagt_9_7_def:
  attr_applicable SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r G m <=>
    is_typed_attr_production SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r /\
    ?D k f.
      is_pushout (AGraphs_ATG SIG Sd zc TG)
        (((GK,Alg),tK),((GL,Alg),tL),D,G)
        ((((GK,Alg),tK),(l,((GL,Alg),tL))), k)
        (f, (((GL,Alg),tL),(m,G)))
End
