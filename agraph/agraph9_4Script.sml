Theory agraph9_4

Ancestors agraph9_2 agraph9_1 agraph8_8 agraph8_7 catA_1 pred_set

(* Def 9.4 p183 l26 | deps: Def 9.1, Def 9.2, Def 8.7, Def 3.4 | proof: book *)
Definition fagt_9_4_def:
  is_typed_attr_gts SIG Sd zc TG P <=>
    is_attr_type_graph SIG Sd zc TG /\
    !Alg GL tL GK tK GR tR l r.
      (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P ==>
      is_typed_attr_production SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
End

(* Def 9.4 p183 l31 | deps: Def 9.1, Def 8.7, Def 8.8 | proof: book *)
Definition fagt_9_4_grammar_def:
  is_typed_attr_grammar ((SIG,Sd,zc,TG,P),S) <=>
    is_typed_attr_gts SIG Sd zc TG P /\ S IN (AGraphs_ATG SIG Sd zc TG).obj
End

(* Def 9.4 p183 l33 | deps: Def 9.2, Def 3.4 | proof: book *)
Definition fagt_9_4_lang_def:
  typed_attr_language ((SIG,Sd,zc,TG,P),S) =
    {G | attr_gt_star SIG Sd zc TG P S G}
End
