Theory agraph8_4

Ancestors agraph8_1 algB_8 algB_7 algB_1 pred_set

(* Def 8.4 p173 l17 | deps: Def 8.1, Def B.9 | proof: book *)
Definition fagt_8_4_def:
  is_attr_graph SIG Sd G D <=>
    wf_egraph G /\ is_alg SIG D /\ Sd SUBSET SIG.sorts /\
    G.VD = BIGUNION (IMAGE D.carrier Sd) /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
             DISJOINT (D.carrier s1) (D.carrier s2))
End

(* Def 8.4 p173 l30 | deps: Def 8.1, Def B.9 | proof: book *)
Definition fagt_8_4_mor_def:
  is_attr_gmor SIG Sd G1 D1 G2 D2 fG fD <=>
    is_attr_graph SIG Sd G1 D1 /\ is_attr_graph SIG Sd G2 D2 /\
    is_egmor G1 G2 fG /\ is_hom SIG D1 D2 fD /\
    (!s x. s IN Sd /\ x IN D1.carrier s ==> fG.fVD x = fD s x)
End
