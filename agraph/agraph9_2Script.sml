Theory agraph9_2

Ancestors agraph9_1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 catA_1 catA_1b relation pred_set

(* Def 9.2 p182 l16 | deps: Def 9.1, Def 8.7, Def 8.8, Def 8.10, Fact 8.12, Def 3.2, Def A.17 | proof: book *)
Definition fagt_9_2_def:
  attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g <=>
    is_typed_attr_production SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r /\
    (((GL,Alg),tL),(m,G)) IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Alg),tL) G /\
    is_pushout (AGraphs_ATG SIG Sd zc TG)
      (((GK,Alg),tK),((GL,Alg),tL),D,G)
      ((((GK,Alg),tK),(l,((GL,Alg),tL))), k)
      (f, (((GL,Alg),tL),(m,G))) /\
    is_pushout (AGraphs_ATG SIG Sd zc TG)
      (((GK,Alg),tK),((GR,Alg),tR),D,H)
      ((((GK,Alg),tK),(r,((GR,Alg),tR))), k)
      (g, (((GR,Alg),tR),(n,H)))
End

(* aux for 9.2: G => H by some production of the set P *)
Definition attr_gt_direct_def:
  attr_gt_direct SIG Sd zc TG P G H <=>
    ?Alg GL tL GK tK GR tR l r m D k f n g.
      (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P /\
      attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g
End

(* aux for 9.2: =>* closed under isomorphism, as the book allows for n = 0 *)
Definition attr_gt_star_def:
  attr_gt_star SIG Sd zc TG P G H <=>
    RTC (\G1 H1. attr_gt_direct SIG Sd zc TG P G1 H1 \/
                 ?i. iso (AGraphs_ATG SIG Sd zc TG) G1 H1 i) G H
End
