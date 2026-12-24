Theory agraph9_12

Ancestors agraph9_2 agraph9_1 agraph8_10 agraph8_8 catA_1 catA_1b pred_set

(* Def 9.12 p191 l8 | deps: Def 9.1, Def 9.2, Def 5.9, Fact 3.18 | proof: book *)
Definition fagt_9_12_def:
  attr_par_indep SIG Sd zc TG
      (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
      (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
      G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,H2,n2,g2) <=>
    attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
      G m1 D1 k1 f1 H1 n1 g1 /\
    attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
      G m2 D2 k2 f2 H2 n2 g2 /\
    ?i j.
      i IN (AGraphs_ATG SIG Sd zc TG).hom ((GL1,Alg1),tL1) D2 /\
      j IN (AGraphs_ATG SIG Sd zc TG).hom ((GL2,Alg2),tL2) D1 /\
      (AGraphs_ATG SIG Sd zc TG).comp ((GL1,Alg1),tL1) D2 G f2 i =
        (((GL1,Alg1),tL1),(m1,G)) /\
      (AGraphs_ATG SIG Sd zc TG).comp ((GL2,Alg2),tL2) D1 G f1 j =
        (((GL2,Alg2),tL2),(m2,G))
End

(* Def 9.12 p191 l18 | deps: Def 9.1, Def 9.2, Def 5.9, Fact 3.18 | proof: book *)
Definition fagt_9_12_seq_def:
  attr_seq_indep SIG Sd zc TG
      (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
      (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
      G (m1,D1,k1,f1,H,n1,g1) (m2,D2,k2,f2,G',n2,g2) <=>
    attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
      G m1 D1 k1 f1 H n1 g1 /\
    attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
      H m2 D2 k2 f2 G' n2 g2 /\
    ?i j.
      i IN (AGraphs_ATG SIG Sd zc TG).hom ((GR1,Alg1),tR1) D2 /\
      j IN (AGraphs_ATG SIG Sd zc TG).hom ((GL2,Alg2),tL2) D1 /\
      (AGraphs_ATG SIG Sd zc TG).comp ((GR1,Alg1),tR1) D2 H f2 i =
        (((GR1,Alg1),tR1),(n1,H)) /\
      (AGraphs_ATG SIG Sd zc TG).comp ((GL2,Alg2),tL2) D1 H g1 j =
        (((GL2,Alg2),tL2),(m2,H))
End
