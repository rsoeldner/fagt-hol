Theory agraph10_13

Ancestors agraph9_20 agraph9_12 agraph9_2 agraph8_8 catA_1 pred_set

(* Def 10.13 p215 l11 | deps: Def 9.20, Def 9.12, Def 9.2, Def 6.20 | proof: book *)
Definition fagt_10_13_def:
  attr_critical_pair SIG Sd zc TG E' M'
      (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
      (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
      K (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) <=>
    fagt_9_20 SIG Sd zc TG E' M' /\
    attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
      K o1 D1 k1 f1 P1 n1 g1 /\
    attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
      K o2 D2 k2 f2 P2 n2 g2 /\
    ~attr_par_indep SIG Sd zc TG
       (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
       (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
       K (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) /\
    ((((GL1,Alg1),tL1),(o1,K)), (((GL2,Alg2),tL2),(o2,K))) IN E'
End
