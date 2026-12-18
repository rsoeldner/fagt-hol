Theory graph3_16u1

Ancestors graph3_2

(* Def 3.16-u1 p48 l15 | deps: Def 3.15 | proof: book *)
Definition fagt_3_16_u1_def:
  parallel_dependent
    L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 <=>
    dpo_step L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 /\
    dpo_step L2 K2 R2 l2 r2 G m2 D2 k2 f2 H2 n2 g2 /\
    ~parallel_independent
      L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
      L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2
End

(* Def 3.16-u1 p48 l15 | deps: Def 3.15 | proof: book *)
Definition fagt_3_16_u1_sequential_def:
  sequential_dependent
    L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 <=>
    dpo_step L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 /\
    dpo_step L2 K2 R2 l2 r2 H1 m2 D2 k2 f2 H2 n2 g2 /\
    ~sequential_independent
      L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
      L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2
End

(* Def 3.16-u1 p48 l15 | deps: Def 3.15 | proof: book *)
Definition fagt_3_16_u1_tparallel_def:
  tparallel_dependent TG
    L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
    L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 <=>
    tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 /\
    tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2 D2 tD2 k2 f2 H2 tH2 n2 g2 /\
    ~tparallel_independent TG
      L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
      L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2
End

(* Def 3.16-u1 p48 l15 | deps: Def 3.15 | proof: book *)
Definition fagt_3_16_u1_tsequential_def:
  tsequential_dependent TG
    L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
    L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 <=>
    tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 /\
    tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 H1 tH1 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 /\
    ~tsequential_independent TG
      L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
      L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2
End
