Theory graph3_20

Ancestors graph3_18 graph3_16u1 graph3_2 graph3_1 graph2_2 graph2_1

(* Thm 3.20 p50 l47 | deps: Thm 5.12, Def 3.15, Fact 3.18, Def 3.2, Def 5.9, Fact 4.16, Def 4.9, Def 5.1, Def 5.2 | proof: book *)
Theorem fagt_3_20:
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !L1 K1 R1 l1 r1 (G : ('v,'e) graph) m1 D1 k1 f1 H1 n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2.
     parallel_independent
       L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
       L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 ==>
     ?G' D1' D2' m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
       dpo_step L2 K2 R2 l2 r2 H1 m2' D2' k2' f2' G' n2' g2' /\
       dpo_step L1 K1 R1 l1 r1 H2 m1' D1' k1' f1' G' n1' g1' /\
       sequential_independent
         L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
         L2 K2 R2 l2 r2 m2' D2' k2' f2' G' n2' g2' /\
       sequential_independent
         L2 K2 R2 l2 r2 G m2 D2 k2 f2 H2 n2 g2
         L1 K1 R1 l1 r1 m1' D1' k1' f1' G' n1' g1') /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !L1 K1 R1 l1 r1 (G : ('v,'e) graph) m1 D1 k1 f1 H1 n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 G' n2 g2.
     sequential_independent
       L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
       L2 K2 R2 l2 r2 m2 D2 k2 f2 G' n2 g2 ==>
     ?H2 D2' D1' m2' k2' n2' f2' g2' m1' k1' n1' f1' g1'.
       dpo_step L2 K2 R2 l2 r2 G m2' D2' k2' f2' H2 n2' g2' /\
       dpo_step L1 K1 R1 l1 r1 H2 m1' D1' k1' f1' G' n1' g1' /\
       parallel_independent
         L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
         L2 K2 R2 l2 r2 m2' D2' k2' f2' H2 n2' g2') /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !TG L1 tL1 K1 tK1 R1 tR1 l1 r1 (G : ('v,'e) graph) tG m1 D1 tD1 k1 f1
    H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2.
     wf_graph TG /\
     tparallel_independent TG
       L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
       L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 ==>
     ?G' tG' D1' tD1' D2' tD2' m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
       tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 H1 tH1 m2' D2' tD2' k2' f2'
         G' tG' n2' g2' /\
       tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 H2 tH2 m1' D1' tD1' k1' f1'
         G' tG' n1' g1' /\
       tsequential_independent TG
         L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
         L2 tL2 K2 tK2 R2 tR2 l2 r2 m2' D2' tD2' k2' f2' G' tG' n2' g2' /\
       tsequential_independent TG
         L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2 D2 tD2 k2 f2 H2 tH2 n2 g2
         L1 tL1 K1 tK1 R1 tR1 l1 r1 m1' D1' tD1' k1' f1' G' tG' n1' g1') /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !TG L1 tL1 K1 tK1 R1 tR1 l1 r1 (G : ('v,'e) graph) tG m1 D1 tD1 k1 f1
    H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 G' tG' n2 g2.
     wf_graph TG /\
     tsequential_independent TG
       L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
       L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 G' tG' n2 g2 ==>
     ?H2 tH2 D2' tD2' D1' tD1' m2' k2' n2' f2' g2' m1' k1' n1' f1' g1'.
       tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2' D2' tD2' k2' f2'
         H2 tH2 n2' g2' /\
       tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 H2 tH2 m1' D1' tD1' k1' f1'
         G' tG' n1' g1' /\
       tparallel_independent TG
         L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
         L2 tL2 K2 tK2 R2 tR2 l2 r2 m2' D2' tD2' k2' f2' H2 tH2 n2' g2')
Proof
  cheat
QED
