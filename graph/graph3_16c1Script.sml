Theory graph3_16c1

Ancestors graph3_2 graph3_3

(* Claim 3.16-c1 p48 l13 | deps: Def 3.15, Fact 3.3 | proof: own *)
Theorem fagt_3_16_c1:
  !L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2.
    sequential_independent
      L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
      L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 <=>
    parallel_independent
      R1 K1 L1 r1 l1 H1 n1 D1 k1 g1 G m1 f1
      L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2
Proof
  rpt gen_tac >> simp[fagt_3_15_def, fagt_3_15_sequential_def] >>
  eq_tac >> strip_tac >> simp[] >>
  metis_tac[fagt_3_3]
QED
