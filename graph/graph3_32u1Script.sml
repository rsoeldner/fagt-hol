Theory graph3_32u1

Ancestors graph3_2 graph2_2 catA_1 pred_set

(* Def 3.32-u1 p60 l26 | deps: Def 3.2, Def 3.15, Def A.16, Def 6.20 | proof: book *)
Definition fagt_3_32_u1_def:
  critical_pair
    (L1 : ('v,'e) graph) (K1 : ('v,'e) graph) (R1 : ('v,'e) graph)
    (l1 : ('v,'v,'e,'e) gmor) (r1 : ('v,'v,'e,'e) gmor)
    (L2 : ('v,'e) graph) (K2 : ('v,'e) graph) (R2 : ('v,'e) graph)
    (l2 : ('v,'v,'e,'e) gmor) (r2 : ('v,'v,'e,'e) gmor)
    (K : ('v,'e) graph)
    (o1 : ('v,'v,'e,'e) gmor) (D1 : ('v,'e) graph)
    (k1 : ('v,'v,'e,'e) gmor) (f1 : ('v,'v,'e,'e) gmor)
    (P1 : ('v,'e) graph) (n1 : ('v,'v,'e,'e) gmor)
    (g1 : ('v,'v,'e,'e) gmor)
    (o2 : ('v,'v,'e,'e) gmor) (D2 : ('v,'e) graph)
    (k2 : ('v,'v,'e,'e) gmor) (f2 : ('v,'v,'e,'e) gmor)
    (P2 : ('v,'e) graph) (n2 : ('v,'v,'e,'e) gmor)
    (g2 : ('v,'v,'e,'e) gmor) <=>
    dpo_step L1 K1 R1 l1 r1 K o1 D1 k1 f1 P1 n1 g1 /\
    dpo_step L2 K2 R2 l2 r2 K o2 D2 k2 f2 P2 n2 g2 /\
    ~parallel_independent
      L1 K1 R1 l1 r1 K o1 D1 k1 f1 P1 n1 g1
      L2 K2 R2 l2 r2 o2 D2 k2 f2 P2 n2 g2 /\
    jointly_epi Graphs L1 L2 K o1 o2
End

(* Def 3.32-u1 p60 l26 | deps: Def 3.2, Def 3.15, Def A.16, Def 6.20 | proof: book *)
Definition fagt_3_32_u1_t_def:
  tcritical_pair TG
    (L1 : ('v,'e) graph) (tL1 : ('v,'vt,'e,'et) gmor)
    (K1 : ('v,'e) graph) (tK1 : ('v,'vt,'e,'et) gmor)
    (R1 : ('v,'e) graph) (tR1 : ('v,'vt,'e,'et) gmor)
    (l1 : ('v,'v,'e,'e) gmor) (r1 : ('v,'v,'e,'e) gmor)
    (L2 : ('v,'e) graph) (tL2 : ('v,'vt,'e,'et) gmor)
    (K2 : ('v,'e) graph) (tK2 : ('v,'vt,'e,'et) gmor)
    (R2 : ('v,'e) graph) (tR2 : ('v,'vt,'e,'et) gmor)
    (l2 : ('v,'v,'e,'e) gmor) (r2 : ('v,'v,'e,'e) gmor)
    (K : ('v,'e) graph) (tK : ('v,'vt,'e,'et) gmor)
    (o1 : ('v,'v,'e,'e) gmor) (D1 : ('v,'e) graph)
    (tD1 : ('v,'vt,'e,'et) gmor)
    (k1 : ('v,'v,'e,'e) gmor) (f1 : ('v,'v,'e,'e) gmor)
    (P1 : ('v,'e) graph) (tP1 : ('v,'vt,'e,'et) gmor)
    (n1 : ('v,'v,'e,'e) gmor) (g1 : ('v,'v,'e,'e) gmor)
    (o2 : ('v,'v,'e,'e) gmor) (D2 : ('v,'e) graph)
    (tD2 : ('v,'vt,'e,'et) gmor)
    (k2 : ('v,'v,'e,'e) gmor) (f2 : ('v,'v,'e,'e) gmor)
    (P2 : ('v,'e) graph) (tP2 : ('v,'vt,'e,'et) gmor)
    (n2 : ('v,'v,'e,'e) gmor) (g2 : ('v,'v,'e,'e) gmor) <=>
    tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1
      K tK o1 D1 tD1 k1 f1 P1 tP1 n1 g1 /\
    tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2
      K tK o2 D2 tD2 k2 f2 P2 tP2 n2 g2 /\
    ~tparallel_independent TG
      L1 tL1 K1 tK1 R1 tR1 l1 r1 K tK o1 D1 tD1 k1 f1 P1 tP1 n1 g1
      L2 tL2 K2 tK2 R2 tR2 l2 r2 o2 D2 tD2 k2 f2 P2 tP2 n2 g2 /\
    jointly_epi (GraphsTG TG) (L1,tL1) (L2,tL2) (K,tK) o1 o2
End
