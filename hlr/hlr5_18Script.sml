Theory hlr5_18

Ancestors hlr5_9 hlr5_2 hlr5_1 catA_1 pred_set

(* aux for 5.18: parallel independence is symmetric, used for G => H_2 => G' in the analysis *)
Theorem fagt_5_18_aux_par_sym:
  !C M p1 p2 G D1 H1 D2 H2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
    is_parallel_independent C M p1 p2 (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) ==>
    is_parallel_independent C M p2 p1 (G,D2,H2) (m2,k2,n2,f2,g2) (D1,H1) (m1,k1,n1,f1,g1)
Proof
  rpt gen_tac >> PairCases_on `p1` >> PairCases_on `p2` >>
  rw[fagt_5_9_par_def] >> metis_tac[]
QED
