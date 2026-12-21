Theory hlr6_20

Ancestors hlr6_19u1 hlr5_25 hlr5_10u1 hlr5_9 hlr5_2 hlr5_4 hlr5_1 catA_1 pred_set

(* Def 6.20 p141 l3 | deps: Def 5.25, Def 5.9, Def 5.10-u1, Def 5.2, Def 5.4, Assum 6.19-u1 | proof: book *)
Definition fagt_6_20_def:
  is_critical_pair C M P E' M'
      p1 p2 (K,D1,P1)
      (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2) <=>
    is_ahs C M P /\
    mprime_closed_along_M C M M' /\
    has_pair_factorization C E' M' /\
    is_parallel_dependent C M p1 p2
      (K,D1,P1) (o1,k1,n1,f1,g1)
      (D2,P2) (o2,k2,n2,f2,g2) /\
    (o1,o2) IN E'
End
