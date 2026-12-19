Theory hlr5_10u1

Ancestors hlr5_9 hlr5_2 hlr5_1 catA_1 pred_set

(* Def 5.10-u1 p109 l43 | deps: Def 5.9 | proof: book *)
Definition fagt_5_10_u1_par_def:
  is_parallel_dependent C M p1 p2 (G,D1,H1) d1 (D2,H2) d2 <=>
    is_direct_trans C M p1 (G,D1,H1) d1 /\
    is_direct_trans C M p2 (G,D2,H2) d2 /\
    ~is_parallel_independent C M p1 p2 (G,D1,H1) d1 (D2,H2) d2
End

(* Def 5.10-u1 p109 l44 | deps: Def 5.9 | proof: book *)
Definition fagt_5_10_u1_def:
  is_sequential_dependent C M p1 p2 (G,D1,H) d1 (D2,G') d2 <=>
    is_direct_trans C M p1 (G,D1,H) d1 /\
    is_direct_trans C M p2 (H,D2,G') d2 /\
    ~is_sequential_independent C M p1 p2 (G,D1,H) d1 (D2,G') d2
End
