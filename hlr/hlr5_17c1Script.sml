Theory hlr5_17c1

Ancestors hlr5_17c2 hlr5_16 graph2_2 graph3_4

(* Claim 5.17-c1 p115 l20 | deps: Def 5.16, Ex 5.15, Ex 5.5, Claim 5.17-c2 | proof: own *)
Theorem fagt_5_17_c1:
  is_parallel_production Graphs c517_M
    (gempty, gempty, c517_R1, gempty_mor, gempty_mor)
    (c517_L2, c517_L2, c517_R2, gmor_id c517_L2, c517_incl c517_L2)
    (c517_L2, c517_L2, c517_R, gmor_id c517_L2, c517_incl c517_L2)
    (c517_incl gempty, c517_incl c517_L2) (c517_incl gempty, c517_incl c517_L2)
    (c517_incl c517_R1, c517_incl c517_R2)
Proof
  ACCEPT_TAC fagt_5_17_c2
QED
