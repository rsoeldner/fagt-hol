Theory hlr6_24

Ancestors hlr5_4 hlr5_2 hlr5_1 hlr4_13 hlr4_4 catA_1 pred_set

(* Def 6.24 p144 l36 | deps: Def 5.2, Def 5.4 | proof: book *)
Definition fagt_6_24_def:
  is_confluent_pair C M P G H1 H2 <=>
    is_transformation_P C M P G H1 /\ is_transformation_P C M P G H2 /\
    ?X. is_transformation_P C M P H1 X /\ is_transformation_P C M P H2 X
End

(* Def 6.24 p144 l45 | deps: Def 5.2, Def 5.4 | proof: book *)
Definition fagt_6_24_local_def:
  is_locally_confluent C M P <=>
    is_ahs C M P /\
    !G H1 H2 p1 p2 D1 D2 d1 d2.
      p1 IN P /\ p2 IN P /\
      is_direct_trans C M p1 (G,D1,H1) d1 /\
      is_direct_trans C M p2 (G,D2,H2) d2 ==>
      ?X. is_transformation_P C M P H1 X /\ is_transformation_P C M P H2 X
End

(* Def 6.24 p144 l46 | deps: Def 5.2, Def 5.4 | proof: book *)
Definition fagt_6_24_global_def:
  is_confluent C M P <=>
    is_ahs C M P /\
    !G H1 H2. is_transformation_P C M P G H1 /\ is_transformation_P C M P G H2 ==>
      is_confluent_pair C M P G H1 H2
End
