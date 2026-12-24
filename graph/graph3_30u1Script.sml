Theory graph3_30u1

Ancestors graph3_2

(* Def 3.30-u1 p59 l3 | deps: Def 3.2, Def 3.4, Thm 3.20 | proof: book *)
Definition fagt_3_30_u1_def:
  is_confluent_gts P <=>
    !(G : ('v,'e) graph) (H1 : ('v,'e) graph) (H2 : ('v,'e) graph).
      gt_star P G H1 /\ gt_star P G H2 ==>
      ?X. gt_star P H1 X /\ gt_star P H2 X
End

(* Def 3.30-u1 p59 l3 | deps: Def 3.2, Def 3.4, Thm 3.20 | proof: book *)
Definition fagt_3_30_u1_typed_def:
  is_tconfluent_gts TG P <=>
    !GG HH1 HH2.
      tgt_star TG P GG HH1 /\ tgt_star TG P GG HH2 ==>
      ?XX. tgt_star TG P HH1 XX /\ tgt_star TG P HH2 XX
End

(* Def 3.30-u1 p59 l3 | deps: Def 3.2, Def 3.4, Thm 3.20 | proof: book *)
Definition fagt_3_30_u1_local_def:
  is_locally_confluent_gts P <=>
    !(G : ('v,'e) graph) (H1 : ('v,'e) graph) (H2 : ('v,'e) graph).
      gt_direct P G H1 /\ gt_direct P G H2 ==>
      ?X. gt_star P H1 X /\ gt_star P H2 X
End

(* Def 3.30-u1 p59 l3 | deps: Def 3.2, Def 3.4, Thm 3.20 | proof: book *)
Definition fagt_3_30_u1_tlocal_def:
  is_tlocally_confluent_gts TG P <=>
    !GG HH1 HH2.
      tgt_direct TG P GG HH1 /\ tgt_direct TG P GG HH2 ==>
      ?XX. tgt_star TG P HH1 XX /\ tgt_star TG P HH2 XX
End
