Theory graph3_30u2

Ancestors graph3_2

(* aux for 3.30-u2: G =>* H with no production applicable to H *)
Definition gt_terminating_def:
  gt_terminating P (G : ('v,'e) graph) (H : ('v,'e) graph) <=>
    gt_star P G H /\
    !L K R l r m. (L,K,R,l,r) IN P ==> ~applicable L K R l r H m
End

Definition tgt_terminating_def:
  tgt_terminating TG P GG HH <=>
    tgt_star TG P GG HH /\
    !L tL K tK R tR l r m. ((L,tL),(K,tK),(R,tR),l,r) IN P ==>
      ~tapplicable TG L tL K tK R tR l r (FST HH) (SND HH) m
End

(* Def 3.30-u2 p59 l29 | deps: Def 3.2, Def 3.4 | proof: book *)
Definition fagt_3_30_u2_def:
  globally_deterministic P <=>
    !G H1 H2. wf_graph G /\
      gt_terminating P G H1 /\ gt_terminating P G H2 ==>
      ?i. iso Graphs H1 H2 i
End

(* Def 3.30-u2 p59 l29 | deps: Def 3.2, Def 3.4 | proof: book *)
Definition fagt_3_30_u2_typed_def:
  tglobally_deterministic TG P <=>
    !GG HH1 HH2. GG IN (GraphsTG TG).obj /\
      tgt_terminating TG P GG HH1 /\ tgt_terminating TG P GG HH2 ==>
      ?i. iso (GraphsTG TG) HH1 HH2 i
End
