Theory graph3_31u1

Ancestors graph3_2

(* Def 3.31-u1 p60 l12 | deps: Def 3.2, Def 3.4 | proof: book *)
Definition fagt_3_31_u1_def:
  gts_terminating P <=>
    ~?(Gs : num -> ('v,'e) graph). !n. gt_direct P (Gs n) (Gs (SUC n))
End

(* Def 3.31-u1 p60 l12 | deps: Def 3.2, Def 3.4 | proof: book *)
Definition fagt_3_31_u1_typed_def:
  tgts_terminating TG P <=>
    ~?GGs. !n. tgt_direct TG P (GGs n) (GGs (SUC n))
End
