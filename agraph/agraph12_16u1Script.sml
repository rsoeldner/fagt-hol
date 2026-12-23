Theory agraph12_16u1

Ancestors agraph12_15 pred_set

(* Def 12.16-u1 p251 l25 | deps: Def 12.15, Def 9.1 | proof: book *)
Definition fagt_12_16_u1_def:
  fagt_12_16_u1 TG = (f1215_deletes TG, f1215_creates TG, f1215_item_in TG)
End

(* aux for 12.16-u1: p deletes t, p creates t, and x in L, unfolded *)
Theorem fagt_12_16_u1_thm:
  (FST (fagt_12_16_u1 TG) (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) t <=>
     ?x. x IN f1215_items GL /\ f1215_type tL x = t /\ t IN f1215_TYPE TG /\
         x NOTIN IMAGE (f1215_img (FST l)) (f1215_items GK)) /\
  (FST (SND (fagt_12_16_u1 TG)) (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) t <=>
     ?x. x IN f1215_items GR /\ f1215_type tR x = t /\ t IN f1215_TYPE TG /\
         x NOTIN IMAGE (f1215_img (FST r)) (f1215_items GK)) /\
  (SND (SND (fagt_12_16_u1 TG)) (GL,tL) x <=>
     x IN f1215_items GL /\ f1215_type tL x IN f1215_TYPE TG)
Proof
  simp[fagt_12_16_u1_def, f1215_deletes_def, f1215_creates_def, f1215_item_in_def]
QED
