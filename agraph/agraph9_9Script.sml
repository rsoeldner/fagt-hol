Theory agraph9_9

Ancestors agraph9_8 agraph9_1 agraph8_12 agraph8_8 agraph8_1 pred_set

(* aux for 9.9: the graph nodes of the context graph D, items of G outside m(L) plus m(l(K)) *)
Definition ctx_vg_def:
  ctx_vg L K l G m =
    ((FST G).VG DIFF IMAGE (FST m).fVG (FST L).VG) UNION
    IMAGE (FST m).fVG (gp_vg L K l)
End

(* aux for 9.9: the context nodes lie in G, given that m maps L into G *)
Theorem fagt_9_9_aux_vg_sub:
  (!a. a IN (FST L).VG ==> (FST m).fVG a IN (FST G).VG) ==>
  ctx_vg L K l G m SUBSET (FST G).VG /\
  ((!a. a IN (FST K).VG ==> (FST l).fVG a IN (FST L).VG) ==>
   !a. a IN (FST K).VG ==> (FST m).fVG ((FST l).fVG a) IN ctx_vg L K l G m)
Proof
  strip_tac >> conj_tac
  >- (rw[ctx_vg_def, SUBSET_DEF, gp_vg_def] >> gvs[] >> metis_tac[])
  >> rw[ctx_vg_def, gp_vg_def] >> disj2_tac >> metis_tac[IN_IMAGE]
QED
