Theory agraph10_6c6

Ancestors agraph10_6c4 agraph10_5u2 agraph10_5 agraph9_8 agraph8_8 agraph8_6 agraph8_4 agraph8_1 pred_set

(* Claim 10.6-c6 p212 l20 | deps: Def 10.5, Constr 10.5-u2, Claim 10.6-c4 | proof: own *)
Theorem fagt_10_6_c6:
  G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
  f IN (AGraphs SIG Sd).hom G H ==>
  IMAGE (FST G).targetNA (ip_ena G f) SUBSET (bnd_graph SIG Sd G H f).VD /\
  IMAGE (FST G).targetEA (ip_eea G f) SUBSET (bnd_graph SIG Sd G H f).VD
Proof
  strip_tac >>
  drule_all fagt_10_6_c4 >> strip_tac >>
  `?GG D. G = (GG, D)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >>
  `is_attr_graph SIG Sd GG D` by fs[fagt_8_6_def] >>
  `wf_egraph GG` by fs[fagt_8_4_def] >>
  `ip_ena (GG,D) f SUBSET GG.ENA /\ ip_eea (GG,D) f SUBSET GG.EEA` by
    metis_tac[SUBSET_TRANS] >>
  fs[fagt_8_1_def, SUBSET_DEF] >> rw[] >> metis_tac[]
QED
