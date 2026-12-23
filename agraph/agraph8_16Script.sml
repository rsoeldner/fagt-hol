Theory agraph8_16

Ancestors agraph8_14Aux graph2_3 graph2_2 catA_1 pred_set

(* aux for 8.16: in Sets, a pushout along an injective map is a pullback *)
Theorem fagt_8_16_aux_sets:
  !(A : 'a set) B C D f g f' g'.
    spo A B C f g D f' g' /\ f IN Sets.hom A B /\ g IN Sets.hom A C /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f a1 = f a2 ==> a1 = a2) ==>
    is_pullback Sets (A,B,C,D) (f',g') (f,g)
Proof
  rpt strip_tac >>
  simp[fagt_8_14_aux_spb] >>
  `f' IN Sets.hom C D /\ g' IN Sets.hom B D` by metis_tac[spo_hom] >>
  `Sets.comp A C D f' g = Sets.comp A B D g' f` by metis_tac[spo_pushout_comm] >>
  fs[Sets_def] >>
  rpt conj_tac >> rpt strip_tac >> fs[Sets_def, FUN_EQ_THM] >>
  TRY (`g' b = f' c` by simp[] >> drule_all spo_props_3 >>
       rw[EXISTS_UNIQUE_THM] >> metis_tac[] >> NO_TAC) >>
  metis_tac[]
QED
