Theory graph3_34

Ancestors graph3_34a graph3_33u1 graph3_33 graph3_20 agraph11_11 hlr6_28 hlr5_25 graph2_2 catA_1 pred_set

(* aux for 3.34: E'-M' pair factorization in tag_cat Graphs, E' jointly surjective, M' tagged monos *)
Theorem fagt_3_34_aux_1:
  has_pair_factorization (tag_cat (Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat))
    gcrit_E (tag_mono Graphs)
Proof
  rewrite_tac[fagt_5_25_def, fagt_11_11_aux_1] >> rpt strip_tac >> gvs[] >>
  qspecl_then [`A1`,`A2`,`Cc`,`f`,`f'`] mp_tac fagt_3_33_aux_5 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`K'`,`(A1,(e1,K'))`,`(A2,(e2,K'))`,`(K',(m,Cc))`] >>
  simp[gcrit_E_def, tag_mono_def] >> metis_tac[fagt_A_12_def]
QED
