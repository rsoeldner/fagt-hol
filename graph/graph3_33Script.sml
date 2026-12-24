Theory graph3_33

Ancestors graph3_32u1 graph3_22 hlr5_2 hlr5_1 graph3_2 graph3_1 graph2_2 graph2_1 catA_1b catA_1 pred_set

(* aux for 3.33: a direct graph transformation is a direct transformation in Graphs *)
Theorem fagt_3_33_aux_dpo:
  !(L : ('v,'e) graph) K R l r G m D k f H n g.
    dpo_step L K R l r G m D k f H n g ==>
    is_direct_trans Graphs gr322_M (L,K,R,l,r) (G,D,H) (m,k,n,f,g)
Proof
  rpt gen_tac >> REWRITE_TAC [fagt_3_2_def, fagt_5_2_def, fagt_5_1_def] >>
  strip_tac >> asm_rewrite_tac[] >>
  qpat_x_assum `is_pushout _ (_,L,D,G) _ _` (strip_assume_tac o
    REWRITE_RULE [fagt_A_17_def]) >>
  qpat_x_assum `is_pushout _ (_,R,D,H) _ _` (strip_assume_tac o
    REWRITE_RULE [fagt_A_17_def]) >>
  fs[fagt_3_1_def, gr322_M_def] >> metis_tac[]
QED
