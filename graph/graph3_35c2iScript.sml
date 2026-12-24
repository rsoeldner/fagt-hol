Theory graph3_35c2i

Ancestors graph3_35c2h graph3_35c2g graph3_35c2f graph3_35c2d graph3_35c2c graph3_35c2b graph3_35c2a graph3_13 graph3_32 graph3_31 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1 catA_1b catA_1 pred_set relation

(* aux for 3.35-c2: the eight typed graphs of the derivation graph of MutualExclusion *)
Definition c2_states_def:
  c2_states = {(sf_S,sf_tS); (c2_A,c2_tA); (c2_B,c2_tB); (c2_C,c2_tC);
               (c2_A,c2_tE); (c2_C,c2_tC5); (c2_A,c2_tG); (c2_C,c2_tC7)}
End

(* aux for 3.35-c2: a typed graph isomorphic to one of the eight states *)
Definition c2_st_def:
  c2_st XX <=> ?YY i. YY IN c2_states /\ iso (GraphsTG ME_TG) XX YY i
End

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_st_0:
  (?i. iso (GraphsTG ME_TG) XX (sf_S,sf_tS) i) ==> c2_st XX
Proof
  rw[c2_st_def, c2_states_def] >> metis_tac[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_st_1:
  (?i. iso (GraphsTG ME_TG) XX (c2_A,c2_tA) i) ==> c2_st XX
Proof
  rw[c2_st_def, c2_states_def] >> metis_tac[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_st_2:
  (?i. iso (GraphsTG ME_TG) XX (c2_B,c2_tB) i) ==> c2_st XX
Proof
  rw[c2_st_def, c2_states_def] >> metis_tac[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_st_3:
  (?i. iso (GraphsTG ME_TG) XX (c2_C,c2_tC) i) ==> c2_st XX
Proof
  rw[c2_st_def, c2_states_def] >> metis_tac[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_st_4:
  (?i. iso (GraphsTG ME_TG) XX (c2_A,c2_tE) i) ==> c2_st XX
Proof
  rw[c2_st_def, c2_states_def] >> metis_tac[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_st_5:
  (?i. iso (GraphsTG ME_TG) XX (c2_C,c2_tC5) i) ==> c2_st XX
Proof
  rw[c2_st_def, c2_states_def] >> metis_tac[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_st_6:
  (?i. iso (GraphsTG ME_TG) XX (c2_A,c2_tG) i) ==> c2_st XX
Proof
  rw[c2_st_def, c2_states_def] >> metis_tac[]
QED

(* aux for 3.35-c2 *)
Theorem fagt_3_35_c2_aux_st_7:
  (?i. iso (GraphsTG ME_TG) XX (c2_C,c2_tC7) i) ==> c2_st XX
Proof
  rw[c2_st_def, c2_states_def] >> metis_tac[]
QED

(* aux for 3.35-c2: the result of a typed step is unique up to isomorphism (Fact 3.13 at num) *)
Theorem fagt_3_35_c2_aux_tuniq:
  tdpo_step ME_TG L tL K0 tK R tR l r (G : (num,num) graph) tG m D tD k f H tH n g /\
  tdpo_step ME_TG L tL K0 tK R tR l r G tG m D' tD' k' f' H' tH' n' g' ==>
  ?i. iso (GraphsTG ME_TG) (H,tH) (H',tH') i
Proof
  strip_tac >>
  `(G,tG) IN (GraphsTG ME_TG).obj /\ (H,tH) IN (GraphsTG ME_TG).obj /\
   (H',tH') IN (GraphsTG ME_TG).obj` by
    (fs[tdpo_step_def] >> metis_tac[fagt_A_17_def]) >>
  `wf_graph G /\ is_typed_graph ME_TG G tG /\ wf_graph H /\ is_typed_graph ME_TG H tH /\
   wf_graph H' /\ is_typed_graph ME_TG H' tH'` by fs[GraphsTG_def] >>
  assume_tac fagt_3_6_u1_aux_TG_wf >>
  qspecl_then [`ME_TG`,`L`,`tL`,`K0`,`tK`,`R`,`tR`,`l`,`r`,`G`,`tG`,`m`,
    `D`,`tD`,`k`,`f`,`H`,`tH`,`n`,`g`,`D'`,`tD'`,`k'`,`f'`,`H'`,`tH'`,`n'`,`g'`] mp_tac
    (MATCH_MP (Q.INST_TYPE [`:'v` |-> `:num`, `:'e` |-> `:num`] fagt_3_13_aux_tuniq)
       (CONJ INFINITE_NUM_UNIV INFINITE_NUM_UNIV)) >>
  simp[] >> strip_tac >>
  qexists_tac `j` >> simp[fagt_2_15_aux_21]
QED
