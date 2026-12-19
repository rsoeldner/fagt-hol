Theory case13_7c2

Ancestors case13_7c1 case13_4 case13_1 graph2_1 agraph8_1 pred_set

Theorem c137b_EG:
  (concrete_closure c137_I {1} c137_TG).EG = {(0,0,x) | x IN {2;3;4}}
Proof
  simp[fagt_13_4_concrete_def, c137_EG] >>
  simp[c137_TG_def, EXTENSION] >>
  rw[EQ_IMP_THM] >> gvs[]
QED

Theorem c137b_EEA:
  (concrete_closure c137_I {1} c137_TG).EEA = {((0,0,x),0,0) | x IN {2;3;4}}
Proof
  simp[fagt_13_4_concrete_def, c137_EG, c137_EEA] >>
  simp[c137_TG_def, EXTENSION] >>
  rw[EQ_IMP_THM] >> gvs[]
QED

Theorem c137b_ENA:
  (concrete_closure c137_I {1} c137_TG).ENA =
    (abstract_closure c137_I c137_TG).ENA DIFF {(1,0,1); (1,1,0); (1,2,0)}
Proof
  simp[fagt_13_4_concrete_def, c137_ENA] >>
  simp[c137_TG_def, EXTENSION] >>
  rw[EQ_IMP_THM] >> gvs[]
QED

(* Claim 13.7-c2 p265 l15 | deps: Def 13.4, Ex 13.7 | proof: own *)
Theorem fagt_13_7_c2:
  (concrete_closure c137_I {1} c137_TG).VG = {0;2;3;4} /\
  (concrete_closure c137_I {1} c137_TG).VD = {0;1} /\
  (concrete_closure c137_I {1} c137_TG).EG = {(0,0,x) | x IN {2;3;4}} /\
  (concrete_closure c137_I {1} c137_TG).EEA = {((0,0,x),0,0) | x IN {2;3;4}} /\
  (concrete_closure c137_I {1} c137_TG).ENA =
    (abstract_closure c137_I c137_TG).ENA DIFF {(1,0,1); (1,1,0); (1,2,0)}
Proof
  simp[c137b_EG, c137b_EEA, c137b_ENA] >>
  simp[fagt_13_4_concrete_def, c137_TG_def, fagt_13_4_def]
QED
