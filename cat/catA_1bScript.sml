Theory catA_1b

Ancestors graph2_2 catA_1

(* Claim A.3-c1 p330 l4 | deps: Def A.1 | proof: book *)
Theorem fagt_A_3_c1:
  is_category Sets
Proof
rw[fagt_A_1_def, Sets_def] >> rw[FUN_EQ_THM] >> rw[]
QED
