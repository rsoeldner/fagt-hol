Theory case13_21c2

Ancestors case13_7c1 case13_4 case13_1 agraph8_1 pred_set

(* aux for 13.21-c2: in c137 (Ex 13.3) Screen=0, Figure=1, Circle=2; Circle is in clan Figure, Screen is not, and Circle's visible, x, y edges lie in the abstract closure *)
Theorem fagt_13_21_c2_aux_clan:
  2 IN clan c137_I 1 /\ 0 NOTIN clan c137_I 1 /\ clan c137_I 2 = {2} /\
  (2n,0n,1n) IN (abstract_closure c137_I c137_TG).ENA /\
  (2n,1n,0n) IN (abstract_closure c137_I c137_TG).ENA /\
  (2n,2n,0n) IN (abstract_closure c137_I c137_TG).ENA /\
  (0n,0n,2n) IN (abstract_closure c137_I c137_TG).EG
Proof
  simp[c137_clan, c137_EG, c137_ENA]
QED
