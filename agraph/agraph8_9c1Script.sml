Theory agraph8_9c1

Ancestors algB_11on algB_11 algB_7 algB_1 pred_set

(* Claim 8.9-c1 p176 l1 | deps: Def B.11, Ex 8.5 | proof: book *)
Theorem fagt_8_9_c1:
  !(SIG : ('s, 'o) alg_sig) s.
    s IN SIG.sorts ==> (final_alg_on I SIG).carrier s = {s}
Proof
  rw[final_alg_on_carrier]
QED
