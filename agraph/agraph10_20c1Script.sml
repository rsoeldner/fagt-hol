Theory agraph10_20c1

Ancestors agraph10_20c1a agraph10_20c1c1 agraph10_20c1s3 agraph10_20c1c2 agraph10_20c1c3b agraph10_20c1x2

(* Claim 10.20-c1 p220 l4 | deps: Claim 10.16-c2, Def 10.17, Def 10.13, Def 10.2, Def 9.2, Ex 9.6 | proof: own *)
Theorem fagt_10_20_c1:
  c1020_c1 /\ c1020_c1r /\ c1020_c2 /\ c1020_c3 /\ c1020_c4 /\ c1020_c5
Proof
  simp[fagt_10_20_c1_aux_c1, fagt_10_20_c1_aux_c1r, fagt_10_20_c1_aux_c2, fagt_10_20_c1_aux_c3,
       fagt_10_20_c1_aux_c4, fagt_10_20_c1_aux_c5]
QED
