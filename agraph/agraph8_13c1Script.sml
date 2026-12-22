Theory agraph8_13c1

Ancestors agraph8_13c2 agraph8_12 agraph8_10 agraph8_5c1 agraph8_5c3 agraph8_5c2 agraph8_6 agraph8_4 agraph8_1 algB_7 algB_1 pred_set list

(* Claim 8.13-c1 p178 l24 | deps: Fact 8.12, Def 8.10, Ex 8.5, Ex 8.9 | proof: own *)
Theorem fagt_8_13_c1:
  (?AG3 f' g'. apo (ex813_G0, fagt_8_5_c2) (fagt_8_5_c3, fagt_8_5_c2)
                   (ex813_G2, fagt_8_5_c2) ex813_incl ex813_incl AG3 f' g') /\
  (!AG3 f' g'. apo (ex813_G0, fagt_8_5_c2) (fagt_8_5_c3, fagt_8_5_c2)
                   (ex813_G2, fagt_8_5_c2) ex813_incl ex813_incl AG3 f' g' ==>
               is_pushout (AGraphs dsig dsig_SD)
                 ((ex813_G0, fagt_8_5_c2), (fagt_8_5_c3, fagt_8_5_c2),
                  (ex813_G2, fagt_8_5_c2), AG3)
                 (ex813_incl, ex813_incl) (f', g'))
Proof
  metis_tac[fagt_8_13_c2]
QED
