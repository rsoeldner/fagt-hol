Theory case13_2c1

Ancestors case13_1 graph2_1 relation pred_set

(* Claim 13.2-c1 p261 l12 | deps: Def 13.1 | proof: own *)
Theorem fagt_13_2_c1:
  !(I : ('vg, 'ei) graph) x y.
    x IN clan I y ==> clan I x SUBSET clan I y
Proof
  rw[fagt_13_1_clan_def, SUBSET_DEF] >>
  metis_tac[RTC_TRANSITIVE, transitive_def]
QED
