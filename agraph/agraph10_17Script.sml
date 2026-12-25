Theory agraph10_17

Ancestors agraph10_13 agraph10_2 agraph9_2 agraph8_14 agraph8_10 agraph8_8
  agraph8_7 agraph8_6 agraph8_4 agraph8_1 hlr6_26 hlr6_24 hlr6_9 hlr5_4
  hlr5_2 hlr5_1 catA_1b catA_1 pred_set pair list

(* Def 10.17 p218 l47 | deps: Def 10.13, Def 10.2, Fact 8.14, Def 6.26 | proof: book *)
Definition fagt_10_17_def:
  attr_strictly_confluent_pair SIG Sd zc TG P E' M'
      p1 p2 K (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) <=>
    attr_critical_pair SIG Sd zc TG E' M' p1 p2 K
      (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) /\
    ?K' ts1 ts2 N3 N4 v3 w3 v4 w4 N z1 z2 z3 z4.
      K' IN (AGraphs_ATG SIG Sd zc TG).obj /\
      attr_derived_span SIG Sd zc TG ts1 P1 N3 K' v3 w3 /\
      attr_derived_span SIG Sd zc TG ts2 P2 N4 K' v4 w4 /\
      (!x. MEM x ts1 ==> FST x IN P) /\
      (!x. MEM x ts2 ==> FST x IN P) /\
      is_pullback (AGraphs_ATG SIG Sd zc TG)
        (N,D1,D2,K) (f2,f1) (z1,z2) /\
      z3 IN (AGraphs_ATG SIG Sd zc TG).hom N N3 /\
      z4 IN (AGraphs_ATG SIG Sd zc TG).hom N N4 /\
      (AGraphs_ATG SIG Sd zc TG).comp N D1 P1 g1 z1 =
      (AGraphs_ATG SIG Sd zc TG).comp N N3 P1 v3 z3 /\
      (AGraphs_ATG SIG Sd zc TG).comp N D2 P2 g2 z2 =
      (AGraphs_ATG SIG Sd zc TG).comp N N4 P2 v4 z4 /\
      (AGraphs_ATG SIG Sd zc TG).comp N N3 K' w3 z3 =
      (AGraphs_ATG SIG Sd zc TG).comp N N4 K' w4 z4
End
