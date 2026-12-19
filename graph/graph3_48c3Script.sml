Theory graph3_48c3

Ancestors graph2_1 graph2_2 graph3_4 graph3_4b

(* Claim 3.48-c3 p69 l10 | deps: Def 3.45, Def 3.48-u1, Claim 3.48-c1 | proof: own *)
Theorem fagt_3_48_c3:
  (!(L : ('v,'e) graph) (G : ('v,'e) graph) (m : ('v,'v,'e,'e) gmor)
    (X : ('v,'e) graph) (x : ('v,'v,'e,'e) gmor).
     wf_graph L /\ wf_graph G /\ wf_graph X /\ is_gmor L G m /\
     is_gmor L X x ==>
     (acon_sat L G m
        (acon_neg (acon_atom ({} : num set) X x (\i. ARB) (\i. ARB))) <=>
      ?p. gmor_inj X G p /\ gmor_comp L p x = m)) /\
  (!(TG : ('vt,'et) graph) (L : ('v,'e) graph) (tL : ('v,'vt,'e,'et) gmor)
    (G : ('v,'e) graph) (tG : ('v,'vt,'e,'et) gmor)
    (X : ('v,'e) graph) (tX : ('v,'vt,'e,'et) gmor)
    (x : ('v,'v,'e,'e) gmor) (m : ('v,'v,'e,'e) gmor).
     wf_graph L /\ wf_graph G /\ wf_graph X /\
     is_typed_graph TG L tL /\ is_typed_graph TG G tG /\
     is_typed_graph TG X tX /\
     is_typed_gmor TG L tL G tG m /\
     is_typed_gmor TG L tL X tX x ==>
     (tacon_sat TG L tL G tG m
        (tacon_neg (tacon_atom ({} : num set) X tX x (\i. ARB) (\i. ARB)
                      (\i. ARB))) <=>
      ?p. is_typed_gmor TG X tX G tG p /\ gmor_inj X G p /\
          gmor_comp L p x = m))
Proof
  conj_tac
  >- (rw[fagt_3_45_def] >> metis_tac[])
  >- (rw[tacon_sat_def] >> metis_tac[])
QED
