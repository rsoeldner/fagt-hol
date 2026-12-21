Theory hlr7_7c1

Ancestors hlr7_6 hlr7_8

(* Claim 7.7-c1 p155 l3 | deps: Def 7.6, Def 7.8, Fact 7.9 | proof: book *)
Theorem fagt_7_7_c1:
  !(C : ('o,'m) cat) Mp L G X x m.
    L IN C.obj /\ G IN C.obj /\ X IN C.obj /\
    x IN C.hom L X /\ m IN C.hom L G ==>
    (acon_sat C Mp L G m
       (acon_atom ({} : 'i set) X x (\i. ARB) (\i. ARB)) <=>
     nac_sat C Mp L G m X x)
Proof
  rpt strip_tac >>
  simp[fagt_7_6_def, fagt_7_8_nac_def] >>
  metis_tac[]
QED
