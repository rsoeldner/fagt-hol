Theory hlr4_26c2

Ancestors catA_1 catA_1b graph2_2 hlr4_27 pred_set

(* Claim 4.26-c2 p96 l5 | deps: Def A.17, Def A.22 | proof: elsewhere *)
Theorem fagt_4_26_c2:
  !(C : ('o,'m) cat) A B f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    is_pushout C (A,B,A,B) (f, C.id A) (f, C.id B) /\
    is_pullback C (A,B,A,B) (f, C.id B) (f, C.id A)
Proof
  rpt strip_tac >> metis_tac[fagt_4_27]
QED
