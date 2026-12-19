Theory hlr4_26c8

Ancestors hlr4_4 catA_1 catA_1b graph2_2 pred_set

(* Claim 4.26-c8 p96 l5 | deps: Def 4.9 | proof: book *)
Theorem fagt_4_26_c8:
  !(C : ('o,'m) cat) M A B Cc D w x r y.
    is_adhesive_hlr_category C M /\
    is_pullback C (A,B,Cc,D) (w,x) (r,y) ==>
    (w IN M ==> r IN M) /\ (x IN M ==> y IN M)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_9_def]) >>
  metis_tac[]
QED
