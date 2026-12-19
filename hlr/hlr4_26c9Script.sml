Theory hlr4_26c9

Ancestors hlr4_4 catA_1 catA_1b graph2_2 pred_set

(* Claim 4.26-c9 p96 l5 | deps: Def 4.9 | proof: book *)
Theorem fagt_4_26_c9:
  !(C : ('o,'m) cat) M A B Cc k r.
    is_adhesive_hlr_category C M /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    k IN C.hom A B /\ r IN C.hom B Cc /\
    k IN M /\ r IN M ==>
    C.comp A B Cc r k IN M
Proof
  rpt strip_tac >>
  qpat_x_assum `is_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_9_def]) >>
  metis_tac[]
QED
