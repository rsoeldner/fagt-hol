Theory hlr4_26c19

Ancestors hlr4_4 hlr4_26c4 catA_1 catA_1b graph2_2 pred_set

(* Claim 4.26-c19 p96 l5 | deps: Def 4.9, Claim 4.26-c4 | proof: book *)
Theorem fagt_4_26_c19:
  !(C : ('o,'m) cat) M U B Cc D u u' x y W l' l.
    is_adhesive_hlr_category C M /\
    is_pullback C (U,B,Cc,D) (u,u') (x,y) /\
    u IN M /\ u' IN M /\
    W IN C.obj /\ l' IN C.hom W B /\ l IN C.hom W Cc /\
    C.comp W B D u' l' = C.comp W Cc D u l ==>
    x IN M /\ y IN M /\
    ?!h. h IN C.hom W U /\
         C.comp W U B x h = l' /\
         C.comp W U Cc y h = l
Proof
  rpt strip_tac >>
  qpat_x_assum `is_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_9_def]) >>
  metis_tac[fagt_4_26_c4]
QED
