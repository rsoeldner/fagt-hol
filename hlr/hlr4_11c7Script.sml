Theory hlr4_11c7

Ancestors hlr4_4 hlr4_1 catA_1b catA_1 graph2_2

(* Claim 4.11-c7 p87 l20 | deps: Def 4.5, Def 4.9, Claim 4.11-c6 | proof: own *)
Theorem fagt_4_11_c7:
  !(C : ('o,'m) cat) A B Cc D m f n g.
    is_adhesive_category C /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
    (mono C A B m \/ mono C A Cc f) ==>
    is_van_kampen_square C A B Cc D m f g n
Proof
  rpt strip_tac >>
  qpat_x_assum `is_adhesive_category C` (strip_assume_tac o REWRITE_RULE [fagt_4_5_def]) >>
  first_x_assum irule >> metis_tac[]
QED
