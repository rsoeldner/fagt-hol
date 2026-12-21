Theory hlr7_3c1

Ancestors hlr6_29u1

(* Claim 7.3-c1 p153 l30 | deps: Assum 6.29-u1, Def 7.2 | proof: book *)
Theorem fagt_7_3_c1:
  !(C : ('o,'m) cat) Mp P Cc G a p q.
    is_category C /\ mprime_comp_decomp_closed C Mp /\
    P IN C.obj /\ Cc IN C.obj /\ G IN C.obj /\
    a IN C.hom P Cc /\ p IN C.hom P G /\ q IN C.hom Cc G /\
    p IN Mp /\ q IN Mp /\ C.comp P Cc G q a = p ==>
    a IN Mp
Proof
  rpt strip_tac >>
  fs[fagt_6_29_u1_comp_def] >>
  first_x_assum (qspecl_then [`P`,`Cc`,`G`,`a`,`q`] mp_tac) >>
  simp[] >> metis_tac[]
QED
