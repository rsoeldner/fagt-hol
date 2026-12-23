Theory hlr6_28

Ancestors catA_1 pred_set

(* aux for 6.28: b'3 = z3 o b3 satisfies v3 o b'3 = w1 o b1, from (2) and z1 o b3 = b1 *)
Theorem fagt_6_28_aux_cons:
  !(C : ('o,'m) cat) B N N1 N3 P1 b3 z1 z3 v3 w1 b1.
    is_category C /\ B IN C.obj /\ N IN C.obj /\ N1 IN C.obj /\
    N3 IN C.obj /\ P1 IN C.obj /\
    b3 IN C.hom B N /\ z1 IN C.hom N N1 /\ z3 IN C.hom N N3 /\
    v3 IN C.hom N3 P1 /\ w1 IN C.hom N1 P1 /\
    C.comp N N3 P1 v3 z3 = C.comp N N1 P1 w1 z1 /\
    C.comp B N N1 z1 b3 = b1 ==>
    C.comp B N3 P1 v3 (C.comp B N N3 z3 b3) = C.comp B N1 P1 w1 b1
Proof
  rpt strip_tac >> fs[fagt_A_1_def] >>
  `C.comp B N3 P1 v3 (C.comp B N N3 z3 b3) = C.comp B N P1 (C.comp N N3 P1 v3 z3) b3`
    by metis_tac[] >>
  `C.comp B N1 P1 w1 (C.comp B N N1 z1 b3) = C.comp B N P1 (C.comp N N1 P1 w1 z1) b3`
    by metis_tac[] >>
  metis_tac[]
QED
