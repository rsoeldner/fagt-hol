Theory hlr6_5

Ancestors hlr6_5u2 hlr6_4 hlr6_5u1 hlr6_6u1 hlr6_1 hlr4_13 hlr4_4 catA_1b catA_1 pred_set

(* Lem 6.5 p127 l53 | deps: Lem 6.5-u1, Lem 6.5-u2, Def 6.6-u1, Def 6.1, Thm 4.26, Lem A.21, Def 4.9, Def 4.13 | proof: book *)
Theorem fagt_6_5:
  !(C : ('o,'m) cat) M M' G0 G0' G1 G1' D D' B Cc h0 d0 d1 d n0 n1 h1 b0 u c0.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    po_closed_along_M C M M' /\ pb_closed_along_M C M M' /\
    (!X Y f. X IN C.obj /\ Y IN C.obj /\ f IN C.hom X Y /\ f IN M' ==>
             ?B0 C0 b0 u0 c0. is_initial_pushout C M X Y f B0 C0 b0 u0 c0) /\
    is_initial_pushout C M G0 G0' h0 B Cc b0 u c0 /\ h0 IN M' /\
    is_pushout C (D,G0,D',G0') (d0,d) (n0,h0) /\ d0 IN M /\
    is_pushout C (D,G1,D',G1') (d1,d) (n1,h1) /\ d1 IN M ==>
    (?b c'. b IN C.hom B D /\ c' IN C.hom Cc D' /\ b IN M /\ c' IN M /\
            C.comp B D G0 d0 b = b0 /\
            C.comp Cc D' G0' n0 c' = c0 /\
            d IN M' /\
            is_initial_pushout C M D D' d B Cc b u c' /\
            h1 IN M' /\
            is_initial_pushout C M G1 G1' h1 B Cc
              (C.comp B D G1 d1 b) u (C.comp Cc D' G1' n1 c'))
Proof
  rpt gen_tac >> strip_tac >>
  `?b' c'. b' IN C.hom B D /\ c' IN C.hom Cc D' /\ b' IN M /\ c' IN M /\
           C.comp B D G0 d0 b' = b0 /\ C.comp Cc D' G0' n0 c' = c0 /\
           d IN M' /\ is_initial_pushout C M D D' d B Cc b' u c'` by
    (mp_tac (Q.SPECL [`C`,`M`,`M'`,`G0`,`G0'`,`D`,`D'`,`B`,`Cc`,`h0`,`d`,`d0`,`n0`,`b0`,`u`,`c0`] fagt_6_5_u1) >>
     impl_tac >- fs[] >> simp[]) >>
  `h1 IN M' /\ is_initial_pushout C M G1 G1' h1 B Cc (C.comp B D G1 d1 b') u (C.comp Cc D' G1' n1 c')` by
    (mp_tac (Q.SPECL [`C`,`M`,`M'`,`D`,`D'`,`G1`,`G1'`,`B`,`Cc`,`d`,`h1`,`d1`,`n1`,`b'`,`u`,`c'`] fagt_6_5_u2) >>
     impl_tac >- fs[] >> simp[]) >>
  metis_tac[]
QED
