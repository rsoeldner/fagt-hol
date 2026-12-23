Theory hlr6_16

Ancestors hlr6_5 hlr6_1 hlr5_2 catA_1b catA_1 pred_set

(* aux for 6.16: base case n = 1, items 1-3 from Lemma 6.5 on the pushouts (7), (8) *)
Theorem fagt_6_16_aux_base:
  !(C : ('o,'m) cat) M M' G G' G1 G1' D D' B Cc k f g d f' g' k1 b0 u c0.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    po_closed_along_M C M M' /\ pb_closed_along_M C M M' /\
    (!X Y h. X IN C.obj /\ Y IN C.obj /\ h IN C.hom X Y /\ h IN M' ==>
             ?B0 C0 b1 u0 c1. is_initial_pushout C M X Y h B0 C0 b1 u0 c1) /\
    is_initial_pushout C M G G' k B Cc b0 u c0 /\ k IN M' /\
    is_pushout C (D,G,D',G') (f,d) (f',k) /\ f IN M /\
    is_pushout C (D,G1,D',G1') (g,d) (g',k1) /\ g IN M ==>
    ?b c'. b IN C.hom B D /\ b IN M /\ C.comp B D G f b = b0 /\
           d IN M' /\ k1 IN M' /\
           is_initial_pushout C M D D' d B Cc b u c' /\
           is_initial_pushout C M G1 G1' k1 B Cc
             (C.comp B D G1 g b) u (C.comp Cc D' G1' g' c')
Proof
  rpt strip_tac >>
  qspecl_then [`C`,`M`,`M'`,`G`,`G'`,`G1`,`G1'`,`D`,`D'`,`B`,`Cc`,`k`,`f`,`g`,
                `d`,`f'`,`g'`,`k1`,`b0`,`u`,`c0`] mp_tac fagt_6_5 >>
  impl_tac >- simp[] >> metis_tac[]
QED
