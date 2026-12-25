Theory agraph10_20c2

Ancestors agraph10_20c2a agraph10_20c1 agraph10_20c1a agraph9_6u1

(* Claim 10.20-c2 p220 l32 | deps: Claim 10.20-c1, Claim 10.16-c2, Def 10.17, Remark 10.19 (10.19-c1, 10.19-c2), Ex 9.6 | proof: own *)
Theorem fagt_10_20_c2:
  (!p1 p2 Q c1 c2.
     p1 IN mm_P /\ p2 IN mm_P /\ c1020_cp p1 p2 Q c1 c2 ==>
     attr_strictly_confluent_pair mm_sig mm_SD I mm_TG mm_P
       (agE2p mm_sig mm_SD I mm_TG) (agM2 mm_sig mm_SD I mm_TG) p1 p2 Q c1 c2) /\
  !G H1 H2.
    G IN typed_attr_language fagt_9_6_u1 /\
    attr_gt_direct mm_sig mm_SD I mm_TG mm_P G H1 /\
    attr_gt_direct mm_sig mm_SD I mm_TG mm_P G H2 ==>
    ?X. attr_gt_star mm_sig mm_SD I mm_TG mm_P H1 X /\
        attr_gt_star mm_sig mm_SD I mm_TG mm_P H2 X
Proof
  strip_assume_tac fagt_10_20_c1 >>
  metis_tac[fagt_10_20_c2_aux_scp, fagt_10_20_c2_aux_lc]
QED
