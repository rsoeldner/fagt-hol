Theory agraph10_20c1a

Ancestors agraph10_16c2a agraph10_13 agraph9_2 agraph9_6u1 agraph12_2c3 agraph10_16c3a agraph8_8 catA_1 pred_set

(* aux for 10.20-c1: G => H by one direct transformation with production p of MethodModeling *)
Definition c1020_step_def:
  c1020_step (A,L,K,R,l,r) G H <=>
    ?m D k f n g. attr_dpo_step mm_sig mm_SD I mm_TG A L K R l r G m D k f H n g
End

(* aux for 10.20-c1: P1 <= Q => P2 with matches o1, o2 is a critical pair of p1, p2 whose overlap has an M'_2 morphism into a graph of the language *)
Definition c1020_cp_def:
  c1020_cp p1 p2 Q o1 P1 o2 P2 <=>
    ?D1 k1 f1 n1 g1 D2 k2 f2 n2 g2 G m.
      attr_critical_pair mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG) (agM2 mm_sig mm_SD I mm_TG)
        p1 p2 Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) /\
      G IN typed_attr_language fagt_9_6_u1 /\
      m IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom Q G /\ m IN agM2 mm_sig mm_SD I mm_TG
End
