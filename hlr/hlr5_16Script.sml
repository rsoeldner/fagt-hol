Theory hlr5_16

Ancestors hlr5_14 hlr5_1 hlr5_2 catA_1 pred_set

(* Def 5.16 p115 l9 | deps: Def 5.1, Def 5.2, Def 5.4, Def 5.14, Def A.26 | proof: book *)
Definition fagt_5_16_def:
  is_parallel_production C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (L,K,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) <=>
    is_production C M L1 K1 R1 l1 r1 /\ is_production C M L2 K2 R2 l2 r2 /\
    is_coproduct C (L1,L2,L) (iL1,iL2) /\
    is_coproduct C (K1,K2,K) (iK1,iK2) /\
    is_coproduct C (R1,R2,R) (iR1,iR2) /\
    l IN C.hom K L /\ r IN C.hom K R /\
    C.comp K1 K L l iK1 = C.comp K1 L1 L iL1 l1 /\
    C.comp K2 K L l iK2 = C.comp K2 L2 L iL2 l2 /\
    C.comp K1 K R r iK1 = C.comp K1 R1 R iR1 r1 /\
    C.comp K2 K R r iK2 = C.comp K2 R2 R iR2 r2
End

(* Def 5.16 p115 l17 | deps: Def 5.2, Def 5.16 | proof: book *)
Definition fagt_5_16_trans_def:
  is_parallel_direct_trans C M p1 p2 pp c1 c2 c3 G D H d <=>
    is_parallel_production C M p1 p2 pp c1 c2 c3 /\
    is_direct_trans C M pp (G,D,H) d
End
