Theory hlr5_14

Ancestors catA_1 pred_set

(* Def 5.14 p114 l38 | deps: Def 4.9, Def 4.13, Def A.26 | proof: book *)
Definition fagt_5_14_def:
  has_M_compatible_coproducts C M <=>
    (!A B. A IN C.obj /\ B IN C.obj ==>
       ?D iA iB. is_coproduct C (A,B,D) (iA,iB)) /\
    (!A B A' B' D D' iA iB iA' iB' f g h.
       is_coproduct C (A,B,D) (iA,iB) /\
       is_coproduct C (A',B',D') (iA',iB') /\
       f IN C.hom A A' /\ g IN C.hom B B' /\ f IN M /\ g IN M /\
       h IN C.hom D D' /\
       C.comp A D D' h iA = C.comp A A' D' iA' f /\
       C.comp B D D' h iB = C.comp B B' D' iB' g ==>
       h IN M)
End
