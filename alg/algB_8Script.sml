Theory algB_8

Ancestors algB_7 algB_1 pred_set list

(* Def B.8 p355 l20 | deps: Def B.7, Def B.1 | proof: book *)
Definition fagt_B_8_def:
  is_hom SIG A B h <=>
    is_alg SIG A /\ is_alg SIG B /\
    (!s x. x IN A.carrier s ==> h s x IN B.carrier s) /\
    (!s x. x NOTIN A.carrier s ==> h s x = ARB) /\
    (!w s op args.
       op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
       h s (A.opfn op args) =
       B.opfn op (GENLIST (\i. h (EL i w) (EL i args)) (LENGTH w)))
End
