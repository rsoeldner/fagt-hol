Theory algB_15

Ancestors algB_7 algB_1 pred_set list

(* Def B.15 p358 l16 | deps: Def B.13, Def B.7, Def B.1 | proof: book; opfn is ARB on ill-fitting arguments, as is_alg (B.7) requires *)
(* Def B.15 p358 l16 | deps: Def B.13, Def B.7, Def B.1 | proof: book *)
  term_alg SIG X =
    <| carrier := fagt_B_13 SIG X ;
       opfn := (\op args.
         if ?w s. op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
                  (!i. i < LENGTH w ==> EL i args IN fagt_B_13 SIG X (EL i w))
         then (if args = []
               then TConst (@s. op IN SIG.ops ([], s)) op
               else TOp (@s. ?w. op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
                                 (!i. i < LENGTH w ==> EL i args IN fagt_B_13 SIG X (EL i w)))
                        op args)
         else ARB) |>
End
