Theory algB_15

Ancestors algB_7 algB_1 pred_set list

(* Def B.15 p358 l16 | deps: Def B.13, Def B.7, Def B.1 | proof: book *)
Definition fagt_B_15_def:
  term_alg SIG X =
    <| carrier := fagt_B_13 SIG X ;
       opfn := (\op args.
         if args = []
         then TConst (@s. op IN SIG.ops ([], s)) op
         else TOp (@s. ?w. op IN SIG.ops (w, s)) op args) |>
End
