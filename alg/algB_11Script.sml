Theory algB_11

Ancestors algB_7 algB_1 pred_set list

(* Def B.11 p356 l46 | deps: Def B.1, Def B.7, Def B.2-u1 | proof: book *)
Definition fagt_B_11_def:
  final_alg (SIG : ('s, 'o) alg_sig) =
    <| carrier := (\s. if s IN SIG.sorts then {s} else EMPTY) ;
       opfn := (\op args.
         if ?w s. op IN SIG.ops (w, s) /\ args = w
         then (@s. ?w. op IN SIG.ops (w, s) /\ args = w)
         else ARB) |>
End
