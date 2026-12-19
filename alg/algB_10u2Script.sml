Theory algB_10u2

Ancestors algB_7 algB_1 pred_set list

Datatype:
  abc_letter = LET_a | LET_b | LET_c
End

(* Def B.10-u2 p356 l3 | deps: Def B.3-u1, Def B.7 | proof: book *)
Definition fagt_B_10_u2_def:
  fagt_B_10_u2 =
    <| carrier := (\s. if s = NAT_sort_nat then UNIV else EMPTY) ;
       opfn := (\op args.
         case (op, args) of
           (NAT_zero, []) => ([] : abc_letter list)
         | (NAT_succ, [w]) => LET_a :: w
         | (NAT_add, [v; w]) => v ++ w
         | (NAT_mult, [v; w]) => FLAT (REPLICATE (LENGTH w) v)
         | _ => ARB) |>
End
