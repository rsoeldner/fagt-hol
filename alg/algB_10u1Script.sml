Theory algB_10u1

Ancestors algB_7 algB_1 pred_set list

(* Def B.10-u1 p355 l32 | deps: Def B.3-u1, Def B.7 | proof: book *)
Definition fagt_B_10_u1_def:
  fagt_B_10_u1 =
    <| carrier := (\s. if s = NAT_sort_nat then UNIV else EMPTY) ;
       opfn := (\op args.
         case (op, args) of
           (NAT_zero, []) => (0n)
         | (NAT_succ, [x]) => x + 1
         | (NAT_add, [x; y]) => x + y
         | (NAT_mult, [x; y]) => x * y
         | _ => ARB) |>
End
