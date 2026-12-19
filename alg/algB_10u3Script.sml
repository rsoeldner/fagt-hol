Theory algB_10u3

Ancestors algB_7 algB_1 pred_set list

(* characters are numbered 0..61: a..z = 0..25, A..Z = 26..51, 0..9 = 52..61 *)
(* Def B.10-u3 p356 l20 | deps: Def B.3-u2, Def B.7 | proof: book *)
Definition fagt_B_10_u3_def:
  fagt_B_10_u3 =
    <| carrier := (\s. if s = CHAR_sort_char then {n | n < 62n} else EMPTY) ;
       opfn := (\op args.
         case (op, args) of
           (CHAR_a, []) => 26n
         | (CHAR_next, [n]) => (n + 1) MOD 62
         | _ => ARB) |>
End
