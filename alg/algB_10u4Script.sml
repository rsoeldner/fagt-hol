Theory algB_10u4

Ancestors algB_5c1 algB_7 algB_1 pred_set list

(* characters are numbered 0..61 as in algebra C; a char is a singleton list, a string a list *)
(* Def B.10-u4 p356 l25 | deps: Def B.3-u3, Def B.7, Def B.10-u3 | proof: book *)
Definition fagt_B_10_u4_def:
  fagt_B_10_u4 =
    <| carrier := (\s. if s = STR_sort_char then {w | ?n. w = [n] /\ n < 62n}
                       else if s = STR_sort_string then {w | EVERY (\n. n < 62n) w}
                       else EMPTY) ;
       opfn := (\op args.
         case (op, args) of
           (STR_a, []) => [26n]
         | (STR_next, [[n]]) => [(n + 1) MOD 62]
         | (STR_empty, []) => []
         | (STR_concat, [s; t]) => s ++ t
         | (STR_ladd, [[x]; s]) => x :: s
         | (STR_first, [s]) => (case s of [] => [26n] | x :: _ => [x])
         | _ => ARB) |>
End
