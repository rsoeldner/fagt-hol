Theory algB_9

Ancestors algB_8 algB_7 algB_1 catA_1 pred_set list

(* Def B.9 p355 l27 | deps: Def B.7, Def B.8, Def A.1 | proof: book *)
Definition fagt_B_9_def:
  Alg SIG =
    <| obj := {A | is_alg SIG A} ;
       hom := (\A B. {h | is_hom SIG A B h}) ;
       id := (\A. \s x. if x IN A.carrier s then x else ARB) ;
       comp := (\A B Cc g f. \s x. if x IN A.carrier s then g s (f s x) else ARB) |>
End
