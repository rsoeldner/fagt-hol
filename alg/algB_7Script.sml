Theory algB_7

Ancestors algB_1 pred_set list

Datatype:
  alg = <| carrier : 's -> 'a set ;
           opfn    : 'o -> 'a list -> 'a |>
End

(* Def B.7 p355 l9 | deps: Def B.1, Def B.2-u1 | proof: book *)
Definition fagt_B_7_def:
  is_alg (SIG : ('s, 'o) alg_sig) A <=>
    (!s. s NOTIN SIG.sorts ==> A.carrier s = EMPTY) /\
    (!w s op args.
       op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
       A.opfn op args IN A.carrier s) /\
    (!op args. (!w s. op IN SIG.ops (w, s) ==>
                 ~(LENGTH args = LENGTH w /\
                   (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)))) ==>
       A.opfn op args = ARB)
End
