Theory agraph9_17c1

Ancestors agraph9_17u1 pred_set sum

(* aux for 9.17-c1: the sum of two maps on a disjoint union, INL to INL and INR to INR *)
Definition sum_map_on_def:
  sum_map_on (f : 'a -> 'c) (g : 'b -> 'd) x =
    case x of INL a => INL (f a) | INR b => INR (g b)
End

(* aux for 9.17-c1: the sum of injective maps is injective on the disjoint union *)
Theorem fagt_9_17_c1_aux_inj:
  !f g A B.
    INJ f A (UNIV : 'c set) /\ INJ g B (UNIV : 'd set) ==>
    INJ (sum_map_on f g) (IMAGE INL A UNION IMAGE INR B) (UNIV : ('c + 'd) set)
Proof
  rw[INJ_DEF, sum_map_on_def] >> gvs[]
QED

(* aux for 9.17-c1: the sum map commutes with the injections *)
Theorem fagt_9_17_c1_aux_comm:
  !f g a b. sum_map_on f g (INL a) = INL (f a) /\ sum_map_on f g (INR b) = INR (g b)
Proof
  rw[sum_map_on_def]
QED
