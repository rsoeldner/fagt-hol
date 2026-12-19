Theory agraph8_6

Ancestors agraph8_4 agraph8_1 algB_8 algB_7 algB_1 catA_1 pred_set

(* Def 8.6 p174 l60 | deps: Def 8.4, Def 8.3, Def B.9 | proof: book *)
Definition fagt_8_6_def:
  AGraphs SIG Sd =
    <| obj := {P | is_attr_graph SIG Sd (FST P) (SND P)};
       hom := (\P Q. {f | is_attr_gmor SIG Sd (FST P) (SND P) (FST Q) (SND Q)
                                       (FST f) (SND f)});
       id := (\P. (egmor_id (FST P),
                   (\s x. if x IN (SND P).carrier s then x else ARB)));
       comp := (\P Q R g f.
                  (egmor_comp (FST P) (FST g) (FST f),
                   (\s x. if x IN (SND P).carrier s
                          then (SND g) s ((SND f) s x) else ARB))) |>
End
