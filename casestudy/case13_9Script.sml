Theory case13_9

Ancestors case13_8 case13_4 case13_1 agraph8_1 pred_set

(* Def 13.9 p267 l3 | deps: Def 13.4, Def 13.1, Def 13.8 | proof: book *)
Definition fagt_13_9_def:
  universal_clan_morphism =
    <| fVG := (\v. v); fVD := (\v. v);
       fEG := (\x. FST (SND x));
       fENA := (\x. FST (SND x));
       fEEA := (\x. FST (SND x)) |>
End
