Theory case13_9

Ancestors algB_11on case13_8 case13_4 case13_1 agraph8_1 algB_11 algB_7 pred_set

(* Def 13.9 p267 l3 | deps: Def 13.4, Def 13.1, Def 13.8 | proof: book *)
Definition fagt_13_9_def:
  fagt_13_9 zc SIG =
    (<| fVG := (\v. v); fVD := (\v. v);
        fEG := (\x. FST (SND x));
        fENA := (\x. FST (SND x));
        fEEA := (\x. FST (SND x)) |>,
     (\s x. if x IN (final_alg_on zc SIG).carrier s then x else ARB))
End
