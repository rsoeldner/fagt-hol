Theory case13_4

Ancestors case13_1 case13_1u1 agraph8_7 agraph8_4 agraph8_1 graph2_1 pred_set

(* Def 13.4 p262 l26 | deps: Def 13.1, Def 8.7, Def 8.1, Def 13.1-u1 | proof: book *)
Definition fagt_13_4_def:
  abstract_closure I (TG : ('vg, 'eg, 'vd, 'ena, 'eea) egraph) =
    <| VG := TG.VG;
       VD := TG.VD;
       EG := {(n1, e, n2) | e IN TG.EG /\ n1 IN clan I (TG.sourceG e) /\
                            n2 IN clan I (TG.targetG e)};
       ENA := {(n1, e, n2) | e IN TG.ENA /\ n1 IN clan I (TG.sourceNA e) /\
                             n2 = TG.targetNA e};
       EEA := {((n11, e1, n12), e, n2) | e IN TG.EEA /\ e1 = TG.sourceEA e /\
                  e1 IN TG.EG /\ n11 IN clan I (TG.sourceG e1) /\
                  n12 IN clan I (TG.targetG e1) /\ n2 = TG.targetEA e};
       sourceG := (\x. FST x);
       targetG := (\x. SND (SND x));
       sourceNA := (\x. FST x);
       targetNA := (\x. SND (SND x));
       sourceEA := (\x. FST x);
       targetEA := (\x. SND (SND x)) |>
End

(* Def 13.4 p262 l60 | deps: Def 13.4, Def 13.1 | proof: book *)
Definition fagt_13_4_concrete_def:
  concrete_closure I A
      (TG : ('vg, 'eg, 'vd, 'ena, 'eea) egraph) =
    let C = abstract_closure I TG in
    C with <| VG := TG.VG DIFF A;
              EG := {x | x IN C.EG /\ FST x IN TG.VG DIFF A /\
                         SND (SND x) IN TG.VG DIFF A};
              ENA := {x | x IN C.ENA /\ FST x IN TG.VG DIFF A};
              EEA := {x | x IN C.EEA /\
                          FST x IN {y | y IN C.EG /\ FST y IN TG.VG DIFF A /\
                                        SND (SND y) IN TG.VG DIFF A}} |>
End
