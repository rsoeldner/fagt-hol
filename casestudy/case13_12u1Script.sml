Theory case13_12u1

Ancestors case13_9 case13_8 case13_4 case13_1 agraph8_1 pred_set

(* Constr 13.12-u1 p268 l37 | deps: Def 13.8, Def 13.4, Def 13.9, Fact 13.10, Fact 13.11, Def 8.4, Def 13.1 | proof: book *)
Definition fagt_13_12_u1_def:
  fagt_13_12_u1 SIG (G : ('vg, 'eg, 'vd, 'ena, 'eea) egraph) D ty =
    (let eg = (\e. (ty.fVG (G.sourceG e), ty.fEG e, ty.fVG (G.targetG e))) in
     (<| fVG := ty.fVG; fVD := ty.fVD;
         fEG := (\e. if e IN G.EG then eg e else ARB);
         fENA := (\e. if e IN G.ENA then
                        (ty.fVG (G.sourceNA e), ty.fENA e, ty.fVD (G.targetNA e))
                      else ARB);
         fEEA := (\e. if e IN G.EEA then
                        (eg (G.sourceEA e), ty.fEEA e, ty.fVD (G.targetEA e))
                      else ARB) |>,
      (\s x. if x IN D.carrier s then x else ARB)))
End
