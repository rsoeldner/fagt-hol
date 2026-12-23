Theory case13_24u1

Ancestors case13_23 case13_12 case13_12u1 case13_16 case13_9 case13_8 case13_4 case13_1 agraph8_4 pred_set

(* Constr 13.24-u1 p279 l36 | deps: Thm 13.24, Thm 13.12, Def 13.16, Def 13.9, Def 13.4, Def 13.23, Def 9.4, Def 12.5 | proof: book *)
Definition fagt_13_24_u1_def:
  (* P-hat: all concrete productions with respect to the productions in P *)
  atgi_phat SIG Sd TG Ig A P =
    {(p,(tL,tK,tR),NACbar) |
       ?L K R l r tyL tyK tyR NAC.
         p = (L,K,R,l,r,(tyL,tyK,tyR),NAC) /\ p IN P /\
         fagt_13_16_concrete SIG Sd TG Ig A L K R l r (tyL,tyK,tyR) NAC
           (tL,tK,tR) NACbar}
End

(* Constr 13.24-u1 p279 l40 | deps: Thm 13.12, Def 13.9 | proof: book *)
Definition fagt_13_24_u1_lift_def:
  (* the lift of a clan morphism along u_ATG (unique by Thm 13.12) *)
  atgi_lift SIG Sd TG Ig A G D ty =
    @f. is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg SIG)
          (FST f) (SND f) /\
        (!s x. x NOTIN D.carrier s ==> SND f s x = ARB) /\
        egmor_comp G (FST (fagt_13_9 SIG)) (FST f) = ty
End
