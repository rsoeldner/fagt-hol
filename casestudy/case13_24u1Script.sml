Theory case13_24u1

Ancestors case13_23 case13_12 case13_12u1 case13_16 case13_9 case13_8 case13_4 case13_1 agraph8_4 pred_set

(* Constr 13.24-u1 p279 l36 | deps: Thm 13.24, Thm 13.12, Def 13.16, Def 13.9, Def 13.4, Def 13.23, Def 9.4, Def 12.5 | proof: book *)
Definition fagt_13_24_u1_def:
  (* P-hat: all concrete productions with respect to the productions in P *)
  atgi_phat SIG Sd zc TG Ig A P =
    {(p,(tL,tK,tR),NACbar) |
       ?L K R l r tyL tyK tyR NAC.
         p = (L,K,R,l,r,(tyL,tyK,tyR),NAC) /\ p IN P /\
         fagt_13_16_concrete SIG Sd zc TG Ig A L K R l r (tyL,tyK,tyR) NAC
           (tL,tK,tR) NACbar}
End

(* Constr 13.24-u1 p279 l40 | deps: Thm 13.12, Def 13.9 | proof: book *)
Definition fagt_13_24_u1_lift_def:
  (* the lift of a clan morphism along u_ATG (unique by Thm 13.12) *)
  atgi_lift SIG Sd zc TG Ig A G D ty =
    @f. is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg_on zc SIG)
          (FST f) (SND f) /\
        (!s x. x NOTIN D.carrier s ==> SND f s x = ARB) /\
        egmor_comp G (FST (fagt_13_9 zc SIG)) (FST f) = ty
End

(* Constr 13.24-u1 p280 l3 | deps: Constr 13.24-u1, Thm 13.12, Def 13.23 | proof: book *)
Definition fagt_13_24_u1_tyG_def:
  atgi_tyG_bar SIG Sd zc TG Ig A G DG tyG =
    atgi_lift SIG Sd zc TG Ig A G DG tyG
End

(* Constr 13.24-u1 p280 l6 | deps: Constr 13.24-u1, Thm 13.12, Def 13.16 | proof: book *)
Definition fagt_13_24_u1_pbar_def:
  atgi_pbar SIG Sd zc TG Ig A P =
    (\q. ?p L Kg R l r tyL tyK tyR NAC tL tK tR NACbar.
       p = (L,Kg,R,l,r,(tyL,tyK,tyR),NAC) /\ p IN P /\
       (p,(tL,tK,tR),NACbar) IN atgi_phat SIG Sd zc TG Ig A P /\
       q = (p,
            (atgi_lift SIG Sd zc TG Ig A (FST L) (SND L) tL,
             atgi_lift SIG Sd zc TG Ig A (FST Kg) (SND Kg) tK,
             atgi_lift SIG Sd zc TG Ig A (FST R) (SND R) tR),
            {(N,DN,nm,atgi_lift SIG Sd zc TG Ig A N DN tN) |
               (N,DN,nm,tN) IN NACbar}))
End
