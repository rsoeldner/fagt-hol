Theory case13_23

Ancestors case13_18 case13_16 case13_8 case13_1 relation pred_set

(* Def 13.23 p279 l21 | deps: Def 13.1, Def 13.8, Def 13.16, Def 13.17, Def 13.18, Lem 13.20 | proof: book *)
Definition fagt_13_23_def:
  atgi_grammar SIG Sd zc TG Ig A G tyG P <=>
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG /\
    (!p. p IN P ==>
       ?L K R l r tyL tyK tyR NAC.
         p = (L,K,R,l,r,(tyL,tyK,tyR),NAC) /\
         fagt_13_16 SIG Sd zc TG Ig A L K R l r (tyL,tyK,tyR) NAC)
End

(* Def 13.23 p279 l30 | deps: Def 13.23, Def 13.18 | proof: book *)
Definition fagt_13_23_step_def:
  atgi_step SIG Sd zc TG Ig A Mp P (G,tyG) (H,tyH) <=>
    ?L K R l r tyL tyK tyR NAC m D k l' r' m' tyD.
      (L,K,R,l,r,(tyL,tyK,tyR),NAC) IN P /\
      fagt_13_18_trans SIG Sd zc TG Ig A Mp L K R l r tyL tyR NAC G tyG m D H
        k l' r' m' tyD tyH
End

(* Def 13.23 p279 l33 | deps: Def 13.23 | proof: book *)
Definition fagt_13_23_lang_def:
  atgi_language SIG Sd zc TG Ig A Mp G tyG P =
    {(H,tyH) | RTC (atgi_step SIG Sd zc TG Ig A Mp P) (G,tyG) (H,tyH)}
End
