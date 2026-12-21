Theory hlr7_8

Ancestors hlr6_29u1

(* Def 7.8 p155 l14 | deps: Def 7.6, Assum 6.29-u1 | proof: book *)
Definition fagt_7_8_nac_def:
  nac_sat (C : ('o,'m) cat) Mp L G m X x <=>
     L IN C.obj /\ G IN C.obj /\ X IN C.obj /\
     m IN C.hom L G /\ x IN C.hom L X /\
     ~(?p. p IN C.hom X G /\ p IN Mp /\ C.comp L X G p x = m)
End

(* Def 7.8 p155 l25 | deps: Def 7.6, Assum 6.29-u1 | proof: book *)
Definition fagt_7_8_def:
  nacon_sat (C : ('o,'m) cat) Mp L G m X x I Cf xif <=>
     L IN C.obj /\ G IN C.obj /\ X IN C.obj /\
     m IN C.hom L G /\ x IN C.hom L X /\
     (!i. i IN I ==> Cf i IN C.obj /\ xif i IN C.hom X (Cf i)) /\
     (!p. p IN C.hom X G /\ p IN Mp /\ C.comp L X G p x = m ==>
          ~(?i q. i IN I /\ q IN C.hom (Cf i) G /\ q IN Mp /\
                 C.comp X (Cf i) G q (xif i) = p))
End
