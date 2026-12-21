Theory hlr7_4

Ancestors hlr6_29u1

(* Def 7.4 p153 l43 | deps: Def 7.2, Assum 6.29-u1 | proof: book *)
Definition fagt_7_4_def:
  nc_sat (C : ('o,'m) cat) Mp G P Cc a <=>
    G IN C.obj /\ P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\
    !p. p IN C.hom P G /\ p IN Mp ==>
        ~(?q. q IN C.hom Cc G /\ q IN Mp /\ C.comp P Cc G q a = p)
End
