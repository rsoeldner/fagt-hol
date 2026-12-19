Theory hlr4_8u1

Ancestors hlr4_4 hlr4_1 catA_1

(* aux for 4.8-u1: m : E -> A is an equalizer of f, g : A -> B *)
Definition is_equalizer_def:
  is_equalizer C E A B m f g <=>
    E IN C.obj /\ A IN C.obj /\ B IN C.obj /\
    m IN C.hom E A /\ f IN C.hom A B /\ g IN C.hom A B /\
    C.comp E A B f m = C.comp E A B g m /\
    (!X h. X IN C.obj /\ h IN C.hom X A /\
           C.comp X A B f h = C.comp X A B g h ==>
           ?!u. u IN C.hom X E /\ C.comp X E A m u = h)
End

(* Def 4.8-u1 p85 l31 | deps: Def 4.5, Def 4.1, Def A.12 | proof: book *)
Definition fagt_4_8_u1_def:
  regular_mono C E A m <=>
    ?B f g. is_equalizer C E A B m f g
End

(* Def 4.8-u1 p85 l31 | deps: Def 4.5, Def 4.1, Def A.12 | proof: book *)
Definition fagt_4_8_u1_quasiadhesive_def:
  is_quasiadhesive_category C <=>
    (!A B Cc m f.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       m IN C.hom A B /\ f IN C.hom A Cc /\
       (regular_mono C A B m \/ regular_mono C A Cc f) ==>
       ?D f' g'. is_pushout C (A,B,Cc,D) (m,f) (f',g')) /\
    (!B Cc D f g.
       B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom Cc D /\ g IN C.hom B D ==>
       ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) /\
    (!A B Cc D m f g n.
       is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
       (regular_mono C A B m \/ regular_mono C A Cc f) ==>
       is_van_kampen_square C A B Cc D m f g n)
End
