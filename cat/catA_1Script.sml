Theory catA_1

Ancestors pred_set

Datatype:
  cat = <| obj : 'o set ;
           hom : 'o -> 'o -> 'm set ;
           id : 'o -> 'm ;
           comp : 'o -> 'o -> 'o -> 'm -> 'm -> 'm |>
End

(* Def 2.10 p25 l36 | deps: - | proof: book *)
Definition fagt_2_10_def:
  is_category (C : ('o, 'm) cat) <=>
    (!A. A IN C.obj ==> C.id A IN C.hom A A) /\
    (!A B Cc g f.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       g IN C.hom B Cc /\ f IN C.hom A B ==>
       C.comp A B Cc g f IN C.hom A Cc) /\
    (!A B Cc D f g h.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
       C.comp A B D (C.comp B Cc D h g) f =
       C.comp A Cc D h (C.comp A B Cc g f)) /\
    (!A B f.
       A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       C.comp A A B f (C.id A) = f /\
       C.comp A B B (C.id B) f = f)
End

(* Def A.1 p329 l20 | deps: - | proof: book *)
Theorem fagt_A_1_def:
  is_category (C : ('o, 'm) cat) <=>
    (!A. A IN C.obj ==> C.id A IN C.hom A A) /\
    (!A B Cc g f.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       g IN C.hom B Cc /\ f IN C.hom A B ==>
       C.comp A B Cc g f IN C.hom A Cc) /\
    (!A B Cc D f g h.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
       C.comp A B D (C.comp B Cc D h g) f =
       C.comp A Cc D h (C.comp A B Cc g f)) /\
    (!A B f.
       A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       C.comp A A B f (C.id A) = f /\
       C.comp A B B (C.id B) f = f)
Proof
  rw[fagt_2_10_def]
QED
