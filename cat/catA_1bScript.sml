Theory catA_1b

Ancestors graph2_2 catA_1

(* Claim A.3-c1 p330 l4 | deps: Def A.1 | proof: book *)
Theorem fagt_A_3_c1:
  is_category Sets
Proof
rw[fagt_A_1_def, Sets_def] >> rw[FUN_EQ_THM] >> rw[]
QED

(* Def A.17 p334 l30 | deps: Def A.1 | proof: book *)
Theorem fagt_A_17_def:
  is_pushout C (A, B, Cc, D) (f, g) (f', g') <=>
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom A Cc /\
    f' IN C.hom Cc D /\ g' IN C.hom B D /\
    C.comp A Cc D f' g = C.comp A B D g' f /\
    (!X h k.
       X IN C.obj /\
       h IN C.hom B X /\ k IN C.hom Cc X /\
       C.comp A Cc X k g = C.comp A B X h f ==>
       ?!x. x IN C.hom D X /\
            C.comp D B X x g' = h /\
            C.comp D Cc X x f' = k)
Proof
  rw[fagt_2_16_def]
QED
