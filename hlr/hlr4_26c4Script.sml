Theory hlr4_26c4

Ancestors catA_1 catA_1b graph2_2 pred_set

(* Claim 4.26-c4 p96 l5 | deps: Def A.22 | proof: book *)
Theorem fagt_4_26_c4:
  !(C : ('o,'m) cat) A B Cc D f g f' g' X l' l.
    is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
    X IN C.obj /\
    l' IN C.hom X B /\ l IN C.hom X Cc /\
    C.comp X B D g l' = C.comp X Cc D f l ==>
    ?!h. h IN C.hom X A /\
         C.comp X A B f' h = l' /\
         C.comp X A Cc g' h = l
Proof
  rpt strip_tac >> fs[fagt_A_22_def]
QED
