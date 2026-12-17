Theory catA_1b

Ancestors graph2_2 catA_1

(* Def A.22 p336 l40 | deps: Def A.1 | proof: book *)
Theorem fagt_A_22_def:
  is_pullback C (A, B, Cc, D) (f, g) (f', g') <=>
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom Cc D /\ g IN C.hom B D /\
    f' IN C.hom A B /\ g' IN C.hom A Cc /\
    C.comp A B D g f' = C.comp A Cc D f g' /\
    (!X h k.
       X IN C.obj /\
       h IN C.hom X B /\ k IN C.hom X Cc /\
       C.comp X Cc D f k = C.comp X B D g h ==>
       ?!x. x IN C.hom X A /\
            C.comp X A B f' x = h /\
            C.comp X A Cc g' x = k)
Proof
  rw[fagt_2_22_def]
QED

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
            C.comp B D X x g' = h /\
            C.comp Cc D X x f' = k)
Proof
  rw[fagt_2_16_def]
QED

(* Claim A.3-c4 p330 l18 | deps: Def 2.1, Def 2.4, Fact 2.5, Def A.1 | proof: own *)
Theorem fagt_A_3_c4:
  is_category Graphs /\
  (!G. G IN Graphs.obj <=> wf_graph G) /\
  (!G H f. f IN Graphs.hom G H <=> is_gmor G H f) /\
  (!G H K g f. Graphs.comp G H K g f = gmor_comp G g f) /\
  (!G. Graphs.id G = gmor_id G)
Proof
  rw[fagt_2_12_c2, Graphs_def]
QED

(* Claim A.3-c5 p330 l21 | deps: Def 2.6, Def A.1, Ex A.3, Ex A.6 | proof: own *)
Theorem fagt_A_3_c5:
  !TG. is_category (GraphsTG TG)
Proof
  ACCEPT_TAC fagt_2_12_c3
QED
