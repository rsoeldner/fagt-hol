Theory hlr4_27

Ancestors catA_1b catA_1 graph2_2 pred_set

(* Fact 4.27 p97 l32 | deps: Def A.17, Def A.22, Def A.12, Def 4.9, Def 4.13 | proof: own *)
Theorem fagt_4_27:
  !(C : ('o,'m) cat) A B f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    is_pushout C (A,B,A,B) (f, C.id A) (f, C.id B) /\
    is_pullback C (A,B,A,B) (f, C.id B) (f, C.id A) /\
    (mono C A B f ==>
     is_pullback C (A,A,A,B) (f,f) (C.id A, C.id A))
Proof
  rpt strip_tac >>
  `C.id A IN C.hom A A /\ C.id B IN C.hom B B` by fs[fagt_2_10_def] >>
  `C.comp A A B f (C.id A) = f /\ C.comp A B B (C.id B) f = f` by
    fs[fagt_2_10_def] >>
  `!X h. X IN C.obj /\ h IN C.hom X A ==> C.comp X A A (C.id A) h = h /\ C.comp X X A h (C.id X) = h` by
    fs[fagt_2_10_def] >>
  `!X h. X IN C.obj /\ h IN C.hom A X ==> C.comp A A X h (C.id A) = h` by
    fs[fagt_2_10_def] >>
  `!X h. X IN C.obj /\ h IN C.hom B X ==> C.comp B B X h (C.id B) = h` by
    fs[fagt_2_10_def] >>
  `!X h. X IN C.obj /\ h IN C.hom X B ==> C.comp X B B (C.id B) h = h` by
    fs[fagt_2_10_def] >>
  `!X h. X IN C.obj /\ h IN C.hom X A ==> C.comp X A A (C.id A) h = h` by
    fs[fagt_2_10_def] >>
  rpt conj_tac
  >- (rw[fagt_2_16_def, EXISTS_UNIQUE_THM] >> rpt strip_tac >>
      TRY (qexists_tac `h` >> rw[] >> NO_TAC) >>
      metis_tac[])
  >- (rw[fagt_2_22_def, EXISTS_UNIQUE_THM] >> rpt strip_tac >>
      TRY (qexists_tac `k` >> rw[] >> NO_TAC) >>
      metis_tac[])
  >- (rw[fagt_2_22_def, EXISTS_UNIQUE_THM] >> rpt strip_tac >>
      TRY (qexists_tac `h` >> rw[] >> NO_TAC) >>
      fs[fagt_A_12_def] >> metis_tac[])
QED
