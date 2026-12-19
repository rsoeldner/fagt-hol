Theory case13_7c1

Ancestors case13_4 case13_1 graph2_1 agraph8_1 relation pred_set

(* nodes: S=0 F=1 C=2 R=3 L=4; data: Nat=0 Bool=1 *)
Definition c137_I_def:
  c137_I : (num, num) graph =
    <| V := {0;1;2;3;4}; E := {0;1;2};
       s := (\e. e + 2); t := (\e. 1) |>
End

(* edges NA: 0 visible,1 x,2 y,3 height1,4 width1,5 radius,6 width2,7 height2,8 endx,9 endy *)
Definition c137_TG_def:
  c137_TG : (num, num, num, num, num) egraph =
    <| VG := {0;1;2;3;4}; VD := {0;1}; EG := {0}; ENA := count 10; EEA := {0};
       sourceG := (\e. 0); targetG := (\e. 1);
       sourceNA := (\e. if e = 0 \/ e = 1 \/ e = 2 then 1
                        else if e = 3 \/ e = 4 then 0
                        else if e = 5 then 2 else if e = 6 \/ e = 7 then 3 else 4);
       targetNA := (\e. if e = 0 then 1 else 0);
       sourceEA := (\e. 0); targetEA := (\e. 0) |>
End

Theorem c137_rtc:
  !a b. RTC (\a b. ?e. e IN c137_I.E /\ c137_I.s e = a /\ c137_I.t e = b) a b <=>
        a = b \/ ((a = 2 \/ a = 3 \/ a = 4) /\ b = 1)
Proof
  rpt gen_tac >> eq_tac
  >- (qid_spec_tac `b` >> qid_spec_tac `a` >>
      ho_match_mp_tac RTC_INDUCT >> rw[c137_I_def] >> rw[] >>
      fs[] >> rw[] >> fs[])
  >- (rw[] >- rw[RTC_REFL] >>
      irule RTC_SINGLE >> rw[c137_I_def] >>
      qexists_tac `a - 2` >> rw[])
QED

Theorem c137_clan:
  clan c137_I 1 = {1;2;3;4} /\ (!x. x IN {0;2;3;4} ==> clan c137_I x = {x})
Proof
  rw[fagt_13_1_clan_def, c137_rtc, c137_I_def, EXTENSION] >>
  rw[EQ_IMP_THM] >> fs[] >> rw[] >> fs[]
QED

Theorem c137_EG:
  (abstract_closure c137_I c137_TG).EG = {(0,0,x) | x IN {1;2;3;4}}
Proof
  simp[fagt_13_4_def, c137_TG_def, EXTENSION] >>
  `clan c137_I 0 = {0}` by simp[c137_clan] >>
  `clan c137_I 1 = {1;2;3;4}` by simp[c137_clan] >>
  rw[EQ_IMP_THM] >> fs[] >> metis_tac[]
QED

Theorem c137_EEA:
  (abstract_closure c137_I c137_TG).EEA = {((0,0,x),0,0) | x IN {1;2;3;4}}
Proof
  simp[fagt_13_4_def, c137_TG_def, EXTENSION] >>
  `clan c137_I 0 = {0}` by simp[c137_clan] >>
  `clan c137_I 1 = {1;2;3;4}` by simp[c137_clan] >>
  rw[EQ_IMP_THM] >> fs[] >> metis_tac[]
QED

Theorem c137_ENA:
  (abstract_closure c137_I c137_TG).ENA =
    {(n,0,1) | n IN {1;2;3;4}} UNION {(n,1,0) | n IN {1;2;3;4}} UNION
    {(n,2,0) | n IN {1;2;3;4}} UNION {(0,3,0); (0,4,0); (2,5,0); (3,6,0);
                                       (3,7,0); (4,8,0); (4,9,0)}
Proof
  simp[fagt_13_4_def, c137_TG_def, EXTENSION] >>
  `clan c137_I 0 = {0}` by simp[c137_clan] >>
  `clan c137_I 1 = {1;2;3;4}` by simp[c137_clan] >>
  `clan c137_I 2 = {2}` by simp[c137_clan] >>
  `clan c137_I 3 = {3}` by simp[c137_clan] >>
  `clan c137_I 4 = {4}` by simp[c137_clan] >>
  strip_tac >> eq_tac
  >- (strip_tac >> BasicProvers.VAR_EQ_TAC >>
      `e = 0 \/ e = 1 \/ e = 2 \/ e = 3 \/ e = 4 \/ e = 5 \/ e = 6 \/ e = 7 \/ e = 8 \/ e = 9`
        by DECIDE_TAC >>
      pop_assum strip_assume_tac >> BasicProvers.VAR_EQ_TAC >> fs[] >> rfs[])
  >- (strip_tac >> gvs[] >>
      TRY (qexistsl_tac [`n`, `0`] >> simp[] >> NO_TAC) >>
      TRY (qexistsl_tac [`n`, `1`] >> simp[] >> NO_TAC) >>
      TRY (qexistsl_tac [`n`, `2`] >> simp[] >> NO_TAC) >>
      TRY (qexistsl_tac [`0`, `3`] >> simp[] >> NO_TAC) >>
      TRY (qexistsl_tac [`0`, `4`] >> simp[] >> NO_TAC) >>
      TRY (qexistsl_tac [`2`, `5`] >> simp[] >> NO_TAC) >>
      TRY (qexistsl_tac [`3`, `6`] >> simp[] >> NO_TAC) >>
      TRY (qexistsl_tac [`3`, `7`] >> simp[] >> NO_TAC) >>
      TRY (qexistsl_tac [`4`, `8`] >> simp[] >> NO_TAC) >>
      TRY (qexistsl_tac [`4`, `9`] >> simp[] >> NO_TAC))
QED

(* Claim 13.7-c1 p264 l50 | deps: Def 13.4, Def 13.1, Ex 13.3 | proof: own *)
Theorem fagt_13_7_c1:
  clan c137_I 1 = {1;2;3;4} /\
  (!x. x IN {0;2;3;4} ==> clan c137_I x = {x}) /\
  (abstract_closure c137_I c137_TG).EG = {(0,0,x) | x IN {1;2;3;4}} /\
  (abstract_closure c137_I c137_TG).EEA = {((0,0,x),0,0) | x IN {1;2;3;4}} /\
  (abstract_closure c137_I c137_TG).ENA =
    {(n,0,1) | n IN {1;2;3;4}} UNION {(n,1,0) | n IN {1;2;3;4}} UNION
    {(n,2,0) | n IN {1;2;3;4}} UNION {(0,3,0); (0,4,0); (2,5,0); (3,6,0);
                                       (3,7,0); (4,8,0); (4,9,0)}
Proof
  simp[c137_clan, c137_EG, c137_EEA, c137_ENA]
QED
