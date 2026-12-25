Theory agraph10_20c1

Ancestors agraph10_20c1a agraph10_16c2a agraph9_6u1 agraph9_2 catA_1 pred_set

(* Claim 10.20-c1 p220 l4 | deps: Claim 10.16-c2, Def 10.13, Def 9.2, Ex 9.6 | proof: own *)
Theorem fagt_10_20_c1:
  (!Q o1 P1 o2 P2. c1020_cp mm_addParameter mm_addParameter Q o1 P1 o2 P2 ==>
     ?X1 X. c1020_step mm_addParameter P1 X1 /\ c1020_step mm_exchangeParameter X1 X /\
            c1020_step mm_addParameter P2 X) /\
  (!Q o1 P1 o2 P2. c1020_cp mm_addParameter mm_checkNewParameter Q o1 P1 o2 P2 ==>
     ?X' X. c1020_step mm_exchangeParameter P1 X' /\ c1020_step mm_checkNewParameter X' X /\
            c1020_step mm_addParameter P2 X) /\
  (!Q o1 P1 o2 P2. c1020_cp mm_checkNewParameter mm_addParameter Q o1 P1 o2 P2 ==>
     ?X' X. c1020_step mm_exchangeParameter P2 X' /\ c1020_step mm_checkNewParameter X' X /\
            c1020_step mm_addParameter P1 X) /\
  (!Q o1 P1 o2 P2. c1020_cp mm_checkNewParameter mm_checkNewParameter Q o1 P1 o2 P2 ==>
     (?X. c1020_step mm_addParameter P1 X /\ c1020_step mm_addParameter P2 X) /\
     (SND o1 (MM_sort DS_nat) mm_vn = SND o2 (MM_sort DS_nat) mm_vn ==>
      ?i. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) P1 P2 i)) /\
  (!Q o1 P1 o2 P2. c1020_cp mm_checkNewParameter mm_exchangeParameter Q o1 P1 o2 P2 ==>
     c1020_step mm_exchangeParameter P2 Q /\ c1020_step mm_checkNewParameter Q P1) /\
  (!Q o1 P1 o2 P2. c1020_cp mm_exchangeParameter mm_checkNewParameter Q o1 P1 o2 P2 ==>
     c1020_step mm_exchangeParameter P1 Q /\ c1020_step mm_checkNewParameter Q P2) /\
  (!Q o1 P1 o2 P2. c1020_cp mm_exchangeParameter mm_exchangeParameter Q o1 P1 o2 P2 ==>
     c1020_step mm_exchangeParameter P1 Q /\ c1020_step mm_exchangeParameter P2 Q) /\
  (?Q o1 P1 o2 P2. c1020_cp mm_addParameter mm_addParameter Q o1 P1 o2 P2 /\
     ~?X1 X2 i. c1020_step mm_addParameter P1 X1 /\ c1020_step mm_addParameter P2 X2 /\
                iso (AGraphs_ATG mm_sig mm_SD I mm_TG) X1 X2 i)
Proof
  cheat
QED
