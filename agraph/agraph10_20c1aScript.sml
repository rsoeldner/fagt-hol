Theory agraph10_20c1a

Ancestors agraph10_17 agraph10_16c2a agraph10_13 agraph10_2 agraph9_2 agraph9_6u1 agraph12_2c3 agraph10_16c3a agraph8_8 catA_1 pred_set list

(* aux for 10.20-c1: G => H by one direct transformation with production p of MethodModeling *)
Definition c1020_step_def:
  c1020_step (A,L,K,R,l,r) G H <=>
    ?m D k f n g. attr_dpo_step mm_sig mm_SD I mm_TG A L K R l r G m D k f H n g
End

(* aux for 10.20-c1: a critical pair of p1, p2 whose overlap has an M'_2 morphism into a graph of the language *)
Definition c1020_cp_def:
  c1020_cp p1 p2 Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) <=>
    attr_critical_pair mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG) (agM2 mm_sig mm_SD I mm_TG)
      p1 p2 Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) /\
    ?G m. G IN typed_attr_language fagt_9_6_u1 /\
          m IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom Q G /\ m IN agM2 mm_sig mm_SD I mm_TG
End

(* aux for 10.20-c1: the pair is joined by derivations with productions r1 from P1 and r2 from P2, kept part of K mapped equally (Def 10.17) *)
Definition c1020_sj_def:
  c1020_sj Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) r1 r2 <=>
    ?K' ts1 ts2 N3 N4 v3 w3 v4 w4 N z1 z2 z3 z4.
      K' IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
      attr_derived_span mm_sig mm_SD I mm_TG ts1 P1 N3 K' v3 w3 /\
      attr_derived_span mm_sig mm_SD I mm_TG ts2 P2 N4 K' v4 w4 /\
      MAP FST ts1 = r1 /\ MAP FST ts2 = r2 /\
      is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (N,D1,D2,Q) (f2,f1) (z1,z2) /\
      z3 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom N N3 /\
      z4 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom N N4 /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D1 P1 g1 z1 =
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N N3 P1 v3 z3 /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D2 P2 g2 z2 =
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N N4 P2 v4 z4 /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N N3 K' w3 z3 =
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N N4 K' w4 z4
End

(* aux for 10.20-c1: case (1), corrected: P1 =>aP X1 =>exch X <=aP P2 *)
Definition c1020_c1_def:
  c1020_c1 <=> !Q c1 c2. c1020_cp mm_addParameter mm_addParameter Q c1 c2 ==>
    c1020_sj Q c1 c2 [mm_addParameter; mm_exchangeParameter] [mm_addParameter]
End

(* aux for 10.20-c1: the printed case (1) fails: no aP step from P1 and none from P2 reach isomorphic graphs *)
Definition c1020_c1r_def:
  c1020_c1r <=>
    ?Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2.
      c1020_cp mm_addParameter mm_addParameter Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) /\
      ~?X1 X2 i. c1020_step mm_addParameter P1 X1 /\ c1020_step mm_addParameter P2 X2 /\
                 iso (AGraphs_ATG mm_sig mm_SD I mm_TG) X1 X2 i
End

(* aux for 10.20-c1: case (2): P1 =>exch X' =>cNP X <=aP P2, and the mirror pair *)
Definition c1020_c2_def:
  c1020_c2 <=>
    (!Q c1 c2. c1020_cp mm_addParameter mm_checkNewParameter Q c1 c2 ==>
       c1020_sj Q c1 c2 [mm_exchangeParameter; mm_checkNewParameter] [mm_addParameter]) /\
    (!Q c1 c2. c1020_cp mm_checkNewParameter mm_addParameter Q c1 c2 ==>
       c1020_sj Q c1 c2 [mm_addParameter] [mm_exchangeParameter; mm_checkNewParameter])
End

(* aux for 10.20-c1: case (3): P1 =>aP X <=aP P2, and P1 iso P2 when both matches give n the same value *)
Definition c1020_c3_def:
  c1020_c3 <=>
    !Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2.
      c1020_cp mm_checkNewParameter mm_checkNewParameter Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) ==>
      c1020_sj Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) [mm_addParameter] [mm_addParameter] /\
      (SND o1 (MM_sort DS_nat) mm_vn = SND o2 (MM_sort DS_nat) mm_vn ==>
       ?i. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) P1 P2 i)
End

(* aux for 10.20-c1: case (4): P2 =>exch K =>cNP P1, and the mirror pair *)
Definition c1020_c4_def:
  c1020_c4 <=>
    (!Q c1 c2. c1020_cp mm_checkNewParameter mm_exchangeParameter Q c1 c2 ==>
       c1020_sj Q c1 c2 [] [mm_exchangeParameter; mm_checkNewParameter]) /\
    (!Q c1 c2. c1020_cp mm_exchangeParameter mm_checkNewParameter Q c1 c2 ==>
       c1020_sj Q c1 c2 [mm_exchangeParameter; mm_checkNewParameter] [])
End

(* aux for 10.20-c1: case (5): P1 =>exch K <=exch P2 *)
Definition c1020_c5_def:
  c1020_c5 <=>
    !Q c1 c2. c1020_cp mm_exchangeParameter mm_exchangeParameter Q c1 c2 ==>
      c1020_sj Q c1 c2 [mm_exchangeParameter] [mm_exchangeParameter]
End

(* aux for 10.20-c1: the joins of 10.20-c1 are strict confluence (Def 10.17) of the critical pair *)
Theorem fagt_10_20_c1_aux_sj:
  !p1 p2 Q c1 c2 r1 r2.
    c1020_cp p1 p2 Q c1 c2 /\ c1020_sj Q c1 c2 r1 r2 /\
    (!x. MEM x r1 ==> x IN mm_P) /\ (!x. MEM x r2 ==> x IN mm_P) ==>
    attr_strictly_confluent_pair mm_sig mm_SD I mm_TG mm_P
      (agE2p mm_sig mm_SD I mm_TG) (agM2 mm_sig mm_SD I mm_TG) p1 p2 Q c1 c2
Proof
  rpt gen_tac >> PairCases_on `c1` >> PairCases_on `c2` >>
  simp[c1020_cp_def, c1020_sj_def, fagt_10_17_def] >> strip_tac >>
  rpt (goal_assum (first_assum o mp_then Any mp_tac)) >>
  rpt (pop_assum mp_tac) >> rw[] >> gvs[MEM_MAP] >> metis_tac[]
QED
