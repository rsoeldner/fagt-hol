Theory agraph9_22u2

Ancestors agraph9_23 agraph9_23c agraph9_23b agraph9_23a agraph9_22c1 agraph9_17u1 agraph8_8 agraph8_6 catA_1

(* Constr 9.22-u2 p197 l12 | deps: Fact 9.23, Constr 9.22-u1, Constr 9.21-u1, Def 9.20, Def B.15, Def 8.7 | proof: book *)
Definition fagt_9_22_u2_def:
  fagt_9_22_u2 SIG Sd zc TG (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) iX1 iX2 D0 i0
               A1 A2 Cc f1 f2 K e1 e2 m <=>
    ?G1 D1 t1 G2 D2 t2 G3 D3 t3 p1 h1 p2 h2.
      A1 = ((G1,D1),t1) /\ A2 = ((G2,D2),t2) /\ Cc = ((G3,D3),t3) /\
      f1 = (A1,((p1,h1),Cc)) /\ f2 = (A2,((p2,h2),Cc)) /\
      f1 IN (AGraphs_ATG SIG Sd zc TG).hom A1 Cc /\
      f2 IN (AGraphs_ATG SIG Sd zc TG).hom A2 Cc /\
      f923_hyp SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 p1 h1 p2 h2 D0 i0 /\
      let v = c922_asg iX1 iX2 h1 h2 in
      let G0 = f923_G0 Sd D0 D3 i0 X1 X2 v G1 G2 G3 p1 p2 in
      let mm = f923_m SIG Sd X1 X2 i0 D0 D3 v G0 in
      K = ((G0,D0), (AGraphs SIG Sd).comp (G0,D0) (G3,D3) (TG, final_alg_on zc SIG) t3 mm) /\
      e1 = (A1, (f923_lift Sd G1 D1 p1 (f923_eD SIG X1 iX1 D1 D0 i0 X1 X2 v INL), K)) /\
      e2 = (A2, (f923_lift Sd G2 D2 p2 (f923_eD SIG X2 iX2 D2 D0 i0 X1 X2 v INR), K)) /\
      m = (K, (mm, Cc))
End
