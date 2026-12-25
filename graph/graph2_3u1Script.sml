Theory graph2_3u1

Ancestors graph2_1 pred_set

(* nodes u, v, x, y are 0, 1, 2, 3; edges a, b are 0, 1 *)
(* Constr 2.3-u1 p22 l3 | deps: Def 2.1 | proof: book *)
Definition fagt_2_3_u1_def:
  fagt_2_3_u1 = <| V := {0n; 1n; 2n; 3n} ; E := {0n; 1n} ;
                   s := \e. if e = 0 \/ e = 1 then 0n else ARB ;
                   t := \e. if e = 0 \/ e = 1 then 1n else ARB |>
End

(* Constr 2.3-u1 p22 l13 | deps: Def 2.1 | proof: book *)
Theorem fagt_2_3_u1_wf:
  wf_graph fagt_2_3_u1 /\
  fagt_2_3_u1.V = {0; 1; 2; 3} /\ fagt_2_3_u1.E = {0; 1} /\
  fagt_2_3_u1.s 0 = 0 /\ fagt_2_3_u1.s 1 = 0 /\
  fagt_2_3_u1.t 0 = 1 /\ fagt_2_3_u1.t 1 = 1 /\
  (!e. e IN fagt_2_3_u1.E ==> fagt_2_3_u1.s e <> 2 /\ fagt_2_3_u1.t e <> 2 /\
                               fagt_2_3_u1.s e <> 3 /\ fagt_2_3_u1.t e <> 3)
Proof
  simp[fagt_2_1_def, fagt_2_3_u1_def] >> rw[] >> simp[]
QED
