Theory case13_3u1

Ancestors case13_21c2 case13_7c1 case13_1 algB_11on agraph8_7 agraph8_4 agraph8_1 graph2_1 algB_1 pred_set

(* graph nodes Screen=0 Figure=1 Circle=2 Rectangle=3 Line=4; data nodes Nat=0 Bool=1 *)
(* Constr 13.3-u1 p261 l13 | deps: Def 13.1 | proof: book *)
Definition fagt_13_3_u1_def:
  fagt_13_3_u1 = (c137_TG, final_alg_on I c1321_sig, c137_I, {1n})
End

(* aux for 13.3-u1: the nodes, edges and inheritance of Figs 13.1 and 13.2 *)
Theorem fagt_13_3_u1_aux_shape:
  c137_TG.VG = {0;1;2;3;4} /\ c137_TG.VD = {0;1} /\
  (* has : Screen -> Figure *)
  c137_TG.EG = {0} /\ c137_TG.sourceG 0 = 0 /\ c137_TG.targetG 0 = 1 /\
  (* visible : Figure -> Bool; x, y : Figure -> Nat *)
  c137_TG.ENA = count 10 /\
  c137_TG.sourceNA 0 = 1 /\ c137_TG.targetNA 0 = 1 /\
  c137_TG.sourceNA 1 = 1 /\ c137_TG.targetNA 1 = 0 /\
  c137_TG.sourceNA 2 = 1 /\ c137_TG.targetNA 2 = 0 /\
  (* height, width : Screen -> Nat *)
  c137_TG.sourceNA 3 = 0 /\ c137_TG.targetNA 3 = 0 /\
  c137_TG.sourceNA 4 = 0 /\ c137_TG.targetNA 4 = 0 /\
  (* radius : Circle -> Nat *)
  c137_TG.sourceNA 5 = 2 /\ c137_TG.targetNA 5 = 0 /\
  (* width, height : Rectangle -> Nat *)
  c137_TG.sourceNA 6 = 3 /\ c137_TG.targetNA 6 = 0 /\
  c137_TG.sourceNA 7 = 3 /\ c137_TG.targetNA 7 = 0 /\
  (* endx, endy : Line -> Nat *)
  c137_TG.sourceNA 8 = 4 /\ c137_TG.targetNA 8 = 0 /\
  c137_TG.sourceNA 9 = 4 /\ c137_TG.targetNA 9 = 0 /\
  (* id : has -> Nat *)
  c137_TG.EEA = {0} /\ c137_TG.sourceEA 0 = 0 /\ c137_TG.targetEA 0 = 0 /\
  (* inheritance Circle, Rectangle, Line -> Figure *)
  c137_I.V = {0;1;2;3;4} /\ c137_I.E = {0;1;2} /\
  c137_I.s 0 = 2 /\ c137_I.s 1 = 3 /\ c137_I.s 2 = 4 /\
  (!e. e IN c137_I.E ==> c137_I.t e = 1) /\
  (* the data sorts are Nat and Bool *)
  c1321_sig.sorts = {0;1}
Proof
  simp[c137_TG_def, c137_I_def, c1321_sig_def]
QED

(* Constr 13.3-u1 p261 l13 | deps: Def 13.1 | proof: book *)
Theorem fagt_13_3_u1_atgi:
  is_atgi c1321_sig {0;1} I c137_TG c137_I {1} /\
  fagt_13_3_u1 = (c137_TG, final_alg_on I c1321_sig, c137_I, {1n})
Proof
  simp[fagt_13_21_c2_aux_atgi, fagt_13_3_u1_def]
QED
