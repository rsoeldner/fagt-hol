Theory agraph11_17

Ancestors algB_7 algB_1 pred_set list

(* aux for 11.17: X is a family of subcarriers of A closed under all operations of SIG *)
Definition f1117_closed_def:
  f1117_closed SIG A X <=>
    (!s. X s SUBSET A.carrier s) /\
    (!w s op args.
       op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN X (EL i w)) ==>
       A.opfn op args IN X s)
End

(* aux for 11.17: the intersection of a nonempty family of closed subcarriers is closed *)
Theorem fagt_11_17_aux_inter:
  !SIG A Fs. Fs <> {} /\ (!X. X IN Fs ==> f1117_closed SIG A X) ==>
    f1117_closed SIG A (\s. BIGINTER {X s | X IN Fs})
Proof
  rw[f1117_closed_def, SUBSET_DEF, PULL_EXISTS] >-
   (`?X. X IN Fs` by metis_tac[MEMBER_NOT_EMPTY] >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 11.17: A itself is closed when A is a SIG-algebra *)
Theorem fagt_11_17_aux_top:
  !SIG A. is_alg SIG A ==> f1117_closed SIG A A.carrier
Proof
  rw[f1117_closed_def, fagt_B_7_def] >> metis_tac[]
QED
