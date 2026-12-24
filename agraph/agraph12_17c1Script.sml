Theory agraph12_17c1

Ancestors agraph12_21 agraph12_15 agraph12_6c1 agraph12_3c1 agraph12_2c3 agraph12_2c2 hlr6_21c1 hlr7_8 agraph12_5 agraph9_4 agraph9_2 agraph9_1 agraph4_11c9 agraph4_11c8 agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_3 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 numpair arithmetic list pred_set

(* aux for 12.17-c1: the signature NAT of Ex 9.22 with the sort nat named 0 *)
Definition f1217_sig_def:
  f1217_sig =
    <| sorts := {0n};
       ops := \(w,s).
         if s = 0n then
           if w = [] then {NAT_zero}
           else if w = [0n] then {NAT_succ}
           else if w = [0n; 0n] then {NAT_add}
           else EMPTY
         else EMPTY |>
End

(* aux for 12.17-c1: the algebra N of the natural numbers *)
Definition f1217_N_def:
  f1217_N =
    <| carrier := (\s. if s = 0n then (UNIV : num set) else {}) ;
       opfn := (\op args.
         case (op, args) of
           (NAT_zero, []) => 0n
         | (NAT_succ, [x]) => x + 1
         | (NAT_add, [x; y]) => x + y
         | _ => ARB) |>
End

(* aux for 12.17-c1: a copy of T_NAT({x}) on the numbers, x = 0, zero = 1, succ t = 2t+2, add t u = 2<t,u>+3 *)
Definition f1217_T_def:
  f1217_T =
    <| carrier := (\s. if s = 0n then (UNIV : num set) else {}) ;
       opfn := (\op args.
         case (op, args) of
           (NAT_zero, []) => 1n
         | (NAT_succ, [x]) => 2 * x + 2
         | (NAT_add, [x; y]) => 2 * (x *, y) + 3
         | _ => ARB) |>
End

(* aux for 12.17-c1: the value in N of a term of the copy when x is assigned k *)
Definition f1217_ev_def:
  f1217_ev (k : num) (n : num) =
    if n = 0 then k
    else if n = 1 then 0
    else if EVEN n then f1217_ev k ((n - 2) DIV 2) + 1
    else f1217_ev k (nfst ((n - 3) DIV 2)) + f1217_ev k (nsnd ((n - 3) DIV 2))
Termination
  WF_REL_TAC `measure SND` >> rw[] >>
  TRY (irule LESS_EQ_LESS_TRANS >> qexists_tac `(n - 3) DIV 2` >>
       simp[nsnd_le, nfst_le, DIV_LT_X] >> NO_TAC) >>
  simp[DIV_LT_X]
End

(* aux for 12.17-c1: the homomorphism from the copy to N that sends x to k *)
Definition f1217_evh_def:
  f1217_evh k = (\(s : num) (n : num). if s = 0 then f1217_ev k n else ARB)
End

(* aux for 12.17-c1: NAT is a signature *)
Theorem fagt_12_17_c1_aux_sig:
  wf_sig f1217_sig
Proof
  simp[fagt_B_1_def, f1217_sig_def] >> conj_tac
  >- (rpt gen_tac >> rw[] >> fs[SUBSET_DEF] >> rw[] >>
      Cases_on `w` >> fs[] >> Cases_on `t` >> fs[] >> Cases_on `t'` >> fs[] >>
      metis_tac[])
  >- (rpt gen_tac >> rw[] >> fs[] >> rw[DISJOINT_DEF, EXTENSION] >> metis_tac[])
QED

(* aux for 12.17-c1: the operations of NAT *)
Theorem fagt_12_17_c1_aux_ops:
  !op w s. op IN f1217_sig.ops (w,s) <=>
           s = 0 /\ (w = [] /\ op = NAT_zero \/ w = [0] /\ op = NAT_succ \/
                     w = [0;0] /\ op = NAT_add)
Proof
  rw[f1217_sig_def] >> metis_tac[]
QED

(* aux for 12.17-c1: both algebras have all numbers as elements of sort nat *)
Theorem fagt_12_17_c1_aux_car:
  f1217_N.carrier s = (if s = 0 then UNIV else {}) /\
  f1217_T.carrier s = (if s = 0 then UNIV else {})
Proof
  simp[f1217_N_def, f1217_T_def]
QED

(* aux for 12.17-c1: N and the copy of T_NAT({x}) are NAT-algebras *)
Theorem fagt_12_17_c1_aux_alg:
  is_alg f1217_sig f1217_N /\ is_alg f1217_sig f1217_T
Proof
  simp[fagt_B_7_def, fagt_12_17_c1_aux_ops, fagt_12_17_c1_aux_car] >> rpt conj_tac >>
  TRY (simp[f1217_sig_def] >> NO_TAC) >>
  TRY (rw[] >> NO_TAC) >>
  rpt strip_tac >> simp[f1217_N_def, f1217_T_def] >>
  Cases_on `op` >> Cases_on `args` >> simp[] >>
  TRY (Cases_on `t` >> simp[]) >> TRY (Cases_on `t'` >> simp[]) >>
  TRY (Cases_on `t''` >> simp[]) >>
  CCONTR_TAC >> fs[] >>
  TRY (first_x_assum (qspec_then `[]` mp_tac) >> simp[] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `[0]` mp_tac) >> simp[] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `[0;0]` mp_tac) >> simp[] >>
       rpt strip_tac >> Cases_on `i` >> fs[] >> Cases_on `n` >> fs[] >> NO_TAC) >>
  `i = 0 \/ i = 1` by decide_tac >> gvs[]
QED

(* aux for 12.17-c1: evaluation at x = k is a homomorphism to N with x |-> k *)
Theorem fagt_12_17_c1_aux_evh:
  !k. is_hom f1217_sig f1217_T f1217_N (f1217_evh k) /\ f1217_evh k 0 0 = k
Proof
  gen_tac >> reverse conj_tac
  >- simp[f1217_evh_def, Once f1217_ev_def] >>
  simp[fagt_B_8_def, fagt_12_17_c1_aux_alg, fagt_12_17_c1_aux_car,
       fagt_12_17_c1_aux_ops] >>
  rpt conj_tac
  >- rw[f1217_evh_def]
  >- rw[f1217_evh_def]
  >> rpt gen_tac >> strip_tac >> gvs[]
  >- (simp[f1217_evh_def, f1217_T_def, f1217_N_def] >> simp[Once f1217_ev_def])
  >- (Cases_on `args` >> fs[] >>
      simp[f1217_evh_def, f1217_T_def, f1217_N_def] >>
      CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [f1217_ev_def])) >>
      simp[EVEN_ADD, EVEN_MULT] >>
      `(2 * h) DIV 2 = h` by simp[] >> simp[])
  >> Cases_on `args` >> fs[] >> Cases_on `t` >> fs[] >>
  simp[f1217_evh_def, f1217_T_def, f1217_N_def] >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [f1217_ev_def])) >>
  simp[EVEN_ADD, EVEN_MULT] >>
  `(2 * h *, h') DIV 2 = h *, h'` by simp[] >>
  simp[GENLIST_CONS]
QED
