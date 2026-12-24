Theory case13_21c2

Ancestors case13_20 case13_18 case13_17 case13_16 case13_14 case13_11 case13_8 case13_7c1 case13_4 case13_1 agraph9_8 agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_10 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_3 graph2_1 algB_16 algB_15 algB_14 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 relation numpair arithmetic list pred_set

(* aux for 13.21-c2: in c137 (Ex 13.3) Screen=0, Figure=1, Circle=2; Circle is in clan Figure, Screen is not, and Circle's visible, x, y edges lie in the abstract closure *)
Theorem fagt_13_21_c2_aux_clan:
  2 IN clan c137_I 1 /\ 0 NOTIN clan c137_I 1 /\ clan c137_I 2 = {2} /\
  (2n,0n,1n) IN (abstract_closure c137_I c137_TG).ENA /\
  (2n,1n,0n) IN (abstract_closure c137_I c137_TG).ENA /\
  (2n,2n,0n) IN (abstract_closure c137_I c137_TG).ENA /\
  (0n,0n,2n) IN (abstract_closure c137_I c137_TG).EG
Proof
  simp[c137_clan, c137_EG, c137_ENA]
QED

(* aux for 13.21-c2: the data signature, sorts nat = 0 and bool = 1; operations zero = 0, succ = 1, add = 2, true = 3, false = 4 *)
Definition c1321_sig_def:
  c1321_sig =
    <| sorts := {0n; 1n};
       ops := \(w,s).
         if s = 0n then
           if w = [] then {0n}
           else if w = [0n] then {1n}
           else if w = [0n; 0n] then {2n}
           else EMPTY
         else if s = 1n then (if w = [] then {3n; 4n} else EMPTY)
         else EMPTY |>
End

(* aux for 13.21-c2: the data elements, numbers from 2 on for the sort nat, 0 and 1 for the sort bool *)
Definition c1321_car_def:
  c1321_car = (\s : num. if s = 0 then {x : num | 2 <= x} else if s = 1 then {0; 1} else {})
End

(* aux for 13.21-c2: the algebra on these elements with the given operations, undefined off the profiles *)
Definition c1321_mk_def:
  c1321_mk (raw : num -> num list -> num) =
    <| carrier := c1321_car ;
       opfn := (\op args.
         if ?w s. op IN c1321_sig.ops (w,s) /\ LENGTH args = LENGTH w /\
                  (!i. i < LENGTH w ==> EL i args IN c1321_car (EL i w))
         then raw op args else ARB) |>
End

(* aux for 13.21-c2: the natural numbers and truth values: n is n + 2, false is 0, true is 1 *)
Definition c1321_N_def:
  c1321_N = c1321_mk (\op args.
    if op = 0 then 2 else if op = 1 then HD args + 1
    else if op = 2 then HD args + EL 1 args - 2 else if op = 3 then 1 else 0)
End

(* aux for 13.21-c2: the code of the term t + u *)
Definition c1321_add_def:
  c1321_add (x : num) (y : num) = 2 * ((x - 2) *, (y - 2)) + 8
End

(* aux for 13.21-c2: a copy of the term algebra over x1 = 2, y1 = 3, dx = 4, dy = 5: zero = 6, succ t = 2(t-2)+7, t + u = 2<t-2,u-2>+8, false = 0, true = 1 *)
Definition c1321_T_def:
  c1321_T = c1321_mk (\op args.
    if op = 0 then 6 else if op = 1 then 2 * (HD args - 2) + 7
    else if op = 2 then c1321_add (HD args) (EL 1 args) else if op = 3 then 1 else 0)
End

(* aux for 13.21-c2: the value of a term of sort nat under x1, y1 |-> 10, dx |-> 50, dy |-> 0 *)
Definition c1321_ev_def:
  c1321_ev (n : num) =
    if n < 4 then 10n else if n = 4 then 50 else if n < 7 then 0
    else if (n - 7) MOD 2 = 0 then c1321_ev ((n - 7) DIV 2 + 2) + 1
    else c1321_ev (nfst ((n - 7) DIV 2) + 2) + c1321_ev (nsnd ((n - 7) DIV 2) + 2)
Termination
  WF_REL_TAC `measure I` >> rpt strip_tac >>
  `(n - 7) DIV 2 <= n - 7` by simp[DIV_LESS_EQ] >>
  `nfst ((n - 7) DIV 2) <= (n - 7) DIV 2 /\ nsnd ((n - 7) DIV 2) <= (n - 7) DIV 2` by
    simp[nfst_le, nsnd_le] >>
  simp[]
End

(* aux for 13.21-c2: the data part of the match, the homomorphism given by that assignment *)
Definition c1321_evh_def:
  c1321_evh = (\(s : num) (x : num).
    if s = 0 /\ 2 <= x then c1321_ev x + 2 else if s = 1 /\ x < 2 then x else ARB)
End

(* aux for 13.21-c2: the same on data nodes *)
Definition c1321_evV_def:
  c1321_evV = (\x : num. if x < 2 then x else c1321_ev x + 2)
End

(* aux for 13.21-c2: the identity homomorphism *)
Definition c1321_idh_def:
  c1321_idh = (\(s : num) (x : num). if x IN c1321_car s then x else ARB)
End

(* aux for 13.21-c2: the operations of the signature *)
Theorem fagt_13_21_c2_aux_ops:
  !op w s. op IN c1321_sig.ops (w,s) <=>
           s = 0 /\ (w = [] /\ op = 0 \/ w = [0] /\ op = 1 \/ w = [0;0] /\ op = 2) \/
           s = 1 /\ w = [] /\ (op = 3 \/ op = 4)
Proof
  rw[c1321_sig_def] >> metis_tac[]
QED

(* aux for 13.21-c2: it is a signature *)
Theorem fagt_13_21_c2_aux_sig:
  wf_sig c1321_sig
Proof
  simp[fagt_B_1_def, DISJOINT_DEF, EXTENSION, fagt_13_21_c2_aux_ops] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> gen_tac >> CCONTR_TAC >> gvs[c1321_sig_def])
  >> rpt gen_tac >> strip_tac >> gen_tac >> CCONTR_TAC >> gvs[]
QED

(* aux for 13.21-c2: the well-sorted argument lists of each operation *)
Theorem fagt_13_21_c2_aux_prof:
  !op w s args.
    op IN c1321_sig.ops (w,s) /\ LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN c1321_car (EL i w)) <=>
    op = 0 /\ args = [] /\ w = [] /\ s = 0 \/
    (?x. op = 1 /\ args = [x] /\ 2 <= x /\ w = [0] /\ s = 0) \/
    (?x y. op = 2 /\ args = [x; y] /\ 2 <= x /\ 2 <= y /\ w = [0;0] /\ s = 0) \/
    (op = 3 \/ op = 4) /\ args = [] /\ w = [] /\ s = 1
Proof
  rpt gen_tac >> simp[fagt_13_21_c2_aux_ops] >> eq_tac >> strip_tac >> gvs[]
  >- (Cases_on `args` >> gvs[c1321_car_def])
  >- (Cases_on `args` >> gvs[] >> Cases_on `t` >> gvs[] >>
      first_assum (qspec_then `0` mp_tac) >> first_x_assum (qspec_then `1` mp_tac) >>
      simp[c1321_car_def])
  >- simp[c1321_car_def]
  >> rpt strip_tac >> `i = 0 \/ i = 1` by decide_tac >> gvs[c1321_car_def]
QED

(* aux for 13.21-c2: operations closed on the elements give an algebra *)
Theorem fagt_13_21_c2_aux_mk:
  !raw.
    (!w s op args.
       op IN c1321_sig.ops (w,s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN c1321_car (EL i w)) ==>
       raw op args IN c1321_car s) ==>
    is_alg c1321_sig (c1321_mk raw)
Proof
  rpt strip_tac >> simp[fagt_B_7_def, c1321_mk_def] >> rpt conj_tac
  >- (simp[c1321_sig_def, c1321_car_def])
  >- (rpt strip_tac >> rw[] >> metis_tac[])
  >> rpt strip_tac >> rw[] >> metis_tac[]
QED

(* aux for 13.21-c2: N and the copy of the term algebra are algebras on the same elements *)
Theorem fagt_13_21_c2_aux_alg:
  is_alg c1321_sig c1321_N /\ is_alg c1321_sig c1321_T /\
  c1321_N.carrier = c1321_car /\ c1321_T.carrier = c1321_car
Proof
  simp[c1321_N_def, c1321_T_def] >> rpt conj_tac >>
  TRY (simp[c1321_mk_def] >> NO_TAC) >>
  irule fagt_13_21_c2_aux_mk >> simp[fagt_13_21_c2_aux_prof] >>
  rpt strip_tac >> gvs[c1321_car_def, c1321_add_def]
QED

(* aux for 13.21-c2: the operations on well-sorted arguments *)
Theorem fagt_13_21_c2_aux_opfn:
  c1321_N.opfn 0 [] = 2 /\ c1321_T.opfn 0 [] = 6 /\
  c1321_N.opfn 3 [] = 1 /\ c1321_T.opfn 3 [] = 1 /\
  c1321_N.opfn 4 [] = 0 /\ c1321_T.opfn 4 [] = 0 /\
  (!x. 2 <= x ==> c1321_N.opfn 1 [x] = x + 1 /\ c1321_T.opfn 1 [x] = 2 * (x - 2) + 7) /\
  (!x y. 2 <= x /\ 2 <= y ==>
         c1321_N.opfn 2 [x; y] = x + y - 2 /\ c1321_T.opfn 2 [x; y] = c1321_add x y)
Proof
  simp[c1321_N_def, c1321_T_def, c1321_mk_def, fagt_13_21_c2_aux_prof]
QED

(* aux for 13.21-c2: the values of the variables, of zero, of successors and of sums *)
Theorem fagt_13_21_c2_aux_ev:
  c1321_ev 2 = 10 /\ c1321_ev 3 = 10 /\ c1321_ev 4 = 50 /\ c1321_ev 5 = 0 /\
  c1321_ev 6 = 0 /\
  (!x. 2 <= x ==> c1321_ev (2 * (x - 2) + 7) = c1321_ev x + 1) /\
  (!x y. 2 <= x /\ 2 <= y ==> c1321_ev (c1321_add x y) = c1321_ev x + c1321_ev y)
Proof
  rpt conj_tac >> TRY (simp[Once c1321_ev_def] >> NO_TAC) >> rpt strip_tac >>
  simp[c1321_add_def] >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [c1321_ev_def])) >>
  qabbrev_tac `q = (x - 2) *, (y - 2)` >>
  `(2 * q + 1) MOD 2 = 1 /\ (2 * q + 1) DIV 2 = q` by simp[] >>
  simp[Abbr `q`]
QED

(* aux for 13.21-c2: the assignment extends to a homomorphism from the copy to N, and the identities are homomorphisms *)
Theorem fagt_13_21_c2_aux_hom:
  is_hom c1321_sig c1321_T c1321_N c1321_evh /\
  is_hom c1321_sig c1321_T c1321_T c1321_idh /\
  is_hom c1321_sig c1321_N c1321_N c1321_idh
Proof
  reverse conj_tac
  >- (qspecl_then [`c1321_sig`,`c1321_T`] mp_tac fagt_B_11_c1_aux_7 >>
      qspecl_then [`c1321_sig`,`c1321_N`] mp_tac fagt_B_11_c1_aux_7 >>
      simp[fagt_13_21_c2_aux_alg, GSYM c1321_idh_def]) >>
  simp[fagt_B_8_def, fagt_13_21_c2_aux_alg, fagt_13_21_c2_aux_prof] >>
  rpt conj_tac
  >- (rw[c1321_evh_def, c1321_car_def] >> gvs[])
  >- (rw[c1321_evh_def, c1321_car_def] >> gvs[])
  >> rpt gen_tac >> strip_tac >> gvs[]
  >> simp[fagt_13_21_c2_aux_opfn, GENLIST_CONS, c1321_evh_def, c1321_add_def,
          fagt_13_21_c2_aux_ev]
  >> simp[GSYM c1321_add_def, fagt_13_21_c2_aux_ev, fagt_13_21_c2_aux_opfn]
QED
