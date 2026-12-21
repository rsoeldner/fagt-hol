Theory agraph9_22u5

Ancestors agraph8_4 agraph8_1 algB_15 algB_16 algB_14 algB_7 algB_1 pred_set list

(* signature NAT of Ex 9.22: zero, succ, add *)
Definition nat_sig_def:
  nat_sig =
    <| sorts := {NAT_sort_nat};
       ops := \(w,s).
         if s = NAT_sort_nat then
           if w = [] then {NAT_zero}
           else if w = [NAT_sort_nat] then {NAT_succ}
           else if w = [NAT_sort_nat; NAT_sort_nat] then {NAT_add}
           else EMPTY
         else EMPTY |>
End

(* standard algebra A of NAT: A_nat = N, zero = 0, succ = +1, add = +, mult = * *)
Definition nat_std_def:
  nat_std =
    <| carrier := (\s. if s = NAT_sort_nat then UNIV else {}) ;
       opfn := (\op args.
         case (op, args) of
           (NAT_zero, []) => 0n
         | (NAT_succ, [x]) => x + 1
         | (NAT_add, [x; y]) => x + y
         | _ => ARB) |>
End

(* variables {x,y} of sort nat *)
Definition nat_vars_def:
  nat_vars = (\s. if s = NAT_sort_nat then {0n; 1n} else {})
End

Definition nat_T_def:
  nat_T = term_alg nat_sig nat_vars
End

Definition nat_t_zero_def: nat_t_zero = TConst NAT_sort_nat NAT_zero
End
Definition nat_t_succ_def: nat_t_succ t = TOp NAT_sort_nat NAT_succ [t]
End
Definition nat_t_add_def: nat_t_add t u = TOp NAT_sort_nat NAT_add [t; u]
End
Definition nat_t_var_def: nat_t_var n = TVar NAT_sort_nat n
End

(* attributed graph with one node, one att-edge targeting a *)
Definition nat_graph_def:
  nat_graph (a : 'a) (carr : 'a set) =
    <| VG := {0n} ; EG := {} ; VD := carr ; ENA := {0n} ; EEA := {} ;
       sourceG := (\e. 0n) ; targetG := (\e. 0n) ;
       sourceNA := (\e. 0n) ; targetNA := (\e. a) ;
       sourceEA := (\e. 0n) ; targetEA := (\e. a) |>
End

Definition nat_SD_def: nat_SD = {NAT_sort_nat}
End

(* Constr 9.22-u5 p198 l1 | deps: Def 8.4, Def B.13, Ex B.3, Ex B.10 | proof: own *)
Definition fagt_9_22_u5_def:
  fagt_9_22_u5 =
    ( (nat_graph (nat_t_add nat_t_zero (nat_t_var 0)) (nat_T.carrier NAT_sort_nat), nat_T),
      (nat_graph (nat_t_add (nat_t_var 1) (nat_t_succ nat_t_zero)) (nat_T.carrier NAT_sort_nat), nat_T),
      (nat_graph (nat_t_add nat_t_zero (nat_t_succ nat_t_zero)) (nat_T.carrier NAT_sort_nat), nat_T),
      (nat_graph 2n UNIV, nat_std) )
End

(* aux for 9.22-u5 *)
Theorem fagt_9_22_u5_aux_wfsig:
  wf_sig nat_sig
Proof
  simp[fagt_B_1_def, nat_sig_def] >> conj_tac
  >- (rpt gen_tac >> rw[] >> fs[pred_setTheory.SUBSET_DEF] >> rw[] >>
      Cases_on `w` >> fs[] >> Cases_on `t` >> fs[] >> Cases_on `t'` >> fs[] >>
      metis_tac[])
  >- (rpt gen_tac >> rw[] >> fs[] >> rw[pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >>
      metis_tac[])
QED

(* aux for 9.22-u5 *)
Theorem fagt_9_22_u5_aux_graph:
  is_alg nat_sig D /\ D.carrier NAT_sort_nat = carr /\ a IN carr ==>
  is_attr_graph nat_sig nat_SD (nat_graph a carr) D
Proof
  strip_tac >>
  simp[fagt_8_4_def, fagt_8_1_def, nat_graph_def, nat_SD_def, nat_sig_def] >>
  rw[pred_setTheory.EXTENSION] >> metis_tac[]
QED

(* Constr 9.22-u5 p198 l1 | deps: Def 8.4, Def B.13, Ex B.3, Ex B.10 | proof: own *)
Theorem nat_std_car[simp]:
  nat_std.carrier s = UNIV
Proof
  Cases_on `s` >> simp[nat_std_def]
QED

Theorem fagt_9_22_u5_aux_std:
  is_alg nat_sig nat_std
Proof
  simp[fagt_B_7_def] >> rpt conj_tac
  >- (Cases_on `s` >> simp[nat_sig_def])
  >- (rpt strip_tac >> simp[nat_std_def] >> Cases_on `op` >> Cases_on `args` >> simp[] >>
      TRY (Cases_on `t` >> simp[]) >> TRY (Cases_on `t'` >> simp[]) >>
      TRY (Cases_on `t''` >> simp[]) >>
      CCONTR_TAC >> fs[] >>
      TRY (first_x_assum (qspecl_then [`[]`,`NAT_sort_nat`] mp_tac) >>
           simp[nat_sig_def] >> NO_TAC) >>
      TRY (first_x_assum (qspecl_then [`[NAT_sort_nat]`,`NAT_sort_nat`] mp_tac) >>
           simp[nat_sig_def] >> NO_TAC) >>
      TRY (first_x_assum (qspecl_then [`[NAT_sort_nat;NAT_sort_nat]`,`NAT_sort_nat`] mp_tac) >>
           simp[nat_sig_def] >> NO_TAC) >>
      TRY (first_x_assum (qspec_then `NAT_sort_nat` mp_tac) >>
           simp[nat_sig_def] >> NO_TAC))
QED

(* Constr 9.22-u5 p198 l1 | deps: Def 8.4, Def B.13, Ex B.3, Ex B.10 | proof: own *)
Theorem fagt_9_22_u5:
  (\(P1,P2,P3,P4).
     is_attr_graph nat_sig nat_SD (FST P1) (SND P1) /\
     is_attr_graph nat_sig nat_SD (FST P2) (SND P2) /\
     is_attr_graph nat_sig nat_SD (FST P3) (SND P3) /\
     is_attr_graph nat_sig nat_SD (FST P4) (SND P4)) fagt_9_22_u5
Proof
  `is_alg nat_sig nat_T` by simp[nat_T_def, fagt_B_16_aux_alg, fagt_9_22_u5_aux_wfsig] >>
  `nat_T.carrier NAT_sort_nat = fagt_B_13 nat_sig nat_vars NAT_sort_nat` by
    simp[nat_T_def, fagt_B_16_aux_car] >>
  simp[fagt_9_22_u5_def] >> rpt conj_tac >>
  irule fagt_9_22_u5_aux_graph
  >- (simp[] >>
      simp[fagt_B_13_def, wf_term_def, term_sort_def, nat_t_add_def, nat_t_zero_def,
           nat_t_var_def, nat_vars_def, nat_sig_def] >>
      qexists_tac `[NAT_sort_nat; NAT_sort_nat]` >> simp[] >>
      rpt strip_tac >> `i = 0 \/ i = 1` by simp[] >> gvs[term_sort_def])
  >- (simp[] >>
      simp[fagt_B_13_def, wf_term_def, term_sort_def, nat_t_add_def, nat_t_zero_def,
           nat_t_succ_def, nat_t_var_def, nat_vars_def, nat_sig_def] >>
      qexists_tac `[NAT_sort_nat; NAT_sort_nat]` >> simp[] >>
      conj_tac >- (rpt strip_tac >> `i = 0 \/ i = 1` by simp[] >> gvs[term_sort_def]) >>
      qexists_tac `[NAT_sort_nat]` >> simp[term_sort_def, nat_sig_def])
  >- (simp[] >>
      simp[fagt_B_13_def, wf_term_def, term_sort_def, nat_t_add_def, nat_t_zero_def,
           nat_t_succ_def, nat_vars_def, nat_sig_def] >>
      qexists_tac `[NAT_sort_nat; NAT_sort_nat]` >> simp[] >>
      conj_tac >- (rpt strip_tac >> `i = 0 \/ i = 1` by simp[] >> gvs[term_sort_def]) >>
      qexists_tac `[NAT_sort_nat]` >> simp[term_sort_def, nat_sig_def])
  >- (simp[fagt_9_22_u5_aux_std, nat_std_car])
QED
