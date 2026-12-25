Theory hlr7_15c1

Ancestors hlr7_2u1 hlr7_2 hlr6_29u1 hlr4_21u1 agraph11_11 catA_4 catA_1 graph2_1 pred_set

(* aux for 7.15-c1: the empty net *)
Definition c715_E_def:
  c715_E = <| places := ({} : num set); trans := ({} : num set);
              pre := (\t p. 0n); post := (\t p. 0n) |>
End

(* aux for 7.15-c1: C, place q = 0 and transition u = 0 with pre(u) = q, post(u) = 0 *)
Definition c715_C_def:
  c715_C = <| places := {0n}; trans := {0n};
              pre := (\t p. if p = 0n then 1n else 0); post := (\t p. 0n) |>
End

(* aux for 7.15-c1: R, places p1 = 1, p2 = 2 and transition t = 0 with pre(t) = p1, post(t) = p2 *)
Definition c715_R_def:
  c715_R = <| places := {1n; 2n}; trans := {0n};
              pre := (\t p. if p = 1n then 1n else 0);
              post := (\t p. if p = 2n then 1n else 0) |>
End

(* aux for 7.15-c1: the empty morphism E -> N *)
Definition c715_e_def:
  c715_e = <| fP := (\p. ARB : num); fT := (\t. ARB : num) |>
End

(* aux for 7.15-c1: the empty morphism is a morphism into any net, and is injective *)
Theorem c715_aux_1:
  !N : (num,num) ptnet.
    is_ptmor c715_E N c715_e /\ inj_ptmor c715_E N c715_e
Proof
  rw[fagt_4_21_u1_ptmor_def, fagt_4_21_u1_inj_def, c715_E_def, c715_e_def]
QED

(* aux for 7.15-c1: every morphism out of the empty net is the empty one *)
Theorem c715_aux_2:
  !N (f : (num,num,num,num) ptmor). is_ptmor c715_E N f ==> f = c715_e
Proof
  rw[fagt_4_21_u1_ptmor_def, c715_E_def, c715_e_def] >>
  rw[ptmor_component_equality, FUN_EQ_THM]
QED

(* aux for 7.15-c1: the example nets are nets *)
Theorem c715_aux_3:
  wf_ptnet c715_E /\ wf_ptnet c715_C /\ wf_ptnet c715_R
Proof
  `!n:num. {x | (if x = n then 1n else 0) <> 0} = {n}` by rw[EXTENSION] >>
  rw[fagt_4_21_u1_def, c715_E_def, c715_C_def, c715_R_def, fcm_multiset_def]
QED

(* aux for 7.15-c1: H satisfies c = not PC(E -> C) iff there is no injective C -> H *)
Theorem c715_aux_4:
  !H : (num,num) ptnet.
    wf_ptnet H ==>
    (con_sat (tag_cat PTNets) ptnets_M H
       (con_neg (con_pc (tag_cat PTNets) c715_E c715_C) : ((num,num) ptnet, (num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet, 'i) constraint) <=>
     ~?q. inj_ptmor c715_C H q)
Proof
  rpt strip_tac >> strip_assume_tac c715_aux_3 >>
  `(tag_cat PTNets).hom c715_E c715_C = {(c715_E,(c715_e,c715_C))}` by
    (rw[EXTENSION, fagt_11_11_aux_1, fagt_4_21_u1_cat_def] >>
     metis_tac[c715_aux_1, c715_aux_2]) >>
  simp[fagt_7_2_def, fagt_7_2_u1_def, fagt_11_11_aux_1, fagt_4_21_u1_cat_def,
       PULL_EXISTS, ptnets_M_def] >>
  `!N. (tag_cat PTNets).hom c715_E N = {(c715_E,(c715_e,N))}` by
    (rw[EXTENSION, fagt_11_11_aux_1, fagt_4_21_u1_cat_def] >>
     metis_tac[c715_aux_1, c715_aux_2]) >>
  fs[EXTENSION, fagt_11_11_aux_1, fagt_4_21_u1_cat_def, PULL_EXISTS] >>
  `!(q : (num,num,num,num) ptmor) N.
     ptmor_comp c715_E q c715_e = c715_e` by
    rw[ptmor_comp_def, c715_E_def, c715_e_def, restrict_def,
       ptmor_component_equality, FUN_EQ_THM] >>
  eq_tac >> rpt strip_tac >> fs[c715_aux_1]
  >- (first_x_assum (qspec_then `q` mp_tac) >> simp[] >>
      fs[fagt_4_21_u1_inj_def] >> metis_tac[c715_aux_2])
  >> fs[fagt_4_21_u1_inj_def] >>
  TRY (qexists_tac `c715_e` >> simp[c715_aux_1, c715_E_def] >> NO_TAC) >>
  metis_tac[c715_aux_2]
QED
