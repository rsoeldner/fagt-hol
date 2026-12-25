Theory hlr7_15c1

Ancestors hlr7_15c1a hlr4_21h hlr4_21c hlr7_13 hlr7_11 hlr7_6 hlr7_2u1 hlr7_2 hlr7_1c1 hlr6_29u1 hlr4_21 hlr4_21g hlr4_21b hlr4_21a hlr4_21u1 hlr4_13 agraph11_11 catA_4 catA_1b catA_1 graph2_2 graph2_1 pred_set

(* aux for 7.15-c1: the empty net *)
Definition c715_E_def:
  c715_E = <| places := ({} : num set); trans := ({} : num set);
              pre := (\t p. 0n); post := (\t p. 0n) |>
End

(* aux for 7.15-c1: C, place q = 0 and transition u = 1 with pre(u) = q, post(u) = 0 *)
Definition c715_C_def:
  c715_C = <| places := {0n}; trans := {1n};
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
  c715_e = (<| fP := (\p. ARB : num); fT := (\t. ARB : num) |> : (num,num,num,num) ptmor)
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

(* aux for 7.15-c1: the pushforward of a one-point multiset *)
Theorem c715_aux_5:
  !(A : 'a set) (f : 'a -> 'b) a.
    a IN A ==> ms_push A f (\p. if p = a then 1 else 0) = (\q. if q = f a then 1 else 0)
Proof
  rw[ms_push_def, FUN_EQ_THM] >>
  `{x | x IN A /\ (if x = a then 1 else 0n) <> 0 /\ f x = q} =
   if f a = q then {a} else {}` by (rw[EXTENSION] >> Cases_on `x = a` >> rw[] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >> rw[SUM_IMAGE_SING, SUM_IMAGE_THM]
QED

(* aux for 7.15-c1: the pushforward over a larger carrier, along a map agreeing on the support *)
Theorem c715_aux_6:
  !A B (f : 'a -> 'b) g w.
    fcm_multiset A w /\ A SUBSET B /\ (!x. x IN A ==> f x = g x) ==>
    ms_push B g w = ms_push A f w
Proof
  rw[ms_push_def, FUN_EQ_THM] >> AP_TERM_TAC >> rw[EXTENSION] >>
  fs[fcm_multiset_def, SUBSET_DEF] >> metis_tac[]
QED

(* aux for 7.15-c1: a nonzero multiset has a nonzero pushforward *)
Theorem c715_aux_7:
  !A (f : 'a -> 'b) w.
    fcm_multiset A w /\ w <> (\p. 0) ==> ms_push A f w <> (\p. 0)
Proof
  rpt strip_tac >> fs[FUN_EQ_THM] >>
  `p IN A` by (fs[fcm_multiset_def] >> metis_tac[]) >>
  metis_tac[fagt_4_21_aux_pos]
QED

(* aux for 7.15-c1: injective morphisms C -> H are the sink transitions of H *)
Theorem c715_aux_8:
  !H : (num,num) ptnet.
    (?g. inj_ptmor c715_C H g) <=>
    ?tr w. tr IN H.trans /\ w IN H.places /\
           H.pre tr = (\p. if p = w then 1 else 0) /\ H.post tr = (\p. 0)
Proof
  gen_tac >> eq_tac >> strip_tac
  >- (qexistsl_tac [`g.fT 1`, `g.fP 0`] >>
      fs[fagt_4_21_u1_inj_def, fagt_4_21_u1_ptmor_def, c715_C_def] >>
      simp[c715_aux_5, fagt_4_21_aux_64])
  >> qexists_tac `<| fP := restrict {0n} (\p. w); fT := restrict {1n} (\t. tr) |>` >>
  simp[fagt_4_21_u1_inj_def, fagt_4_21_u1_ptmor_def, c715_C_def, c715_aux_5,
       fagt_4_21_aux_64] >>
  simp[restrict_def]
QED

(* aux for 7.15-c1: S_2, the net R with p_1 = p_2, i.e. place 1 and transition 0 from 1 to 1 *)
Definition c715_S2_def:
  c715_S2 = <| places := {1n}; trans := {0n};
               pre := (\t p. if p = 1n then 1n else 0);
               post := (\t p. if p = 1n then 1n else 0) |>
End

(* aux for 7.15-c1: the net S_j of the j-th gluing, S_1 = R *)
Definition c715_S_def:
  c715_S (j : num) = if j = 1 then c715_R else c715_S2
End

(* aux for 7.15-c1: the gluing s_j : R -> S_j, s_1 = id_R and s_2 the quotient p_1 = p_2 *)
Definition c715_s_def:
  c715_s (j : num) =
    if j = 1 then ptmor_id c715_R
    else (<| fP := restrict {1n; 2n} (\p. 1n); fT := restrict {0n} (\t. 0n) |>
          : (num,num,num,num) ptmor)
End

(* aux for 7.15-c1: S with a new transition 1 with pre = w and post = 0, and a new place 0 if w = 0 *)
Definition c715_add_def:
  c715_add (S : (num,num) ptnet) (w : num) =
    <| places := (if w = 0 then 0 INSERT S.places else S.places);
       trans := 1 INSERT S.trans;
       pre := (\t. if t = 1 then (\p. if p = w then 1 else 0) else S.pre t);
       post := (\t. if t = 1 then (\p. 0) else S.post t) |>
End

(* aux for 7.15-c1: T_ji, the net S_j + C with q identified with w (w = 0: no identification) *)
Definition c715_U_def:
  c715_U (j : num) (w : num) = c715_add (c715_S j) w
End

(* aux for 7.15-c1: T_j = T_j1 = S_j + C *)
Definition c715_T_def:
  c715_T (j : num) = c715_U j 0
End

(* aux for 7.15-c1: the inclusion of the net S into a net containing it *)
Definition c715_incl_def:
  c715_incl (S : (num,num) ptnet) =
    (<| fP := restrict S.places (\p. p); fT := restrict S.trans (\t. t) |>
     : (num,num,num,num) ptmor)
End

(* aux for 7.15-c1: the inclusion t_j : S_j -> T_j *)
Definition c715_t_def:
  c715_t (j : num) = c715_incl (c715_S j)
End

(* aux for 7.15-c1: the inclusion q : C -> T_j *)
Definition c715_q_def:
  c715_q = c715_incl c715_C
End

(* aux for 7.15-c1: the quotient t_ji : T_j -> T_ji sending q to w *)
Definition c715_u_def:
  c715_u (j : num) (w : num) =
    (<| fP := restrict (c715_T j).places (\p. if p = 0 then w else p);
        fT := restrict (c715_T j).trans (\t. t) |> : (num,num,num,num) ptmor)
End

(* aux for 7.15-c1: the places w of the quotients of T_j: 0 (none), p_1, p_2 for j = 1; 0, the place of S_2 for j = 2 *)
Definition c715_W_def:
  c715_W (j : num) = if j = 1 then {0n; 1; 2} else {0n; 1}
End

(* aux for 7.15-c1: a morphism of PTNets as a morphism of the tagged category *)
Definition c715_tg_def:
  c715_tg (A : (num,num) ptnet) (B : (num,num) ptnet) (f : (num,num,num,num) ptmor) =
    (A,(f,B))
End

(* aux for 7.15-c1: the index of the j-th gluing *)
Definition c715_ix_def:
  c715_ix (j : num) =
    INR (c715_S j, c715_tg c715_R (c715_S j) (c715_s j),
         c715_tg c715_E (c715_S j) c715_e) : num + ((num,num) ptnet # ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet) # ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet))
End

(* aux for 7.15-c1: the index of the quotient t_ji *)
Definition c715_jx_def:
  c715_jx (j : num) (w : num) =
    INR (c715_U j w, c715_tg (c715_T j) (c715_U j w) (c715_u j w),
         c715_tg (c715_T j) (c715_U j w) (c715_u j w)) : num + ((num,num) ptnet # ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet) # ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet))
End

(* aux for 7.15-c1: the target net of a quotient index *)
Definition c715_cod_def:
  c715_cod (i : num + ((num,num) ptnet # ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet) # ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet))) =
    FST (OUTR i)
End

(* aux for 7.15-c1: the quotient morphism of a quotient index *)
Definition c715_quo_def:
  c715_quo (i : num + ((num,num) ptnet # ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet) # ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet))) =
    FST (SND (FST (SND (OUTR i))))
End

(* aux for 7.15-c1: the atom P(s_j, \/_i t_ji o t_j) *)
Definition c715_atom_def:
  c715_atom (j : num) =
    acon_atom (IMAGE (c715_jx j) (c715_W j)) (c715_S j)
      (c715_tg c715_R (c715_S j) (c715_s j)) c715_cod
      (\i. c715_tg (c715_S j) (c715_cod i)
             (ptmor_comp (c715_S j) (c715_quo i) (c715_t j)))
End

(* aux for 7.15-c1: the condition not (P(s_1, \/_i t_1i o t_1) /\ P(s_2, \/_i t_2i o t_2)) *)
Definition c715_acc_def:
  c715_acc =
    acon_neg (acon_conj {c715_ix 1; c715_ix 2}
      (\x. if x = c715_ix 1 then c715_atom 1 else c715_atom 2))
End

(* aux for 7.15-c1: the extension of p : N0 -> H to c715_add N0 w, sending the new transition to tr and place 0 to w0 *)
Definition c715_ext_def:
  c715_ext (N0 : (num,num) ptnet) (w : num) (p : (num,num,num,num) ptmor) (tr : num) (w0 : num) =
    (<| fP := restrict (c715_add N0 w).places (\y. if y = 0 then w0 else p.fP y);
        fT := restrict (c715_add N0 w).trans (\t. if t = 1 then tr else p.fT t) |>
     : (num,num,num,num) ptmor)
End

(* aux for 7.15-c1: an injective N0 -> H extends to c715_add N0 w along a sink transition outside its image *)
Theorem c715_aux_9:
  !N0 w p (H : (num,num) ptnet) tr w0.
    wf_ptnet N0 /\ 0 NOTIN N0.places /\ 1 NOTIN N0.trans /\ (w = 0 \/ w IN N0.places) /\
    inj_ptmor N0 H p /\ tr IN H.trans /\ w0 IN H.places /\
    H.pre tr = (\p. if p = w0 then 1 else 0) /\ H.post tr = (\p. 0) /\
    (!t. t IN N0.trans ==> p.fT t <> tr) /\
    (w = 0 ==> !x. x IN N0.places ==> p.fP x <> w0) /\ (w <> 0 ==> p.fP w = w0) ==>
    inj_ptmor (c715_add N0 w) H (c715_ext N0 w p tr w0) /\
    ptmor_comp N0 (c715_ext N0 w p tr w0) (c715_incl N0) = p
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `is_ptmor N0 H p` by fs[fagt_4_21_u1_inj_def] >>
  qabbrev_tac `U = c715_add N0 w` >>
  `(!y. y IN U.places <=> (y = 0 /\ w = 0) \/ y IN N0.places) /\
   (!t. t IN U.trans <=> t = 1 \/ t IN N0.trans) /\
   U.pre 1 = (\p. if p = w then 1 else 0) /\ U.post 1 = (\p. 0) /\
   (!t. t <> 1 ==> U.pre t = N0.pre t /\ U.post t = N0.post t)` by
    (simp[Abbr`U`, c715_add_def] >> rw[] >> metis_tac[]) >>
  `w IN U.places` by metis_tac[] >>
  `N0.places SUBSET U.places` by metis_tac[SUBSET_DEF] >>
  qabbrev_tac `q = c715_ext N0 w p tr w0` >>
  `!y. y IN U.places ==> (q:(num,num,num,num) ptmor).fP y = if y = 0 then w0 else (p:(num,num,num,num) ptmor).fP y` by
    simp[Abbr`q`, Abbr`U`, c715_ext_def, restrict_def] >>
  `!t. t IN U.trans ==> (q:(num,num,num,num) ptmor).fT t = if t = 1 then tr else (p:(num,num,num,num) ptmor).fT t` by
    simp[Abbr`q`, Abbr`U`, c715_ext_def, restrict_def] >>
  `(!y. y NOTIN U.places ==> (q:(num,num,num,num) ptmor).fP y = ARB) /\ (!t. t NOTIN U.trans ==> q.fT t = ARB)` by
    simp[Abbr`q`, Abbr`U`, c715_ext_def, restrict_def] >>
  `(q:(num,num,num,num) ptmor).fP w = w0` by (Cases_on `w = 0` >> metis_tac[]) >>
  `!y. y IN N0.places ==> y <> 0 /\ (q:(num,num,num,num) ptmor).fP y = (p:(num,num,num,num) ptmor).fP y` by metis_tac[] >>
  `!t. t IN N0.trans ==> t <> 1 /\ (q:(num,num,num,num) ptmor).fT t = (p:(num,num,num,num) ptmor).fT t` by metis_tac[] >>
  `!t. t IN N0.trans ==> fcm_multiset N0.places (N0.pre t) /\ fcm_multiset N0.places (N0.post t)` by
    fs[fagt_4_21_u1_def] >>
  `(!y. y IN N0.places ==> (p:(num,num,num,num) ptmor).fP y IN H.places) /\ (!t. t IN N0.trans ==> p.fT t IN H.trans) /\
   (!t. t IN N0.trans ==> H.pre (p.fT t) = ms_push N0.places p.fP (N0.pre t) /\
                          H.post (p.fT t) = ms_push N0.places p.fP (N0.post t)) /\
   (!x y. x IN N0.places /\ y IN N0.places /\ p.fP x = p.fP y ==> x = y) /\
   (!x y. x IN N0.trans /\ y IN N0.trans /\ p.fT x = p.fT y ==> x = y)` by
    fs[fagt_4_21_u1_inj_def, fagt_4_21_u1_ptmor_def] >>
  `!y. y IN U.places ==> (q:(num,num,num,num) ptmor).fP y IN H.places` by metis_tac[] >>
  `!t. t IN U.trans ==> (q:(num,num,num,num) ptmor).fT t IN H.trans` by metis_tac[] >>
  `!t. t IN U.trans ==> H.pre ((q:(num,num,num,num) ptmor).fT t) = ms_push U.places q.fP (U.pre t)` by
    (rpt strip_tac >> Cases_on `t = 1`
     >- (`(q:(num,num,num,num) ptmor).fT t = tr /\ U.pre t = (\p. if p = w then 1 else 0)` by metis_tac[] >>
         `ms_push U.places (q:(num,num,num,num) ptmor).fP (\p. if p = w then 1 else 0) = (\p. if p = q.fP w then 1 else 0)` by
           (irule c715_aux_5 >> first_assum ACCEPT_TAC) >>
         qpat_x_assum `(q:(num,num,num,num) ptmor).fT t = tr` SUBST1_TAC >>
         qpat_x_assum `U.pre t = _` SUBST1_TAC >>
         qpat_x_assum `ms_push _ _ _ = _` SUBST1_TAC >>
         qpat_x_assum `(q:(num,num,num,num) ptmor).fP w = w0` SUBST1_TAC >>
         qpat_x_assum `H.pre tr = _` ACCEPT_TAC)
     >> `t IN N0.trans` by metis_tac[] >>
     `ms_push U.places (q:(num,num,num,num) ptmor).fP (N0.pre t) = ms_push N0.places (p:(num,num,num,num) ptmor).fP (N0.pre t)` by
       (irule c715_aux_6 >> metis_tac[]) >>
     metis_tac[]) >>
  `!t. t IN U.trans ==> H.post ((q:(num,num,num,num) ptmor).fT t) = ms_push U.places q.fP (U.post t)` by
    (rpt strip_tac >> Cases_on `t = 1`
     >- (`(q:(num,num,num,num) ptmor).fT t = tr /\ U.post t = (\p. 0)` by metis_tac[] >> asm_rewrite_tac[fagt_4_21_aux_64])
     >> `t IN N0.trans` by metis_tac[] >>
     `ms_push U.places (q:(num,num,num,num) ptmor).fP (N0.post t) = ms_push N0.places (p:(num,num,num,num) ptmor).fP (N0.post t)` by
       (irule c715_aux_6 >> metis_tac[]) >>
     metis_tac[]) >>
  `!x y. x IN U.places /\ y IN U.places /\ (q:(num,num,num,num) ptmor).fP x = q.fP y ==> x = y` by
    (rpt strip_tac >> Cases_on `x = 0` >> Cases_on `y = 0` >> metis_tac[]) >>
  `!x y. x IN U.trans /\ y IN U.trans /\ (q:(num,num,num,num) ptmor).fT x = q.fT y ==> x = y` by
    (rpt strip_tac >> Cases_on `x = 1` >> Cases_on `y = 1` >> metis_tac[]) >>
  conj_tac
  >- (PURE_REWRITE_TAC[fagt_4_21_u1_inj_def, fagt_4_21_u1_ptmor_def] >> metis_tac[])
  >> PURE_REWRITE_TAC[fagt_4_21_aux_57] >>
  `(!y. y IN N0.places ==> ptmor_fP (c715_incl N0) y = y) /\
   (!t. t IN N0.trans ==> ptmor_fT (c715_incl N0) t = t)` by
    simp_tac (srw_ss()) [c715_incl_def, restrict_def] >>
  qpat_x_assum `is_ptmor N0 H p` mp_tac >>
  PURE_REWRITE_TAC[fagt_4_21_u1_ptmor_def] >> strip_tac >>
  rpt conj_tac >> rpt strip_tac >> TRY (res_tac >> NO_TAC) >>
  simp_tac (srw_ss()) [c715_incl_def, restrict_def] >> ASM_REWRITE_TAC[] >>
  res_tac >> ASM_REWRITE_TAC[]
QED

(* aux for 7.15-c1: an injective c715_add N0 w -> H gives an injective C -> H *)
Theorem c715_aux_10:
  !N0 w (H : (num,num) ptnet) q.
    (w = 0 \/ w IN N0.places) /\ inj_ptmor (c715_add N0 w) H q ==> ?g. inj_ptmor c715_C H g
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> rewrite_tac[c715_aux_8] >>
  `w IN (c715_add N0 w).places /\ 1 IN (c715_add N0 w).trans` by (rw[c715_add_def] >> fs[]) >>
  `(c715_add N0 w).pre 1 = (\p. if p = w then 1 else 0) /\ (c715_add N0 w).post 1 = (\p. 0)` by
    rw[c715_add_def] >>
  qpat_x_assum `inj_ptmor _ _ _` mp_tac >>
  PURE_REWRITE_TAC[fagt_4_21_u1_inj_def, fagt_4_21_u1_ptmor_def] >> strip_tac >>
  first_x_assum (K ALL_TAC) >> first_x_assum (K ALL_TAC) >>
  qpat_x_assum `!tr. _ ==> H.post _ = _` (qspec_then `1` mp_tac) >>
  qpat_x_assum `!tr. _ ==> H.pre _ = _` (qspec_then `1` mp_tac) >>
  qpat_x_assum `!tr. _ ==> _ IN H.trans` (qspec_then `1` mp_tac) >>
  qpat_x_assum `!p. _ ==> _ IN H.places` (qspec_then `w` mp_tac) >>
  asm_rewrite_tac[fagt_4_21_aux_64] >>
  `!f:num->num. ms_push (c715_add N0 w).places f (\p. if p = w then 1 else 0) = (\p. if p = f w then 1 else 0)` by
    (gen_tac >> irule c715_aux_5 >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  metis_tac[]
QED

(* aux for 7.15-c1: R is the coproduct of R and the empty net *)
Theorem c715_aux_11:
  is_coproduct (PTNets : ((num,num,num,num) ptmor, (num,num) ptnet) cat)
    (c715_R,c715_E,c715_R) (ptmor_id c715_R,c715_e)
Proof
  strip_assume_tac c715_aux_3 >>
  `is_category (PTNets : ((num,num,num,num) ptmor, (num,num) ptnet) cat)` by
    simp_tac bool_ss [fagt_4_21_aux_cat] >>
  `is_ptmor c715_R c715_R (ptmor_id c715_R)` by
    (qpat_x_assum `is_category _` mp_tac >>
     simp_tac bool_ss [fagt_2_10_def, fagt_4_21_aux_51] >> strip_tac >>
     fs[fagt_4_21_u1_cat_def]) >>
  rewrite_tac[fagt_A_26_def, fagt_4_21_aux_51] >> asm_rewrite_tac[c715_aux_1] >>
  rpt strip_tac >> simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `f` >> asm_rewrite_tac[] >>
      `g = c715_e` by metis_tac[c715_aux_2] >>
      conj_tac
      >- (qpat_x_assum `is_category _` mp_tac >>
          simp_tac bool_ss [fagt_2_10_def, fagt_4_21_aux_51] >> strip_tac >>
          `PTNets.id c715_R = ptmor_id c715_R` by simp[fagt_4_21_u1_cat_def] >>
          metis_tac[])
      >> rw[ptmor_comp_def, c715_E_def, c715_e_def, restrict_def,
            fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM])
  >> rpt strip_tac >>
  qpat_x_assum `is_category _` mp_tac >>
  simp_tac bool_ss [fagt_2_10_def, fagt_4_21_aux_51] >> strip_tac >>
  `PTNets.id c715_R = ptmor_id c715_R` by simp[fagt_4_21_u1_cat_def] >>
  metis_tac[]
QED

(* aux for 7.15-c1: a coproduct in the tagged category, as in Thm 11.15 *)
Theorem c715_aux_11t:
  !C A B D iA iB.
    is_coproduct (tag_cat C) (A,B,D) ((A,(iA,D)),(B,(iB,D))) <=>
    is_coproduct C (A,B,D) (iA,iB)
Proof
  simp[fagt_A_26_def, fagt_11_11_aux_2] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS]
QED

(* aux for 7.15-c1: the only morphism E -> N of the tagged category *)
Theorem c715_aux_12:
  !N : (num,num) ptnet.
    (@f. f IN (tag_cat PTNets).hom c715_E N) = (c715_E,(c715_e,N))
Proof
  gen_tac >>
  `(tag_cat PTNets).hom c715_E N = {(c715_E,(c715_e,N))}` by
    (rw[EXTENSION, fagt_11_11_aux_1, fagt_4_21_u1_cat_def] >>
     metis_tac[c715_aux_1, c715_aux_2]) >>
  asm_rewrite_tac[IN_SING, SELECT_REFL]
QED

(* aux for 7.15-c1: n satisfies Acc(c) iff there is no injective C -> H *)
Theorem c715_aux_13:
  !(H : (num,num) ptnet) n.
    wf_ptnet H /\ is_ptmor c715_R H n ==>
    (acon_sat (tag_cat PTNets) ptnets_M c715_R H (c715_R,(n,H))
       (acc_of_con (tag_cat PTNets) (ptnets_M : ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet) set) ptnets_M c715_R
          (con_neg (con_pc (tag_cat PTNets) c715_E c715_C)
           : ((num,num) ptnet, (num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet, 'i) constraint)) <=>
     ~?q. inj_ptmor c715_C H q)
Proof
  rpt strip_tac >> strip_assume_tac c715_aux_3 >>
  qspec_then `H` mp_tac (INST_TYPE [``:'a`` |-> ``:'i``] c715_aux_4) >>
  asm_rewrite_tac[] >> disch_then (SUBST1_TAC o SYM) >>
  rewrite_tac[fagt_7_2_u1_def, c715_aux_12] >>
  `INFINITE univ(:num)` by simp[INFINITE_NUM_UNIV] >>
  qspecl_then [`tag_cat PTNets`, `ptnets_M`, `ptnets_M`, `c715_R`, `c715_E`, `c715_C`,
               `(c715_E,(c715_e,c715_C))`, `H`, `(c715_R,(n,H))`, `c715_R`,
               `(c715_R,(ptmor_id c715_R,c715_R))`, `(c715_E,(c715_e,c715_R))`]
    mp_tac (INST_TYPE [``:'i`` |-> ``:'i``] c715a_aux_6) >>
  impl_tac
  >- (`is_category (tag_cat (PTNets : ((num,num,num,num) ptmor, (num,num) ptnet) cat))` by
        (irule fagt_11_11_aux_3 >> rewrite_tac[fagt_4_21_aux_cat]) >>
      `is_weak_adhesive_hlr_category (tag_cat (PTNets : ((num,num,num,num) ptmor, (num,num) ptnet) cat)) ptnets_M` by
        (irule fagt_4_21_aux_weak >> asm_rewrite_tac[]) >>
      asm_rewrite_tac[c715_aux_11t, c715_aux_11, c715a_aux_3, c715a_aux_4] >>
      simp_tac bool_ss [fagt_11_11_aux_1, fagt_4_21_aux_51, fagt_4_21_aux_47, pairTheory.PAIR_EQ] >>
      asm_rewrite_tac[c715_aux_1] >> metis_tac[c715_aux_1])
  >> disch_then ACCEPT_TAC
QED

(* aux for 7.15-c1: the identity of a net is a morphism *)
Theorem c715_aux_14:
  !N : (num,num) ptnet. wf_ptnet N ==> is_ptmor N N (ptmor_id N)
Proof
  rpt strip_tac >>
  `is_category (PTNets : ((num,num,num,num) ptmor, (num,num) ptnet) cat)` by
    simp_tac bool_ss [fagt_4_21_aux_cat] >>
  pop_assum mp_tac >> simp_tac bool_ss [fagt_2_10_def, fagt_4_21_aux_51] >> strip_tac >>
  `PTNets.id N = ptmor_id N` by simp[fagt_4_21_u1_cat_def] >>
  metis_tac[]
QED

(* aux for 7.15-c1: a finite multiset on A is one on any larger set *)
Theorem c715_aux_15:
  !A B (w : 'a -> num). fcm_multiset A w /\ A SUBSET B ==> fcm_multiset B w
Proof
  rw[fcm_multiset_def, SUBSET_DEF] >> metis_tac[]
QED

(* aux for 7.15-c1: the gluings S_j, s_j for j = 1, 2 *)
Theorem c715_aux_16:
  !j. j = 1 \/ j = 2 ==>
      wf_ptnet (c715_S j) /\ 0 NOTIN (c715_S j).places /\ 1 NOTIN (c715_S j).trans /\
      (c715_S j).trans = {0} /\ (c715_S j).post 0 <> (\p. 0) /\
      fcm_multiset (c715_S j).places ((c715_S j).post 0) /\
      is_ptmor c715_R (c715_S j) (c715_s j) /\
      (!w. w IN c715_W j <=> w = 0 \/ w IN (c715_S j).places)
Proof
  `!n:num. {x | (if x = n then 1n else 0) <> 0} = {n}` by rw[EXTENSION] >>
  `wf_ptnet c715_R` by simp[c715_aux_3] >>
  `wf_ptnet c715_S2` by rw[fagt_4_21_u1_def, c715_S2_def, fcm_multiset_def] >>
  `c715_S 1 = c715_R /\ c715_s 1 = ptmor_id c715_R /\ c715_W 1 = {0; 1; 2} /\
   c715_S 2 = c715_S2 /\ c715_W 2 = {0; 1} /\
   c715_s 2 = <| fP := restrict {1n; 2n} (\p. 1n); fT := restrict {0n} (\t. 0n) |>` by
    simp[c715_S_def, c715_s_def, c715_W_def] >>
  gen_tac >> disch_then (fn th => DISJ_CASES_THEN SUBST1_TAC th) >> asm_rewrite_tac[]
  >- (simp[c715_aux_14] >> simp[c715_R_def, FUN_EQ_THM, fcm_multiset_def] >>
      rw[] >> TRY (qexists_tac `2` >> simp[]) >> metis_tac[])
  >> rpt conj_tac
  >- simp[c715_S2_def]
  >- simp[c715_S2_def]
  >- simp[c715_S2_def]
  >- (simp[c715_S2_def, FUN_EQ_THM] >> qexists_tac `1` >> simp[])
  >- simp[c715_S2_def, fcm_multiset_def]
  >- (`1n IN {1n; 2n} /\ 2n IN {1n; 2n}` by simp[] >>
      `!f:num->num. ms_push {1n; 2n} f (\p. if p = 1 then 1 else 0) = (\q. if q = f 1 then 1 else 0) /\
                    ms_push {1n; 2n} f (\p. if p = 2 then 1 else 0) = (\q. if q = f 2 then 1 else 0)` by
        metis_tac[c715_aux_5] >>
      simp[fagt_4_21_u1_ptmor_def, c715_R_def, c715_S2_def, restrict_def] >>
      `restrict {1n; 2n} (\p. 1n) = (\p. if p = 1 \/ p = 2 then 1 else ARB)` by
        simp[restrict_def, FUN_EQ_THM] >>
      asm_simp_tac (srw_ss()) [restrict_def] >> rw[FUN_EQ_THM])
  >> simp[c715_S2_def] >> metis_tac[]
QED

(* aux for 7.15-c1: N0 with the new transition is a net, and contains N0 *)
Theorem c715_aux_17:
  !(N0 : (num,num) ptnet) w.
    wf_ptnet N0 /\ 1 NOTIN N0.trans /\ (w = 0 \/ w IN N0.places) ==>
    wf_ptnet (c715_add N0 w) /\ is_ptmor N0 (c715_add N0 w) (c715_incl N0)
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `wf_ptnet N0 /\ 1 NOTIN N0.trans` by asm_rewrite_tac[] >>
  `N0.places SUBSET (c715_add N0 w).places` by (rw[c715_add_def, SUBSET_DEF]) >>
  `w IN (c715_add N0 w).places` by (rw[c715_add_def] >> fs[]) >>
  `!t. t IN N0.trans ==> t <> 1` by metis_tac[] >>
  `!t. t IN N0.trans ==> fcm_multiset N0.places (N0.pre t) /\ fcm_multiset N0.places (N0.post t)` by
    fs[fagt_4_21_u1_def] >>
  conj_tac
  >- (simp_tac bool_ss [fagt_4_21_u1_def] >> rpt strip_tac >>
      fs[c715_add_def] >> rw[] >> fs[] >>
      TRY (irule c715_aux_15 >> metis_tac[]) >>
      `!n:num. {x | (if x = n then 1n else 0) <> 0} = {n}` by rw[EXTENSION] >>
      rw[fcm_multiset_def] >> fs[] >> rw[] >> fs[])
  >> simp_tac (srw_ss()) [fagt_4_21_u1_ptmor_def, c715_incl_def, restrict_def] >>
  rpt conj_tac
  >- metis_tac[SUBSET_DEF]
  >- simp[c715_add_def]
  >> `ms_push N0.places (\p. if p IN N0.places then p else ARB) = ms_push N0.places (\p. p)` by
    (mp_tac (ISPECL [``(N0 : (num,num) ptnet).places``, ``\p:num. p``] (CONJUNCT1 (CONJUNCT2 fagt_4_21_aux_64))) >>
     simp_tac bool_ss [restrict_def]) >>
  `!t. t IN N0.trans ==> (c715_add N0 w).pre t = N0.pre t /\ (c715_add N0 w).post t = N0.post t` by
    (rpt strip_tac >> `t <> 1` by metis_tac[] >> asm_simp_tac (srw_ss()) [c715_add_def]) >>
  rpt strip_tac >> TRY (metis_tac[]) >>
  `!t. t IN N0.trans ==> ms_push N0.places (\p. p) (N0.pre t) = N0.pre t /\
                         ms_push N0.places (\p. p) (N0.post t) = N0.post t` by
    metis_tac[fagt_4_21_aux_64] >>
  asm_simp_tac bool_ss []
QED

(* aux for 7.15-c1: t_ji o t_j is the inclusion of S_j *)
Theorem c715_aux_18:
  !j w. ptmor_comp (c715_S j) (c715_u j w) (c715_t j) = c715_incl (c715_S j) /\
        c715_cod (c715_jx j w) = c715_U j w /\ c715_quo (c715_jx j w) = c715_u j w
Proof
  rpt gen_tac >>
  simp[c715_cod_def, c715_quo_def, c715_jx_def, c715_tg_def] >>
  `0 NOTIN (c715_S j).places` by (rw[c715_S_def, c715_R_def, c715_S2_def]) >>
  simp[ptmor_comp_def, c715_u_def, c715_t_def, c715_incl_def, restrict_def, c715_T_def,
       c715_U_def, c715_add_def, fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
  rw[] >> fs[]
QED

(* aux for 7.15-c1: an atom of the tagged category of nets, in terms of injective net morphisms *)
Theorem c715_aux_19:
  !(L : (num,num) ptnet) G m I X x (cf : 'i -> (num,num) ptnet) xf.
    acon_sat (tag_cat PTNets) ptnets_M L G (L,(m,G))
      (acon_atom I X (L,(x,X)) cf (\i. (X,(xf i,cf i)))) <=>
    wf_ptnet L /\ wf_ptnet G /\ is_ptmor L G m /\ wf_ptnet X /\ is_ptmor L X x /\
    (!i. i IN I ==> wf_ptnet (cf i) /\ is_ptmor X (cf i) (xf i)) /\
    (!p. inj_ptmor X G p /\ ptmor_comp L p x = m ==>
         ?i q. i IN I /\ inj_ptmor (cf i) G q /\ ptmor_comp X q (xf i) = p)
Proof
  rpt gen_tac >>
  `!A B (f : (num,num,num,num) ptmor). inj_ptmor A B f ==> is_ptmor A B f` by
    simp_tac bool_ss [fagt_4_21_u1_inj_def] >>
  simp[fagt_7_6_def, fagt_11_11_aux_1, fagt_4_21_aux_51, fagt_4_21_aux_47, PULL_EXISTS] >>
  eq_tac >> rpt strip_tac >> fs[] >> metis_tac[]
QED

(* aux for 7.15-c1: the j-th atom in terms of injective net morphisms *)
Theorem c715_aux_20:
  !j (H : (num,num) ptnet) n.
    (j = 1 \/ j = 2) /\ wf_ptnet H /\ is_ptmor c715_R H n ==>
    (acon_sat (tag_cat PTNets) ptnets_M c715_R H (c715_R,(n,H)) (c715_atom j) <=>
     !p. inj_ptmor (c715_S j) H p /\ ptmor_comp c715_R p (c715_s j) = n ==>
         ?w q. w IN c715_W j /\ inj_ptmor (c715_U j w) H q /\
               ptmor_comp (c715_S j) q (c715_incl (c715_S j)) = p)
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `wf_ptnet c715_R` by simp[c715_aux_3] >>
  qpat_x_assum `j = 1 \/ j = 2` (fn th => assume_tac th >> strip_assume_tac (MATCH_MP c715_aux_16 th)) >>
  `!w. w IN c715_W j ==>
       wf_ptnet (c715_U j w) /\ is_ptmor (c715_S j) (c715_U j w) (c715_incl (c715_S j))` by
    (rpt gen_tac >> strip_tac >> rewrite_tac[c715_U_def] >> irule c715_aux_17 >> metis_tac[]) >>
  rewrite_tac[c715_atom_def, c715_tg_def] >>
  simp[c715_aux_19, PULL_EXISTS, c715_aux_18] >> metis_tac[]
QED

(* aux for 7.15-c1: the gluings are told apart by their nets *)
Theorem c715_aux_21:
  c715_ix 1 <> c715_ix 2
Proof
  strip_tac >>
  pop_assum (mp_tac o Q.AP_TERM `\x. 2n IN (FST (OUTR x) : (num,num) ptnet).places`) >>
  simp[c715_ix_def, c715_S_def, c715_R_def, c715_S2_def]
QED

(* aux for 7.15-c1: with a sink transition in H, every injective S_j -> H extends to some T_ji *)
Theorem c715_aux_22:
  !j (H : (num,num) ptnet) p tr w0.
    (j = 1 \/ j = 2) /\ inj_ptmor (c715_S j) H p /\
    tr IN H.trans /\ w0 IN H.places /\
    H.pre tr = (\p. if p = w0 then 1 else 0) /\ H.post tr = (\p. 0) ==>
    ?w q. w IN c715_W j /\ inj_ptmor (c715_U j w) H q /\
          ptmor_comp (c715_S j) q (c715_incl (c715_S j)) = p
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `j = 1 \/ j = 2` (fn th => assume_tac th >> strip_assume_tac (MATCH_MP c715_aux_16 th)) >>
  `is_ptmor (c715_S j) H p` by fs[fagt_4_21_u1_inj_def] >>
  `H.post (p.fT 0) = ms_push (c715_S j).places p.fP ((c715_S j).post 0)` by
    (qpat_x_assum `is_ptmor (c715_S j) H p` mp_tac >>
     PURE_REWRITE_TAC[fagt_4_21_u1_ptmor_def] >> asm_rewrite_tac[IN_SING] >> metis_tac[]) >>
  `!t. t IN (c715_S j).trans ==> p.fT t <> tr` by
    (asm_rewrite_tac[IN_SING] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
     `ms_push (c715_S j).places p.fP ((c715_S j).post 0) <> (\p. 0)` by
       (irule c715_aux_7 >> asm_rewrite_tac[]) >>
     metis_tac[]) >>
  Cases_on `?y. y IN (c715_S j).places /\ p.fP y = w0`
  >- (pop_assum strip_assume_tac >>
      `y <> 0` by metis_tac[] >>
      qexistsl_tac [`y`, `c715_ext (c715_S j) y p tr w0`] >>
      asm_rewrite_tac[c715_U_def] >>
      qspecl_then [`c715_S j`, `y`, `p`, `H`, `tr`, `w0`] mp_tac c715_aux_9 >>
      impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
      strip_tac >> asm_rewrite_tac[])
  >> qexistsl_tac [`0`, `c715_ext (c715_S j) 0 p tr w0`] >>
  asm_rewrite_tac[c715_U_def] >>
  qspecl_then [`c715_S j`, `0`, `p`, `H`, `tr`, `w0`] mp_tac c715_aux_9 >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  strip_tac >> asm_rewrite_tac[]
QED

(* aux for 7.15-c1: the morphism S_2 -> H through which n factors when it merges p_1 and p_2 *)
Definition c715_p2_def:
  c715_p2 (n : (num,num,num,num) ptmor) =
    (<| fP := restrict {1n} (\p. n.fP 1); fT := restrict {0n} (\t. n.fT 0) |>
     : (num,num,num,num) ptmor)
End

(* aux for 7.15-c1: every n : R -> H is p o s_j for an injective p : S_j -> H *)
Theorem c715_aux_23:
  !(H : (num,num) ptnet) n.
    wf_ptnet H /\ is_ptmor c715_R H n ==>
    ?j p. (j = 1 \/ j = 2) /\ inj_ptmor (c715_S j) H p /\ ptmor_comp c715_R p (c715_s j) = n
Proof
  rpt strip_tac >>
  `wf_ptnet c715_R` by simp[c715_aux_3] >>
  `c715_R.places = {1; 2} /\ c715_R.trans = {0} /\
   c715_R.pre 0 = (\p. if p = 1 then 1 else 0) /\ c715_R.post 0 = (\p. if p = 2 then 1 else 0)` by
    simp[c715_R_def] >>
  `1n IN {1n; 2n} /\ 2n IN {1n; 2n}` by simp[] >>
  `(!x. x IN c715_R.places ==> n.fP x IN H.places) /\ n.fT 0 IN H.trans /\
   (!x. x NOTIN c715_R.places ==> n.fP x = ARB) /\ (!t. t NOTIN c715_R.trans ==> n.fT t = ARB) /\
   H.pre (n.fT 0) = (\q. if q = n.fP 1 then 1 else 0) /\
   H.post (n.fT 0) = (\q. if q = n.fP 2 then 1 else 0)` by
    (`!f:num->num. ms_push {1n; 2n} f (\p. if p = 1 then 1 else 0) = (\q. if q = f 1 then 1 else 0) /\
                   ms_push {1n; 2n} f (\p. if p = 2 then 1 else 0) = (\q. if q = f 2 then 1 else 0)` by
       metis_tac[c715_aux_5] >>
     qpat_x_assum `is_ptmor c715_R H n` mp_tac >>
     PURE_REWRITE_TAC[fagt_4_21_u1_ptmor_def] >> asm_rewrite_tac[IN_SING] >>
     strip_tac >> rpt conj_tac >>
     TRY (first_assum MATCH_ACCEPT_TAC) >>
     qpat_x_assum `!tr. tr = 0 ==> H.post _ = _` (qspec_then `0` mp_tac) >>
     qpat_x_assum `!tr. tr = 0 ==> H.pre _ = _` (qspec_then `0` mp_tac) >>
     qpat_x_assum `!tr. tr = 0 ==> _ IN H.trans` (qspec_then `0` mp_tac) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  Cases_on `n.fP 1 = n.fP 2`
  >- (qexistsl_tac [`2`, `c715_p2 n`] >>
      `c715_S 2 = c715_S2 /\
       c715_s 2 = <| fP := restrict {1n; 2n} (\p. 1n); fT := restrict {0n} (\t. 0n) |>` by
        simp[c715_S_def, c715_s_def] >>
      asm_rewrite_tac[] >>
      `1n IN {1n}` by simp[] >>
      conj_tac
      >- (simp_tac (srw_ss()) [fagt_4_21_u1_inj_def, fagt_4_21_u1_ptmor_def, c715_S2_def,
                               c715_p2_def, restrict_def] >>
          `!f:num->num. ms_push {1n} f (\p. if p = 1 then 1 else 0) = (\q. if q = f 1 then 1 else 0)` by
            metis_tac[c715_aux_5] >>
          asm_simp_tac (srw_ss()) [] >> metis_tac[IN_INSERT])
      >> simp_tac (srw_ss()) [ptmor_comp_def, c715_p2_def, restrict_def,
                              fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
      asm_rewrite_tac[] >> conj_tac >> gen_tac >> rpt (COND_CASES_TAC >> asm_rewrite_tac[]) >>
      fs[] >> metis_tac[IN_INSERT, NOT_IN_EMPTY])
  >> qexistsl_tac [`1`, `n`] >>
  `c715_S 1 = c715_R /\ c715_s 1 = ptmor_id c715_R` by simp[c715_S_def, c715_s_def] >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (asm_rewrite_tac[fagt_4_21_u1_inj_def, IN_INSERT, NOT_IN_EMPTY] >> metis_tac[])
  >> `is_category (PTNets : ((num,num,num,num) ptmor, (num,num) ptnet) cat)` by
       simp_tac bool_ss [fagt_4_21_aux_cat] >>
  pop_assum mp_tac >> simp_tac bool_ss [fagt_2_10_def, fagt_4_21_aux_51] >> strip_tac >>
  `PTNets.id c715_R = ptmor_id c715_R` by simp[fagt_4_21_u1_cat_def] >>
  metis_tac[]
QED

(* aux for 7.15-c1: the explicit condition holds for n iff there is no injective C -> H *)
Theorem c715_aux_24:
  !(H : (num,num) ptnet) n.
    wf_ptnet H /\ is_ptmor c715_R H n ==>
    (acon_sat (tag_cat PTNets) ptnets_M c715_R H (c715_R,(n,H)) c715_acc <=>
     ~?q. inj_ptmor c715_C H q)
Proof
  rpt strip_tac >>
  `wf_ptnet c715_R` by simp[c715_aux_3] >>
  `c715_ix 2 <> c715_ix 1` by metis_tac[c715_aux_21] >>
  `acon_sat (tag_cat PTNets) ptnets_M c715_R H (c715_R,(n,H)) c715_acc <=>
   ~(acon_sat (tag_cat PTNets) ptnets_M c715_R H (c715_R,(n,H)) (c715_atom 1) /\
     acon_sat (tag_cat PTNets) ptnets_M c715_R H (c715_R,(n,H)) (c715_atom 2))` by
    (rewrite_tac[c715_acc_def, fagt_7_6_def] >>
     asm_simp_tac bool_ss [fagt_11_11_aux_1, fagt_4_21_aux_51, IN_INSERT, NOT_IN_EMPTY] >>
     eq_tac >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> fs[] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >>
  qspecl_then [`1`, `H`, `n`] mp_tac c715_aux_20 >> impl_tac >- asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >>
  qspecl_then [`2`, `H`, `n`] mp_tac c715_aux_20 >> impl_tac >- asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >>
  eq_tac
  >- (rpt strip_tac >> qpat_x_assum `~(_ /\ _)` mp_tac >> simp_tac bool_ss [] >>
      `?tr w0. tr IN H.trans /\ w0 IN H.places /\
               H.pre tr = (\p. if p = w0 then 1 else 0) /\ H.post tr = (\p. 0)` by
        metis_tac[c715_aux_8] >>
      conj_tac >> rpt strip_tac >> irule c715_aux_22 >> asm_rewrite_tac[] >> metis_tac[])
  >> rpt strip_tac >>
  qspecl_then [`H`, `n`] mp_tac c715_aux_23 >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`j`, `p`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `?w q. w IN c715_W j /\ inj_ptmor (c715_U j w) H q` by
    (qpat_x_assum `j = 1 \/ j = 2` strip_assume_tac >> rpt BasicProvers.VAR_EQ_TAC >>
     res_tac >> metis_tac[]) >>
  `w = 0 \/ w IN (c715_S j).places` by metis_tac[c715_aux_16] >>
  qpat_x_assum `inj_ptmor (c715_U j w) H q` mp_tac >> rewrite_tac[c715_U_def] >> strip_tac >>
  metis_tac[c715_aux_10]
QED

(* aux for 7.15-c1: an injective net morphism onto both components is an isomorphism *)
Theorem c715_aux_25:
  !(A : (num,num) ptnet) B (i : (num,num,num,num) ptmor).
    wf_ptnet A /\ wf_ptnet B /\ inj_ptmor A B i /\
    IMAGE i.fP A.places = B.places /\ IMAGE i.fT A.trans = B.trans ==>
    iso PTNets A B i
Proof
  rpt strip_tac >>
  `is_ptmor A B i` by fs[fagt_4_21_u1_inj_def] >>
  `(!x. x IN A.places ==> i.fP x IN B.places) /\ (!t. t IN A.trans ==> i.fT t IN B.trans) /\
   (!t. t IN A.trans ==> B.pre (i.fT t) = ms_push A.places i.fP (A.pre t) /\
                         B.post (i.fT t) = ms_push A.places i.fP (A.post t))` by
    (qpat_x_assum `is_ptmor A B i` mp_tac >> PURE_REWRITE_TAC[fagt_4_21_u1_ptmor_def] >>
     metis_tac[]) >>
  `BIJ i.fP A.places B.places /\ BIJ i.fT A.trans B.trans` by
    (qpat_x_assum `inj_ptmor _ _ _` mp_tac >> PURE_REWRITE_TAC[fagt_4_21_u1_inj_def] >>
     strip_tac >> rewrite_tac[BIJ_DEF, INJ_DEF, SURJ_DEF] >>
     qpat_x_assum `IMAGE i.fP _ = _` (assume_tac o SYM) >>
     qpat_x_assum `IMAGE i.fT _ = _` (assume_tac o SYM) >>
     asm_rewrite_tac[IN_IMAGE] >> metis_tac[]) >>
  `(!x. x IN B.places ==> LINV i.fP A.places x IN A.places /\ i.fP (LINV i.fP A.places x) = x) /\
   (!x. x IN A.places ==> LINV i.fP A.places (i.fP x) = x) /\
   (!t. t IN B.trans ==> LINV i.fT A.trans t IN A.trans /\ i.fT (LINV i.fT A.trans t) = t) /\
   (!t. t IN A.trans ==> LINV i.fT A.trans (i.fT t) = t)` by
    metis_tac[BIJ_LINV_INV, BIJ_LINV_BIJ, BIJ_DEF, INJ_DEF, LINV_DEF] >>
  qabbrev_tac `j = (<| fP := restrict B.places (LINV i.fP A.places);
                       fT := restrict B.trans (LINV i.fT A.trans) |> : (num,num,num,num) ptmor)` >>
  `(!x. ptmor_fP j x = if x IN B.places then LINV i.fP A.places x else ARB) /\
   (!t. ptmor_fT j t = if t IN B.trans then LINV i.fT A.trans t else ARB)` by
    simp[Abbr`j`, restrict_def] >>
  `!w. fcm_multiset A.places w ==> ms_push B.places (ptmor_fP j) (ms_push A.places i.fP w) = w` by
    (rpt strip_tac >>
     `ms_push B.places (ptmor_fP j) (ms_push A.places i.fP w) =
      ms_push A.places (\x. ptmor_fP j (i.fP x)) w` by
       (irule fagt_4_21_aux_1 >> metis_tac[]) >>
     pop_assum SUBST1_TAC >>
     `ms_push A.places (\x. ptmor_fP j (i.fP x)) = ms_push A.places (\x. x)` by
       (irule fagt_4_21_aux_3 >> asm_simp_tac bool_ss []) >>
     pop_assum SUBST1_TAC >> metis_tac[fagt_4_21_aux_64]) >>
  `!t. t IN A.trans ==> fcm_multiset A.places (A.pre t) /\ fcm_multiset A.places (A.post t)` by
    fs[fagt_4_21_u1_def] >>
  `is_ptmor B A j` by
    (PURE_REWRITE_TAC[fagt_4_21_u1_ptmor_def] >> asm_simp_tac bool_ss [] >>
     rpt strip_tac >> metis_tac[]) >>
  rewrite_tac[fagt_A_9_def, fagt_4_21_aux_51] >>
  `PTNets.id A = ptmor_id A /\ PTNets.id B = ptmor_id B` by simp[fagt_4_21_u1_cat_def] >>
  asm_rewrite_tac[] >> qexists_tac `j` >> asm_rewrite_tac[] >>
  `(!x. x NOTIN A.places ==> i.fP x = ARB) /\ (!t. t NOTIN A.trans ==> i.fT t = ARB)` by
    (qpat_x_assum `is_ptmor A B i` mp_tac >> PURE_REWRITE_TAC[fagt_4_21_u1_ptmor_def] >>
     metis_tac[]) >>
  rewrite_tac[ptmor_comp_def, ptmor_id_def] >>
  simp_tac (srw_ss()) [fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM, restrict_def] >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >> rpt COND_CASES_TAC >> metis_tac[]
QED

(* aux for 7.15-c1: every gluing s : R -> S0 is isomorphic to s_1 or s_2 *)
Theorem c715_aux_26:
  !(S0 : (num,num) ptnet) s.
    wf_ptnet S0 /\ is_ptmor c715_R S0 s /\
    IMAGE s.fP c715_R.places = S0.places /\ IMAGE s.fT c715_R.trans = S0.trans ==>
    ?j i. (j = 1 \/ j = 2) /\ iso PTNets (c715_S j) S0 i /\ ptmor_comp c715_R i (c715_s j) = s
Proof
  rpt strip_tac >> drule_all c715_aux_23 >> strip_tac >>
  qexistsl_tac [`j`, `p`] >> asm_rewrite_tac[] >>
  `wf_ptnet (c715_S j) /\ is_ptmor c715_R (c715_S j) (c715_s j)` by metis_tac[c715_aux_16] >>
  `(!x. x IN c715_R.places ==> p.fP ((c715_s j).fP x) = s.fP x) /\
   (!t. t IN c715_R.trans ==> p.fT ((c715_s j).fT t) = s.fT t)` by metis_tac[fagt_4_21_aux_57] >>
  `(!x. x IN c715_R.places ==> (c715_s j).fP x IN (c715_S j).places) /\
   (!t. t IN c715_R.trans ==> (c715_s j).fT t IN (c715_S j).trans)` by
    (qpat_x_assum `is_ptmor c715_R (c715_S j) _` mp_tac >> PURE_REWRITE_TAC[fagt_4_21_u1_ptmor_def] >>
     metis_tac[]) >>
  `(!x. x IN (c715_S j).places ==> p.fP x IN S0.places) /\
   (!t. t IN (c715_S j).trans ==> p.fT t IN S0.trans)` by
    (qpat_x_assum `inj_ptmor _ _ p` mp_tac >>
     PURE_REWRITE_TAC[fagt_4_21_u1_inj_def, fagt_4_21_u1_ptmor_def] >> metis_tac[]) >>
  qspecl_then [`c715_S j`, `S0`, `p`] mp_tac c715_aux_25 >> asm_rewrite_tac[] >>
  disch_then irule >>
  `!x. x IN S0.places <=> ?y. x = s.fP y /\ y IN c715_R.places` by
    (qpat_x_assum `IMAGE s.fP _ = _` (fn th => rewrite_tac[GSYM th]) >> rewrite_tac[IN_IMAGE]) >>
  `!t. t IN S0.trans <=> ?y. t = s.fT y /\ y IN c715_R.trans` by
    (qpat_x_assum `IMAGE s.fT _ = _` (fn th => rewrite_tac[GSYM th]) >> rewrite_tac[IN_IMAGE]) >>
  rewrite_tac[EXTENSION, IN_IMAGE] >> conj_tac >> gen_tac >> eq_tac >> strip_tac >>
  metis_tac[]
QED

(* aux for 7.15-c1: s_1 and s_2 are not isomorphic over R *)
Theorem c715_aux_27:
  !j k i. (j = 1 \/ j = 2) /\ (k = 1 \/ k = 2) /\ iso PTNets (c715_S j) (c715_S k) i /\
          ptmor_comp c715_R i (c715_s j) = c715_s k ==> j = k
Proof
  rpt strip_tac >> drule fagt_4_21_aux_49 >> strip_tac >>
  `!x. x IN c715_R.places ==> i.fP ((c715_s j).fP x) = (c715_s k).fP x` by
    metis_tac[fagt_4_21_aux_57] >>
  `1 IN c715_R.places /\ 2 IN c715_R.places` by simp[c715_R_def] >>
  `(c715_s 1).fP 1 = 1 /\ (c715_s 1).fP 2 = 2 /\ (c715_s 2).fP 1 = 1 /\ (c715_s 2).fP 2 = 1` by
    simp[c715_s_def, ptmor_id_def, restrict_def, c715_R_def] >>
  `1 IN (c715_S 1).places /\ 2 IN (c715_S 1).places` by simp[c715_S_def, c715_R_def] >>
  `!x y. x IN (c715_S j).places /\ y IN (c715_S j).places /\ i.fP x = i.fP y ==> x = y` by
    fs[fagt_4_21_u1_inj_def] >>
  CCONTR_TAC >>
  `(j = 1 /\ k = 2) \/ (j = 2 /\ k = 1)` by decide_tac >> rpt BasicProvers.VAR_EQ_TAC
  >- (`i.fP 1 = 1 /\ i.fP 2 = 1` by metis_tac[] >>
      `(1:num) = 2` by metis_tac[] >> fs[])
  >> `i.fP 1 = 1 /\ i.fP 1 = 2` by metis_tac[] >> fs[]
QED

(* aux for 7.15-c1: a pushout of sets over the empty set is the disjoint union *)
Theorem c715_aux_28:
  !(B : 'a set) C0 D f g.
    DISJOINT B C0 /\ D = B UNION C0 /\ (!x. f x = ARB) /\ (!x. g x = ARB) ==>
    is_pushout Sets ({}, B, C0, D) (f, g)
      ((\x. if x IN C0 then x else ARB), (\x. if x IN B then x else ARB))
Proof
  rpt strip_tac >> BasicProvers.VAR_EQ_TAC >>
  simp[fagt_2_16_def, Sets_def] >> rpt strip_tac >>
  TRY (rw[] >> fs[] >> NO_TAC) >> TRY (rw[FUN_EQ_THM] >> NO_TAC) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `\y. if y IN B then h y else if y IN C0 then k y else ARB` >>
      simp[FUN_EQ_THM] >> rw[] >> fs[IN_DISJOINT] >> metis_tac[])
  >> rpt strip_tac >> simp[FUN_EQ_THM] >> qx_gen_tac `z` >>
  fs[FUN_EQ_THM] >>
  Cases_on `z IN B` >- metis_tac[] >>
  Cases_on `z IN C0` >- metis_tac[] >>
  metis_tac[IN_UNION]
QED

(* aux for 7.15-c1: q : C -> T_j is a morphism *)
Theorem c715_aux_29:
  !j. (j = 1 \/ j = 2) ==> is_ptmor c715_C (c715_T j) c715_q /\ inj_ptmor c715_C (c715_T j) c715_q
Proof
  rpt gen_tac >> strip_tac >>
  `0 NOTIN (c715_S j).places /\ 1 NOTIN (c715_S j).trans` by metis_tac[c715_aux_16] >>
  `is_ptmor c715_C (c715_T j) c715_q` by
    (simp_tac (srw_ss()) [fagt_4_21_u1_ptmor_def, c715_q_def, c715_incl_def, restrict_def,
                          c715_C_def, c715_T_def, c715_U_def, c715_add_def] >>
     `ms_push {0n} (\p. if p = 0 then 0 else ARB) (\p. if p = 0 then 1 else 0) =
      (\p. if p = 0 then 1 else 0)` by
       (qspecl_then [`{0n}`, `\p. if p = 0 then 0 else ARB`, `0`] mp_tac c715_aux_5 >>
        simp_tac (srw_ss()) []) >>
     rw[fagt_4_21_aux_64] >> fs[]) >>
  asm_rewrite_tac[fagt_4_21_u1_inj_def] >>
  rw[c715_C_def, c715_incl_def, restrict_def] >> gvs[]
QED

(* aux for 7.15-c1: (1), T_j = S_j + C is the pushout of S_j <- E -> C *)
Theorem c715_aux_30:
  !j. (j = 1 \/ j = 2) ==>
      is_pushout PTNets (c715_E, c715_S j, c715_C, c715_T j) (c715_e, c715_e) (c715_q, c715_t j)
Proof
  rpt gen_tac >> disch_tac >>
  `wf_ptnet (c715_S j) /\ 0 NOTIN (c715_S j).places /\ 1 NOTIN (c715_S j).trans /\
   (c715_S j).trans = {0}` by metis_tac[c715_aux_16] >>
  `wf_ptnet (c715_T j) /\ is_ptmor (c715_S j) (c715_T j) (c715_t j)` by
    (rewrite_tac[c715_T_def, c715_U_def, c715_t_def] >> irule c715_aux_17 >> asm_rewrite_tac[]) >>
  strip_assume_tac c715_aux_3 >>
  `INFINITE univ(:num)` by simp[INFINITE_NUM_UNIV] >>
  irule fagt_4_21_aux_30 >> asm_rewrite_tac[c715_aux_1] >>
  `is_ptmor c715_C (c715_T j) c715_q` by metis_tac[c715_aux_29] >>
  asm_rewrite_tac[] >>
  `(c715_T j).places = (c715_S j).places UNION {0} /\ (c715_T j).trans = (c715_S j).trans UNION {1} /\
   c715_E.places = {} /\ c715_E.trans = {} /\ c715_C.places = {0} /\ c715_C.trans = {1}` by
    (simp[c715_T_def, c715_U_def, c715_add_def, c715_E_def, c715_C_def, EXTENSION] >> metis_tac[]) >>
  `(c715_q.fP = \x. if x IN {0} then x else ARB) /\ (c715_q.fT = \x. if x IN {1} then x else ARB) /\
   ((c715_t j).fP = \x. if x IN (c715_S j).places then x else ARB) /\
   ((c715_t j).fT = \x. if x IN (c715_S j).trans then x else ARB)` by
    simp[c715_q_def, c715_t_def, c715_incl_def, restrict_def, c715_C_def, FUN_EQ_THM] >>
  `(!x. c715_e.fP x = ARB) /\ (!x. c715_e.fT x = ARB)` by simp[c715_e_def] >>
  `is_ptmor c715_C (c715_T 1) c715_q /\ is_ptmor c715_C (c715_T 2) c715_q` by
    metis_tac[c715_aux_29] >>
  asm_rewrite_tac[] >> rpt conj_tac >>
  TRY (simp[ptmor_comp_def, restrict_def, fetch "hlr4_21u1" "ptmor_component_equality",
            FUN_EQ_THM] >> NO_TAC) >>
  irule c715_aux_28 >> asm_rewrite_tac[IN_DISJOINT, IN_SING] >> simp[] >> metis_tac[]
QED

(* aux for 7.15-c1: the quotient c715_add N0 0 -> c715_add N0 w sending place 0 to w *)
Definition c715_qm_def:
  c715_qm (N0 : (num,num) ptnet) (w : num) =
    (<| fP := restrict (c715_add N0 0).places (\p. if p = 0 then w else p);
        fT := restrict (c715_add N0 0).trans (\t. t) |> : (num,num,num,num) ptmor)
End

(* aux for 7.15-c1: the quotient is a morphism onto both components *)
Theorem c715_aux_31:
  !(N0 : (num,num) ptnet) w.
    wf_ptnet N0 /\ 0 NOTIN N0.places /\ 1 NOTIN N0.trans /\ (w = 0 \/ w IN N0.places) ==>
    is_ptmor (c715_add N0 0) (c715_add N0 w) (c715_qm N0 w) /\
    IMAGE (c715_qm N0 w).fP (c715_add N0 0).places = (c715_add N0 w).places /\
    IMAGE (c715_qm N0 w).fT (c715_add N0 0).trans = (c715_add N0 w).trans
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `T0 = c715_add N0 0` >> qabbrev_tac `U = c715_add N0 w` >>
  `(!y. y IN T0.places <=> y = 0 \/ y IN N0.places) /\
   (!t. t IN T0.trans <=> t = 1 \/ t IN N0.trans) /\
   T0.pre 1 = (\p. if p = 0 then 1 else 0) /\ T0.post 1 = (\p. 0) /\
   (!t. t <> 1 ==> T0.pre t = N0.pre t /\ T0.post t = N0.post t)` by
    (simp[Abbr`T0`, c715_add_def] >> rw[] >> metis_tac[]) >>
  `(!y. y IN U.places <=> (y = 0 /\ w = 0) \/ y IN N0.places) /\
   (!t. t IN U.trans <=> t = 1 \/ t IN N0.trans) /\
   U.pre 1 = (\p. if p = w then 1 else 0) /\ U.post 1 = (\p. 0) /\
   (!t. t <> 1 ==> U.pre t = N0.pre t /\ U.post t = N0.post t)` by
    (simp[Abbr`U`, c715_add_def] >> rw[] >> metis_tac[]) >>
  `(!y. (c715_qm N0 w).fP y = if y IN T0.places then (if y = 0 then w else y) else ARB) /\
   (!t. (c715_qm N0 w).fT t = if t IN T0.trans then t else ARB)` by
    simp[c715_qm_def, restrict_def, Abbr`T0`] >>
  `!t. t IN N0.trans ==> t <> 1 /\ fcm_multiset N0.places (N0.pre t) /\
                         fcm_multiset N0.places (N0.post t)` by
    (fs[fagt_4_21_u1_def] >> metis_tac[]) >>
  `N0.places SUBSET T0.places` by metis_tac[SUBSET_DEF] >>
  `!v. fcm_multiset N0.places v ==> ms_push T0.places (c715_qm N0 w).fP v = v` by
    (rpt strip_tac >>
     `ms_push T0.places (c715_qm N0 w).fP v = ms_push N0.places (\p. p) v` by
       (irule c715_aux_6 >> asm_rewrite_tac[] >> metis_tac[]) >>
     metis_tac[fagt_4_21_aux_64]) >>
  `0 IN T0.places` by metis_tac[] >>
  rpt conj_tac
  >- (PURE_REWRITE_TAC[fagt_4_21_u1_ptmor_def] >> asm_rewrite_tac[] >> rpt conj_tac
      >- (rpt strip_tac >> rw[] >> metis_tac[])
      >- (rpt strip_tac >> rw[] >> metis_tac[])
      >- (rpt strip_tac >> rw[] >> metis_tac[])
      >- (rpt strip_tac >> rw[] >> metis_tac[])
      >- (rpt strip_tac >> asm_rewrite_tac[] >> Cases_on `tr = 1`
          >- (asm_rewrite_tac[] >>
              `ms_push T0.places (c715_qm N0 w).fP (\p. if p = 0 then 1 else 0) =
               (\q. if q = (c715_qm N0 w).fP 0 then 1 else 0)` by metis_tac[c715_aux_5] >>
              asm_rewrite_tac[] >> simp[])
          >> metis_tac[])
      >> rpt strip_tac >> asm_rewrite_tac[] >> Cases_on `tr = 1`
      >- asm_rewrite_tac[fagt_4_21_aux_64]
      >> metis_tac[])
  >- (rw[EXTENSION, IN_IMAGE] >> eq_tac >> rpt strip_tac >> rw[] >> fs[] >> metis_tac[])
  >> rw[EXTENSION, IN_IMAGE] >> eq_tac >> rpt strip_tac >> rw[] >> fs[] >> metis_tac[]
QED

(* aux for 7.15-c1: t_ji is the quotient, and t_ji o t_j, t_ji o q are injective *)
Theorem c715_aux_32:
  !j w. (j = 1 \/ j = 2) /\ w IN c715_W j ==>
    wf_ptnet (c715_U j w) /\ c715_u j w = c715_qm (c715_S j) w /\
    is_ptmor (c715_T j) (c715_U j w) (c715_u j w) /\
    epi PTNets (c715_T j) (c715_U j w) (c715_u j w) /\
    inj_ptmor (c715_S j) (c715_U j w) (ptmor_comp (c715_S j) (c715_u j w) (c715_t j)) /\
    inj_ptmor c715_C (c715_U j w) (ptmor_comp c715_C (c715_u j w) c715_q)
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `j = 1 \/ j = 2` (fn th => assume_tac th >> strip_assume_tac (MATCH_MP c715_aux_16 th)) >>
  `c715_u j w = c715_qm (c715_S j) w` by
    simp[c715_u_def, c715_qm_def, c715_T_def, c715_U_def] >>
  `wf_ptnet (c715_U j w) /\ is_ptmor (c715_S j) (c715_U j w) (c715_incl (c715_S j))` by
    (rewrite_tac[c715_U_def] >> irule c715_aux_17 >> asm_rewrite_tac[] >> metis_tac[]) >>
  `wf_ptnet (c715_T j)` by
    (rewrite_tac[c715_T_def, c715_U_def] >> metis_tac[c715_aux_17]) >>
  `is_ptmor (c715_T j) (c715_U j w) (c715_u j w) /\
   IMAGE (c715_u j w).fP (c715_T j).places = (c715_U j w).places /\
   IMAGE (c715_u j w).fT (c715_T j).trans = (c715_U j w).trans` by
    (asm_rewrite_tac[c715_T_def, c715_U_def] >> irule c715_aux_31 >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule c715a_aux_2 >> asm_rewrite_tac[] >> NO_TAC) >>
  rewrite_tac[c715_aux_18] >>
  TRY (asm_rewrite_tac[fagt_4_21_u1_inj_def] >>
       simp_tac (srw_ss()) [c715_incl_def, restrict_def] >> NO_TAC) >>
  `is_ptmor c715_C (c715_T j) c715_q` by metis_tac[c715_aux_29] >>
  `is_ptmor c715_C (c715_U j w) (ptmor_comp c715_C (c715_u j w) c715_q)` by
    (mp_tac (INST_TYPE [``:'p`` |-> ``:num``, ``:'t`` |-> ``:num``] fagt_4_21_aux_cat) >>
     simp_tac bool_ss [fagt_2_10_def, fagt_4_21_aux_51] >> strip_tac >>
     qpat_x_assum `!A B Cc g f. _ ==> is_ptmor A Cc (ptmor_comp A g f)` irule >>
     rewrite_tac[c715_aux_3] >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `c715_T j` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[fagt_4_21_u1_inj_def] >>
  rw[c715_C_def, c715_incl_def, restrict_def] >> gvs[]
QED

(* Claim 7.15-c1 p159 l44 | deps: Def 7.11, Thm 7.13, Def 4.13, Fact 4.21 | proof: book *)
Theorem fagt_7_15_c1:
  (!j. (j = 1 \/ j = 2) ==>
       wf_ptnet (c715_S j) /\ is_ptmor c715_R (c715_S j) (c715_s j) /\
       epi PTNets c715_R (c715_S j) (c715_s j)) /\
  (!(S0 : (num,num) ptnet) s.
     wf_ptnet S0 /\ is_ptmor c715_R S0 s /\
     IMAGE s.fP c715_R.places = S0.places /\ IMAGE s.fT c715_R.trans = S0.trans ==>
     ?j i. (j = 1 \/ j = 2) /\ iso PTNets (c715_S j) S0 i /\ ptmor_comp c715_R i (c715_s j) = s) /\
  (!j k i. (j = 1 \/ j = 2) /\ (k = 1 \/ k = 2) /\ iso PTNets (c715_S j) (c715_S k) i /\
           ptmor_comp c715_R i (c715_s j) = c715_s k ==> j = k) /\
  (!j. (j = 1 \/ j = 2) ==>
       is_pushout PTNets (c715_E, c715_S j, c715_C, c715_T j) (c715_e, c715_e) (c715_q, c715_t j)) /\
  (!j w. (j = 1 \/ j = 2) /\ w IN c715_W j ==>
         wf_ptnet (c715_U j w) /\ epi PTNets (c715_T j) (c715_U j w) (c715_u j w) /\
         inj_ptmor (c715_S j) (c715_U j w) (ptmor_comp (c715_S j) (c715_u j w) (c715_t j)) /\
         inj_ptmor c715_C (c715_U j w) (ptmor_comp c715_C (c715_u j w) c715_q)) /\
  acon_equiv (tag_cat PTNets) ptnets_M c715_R
    (acc_of_con (tag_cat PTNets) (ptnets_M : ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet) set) ptnets_M c715_R
       (con_neg (con_pc (tag_cat PTNets) c715_E c715_C)
        : ((num,num) ptnet, (num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet, num) constraint))
    c715_acc /\
  (!(H : (num,num) ptnet) n.
     wf_ptnet H /\ is_ptmor c715_R H n ==>
     (acon_sat (tag_cat PTNets) ptnets_M c715_R H (c715_R,(n,H))
        (acc_of_con (tag_cat PTNets) (ptnets_M : ((num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet) set) ptnets_M c715_R
           (con_neg (con_pc (tag_cat PTNets) c715_E c715_C)
            : ((num,num) ptnet, (num,num) ptnet # (num,num,num,num) ptmor # (num,num) ptnet, num) constraint)) <=>
      ~?q. inj_ptmor c715_C H q))
Proof
  rpt conj_tac
  >- (gen_tac >> disch_tac >>
      `wf_ptnet (c715_S j) /\ is_ptmor c715_R (c715_S j) (c715_s j)` by metis_tac[c715_aux_16] >>
      asm_rewrite_tac[] >> irule c715a_aux_2 >> asm_rewrite_tac[c715_aux_3] >>
      qpat_x_assum `j = 1 \/ j = 2` strip_assume_tac >> rpt BasicProvers.VAR_EQ_TAC >>
      rw[c715_S_def, c715_s_def, c715_R_def, c715_S2_def, ptmor_id_def, restrict_def, EXTENSION] >>
      metis_tac[])
  >- metis_tac[c715_aux_26]
  >- metis_tac[c715_aux_27]
  >- metis_tac[c715_aux_30]
  >- metis_tac[c715_aux_32]
  >- (rewrite_tac[acon_equiv_def, fagt_11_11_aux_1, fagt_4_21_aux_51] >> rpt gen_tac >> strip_tac >>
      rpt BasicProvers.VAR_EQ_TAC >>
      `wf_ptnet G /\ is_ptmor c715_R G f` by asm_rewrite_tac[] >>
      asm_simp_tac bool_ss [c715_aux_13, c715_aux_24])
  >> rpt strip_tac >> asm_simp_tac bool_ss [c715_aux_13]
QED
