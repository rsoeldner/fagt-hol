Theory hlr5_15c1

Ancestors hlr4_18 graph3_20 agraph11_11 graph2_3 hlr4_6t hlr4_16 hlr4_11c1 hlr7_1c5 catA_14 agraph11_15 hlr5_14 hlr6_29u1 catA_1 graph2_2 graph2_1 pred_set

(* aux for 5.15-c1: Sets has binary coproducts on one carrier type *)
Theorem fagt_5_15_c1_aux_sets:
  INFINITE univ(:'a) ==> has_binary_coproducts (Sets : ('a -> 'a, 'a set) cat)
Proof
  strip_tac >>
  `?i : 'a + 'a -> 'a. !x y. i x = i y ==> x = y` by
    metis_tac[fagt_2_17_aux_sum] >>
  simp[fagt_6_29_u1_def, Sets_def] >> rpt gen_tac >>
  qexists_tac `IMAGE i (IMAGE INL A UNION IMAGE INR B)` >>
  qexists_tac `\x. if x IN A then i (INL x) else ARB` >>
  qexists_tac `\x. if x IN B then i (INR x) else ARB` >>
  simp[fagt_A_26_def, Sets_def] >> rpt conj_tac
  >- (rw[] >> metis_tac[])
  >- (rw[] >> metis_tac[])
  >> qx_genl_tac [`X`,`f`,`g`] >> strip_tac >>
  `!a. a IN A ==> (@x. x IN A /\ i (INL x) = i (INL a)) = a` by
    (rpt strip_tac >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
     rpt strip_tac >> first_x_assum (qspecl_then [`INL x`,`INL a`] mp_tac) >> simp[]) >>
  `!b. b IN B ==> (@x. x IN B /\ i (INR x) = i (INR b)) = b` by
    (rpt strip_tac >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
     rpt strip_tac >> first_x_assum (qspecl_then [`INR x`,`INR b`] mp_tac) >> simp[]) >>
  `!a b. i (INL a) <> i (INR b)` by
    (rpt strip_tac >> first_x_assum (qspecl_then [`INL a`,`INR b`] mp_tac) >> simp[]) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `\y. if ?x. x IN A /\ i (INL x) = y
                       then f (@x. x IN A /\ i (INL x) = y)
                       else if ?x. x IN B /\ i (INR x) = y
                       then g (@x. x IN B /\ i (INR x) = y)
                       else ARB` >>
      rpt conj_tac
      >- (rw[] >> metis_tac[])
      >- (rw[] >> fs[] >> metis_tac[])
      >- (rw[FUN_EQ_THM] >> rw[] >> metis_tac[])
      >- (rw[FUN_EQ_THM] >> rw[] >> metis_tac[]))
  >- (rpt strip_tac >> rw[FUN_EQ_THM] >>
      Cases_on `x IN IMAGE i (IMAGE INL A UNION IMAGE INR B)`
      >- (fs[] >> rpt BasicProvers.VAR_EQ_TAC >> fs[FUN_EQ_THM] >> metis_tac[])
      >- (`h x = ARB /\ h' x = ARB` suffices_by simp[] >>
          conj_tac >> first_x_assum irule >> fs[] >> rpt strip_tac >>
          fs[] >> metis_tac[]))
QED

(* aux for 5.15-c1: injective functions, tagged with domain and codomain *)
Definition sets_M_def:
  sets_M = {h | ?(A : 'a set) f B. h = (A,(f,B)) /\ f IN Sets.hom A B /\ INJ f A B}
End

(* aux for 5.15-c1: (tag Sets, injective) is adhesive HLR *)
Theorem fagt_5_15_c1_aux_S:
  INFINITE univ(:'a) ==>
  is_adhesive_hlr_category (tag_cat (Sets : ('a -> 'a, 'a set) cat)) sets_M
Proof
  strip_tac >> irule fagt_4_11_c1 >>
  `is_adhesive_category (Sets : ('a -> 'a, 'a set) cat)` by
    (mp_tac (CONJUNCT1 fagt_4_6) >> simp[]) >>
  simp[fagt_11_11_aux_3, fagt_3_20_aux_1, fagt_2_12_c1] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS, sets_M_def, fagt_11_11_aux_4] >>
  metis_tac[fagt_A_14]
QED

(* aux for 5.15-c1: coproducts of C give M-compatible coproducts of tag_cat C *)
Theorem fagt_5_15_c1_aux_tag:
  !C M. is_category C /\ has_binary_coproducts C /\
        is_adhesive_hlr_category (tag_cat C) M ==>
        has_M_compatible_coproducts (tag_cat C) M
Proof
  rpt strip_tac >> irule fagt_11_15_aux_4 >> simp[fagt_11_11_aux_3] >>
  simp[fagt_11_11_aux_1] >> rpt strip_tac >>
  `?D iA iB. is_coproduct C (A,B,D) (iA,iB)` by fs[fagt_6_29_u1_def] >>
  qexistsl_tac [`D`,`(A,(iA,D))`,`(B,(iB,D))`] >> simp[fagt_11_15_aux_7]
QED

(* over tag_cat C (ENCODING difference 10) *)
(* Claim 5.15-c1 p115 l1 | deps: Def 5.14, Fact 4.16, Thm 4.6, Claim 7.1-c5 | proof: own *)
Theorem fagt_5_15_c1:
  (INFINITE univ(:'a) ==>
   has_M_compatible_coproducts (tag_cat (Sets : ('a -> 'a, 'a set) cat)) sets_M) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   has_M_compatible_coproducts
     (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(TG : ('e,'v) graph). wf_graph TG ==>
     has_M_compatible_coproducts
       (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat))
       (trgtg_M TG))
Proof
  rpt conj_tac >> rpt strip_tac >> irule fagt_5_15_c1_aux_tag
  >- simp[fagt_2_12_c1, fagt_5_15_c1_aux_sets, fagt_5_15_c1_aux_S]
  >- (simp[fagt_2_12_c2, fagt_4_18_aux_G] >>
      strip_assume_tac fagt_7_1_c5 >> rfs[])
  >> simp[fagt_2_12_c3, fagt_4_18_aux_TG] >>
  strip_assume_tac fagt_7_1_c5 >> rfs[]
QED
