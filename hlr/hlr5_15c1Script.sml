Theory hlr5_15c1

Ancestors graph2_3 hlr4_6t hlr4_16 hlr4_11c1 hlr7_1c5 catA_14 agraph11_15 hlr5_14 hlr6_29u1 catA_1 graph2_2 graph2_1 pred_set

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

(* Claim 5.15-c1 p115 l1 | deps: Def 5.14, Fact 4.16, Thm 4.6, Claim 7.1-c5 | proof: own *)
Theorem fagt_5_15_c1:
  (INFINITE univ(:'a) ==>
   !M. (!A B f. f IN Sets.hom A B ==> (f IN M <=> INJ f A B)) ==>
       has_M_compatible_coproducts (Sets : ('a -> 'a, 'a set) cat) M) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !M. (!A B f. wf_graph A /\ wf_graph B /\ is_gmor A B f ==>
                (f IN M <=> gmor_inj A B f)) ==>
       has_M_compatible_coproducts
         (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(TG : ('e,'v) graph) M.
     wf_graph TG /\
     (!A tA B tB f. wf_graph A /\ is_typed_graph TG A tA /\
                    wf_graph B /\ is_typed_graph TG B tB /\
                    is_typed_gmor TG A tA B tB f ==>
                    (f IN M <=> gmor_inj A B f)) ==>
     has_M_compatible_coproducts
       (GraphsTG TG : (('e,'e,'v,'v) gmor,
                       ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M)
Proof
  rpt conj_tac >> strip_tac
  >- (* Sets *)
     (rpt strip_tac >>
      `is_category (Sets : ('a -> 'a, 'a set) cat)` by MATCH_ACCEPT_TAC fagt_2_12_c1 >>
      `is_adhesive_category (Sets : ('a -> 'a, 'a set) cat)` by
        (mp_tac (CONJUNCT1 fagt_4_6) >> simp[]) >>
      `is_adhesive_hlr_category (Sets : ('a -> 'a, 'a set) cat) M` by
        (irule fagt_4_11_c1 >> simp[] >> rpt strip_tac >>
         metis_tac[fagt_A_14]) >>
      `has_binary_coproducts (Sets : ('a -> 'a, 'a set) cat)` by
        (drule fagt_5_15_c1_aux_sets >> simp[]) >>
      irule fagt_11_15_aux_4 >> fs[fagt_6_29_u1_def])
  >- (* Graphs *)
     (rpt strip_tac >>
      strip_assume_tac (UNDISCH (CONJUNCT1 fagt_4_16)) >>
      `is_category (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)` by
        MATCH_ACCEPT_TAC fagt_2_12_c2 >>
      `is_adhesive_hlr_category
         (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M` by
        (irule fagt_4_11_c1 >> simp[] >> rpt strip_tac >>
         `wf_graph A /\ wf_graph B /\ is_gmor A B f` by fs[Graphs_def] >>
         metis_tac[]) >>
      `has_binary_coproducts
         (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)` by
        (strip_assume_tac fagt_7_1_c5 >> rfs[]) >>
      irule fagt_11_15_aux_4 >> fs[fagt_6_29_u1_def])
  >- (* GraphsTG *)
     (rpt strip_tac >>
      strip_assume_tac (UNDISCH (CONJUNCT2 fagt_4_16)) >>
      first_x_assum (qspec_then `TG` strip_assume_tac) >> gvs[] >>
      `is_category (GraphsTG TG : (('e,'e,'v,'v) gmor,
                                   ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)` by
        MATCH_ACCEPT_TAC fagt_2_12_c3 >>
      `is_adhesive_hlr_category (GraphsTG TG : (('e,'e,'v,'v) gmor,
                                   ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M` by
        (irule fagt_4_11_c1 >> simp[] >> rpt gen_tac >>
         Cases_on `A` >> Cases_on `B` >> rw[GraphsTG_def] >>
         metis_tac[]) >>
      `has_binary_coproducts (GraphsTG TG : (('e,'e,'v,'v) gmor,
                                   ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)` by
        (strip_assume_tac fagt_7_1_c5 >> rfs[]) >>
      irule fagt_11_15_aux_4 >> fs[fagt_6_29_u1_def])
QED
