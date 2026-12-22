Theory hlr4_3c6

Ancestors hlr4_1b graph2_2b graph2_2 catA_1 pred_set

(* aux for 4.3-c6: composition in Sets, as a lambda *)
Theorem fagt_4_3_c6_aux_comp:
  !(A : 'a set) B C (g : 'a -> 'a) f.
    Sets.comp A B C g f = (\x. if x IN A then g (f x) else ARB)
Proof
  rw[Sets_def]
QED

(* aux for 4.3-c6: an equation of composites, read pointwise *)
Theorem fagt_4_3_c6_aux_pt:
  !(A : 'a set) B C (g : 'a -> 'a) f h.
    Sets.comp A B C g f = h ==> !x. x IN A ==> g (f x) = h x
Proof
  rw[fagt_4_3_c6_aux_comp] >> simp[]
QED

(* Claim 4.3-c6 p83 l60 | deps: Def 2.22, Fact 2.17, Rem 2.25 | proof: own *)
Theorem fagt_4_3_c6:
  !(A' : 'a set) B' C' D' (m' : 'a -> 'a) f' g' n'.
    m' IN Sets.hom A' B' /\ f' IN Sets.hom A' C' /\
    g' IN Sets.hom B' D' /\ n' IN Sets.hom C' D' /\
    INJ m' A' B' /\ INJ n' C' D' /\
    Sets.comp A' B' D' g' m' = Sets.comp A' C' D' n' f' /\
    IMAGE g' B' UNION IMAGE n' C' = D' /\
    (!b1 b2. b1 IN B' /\ b2 IN B' /\ b1 <> b2 /\ g' b1 = g' b2 ==>
             b1 IN IMAGE m' A' /\ b2 IN IMAGE m' A') /\
    is_pullback Sets (A',B',C',D') (n',g') (m',f') ==>
    is_pushout Sets (A',B',C',D') (m',f') (n',g')
Proof
  rpt gen_tac >> strip_tac >>
  `!a. a IN A' ==> g' (m' a) = n' (f' a)` by
    (rpt strip_tac >> qpat_x_assum `Sets.comp _ _ _ g' m' = _`
       (mp_tac o REWRITE_RULE [FUN_EQ_THM]) >>
     disch_then (qspec_then `a` mp_tac) >> simp[fagt_4_2_aux_comp]) >>
  `!b c. b IN B' /\ c IN C' /\ g' b = n' c ==> ?a. a IN A' /\ m' a = b /\ f' a = c` by
    metis_tac[fagt_4_2_aux_pb_cond] >>
  `(!x. x IN A' ==> m' x IN B') /\ (!x. x IN A' ==> f' x IN C') /\
   (!x. x IN B' ==> g' x IN D') /\ (!x. x IN C' ==> n' x IN D')` by
    metis_tac[fagt_4_2_aux_hom] >>
  `!c1 c2. c1 IN C' /\ c2 IN C' /\ n' c1 = n' c2 ==> c1 = c2` by
    metis_tac[INJ_DEF] >>
  `!a1 a2. a1 IN A' /\ a2 IN A' /\ m' a1 = m' a2 ==> a1 = a2` by
    metis_tac[INJ_DEF] >>
  simp[fagt_2_16_def] >> rpt conj_tac >> TRY (simp[Sets_def] >> NO_TAC) >>
  rpt gen_tac >> strip_tac >>
  `!a. a IN A' ==> h (m' a) = k (f' a)` by
    (rpt strip_tac >> qpat_x_assum `Sets.comp _ _ _ k f' = _`
       (mp_tac o REWRITE_RULE [FUN_EQ_THM]) >>
     disch_then (qspec_then `a` mp_tac) >> simp[fagt_4_2_aux_comp]) >>
  `(!x. x IN B' ==> h x IN X) /\ (!x. x NOTIN B' ==> h x = ARB) /\
   (!x. x IN C' ==> k x IN X) /\ (!x. x NOTIN C' ==> k x = ARB)` by
    metis_tac[fagt_4_2_aux_hom] >>
  (* h is constant on the fibres of g' *)
  `!b1 b2. b1 IN B' /\ b2 IN B' /\ g' b1 = g' b2 ==> h b1 = h b2` by
    (rpt strip_tac >> Cases_on `b1 = b2` >- asm_rewrite_tac[] >>
     `b1 IN IMAGE m' A' /\ b2 IN IMAGE m' A'` by metis_tac[] >>
     fs[IN_IMAGE] >>
     `n' (f' x) = n' (f' x')` by metis_tac[] >>
     `f' x = f' x'` by metis_tac[] >> metis_tac[]) >>
  `!b c. b IN B' /\ c IN C' /\ g' b = n' c ==> h b = k c` by metis_tac[] >>
  qabbrev_tac `med = \d. if (?b. b IN B' /\ g' b = d) then h (@b. b IN B' /\ g' b = d)
                         else if (?c. c IN C' /\ n' c = d) then k (@c. c IN C' /\ n' c = d)
                         else ARB` >>
  `!b. b IN B' ==> med (g' b) = h b` by
    (rpt strip_tac >>
     qspecl_then [`\b'. b' IN B' /\ g' b' = g' b`, `b`] mp_tac SELECT_AX >>
     simp[] >> strip_tac >>
     qunabbrev_tac `med` >> BETA_TAC >> rpt IF_CASES_TAC >> metis_tac[]) >>
  `!c. c IN C' ==> med (n' c) = k c` by
    (rpt strip_tac >>
     qspecl_then [`\c'. c' IN C' /\ n' c' = n' c`, `c`] mp_tac SELECT_AX >>
     simp[] >> strip_tac >>
     Cases_on `?b. b IN B' /\ g' b = n' c`
     >- (fs[] >>
         qspecl_then [`\b'. b' IN B' /\ g' b' = n' c`, `b`] mp_tac SELECT_AX >>
         simp[] >> strip_tac >>
         qunabbrev_tac `med` >> BETA_TAC >> rpt IF_CASES_TAC >> metis_tac[])
     >- (qunabbrev_tac `med` >> BETA_TAC >> rpt IF_CASES_TAC >> metis_tac[])) >>
  `!d. d NOTIN D' ==> med d = ARB` by
    (rpt strip_tac >> qunabbrev_tac `med` >> BETA_TAC >> rpt IF_CASES_TAC >>
     metis_tac[IN_UNION, IN_IMAGE]) >>
  `med IN Sets.hom D' X` by
    (simp[fagt_4_2_aux_hom] >> rpt strip_tac >>
     `x IN IMAGE g' B' UNION IMAGE n' C'` by metis_tac[] >>
     fs[IN_IMAGE] >> metis_tac[]) >>
  qpat_x_assum `Abbrev _` kall_tac >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `med` >> asm_rewrite_tac[] >>
      rewrite_tac[fagt_4_3_c6_aux_comp, FUN_EQ_THM] >> BETA_TAC >>
      conj_tac >> gen_tac >> IF_CASES_TAC >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> rewrite_tac[FUN_EQ_THM] >>
      qx_gen_tac `d` >>
      `(!b. b IN B' ==> x (g' b) = h b) /\ (!c. c IN C' ==> x (n' c) = k c) /\
       (!b. b IN B' ==> x' (g' b) = h b) /\ (!c. c IN C' ==> x' (n' c) = k c)` by
        metis_tac[fagt_4_3_c6_aux_pt] >>
      Cases_on `d IN D'`
      >- (`d IN IMAGE g' B' UNION IMAGE n' C'` by metis_tac[] >>
          fs[IN_IMAGE] >> metis_tac[])
      >- metis_tac[fagt_4_2_aux_hom])
QED
