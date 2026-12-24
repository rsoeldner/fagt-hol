Theory graph3_34b

Ancestors graph3_34a graph3_18 graph2_3 graph2_2 graph2_1 pred_set

(* aux for 3.34: elementwise facts of a pushout over f along an injective morphism m *)
Theorem fagt_3_34_aux_7:
  !(A : ('v,'e) graph) A' f D E m v n.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    is_pushout Graphs (D,A,E,A') (m,v) (n,f) /\ gmor_inj D A m ==>
    wf_graph D /\ wf_graph E /\ is_gmor D A m /\ is_gmor D E v /\ is_gmor E A' n /\
    (!a. a IN D.V ==> n.fV (v.fV a) = f.fV (m.fV a)) /\
    (!a. a IN D.E ==> n.fE (v.fE a) = f.fE (m.fE a)) /\
    (!a1 a2. a1 IN D.V /\ a2 IN D.V /\ m.fV a1 = m.fV a2 ==> a1 = a2) /\
    (!a1 a2. a1 IN D.E /\ a2 IN D.E /\ m.fE a1 = m.fE a2 ==> a1 = a2) /\
    (!c1 c2. c1 IN E.V /\ c2 IN E.V /\ n.fV c1 = n.fV c2 ==> c1 = c2) /\
    (!c1 c2. c1 IN E.E /\ c2 IN E.E /\ n.fE c1 = n.fE c2 ==> c1 = c2) /\
    (!z. z IN A'.V ==> (?b. b IN A.V /\ f.fV b = z) \/ (?c. c IN E.V /\ n.fV c = z)) /\
    (!z. z IN A'.E ==> (?b. b IN A.E /\ f.fE b = z) \/ (?c. c IN E.E /\ n.fE c = z)) /\
    (!b c. b IN A.V /\ c IN E.V /\ f.fV b = n.fV c ==>
           ?a. a IN D.V /\ m.fV a = b /\ v.fV a = c) /\
    (!b c. b IN A.E /\ c IN E.E /\ f.fE b = n.fE c ==>
           ?a. a IN D.E /\ m.fE a = b /\ v.fE a = c)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`D`,`A`,`E`,`A'`,`m`,`v`,`n`,`f`] mp_tac fagt_3_18_aux_gpo >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `wf_graph D /\ wf_graph A /\ wf_graph E /\ wf_graph A' /\ is_gmor D E v /\
   is_gmor E A' n /\ is_gmor A A' f /\ gmor_comp D n v = gmor_comp D f m` by
    fs[fagt_2_16_def, Graphs_def] >>
  qspecl_then [`D`,`A`,`E`,`A'`,`m`,`v`,`n`,`f`,`D0`,`f0`,`m0`,`d`]
    mp_tac fagt_3_18_aux_transfer >>
  impl_tac >- asm_rewrite_tac[] >>
  rewrite_tac[step_facts_def] >> strip_tac >>
  `is_gmor D A m /\
   (!a1 a2. a1 IN D.V /\ a2 IN D.V /\ m.fV a1 = m.fV a2 ==> a1 = a2) /\
   (!a1 a2. a1 IN D.E /\ a2 IN D.E /\ m.fE a1 = m.fE a2 ==> a1 = a2)` by
    (qpat_x_assum `gmor_inj _ _ _` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def] >> strip_tac >> asm_rewrite_tac[]) >>
  `(!a. a IN D.V ==> n.fV (v.fV a) = f.fV (m.fV a)) /\
   (!a. a IN D.E ==> n.fE (v.fE a) = f.fE (m.fE a))` by
    (qpat_x_assum `gmor_comp D n v = _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[gmor_comp_def, restrict_def, FUN_EQ_THM] >> metis_tac[]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 3.34: how boundary and context sit in a pushout over f along an injective morphism *)
Theorem fagt_3_34_aux_8:
  !(A : ('v,'e) graph) A' f D E m v n.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ gmor_inj A A' f /\
    is_pushout Graphs (D,A,E,A') (m,v) (n,f) /\ gmor_inj D A m ==>
    (!a. a IN (gbd A A' f).V ==> ?d. d IN D.V /\ m.fV d = a) /\
    (!x. x IN (gctx A A' f).V ==> ?c. c IN E.V /\ n.fV c = x) /\
    (!x. x IN (gctx A A' f).E ==> ?c. c IN E.E /\ n.fE c = x) /\
    (!c. c IN E.V ==> n.fV c IN (gctx A A' f).V \/ ?d. d IN D.V /\ v.fV d = c) /\
    (!c. c IN E.E ==> n.fE c IN (gctx A A' f).E \/ ?d. d IN D.E /\ v.fE d = c) /\
    (!d. d IN D.V /\ f.fV (m.fV d) IN (gctx A A' f).V ==> m.fV d IN (gbd A A' f).V) /\
    (!d. d IN D.E ==> f.fE (m.fE d) NOTIN (gctx A A' f).E)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_3_34_aux_7 >> strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` kall_tac >>
  qpat_x_assum `gmor_inj D A m` kall_tac >>
  qspecl_then [`A`,`A'`,`f`] strip_assume_tac fagt_3_34_aux_2 >>
  `(!a. a IN A.V ==> f.fV a IN A'.V) /\ (!e. e IN A.E ==> f.fE e IN A'.E) /\
   (!a b. a IN A.V /\ b IN A.V /\ f.fV a = f.fV b ==> a = b) /\
   (!a b. a IN A.E /\ b IN A.E /\ f.fE a = f.fE b ==> a = b)` by
    (qpat_x_assum `gmor_inj A A' f` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def, fagt_2_4_def] >> strip_tac >> asm_rewrite_tac[]) >>
  `(!a. a IN D.V ==> m.fV a IN A.V) /\ (!e. e IN D.E ==> m.fE e IN A.E)` by
    (qpat_x_assum `is_gmor D A m` mp_tac >> rewrite_tac[fagt_2_4_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  `(!c. c IN E.V ==> n.fV c IN A'.V) /\ (!c. c IN E.E ==> n.fE c IN A'.E) /\
   (!c. c IN E.E ==> n.fV (E.s c) = A'.s (n.fE c)) /\
   (!c. c IN E.E ==> n.fV (E.t c) = A'.t (n.fE c))` by
    (qpat_x_assum `is_gmor E A' n` mp_tac >> rewrite_tac[fagt_2_4_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  `!c. c IN E.E ==> E.s c IN E.V /\ E.t c IN E.V` by
    (qpat_x_assum `wf_graph E` mp_tac >> rewrite_tac[fagt_2_1_def] >> metis_tac[]) >>
  qpat_x_assum `gmor_inj A A' f` kall_tac >>
  qpat_x_assum `is_gmor D A m` kall_tac >>
  qpat_x_assum `is_gmor D E v` kall_tac >>
  qpat_x_assum `is_gmor E A' n` kall_tac >>
  qpat_x_assum `wf_graph E` kall_tac >> qpat_x_assum `wf_graph D` kall_tac >>
  `!a. a IN (gbd A A' f).V ==> ?d. d IN D.V /\ m.fV d = a` by
    (gen_tac >> asm_rewrite_tac[] >> strip_tac >>
     `?c. c IN E.E /\ n.fE c = e` by metis_tac[] >>
     `E.s c IN E.V /\ E.t c IN E.V /\ n.fV (E.s c) = A'.s e /\
      n.fV (E.t c) = A'.t e` by metis_tac[] >>
     metis_tac[]) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (gen_tac >> qpat_x_assum `!x. x IN (gctx A A' f).V <=> _` (fn th => rewrite_tac[th]) >>
      strip_tac >- metis_tac[] >>
      `?d. d IN D.V /\ m.fV d = a` by metis_tac[] >> metis_tac[])
  >- (gen_tac >> qpat_x_assum `!x. x IN (gctx A A' f).E <=> _` (fn th => rewrite_tac[th]) >>
      metis_tac[])
  >- (rpt strip_tac >>
      Cases_on `?b. b IN A.V /\ f.fV b = n.fV c`
      >- (pop_assum strip_assume_tac >>
          Cases_on `b IN (gbd A A' f).V`
          >- (disj1_tac >>
              qpat_x_assum `!x. x IN (gctx A A' f).V <=> _` (fn th => rewrite_tac[th]) >>
              metis_tac[])
          >- (disj2_tac >>
              qpat_x_assum `!b c. b IN A.V /\ c IN E.V /\ _ ==> _`
                (qspecl_then [`b`,`c`] mp_tac) >> asm_rewrite_tac[] >> metis_tac[]))
      >- (disj1_tac >>
          qpat_x_assum `!x. x IN (gctx A A' f).V <=> _` (fn th => rewrite_tac[th]) >>
          metis_tac[]))
  >- (rpt strip_tac >>
      Cases_on `?b. b IN A.E /\ f.fE b = n.fE c`
      >- (pop_assum strip_assume_tac >> disj2_tac >>
          qpat_x_assum `!b c. b IN A.E /\ c IN E.E /\ _ ==> _`
            (qspecl_then [`b`,`c`] mp_tac) >> asm_rewrite_tac[] >> metis_tac[])
      >- (disj1_tac >>
          qpat_x_assum `!x. x IN (gctx A A' f).E <=> _` (fn th => rewrite_tac[th]) >>
          metis_tac[]))
  >- (gen_tac >>
      qpat_x_assum `!x. x IN (gctx A A' f).V <=> _` (fn th => rewrite_tac[th]) >>
      strip_tac >- metis_tac[] >>
      `a IN A.V` by metis_tac[] >> metis_tac[])
  >- (gen_tac >>
      qpat_x_assum `!x. x IN (gctx A A' f).E <=> _` (fn th => rewrite_tac[th]) >>
      metis_tac[])
QED
