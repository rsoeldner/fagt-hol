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

(* aux for 3.34: the mediating morphisms out of the boundary and the context *)
Theorem fagt_3_34_aux_9:
  !(A : ('v,'e) graph) A' f D E m v n.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    wf_graph A /\ wf_graph A' /\ gmor_inj A A' f /\
    is_pushout Graphs (D,A,E,A') (m,v) (n,f) /\ gmor_inj D A m ==>
    ?bs cs.
      gmor_inj (gbd A A' f) D bs /\ gmor_inj (gctx A A' f) E cs /\
      gmor_comp (gbd A A' f) m bs = gmor_id (gbd A A' f) /\
      gmor_comp (gctx A A' f) n cs = gmor_id (gctx A A' f) /\
      is_pushout Graphs (gbd A A' f, D, gctx A A' f, E) (bs, gbu A A' f) (cs, v) /\
      (!bs'. is_gmor (gbd A A' f) D bs' /\
             gmor_comp (gbd A A' f) m bs' = gmor_id (gbd A A' f) ==> bs' = bs) /\
      (!cs'. is_gmor (gctx A A' f) E cs' /\
             gmor_comp (gctx A A' f) n cs' = gmor_id (gctx A A' f) ==> cs' = cs)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`A`,`A'`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_3_34_aux_7 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`A`,`A'`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_3_34_aux_8 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`A`,`A'`,`f`] mp_tac fagt_3_34_aux_5 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` kall_tac >>
  qpat_x_assum `gmor_inj D A m` kall_tac >>
  qspecl_then [`A`,`A'`,`f`] strip_assume_tac fagt_3_34_aux_2 >>
  qspec_then `gbd A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  qspec_then `gctx A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  qpat_x_assum `!a. a IN (gbd A A' f).V <=> _` kall_tac >>
  qpat_x_assum `!x. x IN (gctx A A' f).V <=> _` kall_tac >>
  qpat_x_assum `!x. x IN (gctx A A' f).E <=> _` kall_tac >>
  `(!a. a IN A.V ==> f.fV a IN A'.V) /\ (!e. e IN A.E ==> f.fE e IN A'.E) /\
   (!a b. a IN A.V /\ b IN A.V /\ f.fV a = f.fV b ==> a = b) /\
   (!a b. a IN A.E /\ b IN A.E /\ f.fE a = f.fE b ==> a = b)` by
    (qpat_x_assum `gmor_inj A A' f` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def, fagt_2_4_def] >> strip_tac >> asm_rewrite_tac[]) >>
  `(!a. a IN D.V ==> m.fV a IN A.V) /\ (!e. e IN D.E ==> m.fE e IN A.E)` by
    (qpat_x_assum `is_gmor D A m` mp_tac >> rewrite_tac[fagt_2_4_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  `(!a. a IN D.V ==> v.fV a IN E.V) /\ (!a. a IN D.E ==> v.fE a IN E.E) /\
   (!a. a NOTIN D.V ==> v.fV a = ARB) /\ (!a. a NOTIN D.E ==> v.fE a = ARB)` by
    (qpat_x_assum `is_gmor D E v` mp_tac >> rewrite_tac[fagt_2_4_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  `(!c. c IN E.V ==> n.fV c IN A'.V) /\ (!c. c IN E.E ==> n.fE c IN A'.E) /\
   (!c. c IN E.E ==> n.fV (E.s c) = A'.s (n.fE c)) /\
   (!c. c IN E.E ==> n.fV (E.t c) = A'.t (n.fE c))` by
    (qpat_x_assum `is_gmor E A' n` mp_tac >> rewrite_tac[fagt_2_4_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  `(!c. c IN E.E ==> E.s c IN E.V /\ E.t c IN E.V) /\
   (!c. c IN (gctx A A' f).E ==>
        A'.s c IN (gctx A A' f).V /\ A'.t c IN (gctx A A' f).V)` by
    (qpat_x_assum `wf_graph E` mp_tac >> qpat_x_assum `wf_graph (gctx A A' f)` mp_tac >>
     asm_rewrite_tac[fagt_2_1_def] >> metis_tac[]) >>
  `(!a. a IN (gbd A A' f).V ==> a IN A.V) /\
   (!a. a IN (gbd A A' f).V ==> f.fV a IN (gctx A A' f).V)` by
    (qpat_x_assum `gmor_inj (gbd A A' f) A _` mp_tac >>
     qpat_x_assum `is_gmor (gbd A A' f) (gctx A A' f) _` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def, fagt_2_4_def] >> metis_tac[]) >>
  qabbrev_tac `B = gbd A A' f` >> qabbrev_tac `Cc = gctx A A' f` >>
  qabbrev_tac `u = gbu A A' f` >>
  `?bs : ('v,'v,'e,'e) gmor.
      (!a. a IN B.V ==> bs.fV a IN D.V /\ m.fV (bs.fV a) = a) /\
      (!a. a NOTIN B.V ==> bs.fV a = ARB) /\ (!e. bs.fE e = ARB)` by
    (qexists_tac `<| fV := (\a. if a IN B.V then (@d. d IN D.V /\ m.fV d = a) else ARB);
                     fE := (\e. ARB) |>` >>
     simp_tac (srw_ss()) [] >> rpt strip_tac >> SELECT_ELIM_TAC >> metis_tac[]) >>
  `?cs : ('v,'v,'e,'e) gmor.
      (!x. x IN Cc.V ==> cs.fV x IN E.V /\ n.fV (cs.fV x) = x) /\
      (!x. x NOTIN Cc.V ==> cs.fV x = ARB) /\
      (!x. x IN Cc.E ==> cs.fE x IN E.E /\ n.fE (cs.fE x) = x) /\
      (!x. x NOTIN Cc.E ==> cs.fE x = ARB)` by
    (qexists_tac `<| fV := (\x. if x IN Cc.V then (@c. c IN E.V /\ n.fV c = x) else ARB);
                     fE := (\x. if x IN Cc.E then (@c. c IN E.E /\ n.fE c = x) else ARB) |>` >>
     simp_tac (srw_ss()) [] >> rpt strip_tac >> SELECT_ELIM_TAC >> metis_tac[]) >>
  qexistsl_tac [`bs`,`cs`] >>
  `is_gmor B D bs` by
    (rewrite_tac[fagt_2_4_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `!e. e IN Cc.E ==> cs.fV (A'.s e) = E.s (cs.fE e) /\
                     cs.fV (A'.t e) = E.t (cs.fE e)` by
    (gen_tac >> strip_tac >>
     `cs.fE e IN E.E /\ n.fE (cs.fE e) = e /\ A'.s e IN Cc.V /\ A'.t e IN Cc.V` by
       metis_tac[] >>
     `E.s (cs.fE e) IN E.V /\ E.t (cs.fE e) IN E.V /\
      n.fV (E.s (cs.fE e)) = A'.s e /\ n.fV (E.t (cs.fE e)) = A'.t e` by metis_tac[] >>
     `cs.fV (A'.s e) IN E.V /\ n.fV (cs.fV (A'.s e)) = A'.s e /\
      cs.fV (A'.t e) IN E.V /\ n.fV (cs.fV (A'.t e)) = A'.t e` by metis_tac[] >>
     metis_tac[]) >>
  `is_gmor Cc E cs` by
    (rewrite_tac[fagt_2_4_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `gmor_inj B D bs` by
    (rewrite_tac[fagt_2_4_inj_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `gmor_inj Cc E cs` by
    (rewrite_tac[fagt_2_4_inj_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `is_gmor B A (gmor_id B) /\ is_gmor Cc A' (gmor_id Cc)` by
    (qpat_x_assum `gmor_inj B A _` mp_tac >> qpat_x_assum `gmor_inj Cc A' _` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  `(!(X : ('v,'e) graph) (g : ('v,'v,'e,'e) gmor) (h : ('v,'v,'e,'e) gmor).
      (!a. a IN X.V ==> (gmor_comp X g h).fV a = g.fV (h.fV a)) /\
      (!a. a NOTIN X.V ==> (gmor_comp X g h).fV a = ARB) /\
      (!a. a IN X.E ==> (gmor_comp X g h).fE a = g.fE (h.fE a)) /\
      (!a. a NOTIN X.E ==> (gmor_comp X g h).fE a = ARB))` by
    (rpt (pop_assum kall_tac) >> simp[gmor_comp_def, restrict_def]) >>
  `!(g : ('v,'v,'e,'e) gmor) h.
      (!a. g.fV a = h.fV a) /\ (!a. g.fE a = h.fE a) ==> g = h` by
    (rpt (pop_assum kall_tac) >>
     simp[gmor_component_equality, FUN_EQ_THM]) >>
  `gmor_comp B m bs = gmor_id B` by
    (first_x_assum irule >> conj_tac >> gen_tac
     >- (Cases_on `a IN B.V` >> metis_tac[])
     >- (Cases_on `a IN B.E` >> metis_tac[])) >>
  `gmor_comp Cc n cs = gmor_id Cc` by
    (first_x_assum irule >> conj_tac >> gen_tac
     >- (Cases_on `a IN Cc.V` >> metis_tac[])
     >- (Cases_on `a IN Cc.E` >> metis_tac[])) >>
  `(!a b. a IN D.V /\ b IN D.V /\ v.fV a = v.fV b ==> a = b) /\
   (!a b. a IN D.E /\ b IN D.E /\ v.fE a = v.fE b ==> a = b)` by
    (conj_tac >> rpt strip_tac
     >- (`f.fV (m.fV a) = f.fV (m.fV b)` by metis_tac[] >>
         `m.fV a IN A.V /\ m.fV b IN A.V` by metis_tac[] >>
         `m.fV a = m.fV b` by metis_tac[] >> metis_tac[])
     >- (`f.fE (m.fE a) = f.fE (m.fE b)` by metis_tac[] >>
         `m.fE a IN A.E /\ m.fE b IN A.E` by metis_tac[] >>
         `m.fE a = m.fE b` by metis_tac[] >> metis_tac[])) >>
  `(!c. c IN E.V /\ n.fV c IN Cc.V ==> cs.fV (n.fV c) = c) /\
   (!c. c IN E.E /\ n.fE c IN Cc.E ==> cs.fE (n.fE c) = c)` by
    (conj_tac >> rpt strip_tac
     >- (`cs.fV (n.fV c) IN E.V /\ n.fV (cs.fV (n.fV c)) = n.fV c` by metis_tac[] >>
         metis_tac[])
     >- (`cs.fE (n.fE c) IN E.E /\ n.fE (cs.fE (n.fE c)) = n.fE c` by metis_tac[] >>
         metis_tac[])) >>
  `!d. d IN D.V /\ m.fV d IN B.V ==> bs.fV (m.fV d) = d` by
    (rpt strip_tac >>
     `bs.fV (m.fV d) IN D.V /\ m.fV (bs.fV (m.fV d)) = m.fV d` by metis_tac[] >>
     metis_tac[]) >>
  `(!a. a IN B.V ==> v.fV (bs.fV a) = cs.fV (u.fV a))` by
    (rpt strip_tac >>
     `bs.fV a IN D.V /\ m.fV (bs.fV a) = a /\ f.fV a IN Cc.V /\ u.fV a = f.fV a` by
       metis_tac[] >>
     `n.fV (v.fV (bs.fV a)) = f.fV a /\ v.fV (bs.fV a) IN E.V` by metis_tac[] >>
     metis_tac[]) >>
  `!b c. b IN D.V /\ c IN Cc.V /\ v.fV b = cs.fV c ==>
         m.fV b IN B.V /\ bs.fV (m.fV b) = b /\ u.fV (m.fV b) = c` by
    (rpt gen_tac >> strip_tac >>
     `n.fV (cs.fV c) = c /\ n.fV (v.fV b) = f.fV (m.fV b)` by metis_tac[] >>
     `m.fV b IN B.V` by metis_tac[] >> metis_tac[]) >>
  `!b c. b IN D.E /\ c IN Cc.E ==> v.fE b <> cs.fE c` by
    (rpt strip_tac >>
     `n.fE (cs.fE c) = c /\ n.fE (v.fE b) = f.fE (m.fE b)` by metis_tac[] >>
     metis_tac[]) >>
  `is_pushout Graphs (B,D,Cc,E) (bs,u) (cs,v)` by
    (irule fagt_2_17_aux_graphs >> asm_rewrite_tac[gpo_def] >> conj_tac >>
     irule fagt_2_25_c2_aux_spo >> asm_rewrite_tac[] >>
     rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
     TRY (simp_tac bool_ss [EXISTS_UNIQUE_THM]) >> metis_tac[]) >>
  asm_rewrite_tac[] >> conj_tac >> rpt strip_tac >>
  first_x_assum irule
  >- (`(!a. a IN B.V ==> bs'.fV a IN D.V) /\ (!a. a NOTIN B.V ==> bs'.fV a = ARB) /\
       (!e. bs'.fE e = ARB)` by
        (qpat_x_assum `is_gmor B D bs'` mp_tac >> rewrite_tac[fagt_2_4_def] >>
         asm_rewrite_tac[] >> metis_tac[]) >>
      asm_rewrite_tac[] >> gen_tac >> Cases_on `a IN B.V` >- metis_tac[] >> metis_tac[])
  >- (`(!a. a IN Cc.V ==> cs'.fV a IN E.V) /\ (!a. a NOTIN Cc.V ==> cs'.fV a = ARB) /\
       (!a. a IN Cc.E ==> cs'.fE a IN E.E) /\ (!a. a NOTIN Cc.E ==> cs'.fE a = ARB)` by
        (qpat_x_assum `is_gmor Cc E cs'` mp_tac >> rewrite_tac[fagt_2_4_def] >>
         asm_rewrite_tac[] >> metis_tac[]) >>
      conj_tac >> gen_tac
      >- (Cases_on `a IN Cc.V` >- metis_tac[] >> metis_tac[])
      >- (Cases_on `a IN Cc.E` >- metis_tac[] >> metis_tac[]))
QED
