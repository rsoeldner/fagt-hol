Theory hlr6_2c2

Ancestors hlr6_2c1 agraph11_17 agraph11_11 graph3_20 hlr6_1 catA_1 graph3_34b graph3_34a graph3_18 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 6.2-c2: the boundary edges, those identified with another edge by f *)
Definition gbd2E_def:
  gbd2E (A : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor) =
    {x | x IN A.E /\ ?y. y IN A.E /\ y <> x /\ f.fE x = f.fE y}
End

(* aux for 6.2-c2: the boundary of f : A -> A', nodes (i), (ii) and the endpoints of the edges (iii) *)
Definition gbd2_def:
  gbd2 (A : ('v,'e) graph) (A' : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor) =
    <| V := {a | a IN A.V /\
                 ((?e. e IN A'.E /\ (!x. x IN A.E ==> f.fE x <> e) /\
                       (A'.s e = f.fV a \/ A'.t e = f.fV a)) \/
                  (?y. y IN A.V /\ y <> a /\ f.fV a = f.fV y) \/
                  (?x. x IN gbd2E A f /\ (A.s x = a \/ A.t x = a)))} ;
       E := gbd2E A f ; s := A.s ; t := A.t |>
End

(* aux for 6.2-c2: the context C = (A' without f(A)) together with f(B) *)
Definition gctx2_def:
  gctx2 (A : ('v,'e) graph) (A' : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor) =
    <| V := {x | x IN A'.V /\
                 ((!a. a IN A.V ==> f.fV a <> x) \/
                  ?a. a IN (gbd2 A A' f).V /\ f.fV a = x)} ;
       E := {x | x IN A'.E /\
                 ((!a. a IN A.E ==> f.fE a <> x) \/
                  ?a. a IN (gbd2 A A' f).E /\ f.fE a = x)} ;
       s := A'.s ; t := A'.t |>
End

(* aux for 6.2-c2: f restricted to the boundary *)
Definition gbu2_def:
  gbu2 (A : ('v,'e) graph) (A' : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor) =
    <| fV := restrict (gbd2 A A' f).V f.fV ;
       fE := restrict (gbd2 A A' f).E f.fE |> : ('v,'v,'e,'e) gmor
End

(* aux for 6.2-c2: boundary and context are graphs, b and c are injective, B -> C is a morphism *)
Theorem fagt_6_2_c2_aux_1:
  !(A : ('v,'e) graph) A' f.
    wf_graph A /\ wf_graph A' /\ is_gmor A A' f ==>
    wf_graph (gbd2 A A' f) /\ wf_graph (gctx2 A A' f) /\
    gmor_inj (gbd2 A A' f) A (gmor_id (gbd2 A A' f)) /\
    is_gmor (gbd2 A A' f) (gctx2 A A' f) (gbu2 A A' f) /\
    gmor_inj (gctx2 A A' f) A' (gmor_id (gctx2 A A' f))
Proof
  rpt gen_tac >> strip_tac >>
  `(!e. e IN A.E ==> A.s e IN A.V /\ A.t e IN A.V) /\
   (!e. e IN A'.E ==> A'.s e IN A'.V /\ A'.t e IN A'.V) /\
   (!a. a IN A.V ==> f.fV a IN A'.V) /\
   (!e. e IN A.E ==> f.fE e IN A'.E /\ f.fV (A.s e) = A'.s (f.fE e) /\
                     f.fV (A.t e) = A'.t (f.fE e))` by
    fs[fagt_2_1_def, fagt_2_4_def] >>
  `!x. x IN gbd2E A f ==> x IN A.E` by simp[gbd2E_def] >>
  qabbrev_tac `BE = gbd2E A f` >>
  `!x. x IN BE ==> A.s x IN (gbd2 A A' f).V /\ A.t x IN (gbd2 A A' f).V` by
    (simp[gbd2_def] >> metis_tac[]) >>
  `!x. x IN (gctx2 A A' f).E ==> A'.s x IN (gctx2 A A' f).V /\ A'.t x IN (gctx2 A A' f).V` by
    (simp[gctx2_def] >> gen_tac >> strip_tac
     >- (rpt conj_tac >> TRY (metis_tac[] >> NO_TAC) >>
         (CONV_TAC (REWR_CONV (DECIDE ``a \/ b <=> ~a ==> b``)) >>
          simp_tac bool_ss [NOT_FORALL_THM, NOT_IMP] >> strip_tac >>
          qexists_tac `a` >> asm_simp_tac (srw_ss()) [gbd2_def] >>
          metis_tac[]))
     >> `a IN BE` by fs[gbd2_def, Abbr`BE`] >>
     `A'.s x = f.fV (A.s a) /\ A'.t x = f.fV (A.t a)` by metis_tac[] >>
     rpt conj_tac >> TRY (metis_tac[] >> NO_TAC) >> disj2_tac >> metis_tac[]) >>
  `(gbd2 A A' f).E = BE /\ (gbd2 A A' f).s = A.s /\ (gbd2 A A' f).t = A.t /\
   (gctx2 A A' f).s = A'.s /\ (gctx2 A A' f).t = A'.t` by
    simp[gbd2_def, gctx2_def, Abbr`BE`] >>
  `!a. a IN (gbd2 A A' f).V ==> a IN A.V` by simp[gbd2_def] >>
  `!x. x IN (gctx2 A A' f).V ==> x IN A'.V` by simp[gctx2_def] >>
  `!x. x IN (gctx2 A A' f).E ==> x IN A'.E` by simp[gctx2_def] >>
  `!a. a IN (gbd2 A A' f).V ==> f.fV a IN (gctx2 A A' f).V` by
    (simp[gctx2_def] >> metis_tac[]) >>
  `!a. a IN BE ==> f.fE a IN (gctx2 A A' f).E` by
    (simp[gctx2_def] >> metis_tac[]) >>
  `(!a. a IN (gbd2 A A' f).V ==> (gbu2 A A' f).fV a = f.fV a) /\
   (!a. a NOTIN (gbd2 A A' f).V ==> (gbu2 A A' f).fV a = ARB) /\
   (!a. a IN BE ==> (gbu2 A A' f).fE a = f.fE a) /\
   (!a. a NOTIN BE ==> (gbu2 A A' f).fE a = ARB)` by
    simp[gbu2_def, restrict_def] >>
  qspec_then `gbd2 A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  qspec_then `gctx2 A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  rewrite_tac[fagt_2_1_def, fagt_2_4_def, fagt_2_4_inj_def] >>
  asm_rewrite_tac[] >> rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  rfs[] >> metis_tac[]
QED

(* aux for 6.2-c2: in a pushout over f along an injective m, elements identified by f lie in the image of m *)
Theorem fagt_6_2_c2_aux_2:
  !(A : ('v,'e) graph) A' f D E m v n.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    is_pushout Graphs (D,A,E,A') (m,v) (n,f) /\ gmor_inj D A m ==>
    (!b1 b2. b1 IN A.V /\ b2 IN A.V /\ b1 <> b2 /\ f.fV b1 = f.fV b2 ==>
             ?a. a IN D.V /\ m.fV a = b1) /\
    (!b1 b2. b1 IN A.E /\ b2 IN A.E /\ b1 <> b2 /\ f.fE b1 = f.fE b2 ==>
             ?a. a IN D.E /\ m.fE a = b1)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`D`,`A`,`E`,`A'`,`m`,`v`,`n`,`f`] mp_tac fagt_3_18_aux_gpo >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `wf_graph D /\ wf_graph A /\ wf_graph E /\ wf_graph A' /\ is_gmor D E v /\
   is_gmor E A' n /\ is_gmor A A' f /\ gmor_comp D n v = gmor_comp D f m` by
    fs[fagt_2_16_def, Graphs_def] >>
  `is_gmor D A m` by fs[fagt_2_4_inj_def] >>
  `po_props D.V A.V E.V m.fV v.fV D0.V f0.fV m0.fV /\
   po_props D.E A.E E.E m.fE v.fE D0.E f0.fE m0.fE` by metis_tac[fagt_2_17_aux_gprops] >>
  `is_gmor E D0 f0 /\ is_gmor A D0 m0` by fs[gpo_def] >>
  `(!c. c IN E.V ==> n.fV c = d.fV (f0.fV c)) /\
   (!c. c IN E.E ==> n.fE c = d.fE (f0.fE c)) /\
   (!b. b IN A.V ==> f.fV b = d.fV (m0.fV b)) /\
   (!b. b IN A.E ==> f.fE b = d.fE (m0.fE b))`
    by (rpt (qpat_x_assum `gmor_comp _ d _ = _` (SUBST_ALL_TAC o SYM)) >>
        simp[gmor_comp_def, restrict_def]) >>
  `(!a. a IN D.V ==> n.fV (v.fV a) = f.fV (m.fV a)) /\
   (!a. a IN D.E ==> n.fE (v.fE a) = f.fE (m.fE a))` by
    (qpat_x_assum `gmor_comp D n v = _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[gmor_comp_def, restrict_def, FUN_EQ_THM] >> metis_tac[]) >>
  `(!x y. x IN D0.V /\ y IN D0.V /\ d.fV x = d.fV y ==> x = y) /\
   (!x y. x IN D0.E /\ y IN D0.E /\ d.fE x = d.fE y ==> x = y)`
    by fs[fagt_2_4_iso_def, fagt_2_4_inj_def] >>
  `(!c. c IN E.V ==> f0.fV c IN D0.V) /\ (!c. c IN E.E ==> f0.fE c IN D0.E) /\
   (!b. b IN A.V ==> m0.fV b IN D0.V) /\ (!b. b IN A.E ==> m0.fE b IN D0.E) /\
   (!a. a IN D.V ==> m.fV a IN A.V /\ v.fV a IN E.V) /\
   (!a. a IN D.E ==> m.fE a IN A.E /\ v.fE a IN E.E)`
    by fs[fagt_2_4_def] >>
  `(!a1 a2. a1 IN D.V /\ a2 IN D.V /\ m.fV a1 = m.fV a2 ==> a1 = a2) /\
   (!a1 a2. a1 IN D.E /\ a2 IN D.E /\ m.fE a1 = m.fE a2 ==> a1 = a2)`
    by fs[fagt_2_4_inj_def] >>
  `(!a. a IN D.V ==> m0.fV (m.fV a) = f0.fV (v.fV a)) /\
   (!a. a IN D.E ==> m0.fE (m.fE a) = f0.fE (v.fE a))` by metis_tac[] >>
  qpat_x_assum `!a1 a2. a1 IN D.V /\ _ ==> _` (fn iv =>
  qpat_x_assum `!a1 a2. a1 IN D.E /\ _ ==> _` (fn ie =>
    qpat_x_assum `po_props D.V _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [po_props_def, EQT_INTRO iv]) >>
    qpat_x_assum `po_props D.E _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [po_props_def, EQT_INTRO ie]))) >>
  conj_tac >> rpt strip_tac >> CCONTR_TAC
  >- (`b1 NOTIN IMAGE m.fV D.V` by (simp[] >> metis_tac[]) >>
      `m0.fV b1 = m0.fV b2` by metis_tac[] >>
      Cases_on `b2 IN IMAGE m.fV D.V`
      >- (fs[] >> `m0.fV b2 = f0.fV (v.fV x)` by metis_tac[] >>
          `h (m0.fV b1) = INL b1 /\ h (f0.fV (v.fV x)) = INR (v.fV x)` by metis_tac[] >>
          metis_tac[sumTheory.INR_neq_INL])
      >- (`h (m0.fV b1) = INL b1 /\ h (m0.fV b2) = INL b2` by metis_tac[] >>
          metis_tac[sumTheory.INL_11]))
  >- (`b1 NOTIN IMAGE m.fE D.E` by (simp[] >> metis_tac[]) >>
      `m0.fE b1 = m0.fE b2` by metis_tac[] >>
      Cases_on `b2 IN IMAGE m.fE D.E`
      >- (fs[] >> `m0.fE b2 = f0.fE (v.fE x)` by metis_tac[] >>
          `h' (m0.fE b1) = INL b1 /\ h' (f0.fE (v.fE x)) = INR (v.fE x)` by metis_tac[] >>
          metis_tac[sumTheory.INR_neq_INL])
      >- (`h' (m0.fE b1) = INL b1 /\ h' (m0.fE b2) = INL b2` by metis_tac[] >>
          metis_tac[sumTheory.INL_11]))
QED

(* aux for 6.2-c2: boundary, context and B -> C, elementwise *)
Theorem fagt_6_2_c2_aux_3:
  !(A : ('v,'e) graph) A' f.
    (!x. x IN (gbd2 A A' f).E <=>
         x IN A.E /\ ?y. y IN A.E /\ y <> x /\ f.fE x = f.fE y) /\
    (!a. a IN (gbd2 A A' f).V <=>
         a IN A.V /\
         ((?e. e IN A'.E /\ (!x. x IN A.E ==> f.fE x <> e) /\
               (A'.s e = f.fV a \/ A'.t e = f.fV a)) \/
          (?y. y IN A.V /\ y <> a /\ f.fV a = f.fV y) \/
          (?x. x IN (gbd2 A A' f).E /\ (A.s x = a \/ A.t x = a)))) /\
    (gbd2 A A' f).s = A.s /\ (gbd2 A A' f).t = A.t /\
    (!x. x IN (gctx2 A A' f).V <=>
         x IN A'.V /\ ((!a. a IN A.V ==> f.fV a <> x) \/
                       ?a. a IN (gbd2 A A' f).V /\ f.fV a = x)) /\
    (!x. x IN (gctx2 A A' f).E <=>
         x IN A'.E /\ ((!a. a IN A.E ==> f.fE a <> x) \/
                       ?a. a IN (gbd2 A A' f).E /\ f.fE a = x)) /\
    (gctx2 A A' f).s = A'.s /\ (gctx2 A A' f).t = A'.t /\
    (!a. a IN (gbd2 A A' f).V ==> (gbu2 A A' f).fV a = f.fV a) /\
    (!a. a NOTIN (gbd2 A A' f).V ==> (gbu2 A A' f).fV a = ARB) /\
    (!e. e IN (gbd2 A A' f).E ==> (gbu2 A A' f).fE e = f.fE e) /\
    (!e. e NOTIN (gbd2 A A' f).E ==> (gbu2 A A' f).fE e = ARB)
Proof
  rpt gen_tac >> simp[gctx2_def, gbu2_def, restrict_def] >>
  simp[gbd2_def, gbd2E_def]
QED

(* aux for 6.2-c2: the boundary square is a pushout of graphs *)
Theorem fagt_6_2_c2_aux_4:
  !(A : ('v,'e) graph) A' f.
    wf_graph A /\ wf_graph A' /\ is_gmor A A' f ==>
    is_pushout Graphs (gbd2 A A' f, A, gctx2 A A' f, A')
      (gmor_id (gbd2 A A' f), gbu2 A A' f) (gmor_id (gctx2 A A' f), f)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_6_2_c2_aux_1 >> strip_tac >>
  `(!a. a IN A.V ==> f.fV a IN A'.V) /\ (!e. e IN A.E ==> f.fE e IN A'.E) /\
   (!a. a NOTIN A.V ==> f.fV a = ARB) /\ (!e. e NOTIN A.E ==> f.fE e = ARB)` by
    (qpat_x_assum `is_gmor A A' f` mp_tac >> rewrite_tac[fagt_2_4_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  qspecl_then [`A`,`A'`,`f`] strip_assume_tac fagt_6_2_c2_aux_3 >>
  qspec_then `gbd2 A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  qspec_then `gctx2 A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  irule fagt_2_17_aux_graphs >>
  `is_gmor (gbd2 A A' f) A (gmor_id (gbd2 A A' f)) /\
   is_gmor (gctx2 A A' f) A' (gmor_id (gctx2 A A' f))` by
    (qpat_x_assum `gmor_inj (gbd2 A A' f) _ _` mp_tac >>
     qpat_x_assum `gmor_inj (gctx2 A A' f) _ _` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[gpo_def] >>
  qabbrev_tac `B = gbd2 A A' f` >> qabbrev_tac `Cc = gctx2 A A' f` >>
  qabbrev_tac `u = gbu2 A A' f` >>
  conj_tac >> irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  TRY (simp_tac bool_ss [EXISTS_UNIQUE_THM]) >> metis_tac[]
QED

(* aux for 6.2-c2: the mediating morphisms out of the boundary and the context *)
Theorem fagt_6_2_c2_aux_5:
  !(A : ('v,'e) graph) A' f D E m v n.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    wf_graph A /\ wf_graph A' /\ is_gmor A A' f /\
    is_pushout Graphs (D,A,E,A') (m,v) (n,f) /\ gmor_inj D A m ==>
    ?bs cs.
      gmor_inj (gbd2 A A' f) D bs /\ gmor_inj (gctx2 A A' f) E cs /\
      gmor_comp (gbd2 A A' f) m bs = gmor_id (gbd2 A A' f) /\
      gmor_comp (gctx2 A A' f) n cs = gmor_id (gctx2 A A' f) /\
      is_pushout Graphs (gbd2 A A' f, D, gctx2 A A' f, E) (bs, gbu2 A A' f) (cs, v) /\
      (!bs'. is_gmor (gbd2 A A' f) D bs' /\
             gmor_comp (gbd2 A A' f) m bs' = gmor_id (gbd2 A A' f) ==> bs' = bs) /\
      (!cs'. is_gmor (gctx2 A A' f) E cs' /\
             gmor_comp (gctx2 A A' f) n cs' = gmor_id (gctx2 A A' f) ==> cs' = cs)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`A`,`A'`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_3_34_aux_7 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`A`,`A'`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_6_2_c2_aux_2 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`A`,`A'`,`f`] mp_tac fagt_6_2_c2_aux_1 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` kall_tac >>
  qpat_x_assum `gmor_inj D A m` kall_tac >>
  `(gbd2 A A' f).s = A.s /\ (gbd2 A A' f).t = A.t /\
   (gctx2 A A' f).s = A'.s /\ (gctx2 A A' f).t = A'.t` by
    (rpt (pop_assum kall_tac) >> simp[gbd2_def, gctx2_def]) >>
  `(!c. c IN E.E ==> E.s c IN E.V /\ E.t c IN E.V) /\
   (!c. c IN D.E ==> D.s c IN D.V /\ D.t c IN D.V) /\
   (!c. c IN (gbd2 A A' f).E ==> A.s c IN (gbd2 A A' f).V /\ A.t c IN (gbd2 A A' f).V) /\
   (!c. c IN (gctx2 A A' f).E ==>
        A'.s c IN (gctx2 A A' f).V /\ A'.t c IN (gctx2 A A' f).V)` by
    (fs[fagt_2_1_def] >> metis_tac[]) >>
  `(!a. a IN (gbd2 A A' f).V ==> (gbu2 A A' f).fV a IN (gctx2 A A' f).V) /\
   (!a. a IN (gbd2 A A' f).E ==> (gbu2 A A' f).fE a IN (gctx2 A A' f).E)` by
    (qpat_x_assum `is_gmor (gbd2 A A' f) (gctx2 A A' f) _` mp_tac >> rpt (pop_assum kall_tac) >>
     rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
  qspecl_then [`A`,`A'`,`f`] strip_assume_tac fagt_6_2_c2_aux_3 >>
  qspec_then `gbd2 A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  qspec_then `gctx2 A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  `(!a. a IN A.V ==> f.fV a IN A'.V) /\ (!e. e IN A.E ==> f.fE e IN A'.E)` by
    (qpat_x_assum `is_gmor A A' f` mp_tac >> rpt (pop_assum kall_tac) >>
     rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
  `(!a. a IN D.V ==> m.fV a IN A.V) /\ (!e. e IN D.E ==> m.fE e IN A.E) /\
   (!e. e IN D.E ==> m.fV (D.s e) = A.s (m.fE e) /\ m.fV (D.t e) = A.t (m.fE e))` by
    (qpat_x_assum `is_gmor D A m` mp_tac >> rpt (pop_assum kall_tac) >>
     rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
  `(!a. a IN D.V ==> v.fV a IN E.V) /\ (!a. a IN D.E ==> v.fE a IN E.E) /\
   (!a. a NOTIN D.V ==> v.fV a = ARB) /\ (!a. a NOTIN D.E ==> v.fE a = ARB)` by
    (qpat_x_assum `is_gmor D E v` mp_tac >> rpt (pop_assum kall_tac) >>
     rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
  `(!c. c IN E.V ==> n.fV c IN A'.V) /\ (!c. c IN E.E ==> n.fE c IN A'.E) /\
   (!c. c IN E.E ==> n.fV (E.s c) = A'.s (n.fE c) /\ n.fV (E.t c) = A'.t (n.fE c))` by
    (qpat_x_assum `is_gmor E A' n` mp_tac >> rpt (pop_assum kall_tac) >>
     rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
  qabbrev_tac `B = gbd2 A A' f` >> qabbrev_tac `Cc = gctx2 A A' f` >>
  qabbrev_tac `u = gbu2 A A' f` >>
  `(!a. a IN B.V ==> a IN A.V) /\ (!x. x IN B.E ==> x IN A.E) /\
   (!x. x IN Cc.V ==> x IN A'.V) /\ (!x. x IN Cc.E ==> x IN A'.E)` by metis_tac[] >>
  `!x. x IN B.E ==> ?d. d IN D.E /\ m.fE d = x` by metis_tac[] >>
  `!a. a IN B.V ==> ?d. d IN D.V /\ m.fV d = a` by
    (gen_tac >> qpat_assum `!a. a IN B.V <=> _` (fn th => rewrite_tac[th]) >>
     strip_tac
     >| [(`?c. c IN E.E /\ n.fE c = e` by metis_tac[] >>
          `E.s c IN E.V /\ E.t c IN E.V /\ n.fV (E.s c) = A'.s e /\
           n.fV (E.t c) = A'.t e` by metis_tac[] >>
          metis_tac[]),
         (`?c. c IN E.E /\ n.fE c = e` by metis_tac[] >>
          `E.s c IN E.V /\ E.t c IN E.V /\ n.fV (E.s c) = A'.s e /\
           n.fV (E.t c) = A'.t e` by metis_tac[] >>
          metis_tac[]),
         metis_tac[],
         (`?d. d IN D.E /\ m.fE d = x` by metis_tac[] >> metis_tac[]),
         (`?d. d IN D.E /\ m.fE d = x` by metis_tac[] >> metis_tac[])]) >>
  `!x. x IN Cc.V ==> ?c. c IN E.V /\ n.fV c = x` by
    (gen_tac >> qpat_assum `!x. x IN Cc.V <=> _` (fn th => rewrite_tac[th]) >>
     strip_tac >- metis_tac[] >>
     `?d. d IN D.V /\ m.fV d = a` by metis_tac[] >> metis_tac[]) >>
  `!x. x IN Cc.E ==> ?c. c IN E.E /\ n.fE c = x` by
    (gen_tac >> qpat_assum `!x. x IN Cc.E <=> _` (fn th => rewrite_tac[th]) >>
     strip_tac >- metis_tac[] >>
     `?d. d IN D.E /\ m.fE d = a` by metis_tac[] >> metis_tac[]) >>
  (* elements of the image of m identified by f lie in B *)
  `(!b1 b2. b1 IN A.V /\ b2 IN A.V /\ b1 <> b2 /\ f.fV b1 = f.fV b2 ==> b1 IN B.V) /\
   (!b1 b2. b1 IN A.E /\ b2 IN A.E /\ b1 <> b2 /\ f.fE b1 = f.fE b2 ==> b1 IN B.E)` by
    metis_tac[] >>
  `(!d. d IN D.V /\ f.fV (m.fV d) IN Cc.V ==> m.fV d IN B.V) /\
   (!d. d IN D.E /\ f.fE (m.fE d) IN Cc.E ==> m.fE d IN B.E)` by
    (conj_tac >> rpt strip_tac
     >- (qpat_x_assum `f.fV _ IN Cc.V` mp_tac >>
         qpat_assum `!x. x IN Cc.V <=> _` (fn th => rewrite_tac[th]) >> strip_tac
         >- metis_tac[] >>
         Cases_on `a = m.fV d` >- metis_tac[] >> metis_tac[])
     >- (qpat_x_assum `f.fE _ IN Cc.E` mp_tac >>
         qpat_assum `!x. x IN Cc.E <=> _` (fn th => rewrite_tac[th]) >> strip_tac
         >- metis_tac[] >>
         Cases_on `a = m.fE d` >- metis_tac[] >> metis_tac[])) >>
  `!a. a IN B.V ==> f.fV a IN Cc.V` by metis_tac[] >>
  `!a. a IN B.E ==> f.fE a IN Cc.E` by metis_tac[] >>
  `(!x. x IN A'.V /\ (!a. a IN A.V ==> f.fV a <> x) ==> x IN Cc.V) /\
   (!x. x IN A'.E /\ (!a. a IN A.E ==> f.fE a <> x) ==> x IN Cc.E)` by metis_tac[] >>
  qpat_x_assum `!a. a IN B.V <=> _` kall_tac >>
  qpat_x_assum `!x. x IN B.E <=> _` kall_tac >>
  qpat_x_assum `!x. x IN Cc.V <=> _` kall_tac >>
  qpat_x_assum `!x. x IN Cc.E <=> _` kall_tac >>
  `?bs : ('v,'v,'e,'e) gmor.
      (!a. a IN B.V ==> bs.fV a IN D.V /\ m.fV (bs.fV a) = a) /\
      (!a. a NOTIN B.V ==> bs.fV a = ARB) /\
      (!x. x IN B.E ==> bs.fE x IN D.E /\ m.fE (bs.fE x) = x) /\
      (!x. x NOTIN B.E ==> bs.fE x = ARB)` by
    (qexists_tac `<| fV := (\a. if a IN B.V then (@d. d IN D.V /\ m.fV d = a) else ARB);
                     fE := (\x. if x IN B.E then (@d. d IN D.E /\ m.fE d = x) else ARB) |>` >>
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
  `!e. e IN B.E ==> bs.fV (A.s e) = D.s (bs.fE e) /\ bs.fV (A.t e) = D.t (bs.fE e)` by
    (gen_tac >> strip_tac >>
     `bs.fE e IN D.E /\ m.fE (bs.fE e) = e /\ A.s e IN B.V /\ A.t e IN B.V` by metis_tac[] >>
     `D.s (bs.fE e) IN D.V /\ D.t (bs.fE e) IN D.V /\
      m.fV (D.s (bs.fE e)) = A.s e /\ m.fV (D.t (bs.fE e)) = A.t e` by metis_tac[] >>
     `bs.fV (A.s e) IN D.V /\ m.fV (bs.fV (A.s e)) = A.s e /\
      bs.fV (A.t e) IN D.V /\ m.fV (bs.fV (A.t e)) = A.t e` by metis_tac[] >>
     metis_tac[]) >>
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
  `is_gmor B D bs` by
    (rewrite_tac[fagt_2_4_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `is_gmor Cc E cs` by
    (rewrite_tac[fagt_2_4_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `gmor_inj B D bs` by
    (rewrite_tac[fagt_2_4_inj_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `gmor_inj Cc E cs` by
    (rewrite_tac[fagt_2_4_inj_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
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
  `(!c. c IN E.V /\ n.fV c IN Cc.V ==> cs.fV (n.fV c) = c) /\
   (!c. c IN E.E /\ n.fE c IN Cc.E ==> cs.fE (n.fE c) = c)` by
    (conj_tac >> rpt strip_tac
     >- (`cs.fV (n.fV c) IN E.V /\ n.fV (cs.fV (n.fV c)) = n.fV c` by metis_tac[] >>
         metis_tac[])
     >- (`cs.fE (n.fE c) IN E.E /\ n.fE (cs.fE (n.fE c)) = n.fE c` by metis_tac[] >>
         metis_tac[])) >>
  `(!d. d IN D.V /\ m.fV d IN B.V ==> bs.fV (m.fV d) = d) /\
   (!d. d IN D.E /\ m.fE d IN B.E ==> bs.fE (m.fE d) = d)` by
    (conj_tac >> rpt strip_tac
     >- (`bs.fV (m.fV d) IN D.V /\ m.fV (bs.fV (m.fV d)) = m.fV d` by metis_tac[] >>
         metis_tac[])
     >- (`bs.fE (m.fE d) IN D.E /\ m.fE (bs.fE (m.fE d)) = m.fE d` by metis_tac[] >>
         metis_tac[])) >>
  `(!a. a IN B.V ==> v.fV (bs.fV a) = cs.fV (u.fV a)) /\
   (!a. a IN B.E ==> v.fE (bs.fE a) = cs.fE (u.fE a))` by
    (conj_tac >> rpt strip_tac
     >- (`bs.fV a IN D.V /\ m.fV (bs.fV a) = a /\ f.fV a IN Cc.V /\ u.fV a = f.fV a` by
           metis_tac[] >>
         `n.fV (v.fV (bs.fV a)) = f.fV a /\ v.fV (bs.fV a) IN E.V` by metis_tac[] >>
         metis_tac[])
     >- (`bs.fE a IN D.E /\ m.fE (bs.fE a) = a /\ f.fE a IN Cc.E /\ u.fE a = f.fE a` by
           metis_tac[] >>
         `n.fE (v.fE (bs.fE a)) = f.fE a /\ v.fE (bs.fE a) IN E.E` by metis_tac[] >>
         metis_tac[])) >>
  `(!b c. b IN D.V /\ c IN Cc.V /\ v.fV b = cs.fV c ==>
          m.fV b IN B.V /\ bs.fV (m.fV b) = b /\ u.fV (m.fV b) = c) /\
   (!b c. b IN D.E /\ c IN Cc.E /\ v.fE b = cs.fE c ==>
          m.fE b IN B.E /\ bs.fE (m.fE b) = b /\ u.fE (m.fE b) = c)` by
    (conj_tac >> rpt gen_tac >> strip_tac
     >- (`n.fV (cs.fV c) = c /\ n.fV (v.fV b) = f.fV (m.fV b)` by metis_tac[] >>
         `m.fV b IN B.V` by metis_tac[] >> metis_tac[])
     >- (`n.fE (cs.fE c) = c /\ n.fE (v.fE b) = f.fE (m.fE b)` by metis_tac[] >>
         `m.fE b IN B.E` by metis_tac[] >> metis_tac[])) >>
  `(!z. z IN E.V ==> (?b. b IN D.V /\ v.fV b = z) \/ (?c. c IN Cc.V /\ cs.fV c = z)) /\
   (!z. z IN E.E ==> (?b. b IN D.E /\ v.fE b = z) \/ (?c. c IN Cc.E /\ cs.fE c = z))` by
    (conj_tac >> rpt strip_tac
     >- (Cases_on `?b. b IN A.V /\ f.fV b = n.fV z` >- metis_tac[] >>
         `n.fV z IN Cc.V` by metis_tac[] >> metis_tac[])
     >- (Cases_on `?b. b IN A.E /\ f.fE b = n.fE z` >- metis_tac[] >>
         `n.fE z IN Cc.E` by metis_tac[] >> metis_tac[])) >>
  `(!b1 b2. b1 IN D.V /\ b2 IN D.V /\ b1 <> b2 /\ v.fV b1 = v.fV b2 ==>
            m.fV b1 IN B.V /\ bs.fV (m.fV b1) = b1) /\
   (!b1 b2. b1 IN D.E /\ b2 IN D.E /\ b1 <> b2 /\ v.fE b1 = v.fE b2 ==>
            m.fE b1 IN B.E /\ bs.fE (m.fE b1) = b1)` by
    (conj_tac >> rpt gen_tac >> strip_tac
     >- (`f.fV (m.fV b1) = f.fV (m.fV b2) /\ m.fV b1 <> m.fV b2` by metis_tac[] >>
         `m.fV b1 IN B.V` by (`m.fV b1 IN A.V /\ m.fV b2 IN A.V` by metis_tac[] >>
           qpat_assum `!b1 b2. b1 IN A.V /\ _ ==> b1 IN B.V` irule >>
           asm_rewrite_tac[] >> qexists_tac `m.fV b2` >> asm_rewrite_tac[]) >> metis_tac[])
     >- (`f.fE (m.fE b1) = f.fE (m.fE b2) /\ m.fE b1 <> m.fE b2` by metis_tac[] >>
         `m.fE b1 IN B.E` by (`m.fE b1 IN A.E /\ m.fE b2 IN A.E` by metis_tac[] >>
           qpat_assum `!b1 b2. b1 IN A.E /\ _ ==> b1 IN B.E` irule >>
           asm_rewrite_tac[] >> qexists_tac `m.fE b2` >> asm_rewrite_tac[]) >> metis_tac[])) >>
  `is_gmor B Cc u` by metis_tac[] >>
  `is_pushout Graphs (B,D,Cc,E) (bs,u) (cs,v)` by
    (irule fagt_2_17_aux_graphs >> asm_rewrite_tac[gpo_def] >>
     `wf_graph Cc` by metis_tac[] >>
     conj_tac >> irule fagt_2_25_c2_aux_spo >>
     rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
     TRY (simp_tac bool_ss [EXISTS_UNIQUE_THM]) >> metis_tac[]) >>
  asm_rewrite_tac[] >> conj_tac >> rpt strip_tac >>
  first_x_assum irule >> conj_tac >> gen_tac
  >| [(Cases_on `a IN B.V` >| [ALL_TAC, qpat_x_assum `is_gmor B _ bs'` mp_tac >>
        rewrite_tac[fagt_2_4_def] >> metis_tac[]] >>
       `bs'.fV a IN D.V` by (qpat_x_assum `is_gmor B _ bs'` mp_tac >>
          rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
       `m.fV (bs'.fV a) = a` by
         (qpat_x_assum `gmor_comp B m bs' = _` mp_tac >>
          disch_then (mp_tac o AP_TERM ``\g : ('v,'v,'e,'e) gmor. g.fV a``) >>
          BETA_TAC >> metis_tac[]) >>
       metis_tac[]),
      (Cases_on `a IN B.E` >| [ALL_TAC, qpat_x_assum `is_gmor B _ bs'` mp_tac >>
        rewrite_tac[fagt_2_4_def] >> metis_tac[]] >>
       `bs'.fE a IN D.E` by (qpat_x_assum `is_gmor B _ bs'` mp_tac >>
          rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
       `m.fE (bs'.fE a) = a` by
         (qpat_x_assum `gmor_comp B m bs' = _` mp_tac >>
          disch_then (mp_tac o AP_TERM ``\g : ('v,'v,'e,'e) gmor. g.fE a``) >>
          BETA_TAC >> metis_tac[]) >>
       metis_tac[]),
      (Cases_on `a IN Cc.V` >| [ALL_TAC, qpat_x_assum `is_gmor Cc _ cs'` mp_tac >>
        rewrite_tac[fagt_2_4_def] >> metis_tac[]] >>
       `cs'.fV a IN E.V` by (qpat_x_assum `is_gmor Cc _ cs'` mp_tac >>
          rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
       `n.fV (cs'.fV a) = a` by
         (qpat_x_assum `gmor_comp Cc n cs' = _` mp_tac >>
          disch_then (mp_tac o AP_TERM ``\g : ('v,'v,'e,'e) gmor. g.fV a``) >>
          BETA_TAC >> metis_tac[]) >>
       metis_tac[]),
      (Cases_on `a IN Cc.E` >| [ALL_TAC, qpat_x_assum `is_gmor Cc _ cs'` mp_tac >>
        rewrite_tac[fagt_2_4_def] >> metis_tac[]] >>
       `cs'.fE a IN E.E` by (qpat_x_assum `is_gmor Cc _ cs'` mp_tac >>
          rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
       `n.fE (cs'.fE a) = a` by
         (qpat_x_assum `gmor_comp Cc n cs' = _` mp_tac >>
          disch_then (mp_tac o AP_TERM ``\g : ('v,'v,'e,'e) gmor. g.fE a``) >>
          BETA_TAC >> metis_tac[]) >>
       metis_tac[])]
QED

(* aux for 6.2-c2: the boundary square is an initial pushout in the tagged category *)
Theorem fagt_6_2_c2_aux_6:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(A : ('v,'e) graph) A' f.
    wf_graph A /\ wf_graph A' /\ is_gmor A A' f ==>
    is_initial_pushout (tag_cat Graphs) (tag_mono Graphs) A A' (A,(f,A'))
      (gbd2 A A' f) (gctx2 A A' f)
      (gbd2 A A' f,(gmor_id (gbd2 A A' f),A))
      (gbd2 A A' f,(gbu2 A A' f,gctx2 A A' f))
      (gctx2 A A' f,(gmor_id (gctx2 A A' f),A'))
Proof
  rpt strip_tac >>
  qspecl_then [`A`,`A'`,`f`] mp_tac fagt_6_2_c2_aux_1 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `(!(X : ('v,'e) graph) Y h. h IN Graphs.hom X Y <=> is_gmor X Y h) /\
   (!(X : ('v,'e) graph) Y Z g h. Graphs.comp X Y Z g h = gmor_comp X g h)` by
    simp[Graphs_def] >>
  irule fagt_11_17_aux_tag >> rpt conj_tac
  >- (rpt gen_tac >> simp_tac (srw_ss()) [tag_mono_def] >> strip_tac >>
      `wf_graph D` by
        (qpat_x_assum `mono Graphs D A m` mp_tac >>
         simp[fagt_A_12_def, Graphs_def]) >>
      `gmor_inj D A m` by metis_tac[fagt_2_15_aux_16] >>
      qspecl_then [`A`,`A'`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_6_2_c2_aux_5 >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      `wf_graph E` by
        (qpat_x_assum `is_pushout Graphs (D,A,E,A') _ _` mp_tac >>
         rpt (pop_assum kall_tac) >> simp[fagt_2_16_def, Graphs_def]) >>
      qexistsl_tac [`bs`,`cs`] >> asm_rewrite_tac[] >>
      `is_gmor (gbd2 A A' f) D bs /\ is_gmor (gctx2 A A' f) E cs` by
        (qpat_x_assum `gmor_inj (gbd2 A A' f) D bs` mp_tac >>
         qpat_x_assum `gmor_inj (gctx2 A A' f) E cs` mp_tac >>
         rewrite_tac[fagt_2_4_inj_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
      asm_rewrite_tac[] >> metis_tac[fagt_2_15_aux_16])
  >- (simp_tac (srw_ss()) [tag_mono_def] >> metis_tac[fagt_2_15_aux_16])
  >- (irule fagt_6_2_c2_aux_4 >> asm_rewrite_tac[])
QED

(* Claim 6.2-c2 p126 l45 | deps: Def 6.1, Def 2.1, Def 2.4 | proof: elsewhere *)
Theorem fagt_6_2_c2:
  (!(A : ('v,'e) graph) A' f.
     wf_graph A /\ wf_graph A' /\ is_gmor A A' f ==>
     subgraph (gbd2 A A' f) A /\
     {a | a IN A.V /\ ?e. e IN A'.E /\ (!x. x IN A.E ==> f.fE x <> e) /\
                         (A'.s e = f.fV a \/ A'.t e = f.fV a)} SUBSET (gbd2 A A' f).V /\
     {a | a IN A.V /\ ?y. y IN A.V /\ y <> a /\ f.fV a = f.fV y} SUBSET (gbd2 A A' f).V /\
     {x | x IN A.E /\ ?y. y IN A.E /\ y <> x /\ f.fE x = f.fE y} SUBSET (gbd2 A A' f).E /\
     (!H. subgraph H A /\
          {a | a IN A.V /\ ?e. e IN A'.E /\ (!x. x IN A.E ==> f.fE x <> e) /\
                              (A'.s e = f.fV a \/ A'.t e = f.fV a)} SUBSET H.V /\
          {a | a IN A.V /\ ?y. y IN A.V /\ y <> a /\ f.fV a = f.fV y} SUBSET H.V /\
          {x | x IN A.E /\ ?y. y IN A.E /\ y <> x /\ f.fE x = f.fE y} SUBSET H.E ==>
          subgraph (gbd2 A A' f) H) /\
     (gctx2 A A' f).V =
       {x | x IN A'.V /\ !a. a IN A.V ==> f.fV a <> x} UNION IMAGE f.fV (gbd2 A A' f).V /\
     (gctx2 A A' f).E =
       {x | x IN A'.E /\ !a. a IN A.E ==> f.fE a <> x} UNION IMAGE f.fE (gbd2 A A' f).E /\
     (gctx2 A A' f).s = A'.s /\ (gctx2 A A' f).t = A'.t /\
     (!a. a IN (gbd2 A A' f).V ==> (gbu2 A A' f).fV a = f.fV a) /\
     (!e. e IN (gbd2 A A' f).E ==> (gbu2 A A' f).fE e = f.fE e) /\
     (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
      is_initial_pushout (tag_cat Graphs) trg_M A A' (A,(f,A'))
        (gbd2 A A' f) (gctx2 A A' f)
        (gbd2 A A' f,(gmor_id (gbd2 A A' f),A))
        (gbd2 A A' f,(gbu2 A A' f,gctx2 A A' f))
        (gctx2 A A' f,(gmor_id (gctx2 A A' f),A')))) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(A : ('v,'e) graph) A' h.
     A IN (tag_cat Graphs).obj /\ A' IN (tag_cat Graphs).obj /\
     h IN (tag_cat Graphs).hom A A' ==>
     ?B0 C0 b0 u0 c0.
       is_initial_pushout (tag_cat Graphs) (tag_mono Graphs) A A' h B0 C0 b0 u0 c0)
Proof
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qspecl_then [`A`,`A'`,`f`] mp_tac fagt_6_2_c2_aux_1 >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      qspecl_then [`A`,`A'`,`f`] strip_assume_tac fagt_6_2_c2_aux_3 >>
      `(!a. a IN A.V ==> f.fV a IN A'.V) /\ (!e. e IN A.E ==> f.fE e IN A'.E)` by
        fs[fagt_2_4_def] >>
      `!e. e IN A.E ==> A.s e IN A.V /\ A.t e IN A.V` by fs[fagt_2_1_def] >>
      rpt conj_tac
      >- (asm_rewrite_tac[subgraph_def, SUBSET_DEF] >> metis_tac[])
      >- (rewrite_tac[SUBSET_DEF] >> asm_simp_tac (srw_ss()) [] >> metis_tac[])
      >- (rewrite_tac[SUBSET_DEF] >> asm_simp_tac (srw_ss()) [] >> metis_tac[])
      >- (rewrite_tac[SUBSET_DEF] >> asm_simp_tac (srw_ss()) [] >> metis_tac[])
      >- (gen_tac >> rewrite_tac[subgraph_def, SUBSET_DEF] >>
          simp_tac (srw_ss()) [] >> strip_tac >> asm_rewrite_tac[] >>
          `!e. e IN H.E ==> H.s e IN H.V /\ H.t e IN H.V` by fs[fagt_2_1_def] >>
          rpt conj_tac >> TRY (metis_tac[]) >>
          gen_tac >> asm_rewrite_tac[] >> strip_tac >> metis_tac[])
      >- (asm_simp_tac (srw_ss()) [EXTENSION] >> metis_tac[])
      >- (asm_simp_tac (srw_ss()) [EXTENSION] >> metis_tac[])
      >- asm_rewrite_tac[]
      >- asm_rewrite_tac[]
      >- metis_tac[]
      >- metis_tac[]
      >- (strip_tac >> rewrite_tac[fagt_6_2_c1_aux_1] >>
          irule fagt_6_2_c2_aux_6 >> asm_rewrite_tac[]))
  >- (rpt strip_tac >>
      `?f. h = (A,(f,A')) /\ is_gmor A A' f` by
        (qpat_x_assum `h IN _` mp_tac >> simp[fagt_11_11_aux_1, Graphs_def]) >>
      `wf_graph A /\ wf_graph A'` by fs[fagt_11_11_aux_1, Graphs_def] >>
      qexistsl_tac [`gbd2 A A' f`,`gctx2 A A' f`,
                    `(gbd2 A A' f,(gmor_id (gbd2 A A' f),A))`,
                    `(gbd2 A A' f,(gbu2 A A' f,gctx2 A A' f))`,
                    `(gctx2 A A' f,(gmor_id (gctx2 A A' f),A'))`] >>
      asm_rewrite_tac[] >> irule fagt_6_2_c2_aux_6 >> asm_rewrite_tac[])
QED
