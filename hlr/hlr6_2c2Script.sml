Theory hlr6_2c2

Ancestors graph3_34a graph3_18 graph2_3 graph2_2 graph2_1 pred_set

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
