Theory graph3_34a

Ancestors graph3_18 graph2_3 graph2_2 graph2_1 pred_set

(* aux for 3.34: the boundary of an injective morphism f : A -> A', the nodes meeting an edge outside f(A) *)
Definition gbd_def:
  gbd (A : ('v,'e) graph) (A' : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor) =
    <| V := {a | a IN A.V /\
                 ?e. e IN A'.E /\ (!x. x IN A.E ==> f.fE x <> e) /\
                     (A'.s e = f.fV a \/ A'.t e = f.fV a)} ;
       E := {} ; s := A.s ; t := A.t |>
End

(* aux for 3.34: the context of f, A' without f(A) but with the image of the boundary *)
Definition gctx_def:
  gctx (A : ('v,'e) graph) (A' : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor) =
    <| V := {x | x IN A'.V /\
                 ((!a. a IN A.V ==> f.fV a <> x) \/
                  ?a. a IN (gbd A A' f).V /\ f.fV a = x)} ;
       E := {x | x IN A'.E /\ !a. a IN A.E ==> f.fE a <> x} ;
       s := A'.s ; t := A'.t |>
End

(* aux for 3.34: f restricted to the boundary *)
Definition gbu_def:
  gbu (A : ('v,'e) graph) (A' : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor) =
    <| fV := restrict (gbd A A' f).V f.fV ; fE := (\e. ARB) |> : ('v,'v,'e,'e) gmor
End

(* aux for 3.34: boundary and context, elementwise *)
Theorem fagt_3_34_aux_2:
  !(A : ('v,'e) graph) A' f.
    (!e. e NOTIN (gbd A A' f).E) /\
    (!a. a IN (gbd A A' f).V <=>
         a IN A.V /\ ?e. e IN A'.E /\ (!x. x IN A.E ==> f.fE x <> e) /\
                         (A'.s e = f.fV a \/ A'.t e = f.fV a)) /\
    (!x. x IN (gctx A A' f).V <=>
         x IN A'.V /\ ((!a. a IN A.V ==> f.fV a <> x) \/
                       ?a. a IN (gbd A A' f).V /\ f.fV a = x)) /\
    (!x. x IN (gctx A A' f).E <=> x IN A'.E /\ !a. a IN A.E ==> f.fE a <> x) /\
    (gctx A A' f).s = A'.s /\ (gctx A A' f).t = A'.t /\
    (!a. a IN (gbd A A' f).V ==> (gbu A A' f).fV a = f.fV a) /\
    (!a. a NOTIN (gbd A A' f).V ==> (gbu A A' f).fV a = ARB) /\
    (!e. (gbu A A' f).fE e = ARB)
Proof
  rpt gen_tac >> simp[gctx_def, gbu_def, restrict_def] >> simp[gbd_def]
QED

(* aux for 3.34: a morphism is determined by its values on the carriers *)
Theorem fagt_3_34_aux_3:
  !(X : ('v,'e) graph) (Y : ('v,'e) graph) g h.
    is_gmor X Y g /\ is_gmor X Y h /\
    (!a. a IN X.V ==> g.fV a = h.fV a) /\ (!a. a IN X.E ==> g.fE a = h.fE a) ==>
    g = h
Proof
  rw[fagt_2_4_def, gmor_component_equality, FUN_EQ_THM] >> metis_tac[]
QED

(* aux for 3.34: the identity map of a graph, elementwise *)
Theorem fagt_3_34_aux_4:
  !(G : ('v,'e) graph).
    (!a. a IN G.V ==> (gmor_id G).fV a = a) /\
    (!a. a NOTIN G.V ==> (gmor_id G).fV a = ARB) /\
    (!a. a IN G.E ==> (gmor_id G).fE a = a) /\
    (!a. a NOTIN G.E ==> (gmor_id G).fE a = ARB)
Proof
  simp[gmor_id_def, restrict_def]
QED

(* aux for 3.34: boundary, context and their morphisms are well formed *)
Theorem fagt_3_34_aux_5:
  !(A : ('v,'e) graph) A' f.
    wf_graph A /\ wf_graph A' /\ gmor_inj A A' f ==>
    wf_graph (gbd A A' f) /\ wf_graph (gctx A A' f) /\
    gmor_inj (gbd A A' f) A (gmor_id (gbd A A' f)) /\
    is_gmor (gbd A A' f) (gctx A A' f) (gbu A A' f) /\
    gmor_inj (gctx A A' f) A' (gmor_id (gctx A A' f))
Proof
  rpt gen_tac >> strip_tac >>
  `is_gmor A A' f` by fs[fagt_2_4_inj_def] >>
  qspecl_then [`A`,`A'`,`f`] strip_assume_tac fagt_3_34_aux_2 >>
  qspec_then `gbd A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  qspec_then `gctx A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  qabbrev_tac `B = gbd A A' f` >> qabbrev_tac `Cc = gctx A A' f` >>
  qabbrev_tac `u = gbu A A' f` >>
  `(!e. e IN A'.E ==> A'.s e IN A'.V /\ A'.t e IN A'.V) /\
   (!a. a IN A.V ==> f.fV a IN A'.V) /\
   (!e. e IN A.E ==> f.fE e IN A'.E /\ f.fV (A.s e) = A'.s (f.fE e) /\
                     f.fV (A.t e) = A'.t (f.fE e))` by
    (fs[fagt_2_1_def, fagt_2_4_def]) >>
  `!x. x IN Cc.E ==> Cc.s x IN Cc.V /\ Cc.t x IN Cc.V` by
    (rpt gen_tac >> strip_tac >> asm_rewrite_tac[] >>
     `x IN A'.E /\ !a. a IN A.E ==> f.fE a <> x` by metis_tac[] >>
     conj_tac
     >- (Cases_on `?a. a IN A.V /\ f.fV a = A'.s x` >- metis_tac[] >> metis_tac[])
     >- (Cases_on `?a. a IN A.V /\ f.fV a = A'.t x` >- metis_tac[] >> metis_tac[])) >>
  rewrite_tac[fagt_2_1_def, fagt_2_4_def, fagt_2_4_inj_def] >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >> metis_tac[]
QED

(* aux for 3.34: the boundary square is a pushout of graphs *)
Theorem fagt_3_34_aux_6:
  !(A : ('v,'e) graph) A' f.
    wf_graph A /\ wf_graph A' /\ gmor_inj A A' f ==>
    is_pushout Graphs (gbd A A' f, A, gctx A A' f, A')
      (gmor_id (gbd A A' f), gbu A A' f) (gmor_id (gctx A A' f), f)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_3_34_aux_5 >> strip_tac >>
  `is_gmor A A' f /\
   (!a b. a IN A.V /\ b IN A.V /\ f.fV a = f.fV b ==> a = b) /\
   (!a b. a IN A.E /\ b IN A.E /\ f.fE a = f.fE b ==> a = b)` by
    (qpat_x_assum `gmor_inj A A' f` mp_tac >> rewrite_tac[fagt_2_4_inj_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  `(!a. a IN A.V ==> f.fV a IN A'.V) /\ (!e. e IN A.E ==> f.fE e IN A'.E) /\
   (!a. a NOTIN A.V ==> f.fV a = ARB) /\ (!e. e NOTIN A.E ==> f.fE e = ARB)` by
    (qpat_x_assum `is_gmor A A' f` mp_tac >> rewrite_tac[fagt_2_4_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  qspecl_then [`A`,`A'`,`f`] strip_assume_tac fagt_3_34_aux_2 >>
  qspec_then `gbd A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  qspec_then `gctx A A' f` strip_assume_tac fagt_3_34_aux_4 >>
  irule fagt_2_17_aux_graphs >>
  `is_gmor (gbd A A' f) A (gmor_id (gbd A A' f)) /\
   is_gmor (gctx A A' f) A' (gmor_id (gctx A A' f))` by
    (qpat_x_assum `gmor_inj (gbd A A' f) _ _` mp_tac >>
     qpat_x_assum `gmor_inj (gctx A A' f) _ _` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[gpo_def] >>
  qabbrev_tac `B = gbd A A' f` >> qabbrev_tac `Cc = gctx A A' f` >>
  qabbrev_tac `u = gbu A A' f` >>
  conj_tac >> irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  TRY (simp_tac bool_ss [EXISTS_UNIQUE_THM]) >> metis_tac[]
QED
