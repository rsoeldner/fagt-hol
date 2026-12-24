Theory graph3_11

Ancestors graph3_18 graph3_12u1 graph3_2 graph3_1 graph2_3 graph2_2 graph2_1 pred_set

(* aux for 3.11: identified items of a pushout along an injection lie in the gluing part *)
Theorem fagt_3_11_aux_ident:
  !A B C (f : 'a -> 'a) (g : 'a -> 'a) D f' g' b1 b2.
    spo A B C f g D f' g' /\ f IN Sets.hom A B /\ g IN Sets.hom A C /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f a1 = f a2 ==> a1 = a2) /\
    b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g' b1 = g' b2 ==>
    (?a. a IN A /\ f a = b1) /\ (?a. a IN A /\ f a = b2)
Proof
  rpt gen_tac >> strip_tac >>
  `!x y. x IN B /\ y IN B /\ g' x = g' y /\ (?a. a IN A /\ f a = x) ==>
         ?a. a IN A /\ f a = y` by
    (rpt strip_tac >>
     `g a IN C` by fs[Sets_def] >>
     `f a IN B` by fs[Sets_def] >>
     `f' (g a) = g' (f a)` by metis_tac[spo_comm] >>
     `g' y = f' (g a)` by metis_tac[] >>
     `?a'. a' IN A /\ f a' = y /\ g a' = g a` by
       (irule spo_pre3 >> metis_tac[]) >>
     metis_tac[]) >>
  Cases_on `?a. a IN A /\ f a = b1`
  >- metis_tac[]
  >- (Cases_on `?a. a IN A /\ f a = b2`
      >- metis_tac[]
      >- (`!a. a IN A ==> f a <> b1` by metis_tac[] >>
          `!a. a IN A ==> f a <> b2` by metis_tac[] >>
          `b1 = b2` by (irule spo_pre4 >> qexistsl_tac [`A`,`B`,`C`,`D`,`f`,`f'`,`g`,`g'`] >> simp[]) >>
          fs[]))
QED

(* aux for 3.11: the context graph of the gluing condition *)
Definition ctx_graph_def:
  ctx_graph (Kc : ('v,'e) graph) (L : ('v,'e) graph) (G : ('v,'e) graph)
            (l : ('v,'v,'e,'e) gmor) (m : ('v,'v,'e,'e) gmor) =
    <| V := {z | z IN G.V /\ (z NOTIN IMAGE m.fV L.V \/
                              z IN IMAGE m.fV (IMAGE l.fV Kc.V))} ;
       E := {z | z IN G.E /\ (z NOTIN IMAGE m.fE L.E \/
                              z IN IMAGE m.fE (IMAGE l.fE Kc.E))} ;
       s := G.s ; t := G.t |>
End

(* aux for 3.11: projections of the context graph *)
Theorem ctx_graph_proj:
  (ctx_graph Kc L G l m).V = {z | z IN G.V /\ (z NOTIN IMAGE m.fV L.V \/
                              z IN IMAGE m.fV (IMAGE l.fV Kc.V))} /\
  (ctx_graph Kc L G l m).E = {z | z IN G.E /\ (z NOTIN IMAGE m.fE L.E \/
                              z IN IMAGE m.fE (IMAGE l.fE Kc.E))} /\
  (ctx_graph Kc L G l m).s = G.s /\ (ctx_graph Kc L G l m).t = G.t
Proof
  REWRITE_TAC [ctx_graph_def] >> simp_tac (srw_ss()) []
QED

(* aux for 3.11: the context graph is well formed under the gluing condition *)
Theorem fagt_3_11_aux_wf:
  !L Kc R l r (G : ('v,'e) graph) m.
    gluing_condition L Kc R l r G m ==> wf_graph (ctx_graph Kc L G l m)
Proof
  rpt strip_tac >>
  `wf_graph G /\ is_gmor L G m /\ is_gmor Kc L l /\ wf_graph L` by
    fs[fagt_3_9_def, fagt_3_1_def, fagt_2_4_inj_def] >>
  `!v. v IN L.V /\ (?e. e IN G.E /\ e NOTIN IMAGE m.fE L.E /\
                       (G.s e = m.fV v \/ G.t e = m.fV v)) ==>
       ?a. a IN Kc.V /\ l.fV a = v` by
    (qpat_x_assum `gluing_condition _ _ _ _ _ _ _` mp_tac >>
     REWRITE_TAC [fagt_3_9_def, dangling_points_def, gluing_points_def,
                  pred_setTheory.SUBSET_DEF, pred_setTheory.IN_UNION,
                  pred_setTheory.IN_IMAGE, pred_setTheory.GSPECIFICATION] >>
     rpt strip_tac >> first_x_assum (qspec_then `v` mp_tac) >>
     impl_tac >- (DISJ2_TAC >> simp_tac std_ss [pairTheory.EXISTS_PROD] >>
                  metis_tac[]) >>
     simp_tac std_ss [] >> metis_tac[]) >>
  `wf_graph Kc` by fs[fagt_3_9_def, fagt_3_1_def] >>
  `!e. e IN Kc.E ==> Kc.s e IN Kc.V /\ Kc.t e IN Kc.V` by fs[fagt_2_1_def] >>
  `!e. e IN G.E ==> G.s e IN G.V /\ G.t e IN G.V` by fs[fagt_2_1_def] >>
  `(!e. e IN Kc.E ==> l.fV (Kc.s e) = L.s (l.fE e) /\ l.fV (Kc.t e) = L.t (l.fE e)) /\
   (!e. e IN L.E ==> m.fV (L.s e) = G.s (m.fE e) /\ m.fV (L.t e) = G.t (m.fE e)) /\
   (!e. e IN Kc.E ==> l.fE e IN L.E)` by
    fs[fagt_2_4_def] >>
  `!w e. e IN G.E /\ (w = G.s e \/ w = G.t e) /\ e NOTIN IMAGE m.fE L.E ==>
         w IN G.V /\ (w NOTIN IMAGE m.fV L.V \/
                      w IN IMAGE m.fV (IMAGE l.fV Kc.V))` by
    (rpt gen_tac >> disch_then (fn th =>
       assume_tac (CONJUNCT1 th) >>
       assume_tac (CONJUNCT1 (CONJUNCT2 th)) >>
       assume_tac (CONJUNCT2 (CONJUNCT2 th))) >>
     `G.s e IN G.V` by (res_tac >> first_assum ACCEPT_TAC) >>
     `G.t e IN G.V` by (res_tac >> first_assum ACCEPT_TAC) >>
     conj_tac >- (qpat_x_assum `w = G.s e \/ w = G.t e` strip_assume_tac >>
                  ASM_REWRITE_TAC []) >>
     Cases_on `w IN IMAGE m.fV L.V`
     >- (DISJ2_TAC >>
         `?x. w = m.fV x /\ x IN L.V` by
           (qpat_x_assum `w IN IMAGE m.fV L.V` mp_tac >>
            REWRITE_TAC [pred_setTheory.IN_IMAGE] >> metis_tac[]) >>
         `?a. a IN Kc.V /\ l.fV a = x` by
           (first_x_assum (qspec_then `x` mp_tac) >> impl_tac
            >- (conj_tac >- first_assum ACCEPT_TAC >>
                qexists_tac `e` >> rpt conj_tac >>
                TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
            simp_tac std_ss []) >>
         REWRITE_TAC [pred_setTheory.IN_IMAGE] >>
         qexists_tac `x` >> conj_tac >- first_assum ACCEPT_TAC >>
         qexists_tac `a` >> conj_tac >- (ASM_REWRITE_TAC []) >>
         first_assum ACCEPT_TAC)
     >- (DISJ1_TAC >> first_assum ACCEPT_TAC)) >>
  `!w e. e IN G.E /\ (w = G.s e \/ w = G.t e) /\
         e IN IMAGE m.fE (IMAGE l.fE Kc.E) ==>
         w IN G.V /\ (w NOTIN IMAGE m.fV L.V \/
                      w IN IMAGE m.fV (IMAGE l.fV Kc.V))` by
    (rpt gen_tac >> disch_then (fn th =>
       assume_tac (CONJUNCT1 th) >>
       assume_tac (CONJUNCT1 (CONJUNCT2 th)) >>
       assume_tac (CONJUNCT2 (CONJUNCT2 th))) >>
     `G.s e IN G.V` by (res_tac >> first_assum ACCEPT_TAC) >>
     `G.t e IN G.V` by (res_tac >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `e IN IMAGE m.fE (IMAGE l.fE Kc.E)` mp_tac >>
     REWRITE_TAC [pred_setTheory.IN_IMAGE] >> strip_tac >>
     `x' IN Kc.E` by metis_tac[] >>
     `m.fV (L.s (l.fE x')) = G.s (m.fE (l.fE x')) /\
      m.fV (L.t (l.fE x')) = G.t (m.fE (l.fE x'))` by
       (`l.fE x' IN L.E` by res_tac >>
        qpat_x_assum `!e. e IN L.E ==> m.fV (L.s e) = _ /\ _`
          (qspec_then `l.fE x'` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >> simp_tac std_ss []) >>
     `l.fV (Kc.s x') = L.s (l.fE x') /\ l.fV (Kc.t x') = L.t (l.fE x')` by
       (qpat_x_assum `!e. e IN Kc.E ==> l.fV (Kc.s e) = _ /\ _`
          (qspec_then `x'` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >> simp_tac std_ss []) >>
     `e = m.fE (l.fE x')` by metis_tac[] >>
     conj_tac
     >- (qpat_x_assum `w = G.s e \/ w = G.t e` strip_assume_tac >>
         pop_assum SUBST_ALL_TAC >> first_assum ACCEPT_TAC)
     >- (DISJ2_TAC >> REWRITE_TAC [pred_setTheory.IN_IMAGE] >>
         qpat_x_assum `w = G.s e \/ w = G.t e` strip_assume_tac
         >- (qexists_tac `L.s (l.fE x')` >> conj_tac
             >- (ASM_REWRITE_TAC [])
             >- (qexists_tac `Kc.s x'` >> metis_tac[]))
         >- (qexists_tac `L.t (l.fE x')` >> conj_tac
             >- (ASM_REWRITE_TAC [])
             >- (qexists_tac `Kc.t x'` >> metis_tac[])))) >>
  REWRITE_TAC [fagt_2_1_def, ctx_graph_proj] >>
  simp_tac std_ss [pred_setTheory.GSPECIFICATION] >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 3.11: the context graph with its two maps *)
Definition ctx_k_def:
  ctx_k (Kc : ('v,'e) graph) (l : ('v,'v,'e,'e) gmor) (m : ('v,'v,'e,'e) gmor) =
    <| fV := restrict Kc.V (\a. m.fV (l.fV a)) ;
       fE := restrict Kc.E (\a. m.fE (l.fE a)) |>
End

Definition ctx_f_def:
  ctx_f (Kc : ('v,'e) graph) (L : ('v,'e) graph) (G : ('v,'e) graph)
        (l : ('v,'v,'e,'e) gmor) (m : ('v,'v,'e,'e) gmor) =
    <| fV := restrict (ctx_graph Kc L G l m).V (\z. z) ;
       fE := restrict (ctx_graph Kc L G l m).E (\z. z) |>
End

(* aux for 3.11: a pushout along an injection gives the step facts and the identification property *)
Theorem fagt_3_11_aux_core:
  !(Kc : ('v,'e) graph) L D G l k f m D0 f0 m0 d.
    wf_graph Kc /\ wf_graph L /\ wf_graph D /\ wf_graph G /\
    gmor_inj Kc L l /\ is_gmor Kc D k /\ is_gmor D G f /\ is_gmor L G m /\
    gmor_comp Kc f k = gmor_comp Kc m l /\
    gpo Kc L D l k D0 f0 m0 /\ gmor_iso D0 G d /\
    gmor_comp D d f0 = f /\ gmor_comp L d m0 = m ==>
    step_facts L Kc D G l k f m /\
    (!b1 b2. b1 IN L.V /\ b2 IN L.V /\ b1 <> b2 /\ m.fV b1 = m.fV b2 ==>
             ?a. a IN Kc.V /\ l.fV a = b1) /\
    (!b1 b2. b1 IN L.E /\ b2 IN L.E /\ b1 <> b2 /\ m.fE b1 = m.fE b2 ==>
             ?a. a IN Kc.E /\ l.fE a = b1)
Proof
  rpt gen_tac >> strip_tac >>
  `is_gmor Kc L l` by fs[fagt_2_4_inj_def] >>
  `step_facts L Kc D G l k f m` by
    (qspecl_then [`Kc`,`L`,`D`,`G`,`l`,`k`,`f`,`m`,`D0`,`f0`,`m0`,`d`]
        mp_tac fagt_3_18_aux_transfer >> simp[]) >>
  `(!x y. x IN D0.V /\ y IN D0.V /\ d.fV x = d.fV y ==> x = y) /\
   (!x y. x IN D0.E /\ y IN D0.E /\ d.fE x = d.fE y ==> x = y)` by
    fs[fagt_2_4_iso_def, fagt_2_4_inj_def] >>
  `!b. b IN L.V ==> m.fV b = d.fV (m0.fV b)` by
    (rpt strip_tac >> qpat_x_assum `gmor_comp L d m0 = m` (SUBST1_TAC o SYM) >>
     simp[gmor_comp_def, restrict_def]) >>
  `!b. b IN L.E ==> m.fE b = d.fE (m0.fE b)` by
    (rpt strip_tac >> qpat_x_assum `gmor_comp L d m0 = m` (SUBST1_TAC o SYM) >>
     simp[gmor_comp_def, restrict_def]) >>
  `is_gmor L D0 m0` by fs[gpo_def] >>
  `(!b. b IN L.V ==> m0.fV b IN D0.V) /\ (!b. b IN L.E ==> m0.fE b IN D0.E)`
    by fs[fagt_2_4_def] >>
  `spo Kc.V L.V D.V l.fV k.fV D0.V f0.fV m0.fV /\
   spo Kc.E L.E D.E l.fE k.fE D0.E f0.fE m0.fE` by fs[gpo_def] >>
  `l.fV IN Sets.hom Kc.V L.V /\ k.fV IN Sets.hom Kc.V D.V /\
   l.fE IN Sets.hom Kc.E L.E /\ k.fE IN Sets.hom Kc.E D.E` by
    (fs[fagt_2_4_def, Sets_def] >> rpt strip_tac >> metis_tac[]) >>
  `(!a1 a2. a1 IN Kc.V /\ a2 IN Kc.V /\ l.fV a1 = l.fV a2 ==> a1 = a2) /\
   (!a1 a2. a1 IN Kc.E /\ a2 IN Kc.E /\ l.fE a1 = l.fE a2 ==> a1 = a2)` by
    fs[fagt_2_4_inj_def] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >>
      `m0.fV b1 = m0.fV b2` by metis_tac[] >>
      drule_all_then strip_assume_tac
        (INST_TYPE [alpha |-> ``:'v``] fagt_3_11_aux_ident |> SPEC_ALL) >>
      metis_tac[])
  >- (rpt strip_tac >>
      `m0.fE b1 = m0.fE b2` by metis_tac[] >>
      drule_all_then strip_assume_tac
        (INST_TYPE [alpha |-> ``:'e``] fagt_3_11_aux_ident |> SPEC_ALL) >>
      metis_tac[])
QED

(* aux for 3.11: the same from a pushout in Graphs *)
Theorem fagt_3_11_aux_fwd:
  !(Kc : ('v,'e) graph) L D G l k f m.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ gmor_inj Kc L l /\
    is_pushout Graphs (Kc,L,D,G) (l,k) (f,m) ==>
    step_facts L Kc D G l k f m /\
    (!b1 b2. b1 IN L.V /\ b2 IN L.V /\ b1 <> b2 /\ m.fV b1 = m.fV b2 ==>
             ?a. a IN Kc.V /\ l.fV a = b1) /\
    (!b1 b2. b1 IN L.E /\ b2 IN L.E /\ b1 <> b2 /\ m.fE b1 = m.fE b2 ==>
             ?a. a IN Kc.E /\ l.fE a = b1)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_graph Kc /\ wf_graph L /\ wf_graph D /\ wf_graph G /\
   is_gmor Kc D k /\ is_gmor D G f /\ is_gmor L G m /\
   gmor_comp Kc f k = gmor_comp Kc m l` by
    fs[fagt_2_16_def, Graphs_def] >>
  qspecl_then [`Kc`,`L`,`D`,`G`,`l`,`k`,`f`,`m`] mp_tac fagt_3_18_aux_gpo >>
  simp[] >> strip_tac >>
  irule fagt_3_11_aux_core >> simp[] >> metis_tac[]
QED

(* aux for 3.11 *)
Theorem fagt_3_11_aux_restr:
  !Q (f : 'a -> 'b) x. x IN Q ==> restrict Q f x = f x
Proof
  rpt strip_tac >> REWRITE_TAC [restrict_def] >> BETA_TAC >>
  qpat_x_assum `x IN Q` (fn th => REWRITE_TAC [th, COND_CLAUSES])
QED

(* aux for 3.11: the context set is a pushout complement when identified items are glued *)
Theorem fagt_3_11_aux_spo:
  !(Kc : 'a set) L G (l : 'a -> 'a) (m : 'a -> 'a).
    (!a. a IN Kc ==> l a IN L) /\ (!b. b IN L ==> m b IN G) /\
    (!b. b NOTIN L ==> m b = ARB) /\
    (!a1 a2. a1 IN Kc /\ a2 IN Kc /\ l a1 = l a2 ==> a1 = a2) /\
    (!b1 b2. b1 IN L /\ b2 IN L /\ b1 <> b2 /\ m b1 = m b2 ==>
             ?a. a IN Kc /\ l a = b1) ==>
    spo Kc L {z | z IN G /\ (z NOTIN IMAGE m L \/ z IN IMAGE m (IMAGE l Kc))}
      l (restrict Kc (\a. m (l a))) G
      (restrict {z | z IN G /\ (z NOTIN IMAGE m L \/ z IN IMAGE m (IMAGE l Kc))}
         (\z. z)) m
Proof
  rpt strip_tac >>
  qabbrev_tac `Dc = {z | z IN G /\ (z NOTIN IMAGE m L \/ z IN IMAGE m (IMAGE l Kc))}` >>
  `!z. z IN Dc <=> z IN G /\ (z NOTIN IMAGE m L \/ z IN IMAGE m (IMAGE l Kc))` by
    simp[Abbr `Dc`] >>
  `!a. a IN Kc ==> m (l a) IN Dc` by
    (rpt strip_tac >> simp[] >> metis_tac[pred_setTheory.IN_IMAGE]) >>
  irule fagt_2_25_c2_aux_spo >>
  rpt conj_tac
  >- (rpt strip_tac >> res_tac)
  >- (rpt strip_tac >> metis_tac[])
  >- (rpt strip_tac >>
      `c = m b` by fs[restrict_def] >>
      `c IN IMAGE m (IMAGE l Kc)` by
        (`c IN G /\ (c NOTIN IMAGE m L \/ c IN IMAGE m (IMAGE l Kc))` by
           metis_tac[] >>
         `c IN IMAGE m L` by (REWRITE_TAC [pred_setTheory.IN_IMAGE] >> qexists_tac `b` >> conj_tac >> first_assum ACCEPT_TAC) >>
         metis_tac[]) >>
      `?a0. a0 IN Kc /\ m (l a0) = c` by
        (fs[pred_setTheory.IN_IMAGE] >> metis_tac[]) >>
      `?a. a IN Kc /\ l a = b` by
        (Cases_on `l a0 = b`
         >- (qexists_tac `a0` >> simp[])
         >- (`l a0 IN L` by res_tac >>
             `m (l a0) = m b` by metis_tac[] >>
             `m b = m (l a0)` by metis_tac[] >>
             first_x_assum (qspecl_then [`b`,`l a0`] mp_tac) >>
             impl_tac
             >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                 TRY (CCONTR_TAC >> fs[] >> NO_TAC)) >>
             strip_tac >> qexists_tac `a` >> simp[])) >>
      `restrict Kc (\a. m (l a)) a = c` by
        (`m (l a) = c` by metis_tac[] >>
         `a IN Kc` by first_assum ACCEPT_TAC >>
         REWRITE_TAC [restrict_def] >> BETA_TAC >>
         qpat_x_assum `a IN Kc` (fn th => REWRITE_TAC [th, COND_CLAUSES]) >>
         first_assum ACCEPT_TAC) >>
      CONV_TAC EXISTS_UNIQUE_CONV >>
      conj_tac
      >- (qexists_tac `a` >> metis_tac[])
      >- (rpt strip_tac >> metis_tac[]))
  >- (rpt strip_tac >>
      `restrict Dc (\z. z) c1 = c1` by
        (REWRITE_TAC [restrict_def] >> BETA_TAC >>
         qpat_x_assum `c1 IN Dc` (fn th => REWRITE_TAC [th, COND_CLAUSES])) >>
      `restrict Dc (\z. z) c2 = c2` by
        (REWRITE_TAC [restrict_def] >> BETA_TAC >>
         qpat_x_assum `c2 IN Dc` (fn th => REWRITE_TAC [th, COND_CLAUSES])) >>
      metis_tac[])
  >- (rpt strip_tac >> res_tac)
  >- (rpt strip_tac >> REWRITE_TAC [restrict_def] >> BETA_TAC >>
      qpat_x_assum `c NOTIN Dc` (fn th => REWRITE_TAC [th, COND_CLAUSES]))
  >- (rpt strip_tac >> `m (l a) IN Dc` by res_tac >>
      `restrict Kc (\a. m (l a)) a = m (l a)` by
        (qspecl_then [`Kc`,`\a. m (l a)`,`a`] mp_tac fagt_3_11_aux_restr >>
         impl_tac >- first_assum ACCEPT_TAC >> simp_tac std_ss []) >>
      `restrict Dc (\z. z) (m (l a)) = m (l a)` by
        (qspecl_then [`Dc`,`\z. z`,`m (l a)`] mp_tac fagt_3_11_aux_restr >>
         impl_tac >- first_assum ACCEPT_TAC >> simp_tac std_ss []) >>
      metis_tac[])
  >- (rpt strip_tac >> res_tac)
  >- (rpt strip_tac >>
      `restrict Kc (\a. m (l a)) a = m (l a)` by
        (qspecl_then [`Kc`,`\a. m (l a)`,`a`] mp_tac fagt_3_11_aux_restr >>
         impl_tac >- first_assum ACCEPT_TAC >> simp_tac std_ss []) >>
      `m (l a) IN Dc` by res_tac >> metis_tac[])
  >- (rpt strip_tac >> res_tac)
  >- (rpt strip_tac >>
      `restrict Dc (\z. z) c = c` by
        (qspecl_then [`Dc`,`\z. z`,`c`] mp_tac fagt_3_11_aux_restr >>
         impl_tac >- first_assum ACCEPT_TAC >> simp_tac std_ss []) >>
      `c IN G` by metis_tac[] >> metis_tac[])
  >- (rpt strip_tac >> Cases_on `z IN IMAGE m L`
      >- (fs[pred_setTheory.IN_IMAGE] >> metis_tac[])
      >- (disj2_tac >> qexists_tac `z` >>
          `z IN Dc` by (asm_rewrite_tac[]) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          qspecl_then [`Dc`,`\z. z`,`z`] mp_tac fagt_3_11_aux_restr >>
          impl_tac >- first_assum ACCEPT_TAC >> simp_tac std_ss []))
QED

(* aux for 3.11: the gluing condition yields the pushout of graphs *)
Theorem fagt_3_11_aux_gpo:
  !L Kc R l r (G : ('v,'e) graph) m.
    gluing_condition L Kc R l r G m ==>
    wf_graph (ctx_graph Kc L G l m) /\
    is_gmor Kc (ctx_graph Kc L G l m) (ctx_k Kc l m) /\
    gpo Kc L (ctx_graph Kc L G l m) l (ctx_k Kc l m) G (ctx_f Kc L G l m) m
Proof
  rpt strip_tac >>
  `wf_graph G /\ is_gmor L G m /\ is_gmor Kc L l /\ wf_graph L /\ wf_graph Kc /\
   gmor_inj Kc L l` by fs[fagt_3_9_def, fagt_3_1_def, fagt_2_4_inj_def] >>
  `wf_graph (ctx_graph Kc L G l m)` by metis_tac[fagt_3_11_aux_wf] >>
  `(!b1 b2. b1 IN L.V /\ b2 IN L.V /\ b1 <> b2 /\ m.fV b1 = m.fV b2 ==>
            ?a. a IN Kc.V /\ l.fV a = b1) /\
   (!b1 b2. b1 IN L.E /\ b2 IN L.E /\ b1 <> b2 /\ m.fE b1 = m.fE b2 ==>
            ?a. a IN Kc.E /\ l.fE a = b1)` by
    (qpat_x_assum `gluing_condition _ _ _ _ _ _ _` mp_tac >>
     simp[fagt_3_9_def, identification_points_def, gluing_points_def,
          SUBSET_DEF] >> metis_tac[]) >>
  `(!a. a IN Kc.V ==> l.fV a IN L.V) /\ (!a. a IN Kc.E ==> l.fE a IN L.E) /\
   (!b. b IN L.V ==> m.fV b IN G.V) /\ (!b. b IN L.E ==> m.fE b IN G.E) /\
   (!b. b NOTIN L.V ==> m.fV b = ARB) /\ (!b. b NOTIN L.E ==> m.fE b = ARB)` by
    fs[fagt_2_4_def] >>
  `(!a1 a2. a1 IN Kc.V /\ a2 IN Kc.V /\ l.fV a1 = l.fV a2 ==> a1 = a2) /\
   (!a1 a2. a1 IN Kc.E /\ a2 IN Kc.E /\ l.fE a1 = l.fE a2 ==> a1 = a2)` by
    fs[fagt_2_4_inj_def] >>
  `spo Kc.V L.V (ctx_graph Kc L G l m).V l.fV (ctx_k Kc l m).fV G.V
       (ctx_f Kc L G l m).fV m.fV /\
   spo Kc.E L.E (ctx_graph Kc L G l m).E l.fE (ctx_k Kc l m).fE G.E
       (ctx_f Kc L G l m).fE m.fE` by
    (simp_tac (srw_ss()) [ctx_k_def, ctx_f_def] >> REWRITE_TAC [ctx_graph_proj] >>
     conj_tac >> irule fagt_3_11_aux_spo >> asm_rewrite_tac[]) >>
  `is_gmor Kc (ctx_graph Kc L G l m) (ctx_k Kc l m)` by
    (REWRITE_TAC [fagt_2_4_def, ctx_graph_proj] >>
     simp_tac (srw_ss()) [ctx_k_def, restrict_def] >>
     `!e. e IN Kc.E ==> Kc.s e IN Kc.V /\ Kc.t e IN Kc.V` by
       (qpat_x_assum `wf_graph Kc` mp_tac >> simp[fagt_2_1_def]) >>
     `(!e. e IN Kc.E ==> l.fV (Kc.s e) = L.s (l.fE e) /\
                         l.fV (Kc.t e) = L.t (l.fE e)) /\
      (!e. e IN L.E ==> m.fV (L.s e) = G.s (m.fE e) /\
                        m.fV (L.t e) = G.t (m.fE e))` by
       (qpat_x_assum `is_gmor Kc L l` mp_tac >>
        qpat_x_assum `is_gmor L G m` mp_tac >>
        simp_tac std_ss [fagt_2_4_def]) >>
     rpt strip_tac >> simp[] >> metis_tac[]) >>
  `is_gmor (ctx_graph Kc L G l m) G (ctx_f Kc L G l m)` by
    (REWRITE_TAC [fagt_2_4_def, ctx_graph_proj] >>
     simp_tac (srw_ss()) [ctx_f_def, restrict_def] >>
     qpat_x_assum `wf_graph (ctx_graph _ _ _ _ _)` mp_tac >>
     REWRITE_TAC [fagt_2_1_def, ctx_graph_proj] >>
     simp_tac (srw_ss()) [] >> rpt strip_tac >> rpt IF_CASES_TAC >>
     TRY (metis_tac[]) >> fs[]) >>
  asm_rewrite_tac[gpo_def]
QED

(* aux for 3.11: the gluing condition yields the pushout in Graphs *)
Theorem fagt_3_11_aux_bwd:
  !L Kc R l r (G : ('v,'e) graph) m.
    gluing_condition L Kc R l r G m ==>
    is_pushout Graphs (Kc,L,ctx_graph Kc L G l m,G)
      (l,ctx_k Kc l m) (ctx_f Kc L G l m,m)
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac fagt_3_11_aux_gpo >>
  `wf_graph L /\ wf_graph Kc /\ is_gmor Kc L l` by
    fs[fagt_3_9_def, fagt_3_1_def, fagt_2_4_inj_def] >>
  irule fagt_2_17_aux_graphs >> asm_rewrite_tac[]
QED

(* aux for 3.11: the step facts and the identification property give the gluing condition *)
Theorem fagt_3_11_aux_glue:
  !(L : ('v,'e) graph) Kc D G l k f m.
    step_facts L Kc D G l k f m /\
    (!b1 b2. b1 IN L.V /\ b2 IN L.V /\ b1 <> b2 /\ m.fV b1 = m.fV b2 ==>
             ?a. a IN Kc.V /\ l.fV a = b1) /\
    (!b1 b2. b1 IN L.E /\ b2 IN L.E /\ b1 <> b2 /\ m.fE b1 = m.fE b2 ==>
             ?a. a IN Kc.E /\ l.fE a = b1) ==>
    (FST (identification_points L m) UNION dangling_points L G m)
      SUBSET FST (gluing_points Kc l) /\
    SND (identification_points L m) SUBSET SND (gluing_points Kc l)
Proof
  rpt gen_tac >> REWRITE_TAC [step_facts_def] >> strip_tac >>
  `!e. e IN D.E ==> D.s e IN D.V /\ D.t e IN D.V` by fs[fagt_2_1_def] >>
  `!e. e IN D.E ==> f.fV (D.s e) = G.s (f.fE e) /\
                    f.fV (D.t e) = G.t (f.fE e)` by fs[fagt_2_4_def] >>
  simp[identification_points_def, dangling_points_def, gluing_points_def,
       SUBSET_DEF] >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 3.11: an item of one complement has a partner in the other *)
Theorem fagt_3_11_aux_partner:
  !(K : 'a set) L D D' G (l : 'a -> 'a) (m : 'a -> 'a) (k : 'a -> 'a)
   (f : 'a -> 'a) (k' : 'a -> 'a) (f' : 'a -> 'a).
    (!z. z IN G ==> (?b. b IN L /\ m b = z) \/ (?c. c IN D' /\ f' c = z)) /\
    (!b c. b IN L /\ c IN D /\ m b = f c ==> ?a. a IN K /\ l a = b /\ k a = c) /\
    (!a. a IN K ==> f' (k' a) = m (l a)) /\
    (!a. a IN K ==> k' a IN D') /\
    (!c. c IN D ==> f c IN G) ==>
    !c. c IN D ==> ?c'. c' IN D' /\ f' c' = f c
Proof
  rpt strip_tac >>
  `f c IN G` by (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!z. z IN G ==> _` (qspec_then `f c` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac
  >- (qpat_x_assum `!b c. _` (qspecl_then [`b`,`c`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> qexists_tac `k' a` >> metis_tac[])
  >- (qexists_tac `c'` >> conj_tac >> first_assum ACCEPT_TAC)
QED

(* aux for 3.11 *)
Theorem fagt_3_11_aux_choice:
  !(D : 'a set) (D' : 'a set) (f : 'a -> 'a) (f' : 'a -> 'a).
    (!c. c IN D ==> ?c'. c' IN D' /\ f' c' = f c) ==>
    ?i. !c. c IN D ==> i c IN D' /\ f' (i c) = f c
Proof
  rpt strip_tac >> qexists_tac `\c. @c'. c' IN D' /\ f' c' = f c` >>
  gen_tac >> strip_tac >> BETA_TAC >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for 3.11: the chosen map is a bijection commuting with the two maps from the interface *)
Theorem fagt_3_11_aux_bij:
  !(A : 'a set) (D : 'a set) (D' : 'a set) (l : 'a -> 'a) (m : 'a -> 'a)
   (k : 'a -> 'a) (f : 'a -> 'a) (k' : 'a -> 'a) (f' : 'a -> 'a) iv.
    (!x. x IN D ==> iv x IN D' /\ f' (iv x) = f x) /\
    (!c1 c2. c1 IN D /\ c2 IN D /\ f c1 = f c2 ==> c1 = c2) /\
    (!c1 c2. c1 IN D' /\ c2 IN D' /\ f' c1 = f' c2 ==> c1 = c2) /\
    (!c. c IN D' ==> ?c'. c' IN D /\ f c' = f' c) /\
    (!a. a IN A ==> k a IN D) /\ (!a. a IN A ==> k' a IN D') /\
    (!a. a IN A ==> f (k a) = m (l a)) /\
    (!a. a IN A ==> f' (k' a) = m (l a)) /\
    (!a. a NOTIN A ==> k' a = ARB) ==>
    (!v1 v2. v1 IN D /\ v2 IN D /\ restrict D iv v1 = restrict D iv v2 ==>
             v1 = v2) /\
    (!v2. v2 IN D' ==> ?v1. v1 IN D /\ restrict D iv v1 = v2) /\
    restrict A (\a. restrict D iv (k a)) = k'
Proof
  rpt gen_tac >> strip_tac >>
  `!x. x IN D ==> restrict D iv x = iv x` by
    metis_tac[fagt_3_11_aux_restr] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `iv v1 = iv v2` by metis_tac[] >>
      `f v1 = f v2` by metis_tac[] >>
      metis_tac[])
  >- (rpt strip_tac >>
      `?c. c IN D /\ f c = f' v2` by metis_tac[] >>
      qexists_tac `c` >>
      `iv c IN D' /\ f' (iv c) = f c` by metis_tac[] >>
      metis_tac[])
  >- (REWRITE_TAC [FUN_EQ_THM] >> gen_tac >> Cases_on `x IN A`
      >- (`restrict A (\a. restrict D iv (k a)) x = restrict D iv (k x)` by
            (qspecl_then [`A`,`\a. restrict D iv (k a)`,`x`] mp_tac
               fagt_3_11_aux_restr >> asm_simp_tac std_ss []) >>
          `k x IN D /\ k' x IN D'` by metis_tac[] >>
          `iv (k x) IN D' /\ f' (iv (k x)) = f (k x)` by metis_tac[] >>
          `f' (iv (k x)) = f' (k' x)` by metis_tac[] >>
          `iv (k x) = k' x` by metis_tac[] >>
          metis_tac[])
      >- (`k' x = ARB` by metis_tac[] >>
          asm_simp_tac std_ss [restrict_def]))
QED

(* aux for 3.11: two pushout complements along an injection are isomorphic *)
Theorem fagt_3_11_aux_uniq:
  !(L : ('v,'e) graph) Kc D G l k f m D' k' f'.
    step_facts L Kc D G l k f m /\ step_facts L Kc D' G l k' f' m ==>
    ?i. gmor_iso D D' i /\ gmor_comp Kc i k = k' /\ gmor_comp D f' i = f
Proof
  rpt gen_tac >> REWRITE_TAC [step_facts_def] >> strip_tac >>
  `(!a. a IN Kc.V ==> f.fV (k.fV a) = m.fV (l.fV a)) /\
   (!a. a IN Kc.E ==> f.fE (k.fE a) = m.fE (l.fE a)) /\
   (!a. a IN Kc.V ==> f'.fV (k'.fV a) = m.fV (l.fV a)) /\
   (!a. a IN Kc.E ==> f'.fE (k'.fE a) = m.fE (l.fE a))`
    by metis_tac[fagt_3_18_aux_compeq] >>
  `(!c. c IN D.V ==> f.fV c IN G.V) /\ (!c. c IN D.E ==> f.fE c IN G.E) /\
   (!c. c IN D'.V ==> f'.fV c IN G.V) /\ (!c. c IN D'.E ==> f'.fE c IN G.E) /\
   (!a. a IN Kc.V ==> k.fV a IN D.V) /\ (!a. a IN Kc.E ==> k.fE a IN D.E) /\
   (!a. a IN Kc.V ==> k'.fV a IN D'.V) /\ (!a. a IN Kc.E ==> k'.fE a IN D'.E) /\
   (!a. a NOTIN Kc.V ==> k'.fV a = ARB) /\ (!a. a NOTIN Kc.E ==> k'.fE a = ARB)`
    by (rpt (qpat_x_assum `is_gmor _ _ _` mp_tac) >>
     simp_tac std_ss [fagt_2_4_def]) >>
  `!c. c IN D.V ==> ?c'. c' IN D'.V /\ f'.fV c' = f.fV c` by
    (qspecl_then [`Kc.V`,`L.V`,`D.V`,`D'.V`,`G.V`,`l.fV`,`m.fV`,`k.fV`,`f.fV`,`k'.fV`,`f'.fV`]
       mp_tac fagt_3_11_aux_partner >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `!c. c IN D.E ==> ?c'. c' IN D'.E /\ f'.fE c' = f.fE c` by
    (qspecl_then [`Kc.E`,`L.E`,`D.E`,`D'.E`,`G.E`,`l.fE`,`m.fE`,`k.fE`,`f.fE`,`k'.fE`,`f'.fE`]
       mp_tac fagt_3_11_aux_partner >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `!c. c IN D'.V ==> ?c'. c' IN D.V /\ f.fV c' = f'.fV c` by
    (qspecl_then [`Kc.V`,`L.V`,`D'.V`,`D.V`,`G.V`,`l.fV`,`m.fV`,`k'.fV`,`f'.fV`,`k.fV`,`f.fV`]
       mp_tac fagt_3_11_aux_partner >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `!c. c IN D'.E ==> ?c'. c' IN D.E /\ f.fE c' = f'.fE c` by
    (qspecl_then [`Kc.E`,`L.E`,`D'.E`,`D.E`,`G.E`,`l.fE`,`m.fE`,`k'.fE`,`f'.fE`,`k.fE`,`f.fE`]
       mp_tac fagt_3_11_aux_partner >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `?iv. !x. x IN D.V ==> iv x IN D'.V /\ f'.fV (iv x) = f.fV x` by
    (irule fagt_3_11_aux_choice >> first_assum ACCEPT_TAC) >>
  `?ie. !x. x IN D.E ==> ie x IN D'.E /\ f'.fE (ie x) = f.fE x` by
    (irule fagt_3_11_aux_choice >> first_assum ACCEPT_TAC) >>
  qspecl_then [`D`,`D'`,`G`,`f'`,`f`,`iv`,`ie`] mp_tac fagt_3_18_aux_lift >>
  impl_tac >- (asm_rewrite_tac[]) >>
  strip_tac >>
  qexists_tac `<| fV := restrict D.V iv ; fE := restrict D.E ie |>` >>
  qspecl_then [`Kc.V`,`D.V`,`D'.V`,`l.fV`,`m.fV`,`k.fV`,`f.fV`,`k'.fV`,`f'.fV`,`iv`]
    mp_tac fagt_3_11_aux_bij >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qspecl_then [`Kc.E`,`D.E`,`D'.E`,`l.fE`,`m.fE`,`k.fE`,`f.fE`,`k'.fE`,`f'.fE`,`ie`]
    mp_tac fagt_3_11_aux_bij >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  asm_rewrite_tac[fagt_2_4_iso_def, fagt_2_4_inj_def, fagt_2_4_surj_def,
                  gmor_comp_def, gmor_component_equality] >>
  simp_tac (srw_ss()) [] >> asm_rewrite_tac[]
QED

(* aux for 3.11: the gluing condition yields the pushout in GraphsTG *)
Theorem fagt_3_11_aux_tbwd:
  !TG L tL Kc tK R tR l r (G : ('v,'e) graph) tG m.
    wf_graph TG /\ wf_graph G /\
    tgluing_condition TG L tL Kc tK R tR l r G tG m ==>
    is_pushout (GraphsTG TG)
      ((Kc,tK),(L,tL),
       (ctx_graph Kc L G l m,
        gmor_comp (ctx_graph Kc L G l m) tG (ctx_f Kc L G l m)),(G,tG))
      (l,ctx_k Kc l m) (ctx_f Kc L G l m,m)
Proof
  rpt strip_tac >>
  `gluing_condition L Kc R l r G m /\ is_typed_gmor TG Kc tK L tL l /\
   is_typed_gmor TG L tL G tG m /\ is_typed_graph TG G tG /\
   is_typed_graph TG Kc tK /\ is_typed_graph TG L tL /\
   wf_graph L /\ wf_graph Kc /\ is_gmor Kc L l /\ is_gmor L G m` by
    fs[tgluing_condition_def, fagt_3_9_def, is_tprod_def, fagt_3_1_def,
       fagt_2_6_mor_def] >>
  drule_then strip_assume_tac fagt_3_11_aux_gpo >>
  qabbrev_tac `Dc = ctx_graph Kc L G l m` >>
  qabbrev_tac `kc = ctx_k Kc l m` >>
  qabbrev_tac `fc = ctx_f Kc L G l m` >>
  qabbrev_tac `tD = gmor_comp Dc tG fc` >>
  `is_gmor Dc G fc /\ is_gmor G TG tG` by fs[gpo_def, fagt_2_6_def] >>
  `is_gmor Dc TG tD` by
    (qunabbrev_tac `tD` >> REWRITE_TAC [gmor_comp_def] >>
     irule fagt_2_5 >> metis_tac[]) >>
  `(!c. c IN Dc.V ==> tD.fV c = tG.fV (fc.fV c)) /\
   (!c. c IN Dc.E ==> tD.fE c = tG.fE (fc.fE c))` by
    simp[Abbr `tD`, gmor_comp_def, restrict_def] >>
  `(!a. a IN Kc.V ==> fc.fV (kc.fV a) = m.fV (l.fV a)) /\
   (!a. a IN Kc.E ==> fc.fE (kc.fE a) = m.fE (l.fE a))` by
    (fs[gpo_def, fagt_2_4_def] >> metis_tac[spo_comm]) >>
  `(!a. a IN Kc.V ==> kc.fV a IN Dc.V /\ l.fV a IN L.V) /\
   (!a. a IN Kc.E ==> kc.fE a IN Dc.E /\ l.fE a IN L.E)` by
    (rpt (qpat_x_assum `is_gmor _ _ _` mp_tac) >>
     simp_tac std_ss [fagt_2_4_def]) >>
  `(!a. a IN Kc.V ==> tL.fV (l.fV a) = tK.fV a) /\
   (!a. a IN Kc.E ==> tL.fE (l.fE a) = tK.fE a) /\
   (!b. b IN L.V ==> tG.fV (m.fV b) = tL.fV b) /\
   (!b. b IN L.E ==> tG.fE (m.fE b) = tL.fE b)` by fs[fagt_2_6_mor_def] >>
  `is_typed_gmor TG Kc tK Dc tD kc` by
    (asm_rewrite_tac[fagt_2_6_mor_def, fagt_2_6_def] >> metis_tac[]) >>
  `gcompat Kc l kc tL tD` by (REWRITE_TAC [gcompat_def] >> metis_tac[]) >>
  `is_gmor L TG tL` by fs[fagt_2_6_def] >>
  `gmed L Dc G fc m tD tL = tG` by
    (irule fagt_2_17_aux_guniq >>
     qexistsl_tac [`Kc`,`L`,`Dc`,`G`,`TG`,`l`,`fc`,`kc`,`m`] >>
     `is_gmor G TG (gmed L Dc G fc m tD tL)` by
       (irule fagt_2_17_aux_gmed_mor >> asm_rewrite_tac[] >>
        qexistsl_tac [`Kc`,`l`,`kc`] >> asm_rewrite_tac[]) >>
     drule_all_then strip_assume_tac gmed_gens >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  pop_assum (SUBST1_TAC o SYM) >>
  irule fagt_2_17_aux_tgpo >> asm_rewrite_tac[]
QED

(* without INFINITE the hypothesised parts are false: fagt_3_11_aux_cex_ident, _uniq, _tident, _tuniq in graph3_11cex *)
(* Fact 3.11 p45 l37 | deps: Def 3.1, Def 3.9, Def 2.4, Def 2.6, Def 2.16, Fact 2.17, Fact 3.18 | proof: own *)
Theorem fagt_3_11:
  (!L K R l r (G : ('v,'e) graph) m.
     is_prod L K R l r /\ wf_graph G /\ is_gmor L G m ==>
     gluing_condition L K R l r G m ==>
     ?D k f. is_pushout Graphs (K,L,D,G) (l,k) (f,m)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   (!L K R l r (G : ('v,'e) graph) m.
      is_prod L K R l r /\ wf_graph G /\ is_gmor L G m ==>
      (?D k f. is_pushout Graphs (K,L,D,G) (l,k) (f,m)) ==>
      gluing_condition L K R l r G m) /\
   (!L K R l r (G : ('v,'e) graph) m D k f D' k' f'.
      is_prod L K R l r /\ wf_graph G /\ is_gmor L G m /\
      is_pushout Graphs (K,L,D,G) (l,k) (f,m) /\
      is_pushout Graphs (K,L,D',G) (l,k') (f',m) ==>
      ?i. gmor_iso D D' i /\ gmor_comp K i k = k' /\
          gmor_comp D f' i = f)) /\
  (!TG L tL K tK R tR l r (G : ('v,'e) graph) tG m.
     wf_graph TG /\ is_tprod TG L tL K tK R tR l r /\
     is_typed_graph TG G tG /\ wf_graph G /\
     is_typed_gmor TG L tL G tG m ==>
     tgluing_condition TG L tL K tK R tR l r G tG m ==>
     ?D tD k f. is_pushout (GraphsTG TG)
                  ((K,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   (!TG L tL K tK R tR l r (G : ('v,'e) graph) tG m.
      wf_graph TG /\ is_tprod TG L tL K tK R tR l r /\
      is_typed_graph TG G tG /\ wf_graph G /\
      is_typed_gmor TG L tL G tG m ==>
      (?D tD k f. is_pushout (GraphsTG TG)
                    ((K,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m)) ==>
      tgluing_condition TG L tL K tK R tR l r G tG m) /\
   (!TG L tL K tK R tR l r (G : ('v,'e) graph) tG m D tD k f D' tD' k' f'.
      wf_graph TG /\ is_tprod TG L tL K tK R tR l r /\
      is_typed_graph TG G tG /\ wf_graph G /\
      is_typed_gmor TG L tL G tG m /\
      is_pushout (GraphsTG TG) ((K,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m) /\
      is_pushout (GraphsTG TG) ((K,tK),(L,tL),(D',tD'),(G,tG)) (l,k') (f',m) ==>
      ?i. is_typed_gmor TG D tD D' tD' i /\ gmor_iso D D' i /\
          gmor_comp K i k = k' /\ gmor_comp D f' i = f))
Proof
  rpt conj_tac
  >- (rpt strip_tac >> metis_tac[fagt_3_11_aux_bwd])
  >- (strip_tac >> conj_tac >> rpt gen_tac >> strip_tac
      >- (strip_tac >>
          `gmor_inj K' L l` by fs[fagt_3_1_def] >>
          qspecl_then [`K'`,`L`,`D`,`G`,`l`,`k`,`f`,`m`] mp_tac
            fagt_3_11_aux_fwd >>
          impl_tac >- asm_rewrite_tac[] >> strip_tac >>
          asm_rewrite_tac[fagt_3_9_def] >>
          irule fagt_3_11_aux_glue >> metis_tac[])
      >- (`gmor_inj K' L l` by fs[fagt_3_1_def] >>
          irule fagt_3_11_aux_uniq >> metis_tac[fagt_3_11_aux_fwd]))
  >- (rpt strip_tac >> metis_tac[fagt_3_11_aux_tbwd])
  >- (strip_tac >> conj_tac >> rpt gen_tac >> strip_tac
      >- (strip_tac >>
          `gmor_inj K' L l` by fs[is_tprod_def] >>
          qspecl_then [`TG`,`K'`,`tK`,`L`,`tL`,`D`,`tD`,`G`,`tG`,`l`,`k`,`f`,`m`]
            mp_tac fagt_3_18_aux_tgpo >>
          impl_tac >- asm_rewrite_tac[] >> strip_tac >>
          `is_gmor K' D k /\ is_gmor D G f /\ is_gmor L G m` by
            fs[fagt_2_6_mor_def] >>
          qspecl_then [`K'`,`L`,`D`,`G`,`l`,`k`,`f`,`m`,`D0`,`f0`,`m0`,`d`]
            mp_tac fagt_3_11_aux_core >>
          impl_tac >- asm_rewrite_tac[] >> strip_tac >>
          asm_rewrite_tac[tgluing_condition_def] >>
          irule fagt_3_11_aux_glue >> metis_tac[])
      >- (`gmor_inj K' L l` by fs[is_tprod_def] >>
      qspecl_then [`TG`,`K'`,`tK`,`L`,`tL`,`D`,`tD`,`G`,`tG`,`l`,`k`,`f`,`m`]
        mp_tac fagt_3_18_aux_tgpo >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      qspecl_then [`TG`,`K'`,`tK`,`L`,`tL`,`D'`,`tD'`,`G`,`tG`,`l`,`k'`,`f'`,`m`]
        mp_tac fagt_3_18_aux_tgpo >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      `is_gmor K' D k /\ is_gmor D G f /\ is_gmor L G m /\
       is_gmor K' D' k' /\ is_gmor D' G f'` by fs[fagt_2_6_mor_def] >>
      `step_facts L K' D G l k f m` by
        (irule fagt_3_18_aux_transfer >> asm_rewrite_tac[] >> metis_tac[]) >>
      `step_facts L K' D' G l k' f' m` by
        (irule fagt_3_18_aux_transfer >> asm_rewrite_tac[] >> metis_tac[]) >>
      qspecl_then [`L`,`K'`,`D`,`G`,`l`,`k`,`f`,`m`,`D'`,`k'`,`f'`] mp_tac
        fagt_3_11_aux_uniq >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      qexists_tac `i` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      `is_gmor D D' i` by
        (qpat_x_assum `gmor_iso D D' i` mp_tac >>
         simp_tac std_ss [fagt_2_4_iso_def, fagt_2_4_inj_def]) >>
      metis_tac[fagt_3_18_aux_ty]))
QED
