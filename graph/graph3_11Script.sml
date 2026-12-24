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

(* aux for 3.11: the gluing condition yields the pushout in Graphs *)
Theorem fagt_3_11_aux_bwd:
  !L Kc R l r (G : ('v,'e) graph) m.
    gluing_condition L Kc R l r G m ==>
    is_pushout Graphs (Kc,L,ctx_graph Kc L G l m,G)
      (l,ctx_k Kc l m) (ctx_f Kc L G l m,m)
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
     fs[fagt_2_4_def, fagt_2_1_def] >> rw[] >> metis_tac[]) >>
  `is_gmor (ctx_graph Kc L G l m) G (ctx_f Kc L G l m)` by
    (REWRITE_TAC [fagt_2_4_def, ctx_graph_proj] >>
     simp_tac (srw_ss()) [ctx_f_def, restrict_def] >>
     qpat_x_assum `wf_graph (ctx_graph _ _ _ _ _)` mp_tac >>
     REWRITE_TAC [fagt_2_1_def, ctx_graph_proj] >>
     simp_tac (srw_ss()) [] >> rpt strip_tac >> rpt IF_CASES_TAC >>
     TRY (metis_tac[]) >> fs[]) >>
  irule fagt_2_17_aux_graphs >> simp[gpo_def]
QED

(* Fact 3.11 p45 l37 | deps: Def 3.1, Def 3.2, Def 3.7, Def 3.9, Def 3.12-u1, Def 2.16, Fact 2.17, Thm 4.26, Fact 4.16 | proof: book *)
Theorem fagt_3_11:
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   (!L K R l r (G : ('v,'e) graph) m.
      is_prod L K R l r /\ wf_graph G /\ is_gmor L G m ==>
      ((?D k f. is_pushout Graphs (K,L,D,G) (l,k) (f,m)) <=>
       gluing_condition L K R l r G m)) /\
   (!L K R l r (G : ('v,'e) graph) m D k f D' k' f'.
      is_prod L K R l r /\ wf_graph G /\ is_gmor L G m /\
      is_pushout Graphs (K,L,D,G) (l,k) (f,m) /\
      is_pushout Graphs (K,L,D',G) (l,k') (f',m) ==>
      ?i. gmor_iso D D' i /\ gmor_comp K i k = k' /\
          gmor_comp D f' i = f)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   (!TG L tL K tK R tR l r (G : ('v,'e) graph) tG m.
      wf_graph TG /\ is_tprod TG L tL K tK R tR l r /\
      is_typed_graph TG G tG /\ wf_graph G /\
      is_typed_gmor TG L tL G tG m ==>
      ((?D tD k f. is_pushout (GraphsTG TG)
                     ((K,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m)) <=>
       tgluing_condition TG L tL K tK R tR l r G tG m)) /\
   (!TG L tL K tK R tR l r (G : ('v,'e) graph) tG m D tD k f D' tD' k' f'.
      wf_graph TG /\ is_tprod TG L tL K tK R tR l r /\
      is_typed_graph TG G tG /\ wf_graph G /\
      is_typed_gmor TG L tL G tG m /\
      is_pushout (GraphsTG TG) ((K,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m) /\
      is_pushout (GraphsTG TG) ((K,tK),(L,tL),(D',tD'),(G,tG)) (l,k') (f',m) ==>
      ?i. is_typed_gmor TG D tD D' tD' i /\ gmor_iso D D' i /\
          gmor_comp K i k = k' /\ gmor_comp D f' i = f))
Proof
  cheat
QED
