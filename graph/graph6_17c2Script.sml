Theory graph6_17c2

Ancestors graph6_17c1 agraph11_17 agraph11_11 hlr6_1 graph3_18 graph2_3 graph2_2 graph2_1 pred_set

(* aux for 6.17-c2: nodes {b,d} = {1,3} with edge set E (E = {} for B, E = {4} for C) *)
Definition g617_bd_def:
  g617_bd (E : num set) =
    <| V := {1n; 3n}; E := E;
       s := (\e. if e = 3 then 2 else if e = 4 then 1 else 0);
       t := (\e. if e = 3 then 0 else if e = 4 then 3 else 1) |>
End

(* aux for 6.17-c2: (B,K,C,D') is a pushout of the inclusions in Graphs *)
Theorem fagt_6_17_c2_aux_po_d:
  gpo (g617_bd {}) (g617_graph {1}) (g617_bd {4})
      (g617_incl (g617_bd {})) (g617_incl (g617_bd {}))
      (g617_graph {1;4})
      (g617_incl (g617_bd {4})) (g617_incl (g617_graph {1}))
Proof
  rw[gpo_def, fagt_2_4_def, fagt_2_1_def, g617_graph_def, g617_bd_def, g617_incl_def] >>
  TRY (rw[] >> NO_TAC) >>
  irule fagt_2_25_c2_aux_spo >>
  rw[g617_graph_def, g617_bd_def, g617_incl_def] >> rw[] >> fs[] >> metis_tac[]
QED

(* aux for 6.17-c2: (B,H,C,H') is a pushout of the inclusions in Graphs *)
Theorem fagt_6_17_c2_aux_po_k:
  gpo (g617_bd {}) (g617_graph {1;3}) (g617_bd {4})
      (g617_incl (g617_bd {})) (g617_incl (g617_bd {}))
      (g617_graph {1;3;4})
      (g617_incl (g617_bd {4})) (g617_incl (g617_graph {1;3}))
Proof
  rw[gpo_def, fagt_2_4_def, fagt_2_1_def, g617_graph_def, g617_bd_def, g617_incl_def] >>
  TRY (rw[] >> NO_TAC) >>
  irule fagt_2_25_c2_aux_spo >>
  rw[g617_graph_def, g617_bd_def, g617_incl_def] >> rw[] >> fs[] >> metis_tac[]
QED

(* aux for 6.17-c2: elementary facts of a pushout over d along an injective morphism *)
Theorem fagt_6_17_c2_aux_1:
  !EK D E m v n.
    4 NOTIN EK /\
    is_pushout Graphs (D, g617_graph EK, E, g617_graph (4 INSERT EK))
      (m,v) (n, g617_incl (g617_graph EK)) /\
    gmor_inj D (g617_graph EK) m ==>
    wf_graph D /\ wf_graph E /\ is_gmor D (g617_graph EK) m /\ is_gmor D E v /\
    is_gmor E (g617_graph (4 INSERT EK)) n /\
    (!a. a IN D.V ==> n.fV (v.fV a) = m.fV a) /\
    (!a. a IN D.E ==> n.fE (v.fE a) = m.fE a) /\
    (!a1 a2. a1 IN D.V /\ a2 IN D.V /\ m.fV a1 = m.fV a2 ==> a1 = a2) /\
    (!a1 a2. a1 IN D.E /\ a2 IN D.E /\ m.fE a1 = m.fE a2 ==> a1 = a2) /\
    (!c1 c2. c1 IN E.V /\ c2 IN E.V /\ n.fV c1 = n.fV c2 ==> c1 = c2) /\
    (!c1 c2. c1 IN E.E /\ c2 IN E.E /\ n.fE c1 = n.fE c2 ==> c1 = c2) /\
    (!c. c IN E.V ==> ?a. a IN D.V /\ m.fV a = n.fV c /\ v.fV a = c) /\
    (!c. c IN E.E /\ n.fE c <> 4 ==>
         ?a. a IN D.E /\ m.fE a = n.fE c /\ v.fE a = c) /\
    (?x. x IN E.E /\ n.fE x = 4)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`D`,`g617_graph EK`,`E`,`g617_graph (4 INSERT EK)`,`m`,`v`,`n`,
               `g617_incl (g617_graph EK)`] mp_tac fagt_3_18_aux_gpo >>
  impl_tac >- simp[] >> strip_tac >>
  `wf_graph D /\ wf_graph (g617_graph EK) /\ wf_graph E /\
   wf_graph (g617_graph (4 INSERT EK)) /\ is_gmor D E v /\
   is_gmor E (g617_graph (4 INSERT EK)) n /\
   is_gmor (g617_graph EK) (g617_graph (4 INSERT EK)) (g617_incl (g617_graph EK)) /\
   gmor_comp D n v = gmor_comp D (g617_incl (g617_graph EK)) m` by
    fs[fagt_2_16_def, Graphs_def] >>
  qspecl_then [`D`,`g617_graph EK`,`E`,`g617_graph (4 INSERT EK)`,`m`,`v`,`n`,
               `g617_incl (g617_graph EK)`,`D0`,`f0`,`m0`,`d`]
    mp_tac fagt_3_18_aux_transfer >>
  impl_tac >- asm_rewrite_tac[] >>
  rewrite_tac[step_facts_def] >> strip_tac >>
  `is_gmor D (g617_graph EK) m /\
   (!a1 a2. a1 IN D.V /\ a2 IN D.V /\ m.fV a1 = m.fV a2 ==> a1 = a2) /\
   (!a1 a2. a1 IN D.E /\ a2 IN D.E /\ m.fE a1 = m.fE a2 ==> a1 = a2)` by
    (qpat_x_assum `gmor_inj _ _ _` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def] >> strip_tac >> asm_rewrite_tac[]) >>
  `(!b. b IN (g617_graph EK).V ==> (g617_incl (g617_graph EK)).fV b = b) /\
   (!b. b IN (g617_graph EK).E ==> (g617_incl (g617_graph EK)).fE b = b)` by
    (rpt (pop_assum kall_tac) >> simp[g617_incl_def]) >>
  `(!a. a IN D.V ==> m.fV a IN (g617_graph EK).V) /\
   (!a. a IN D.E ==> m.fE a IN (g617_graph EK).E) /\
   (!c. c IN E.V ==> n.fV c IN (g617_graph EK).V) /\
   (!c. c IN E.E ==> n.fE c IN 4 INSERT EK)` by
    (qpat_x_assum `is_gmor D (g617_graph EK) m` mp_tac >>
     qpat_x_assum `is_gmor E _ n` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[fagt_2_4_def, g617_graph_def]) >>
  `(!a. a IN D.V ==> n.fV (v.fV a) = m.fV a) /\
   (!a. a IN D.E ==> n.fE (v.fE a) = m.fE a)` by
    (qpat_x_assum `gmor_comp D n v = _` mp_tac >>
     qpat_x_assum `!b. b IN (g617_graph EK).V ==> _` mp_tac >>
     qpat_x_assum `!b. b IN (g617_graph EK).E ==> _` mp_tac >>
     qpat_x_assum `!a. a IN D.V ==> m.fV a IN _` mp_tac >>
     qpat_x_assum `!a. a IN D.E ==> m.fE a IN _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[gmor_comp_def, restrict_def, FUN_EQ_THM] >> metis_tac[]) >>
  `(g617_graph EK).E = EK /\ (g617_graph (4 INSERT EK)).E = 4 INSERT EK` by
    (rpt (pop_assum kall_tac) >> simp[g617_graph_def]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac[]
  >- (rpt strip_tac >>
      `n.fE c IN EK` by metis_tac[IN_INSERT] >> metis_tac[])
  >- (qpat_x_assum `!z. z IN (g617_graph (4 INSERT EK)).E ==> _`
        (qspec_then `4` mp_tac) >>
      asm_rewrite_tac[IN_INSERT] >> metis_tac[])
QED

(* aux for 6.17-c2: the mediating morphisms out of the boundary and the context *)
Theorem fagt_6_17_c2_aux_2:
  !EK D E m v n.
    4 NOTIN EK /\
    is_pushout Graphs (D, g617_graph EK, E, g617_graph (4 INSERT EK))
      (m,v) (n, g617_incl (g617_graph EK)) /\
    gmor_inj D (g617_graph EK) m ==>
    ?bs cs.
      is_gmor (g617_bd {}) D bs /\ is_gmor (g617_bd {4}) E cs /\
      gmor_inj (g617_bd {}) D bs /\ gmor_inj (g617_bd {4}) E cs /\
      gmor_comp (g617_bd {}) m bs = g617_incl (g617_bd {}) /\
      gmor_comp (g617_bd {4}) n cs = g617_incl (g617_bd {4}) /\
      is_pushout Graphs (g617_bd {}, D, g617_bd {4}, E)
        (bs, g617_incl (g617_bd {})) (cs, v) /\
      (!bs'. is_gmor (g617_bd {}) D bs' /\
             gmor_comp (g617_bd {}) m bs' = g617_incl (g617_bd {}) ==> bs' = bs) /\
      (!cs'. is_gmor (g617_bd {4}) E cs' /\
             gmor_comp (g617_bd {4}) n cs' = g617_incl (g617_bd {4}) ==> cs' = cs)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_6_17_c2_aux_1 >> strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` kall_tac >>
  qpat_x_assum `gmor_inj _ _ _` kall_tac >>
  `n.fV (E.s x) = 1 /\ n.fV (E.t x) = 3 /\ E.s x IN E.V /\ E.t x IN E.V` by
    (qpat_x_assum `is_gmor E _ n` mp_tac >>
     qpat_x_assum `wf_graph E` mp_tac >>
     qpat_x_assum `x IN E.E` mp_tac >>
     qpat_x_assum `n.fE x = 4` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[fagt_2_4_def, fagt_2_1_def, g617_graph_def]) >>
  `?a1. a1 IN D.V /\ m.fV a1 = 1 /\ v.fV a1 = E.s x` by metis_tac[] >>
  `?a3. a3 IN D.V /\ m.fV a3 = 3 /\ v.fV a3 = E.t x` by metis_tac[] >>
  `a1 <> a3 /\ E.s x <> E.t x` by
    (conj_tac >> strip_tac >> `(1:num) = 3` by metis_tac[] >>
     pop_assum mp_tac >> rpt (pop_assum kall_tac) >> simp[]) >>
  `!a. a IN D.E ==> m.fE a <> 4 /\ v.fE a <> x` by
    (`!a. a IN D.E ==> m.fE a IN EK` by
       (qpat_x_assum `is_gmor D (g617_graph EK) m` mp_tac >>
        rpt (pop_assum kall_tac) >> simp[fagt_2_4_def, g617_graph_def]) >>
     metis_tac[]) >>
  `(!a. a IN D.V ==> v.fV a IN E.V) /\ (!a. a IN D.E ==> v.fE a IN E.E) /\
   (!a. a NOTIN D.V ==> v.fV a = ARB) /\ (!a. a NOTIN D.E ==> v.fE a = ARB)` by
    (qpat_x_assum `is_gmor D E v` mp_tac >> rewrite_tac[fagt_2_4_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  `(!a b. a IN D.V /\ b IN D.V /\ v.fV a = v.fV b ==> a = b) /\
   (!a b. a IN D.E /\ b IN D.E /\ v.fE a = v.fE b ==> a = b)` by metis_tac[] >>
  `?bs : (num,num,num,num) gmor. bs.fV 1 = a1 /\ bs.fV 3 = a3 /\
        (!w. w <> 1 /\ w <> 3 ==> bs.fV w = ARB) /\ (!e. bs.fE e = (ARB:num))` by
    (qexists_tac `<| fV := (\w. if w = 1n then a1 else if w = 3 then a3 else ARB);
                     fE := (\e:num. ARB : num) |>` >>
     simp_tac (srw_ss()) []) >>
  `?cs : (num,num,num,num) gmor. cs.fV 1 = E.s x /\ cs.fV 3 = E.t x /\
        (!w. w <> 1 /\ w <> 3 ==> cs.fV w = ARB) /\ cs.fE 4 = x /\
        (!e. e <> 4 ==> cs.fE e = ARB)` by
    (qexists_tac `<| fV := (\w. if w = 1n then E.s x else if w = 3 then E.t x else ARB);
                     fE := (\e. if e = 4n then x else ARB) |>` >>
     simp_tac (srw_ss()) []) >>
  qexistsl_tac [`bs`,`cs`] >>
  `(!w. w IN (g617_bd {}).V <=> w = 1 \/ w = 3) /\ (!e. e NOTIN (g617_bd {}).E) /\
   (!w. w IN (g617_bd {4}).V <=> w = 1 \/ w = 3) /\
   (!e. e IN (g617_bd {4}).E <=> e = 4) /\
   (g617_bd {4}).s 4 = 1 /\ (g617_bd {4}).t 4 = 3 /\
   wf_graph (g617_bd {}) /\ wf_graph (g617_bd {4}) /\
   is_gmor (g617_bd {}) (g617_bd {4}) (g617_incl (g617_bd {})) /\
   (g617_incl (g617_bd {})).fV 1 = 1 /\ (g617_incl (g617_bd {})).fV 3 = 3 /\
   (g617_incl (g617_bd {4})).fV 1 = 1 /\ (g617_incl (g617_bd {4})).fV 3 = 3 /\
   (g617_incl (g617_bd {4})).fE 4 = 4 /\
   (!w. w <> 1 /\ w <> 3 ==> (g617_incl (g617_bd {})).fV w = ARB) /\
   (!w. w <> 1 /\ w <> 3 ==> (g617_incl (g617_bd {4})).fV w = ARB) /\
   (!e. (g617_incl (g617_bd {})).fE e = ARB) /\
   (!e. e <> 4 ==> (g617_incl (g617_bd {4})).fE e = ARB)` by
    (rpt (pop_assum kall_tac) >>
     simp[g617_bd_def, g617_incl_def, fagt_2_1_def, fagt_2_4_def]) >>
  `is_gmor (g617_bd {}) D bs` by
    (rewrite_tac[fagt_2_4_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `is_gmor (g617_bd {4}) E cs` by
    (rewrite_tac[fagt_2_4_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `gmor_inj (g617_bd {}) D bs` by
    (rewrite_tac[fagt_2_4_inj_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `gmor_inj (g617_bd {4}) E cs` by
    (rewrite_tac[fagt_2_4_inj_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  `!(f : (num,num,num,num) gmor) g.
      f.fV 1 = g.fV 1 /\ f.fV 3 = g.fV 3 /\
      (!w. w <> 1 /\ w <> 3 ==> f.fV w = g.fV w) /\
      (!e. f.fE e = g.fE e) ==> f = g` by
    (rpt (pop_assum kall_tac) >> rpt strip_tac >>
     simp[graph2_1Theory.gmor_component_equality, FUN_EQ_THM] >> metis_tac[]) >>
  `(!h : (num,num,num,num) gmor. (gmor_comp (g617_bd {}) h bs).fV 1 = h.fV a1) /\
   (!h : (num,num,num,num) gmor. (gmor_comp (g617_bd {}) h bs).fV 3 = h.fV a3) /\
   (!(h : (num,num,num,num) gmor) w. w <> 1 /\ w <> 3 ==> (gmor_comp (g617_bd {}) h bs).fV w = ARB) /\
   (!(h : (num,num,num,num) gmor) e. (gmor_comp (g617_bd {}) h bs).fE e = ARB) /\
   (!h : (num,num,num,num) gmor. (gmor_comp (g617_bd {4}) h cs).fV 1 = h.fV (E.s x)) /\
   (!h : (num,num,num,num) gmor. (gmor_comp (g617_bd {4}) h cs).fV 3 = h.fV (E.t x)) /\
   (!(h : (num,num,num,num) gmor) w. w <> 1 /\ w <> 3 ==> (gmor_comp (g617_bd {4}) h cs).fV w = ARB) /\
   (!h : (num,num,num,num) gmor. (gmor_comp (g617_bd {4}) h cs).fE 4 = h.fE x) /\
   (!(h : (num,num,num,num) gmor) e. e <> 4 ==> (gmor_comp (g617_bd {4}) h cs).fE e = ARB)` by
    (rewrite_tac[gmor_comp_def, restrict_def] >> simp_tac (srw_ss()) [] >>
     asm_rewrite_tac[] >> simp_tac (srw_ss()) []) >>
  `gmor_comp (g617_bd {}) m bs = g617_incl (g617_bd {})` by
    (first_x_assum irule >> asm_rewrite_tac[] >> metis_tac[]) >>
  `gmor_comp (g617_bd {4}) n cs = g617_incl (g617_bd {4})` by
    (first_x_assum irule >> asm_rewrite_tac[] >> metis_tac[]) >>
  `is_pushout Graphs (g617_bd {},D,g617_bd {4},E) (bs,g617_incl (g617_bd {})) (cs,v)` by
    (irule fagt_2_17_aux_graphs >> asm_rewrite_tac[gpo_def] >> conj_tac >>
     irule fagt_2_25_c2_aux_spo >> asm_rewrite_tac[] >>
     rpt conj_tac >> rpt gen_tac >> TRY strip_tac >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  asm_rewrite_tac[] >> conj_tac >> rpt strip_tac >>
  first_x_assum irule
  >- (`bs'.fV 1 IN D.V /\ bs'.fV 3 IN D.V /\
       (!w. w <> 1 /\ w <> 3 ==> bs'.fV w = ARB) /\ (!e. bs'.fE e = ARB)` by
        (qpat_x_assum `is_gmor _ D bs'` mp_tac >> rewrite_tac[fagt_2_4_def] >>
         asm_rewrite_tac[] >> metis_tac[]) >>
      `m.fV (bs'.fV 1) = 1 /\ m.fV (bs'.fV 3) = 3` by
        (qpat_x_assum `gmor_comp _ m bs' = _` (fn th => mp_tac
           (Q.AP_TERM `\f:(num,num,num,num) gmor. (f.fV 1, f.fV 3)` th)) >>
         rewrite_tac[gmor_comp_def, restrict_def] >> simp_tac (srw_ss()) [] >>
         asm_rewrite_tac[] >> simp_tac (srw_ss()) []) >>
      asm_rewrite_tac[] >> metis_tac[])
  >- (`cs'.fV 1 IN E.V /\ cs'.fV 3 IN E.V /\ cs'.fE 4 IN E.E /\
       (!w. w <> 1 /\ w <> 3 ==> cs'.fV w = ARB) /\
       (!e. e <> 4 ==> cs'.fE e = ARB)` by
        (qpat_x_assum `is_gmor _ E cs'` mp_tac >> rewrite_tac[fagt_2_4_def] >>
         asm_rewrite_tac[] >> metis_tac[]) >>
      `n.fV (cs'.fV 1) = 1 /\ n.fV (cs'.fV 3) = 3 /\ n.fE (cs'.fE 4) = 4` by
        (qpat_x_assum `gmor_comp _ n cs' = _` (fn th => mp_tac
           (Q.AP_TERM `\f:(num,num,num,num) gmor. (f.fV 1, f.fV 3, f.fE 4)` th)) >>
         rewrite_tac[gmor_comp_def, restrict_def] >> simp_tac (srw_ss()) [] >>
         asm_rewrite_tac[] >> simp_tac (srw_ss()) []) >>
      asm_rewrite_tac[] >> metis_tac[])
QED

(* aux for 6.17-c2: M = injective graph morphisms, as morphisms of the tagged category *)
Definition g617_M_def:
  g617_M = {h | ?(A : (num,num) graph) f (B : (num,num) graph).
                  h = (A,(f,B)) /\ gmor_inj A B f}
End

(* aux for 6.17-c2: the square over the inclusion that adds e4 is an initial pushout *)
Theorem fagt_6_17_c2_aux_3:
  !EK.
    4 NOTIN EK /\
    gpo (g617_bd {}) (g617_graph EK) (g617_bd {4})
        (g617_incl (g617_bd {})) (g617_incl (g617_bd {}))
        (g617_graph (4 INSERT EK))
        (g617_incl (g617_bd {4})) (g617_incl (g617_graph EK)) ==>
    is_initial_pushout (tag_cat Graphs) g617_M
      (g617_graph EK) (g617_graph (4 INSERT EK))
      (g617_graph EK, (g617_incl (g617_graph EK), g617_graph (4 INSERT EK)))
      (g617_bd {}) (g617_bd {4})
      (g617_bd {}, (g617_incl (g617_bd {}), g617_graph EK))
      (g617_bd {}, (g617_incl (g617_bd {}), g617_bd {4}))
      (g617_bd {4}, (g617_incl (g617_bd {4}), g617_graph (4 INSERT EK)))
Proof
  rpt strip_tac >>
  `wf_graph (g617_bd {}) /\ wf_graph (g617_graph EK) /\ wf_graph (g617_bd {4}) /\
   is_gmor (g617_bd {}) (g617_graph EK) (g617_incl (g617_bd {})) /\
   is_gmor (g617_bd {}) (g617_bd {4}) (g617_incl (g617_bd {})) /\
   gmor_inj (g617_bd {}) (g617_graph EK) (g617_incl (g617_bd {}))` by
    (rpt (pop_assum kall_tac) >>
     simp[fagt_2_1_def, fagt_2_4_def, fagt_2_4_inj_def, g617_bd_def,
          g617_graph_def, g617_incl_def] >> rw[] >> fs[]) >>
  irule fagt_11_17_aux_tag >> rpt conj_tac
  >- (rpt gen_tac >> simp_tac (srw_ss()) [g617_M_def] >> strip_tac >>
      drule_all fagt_6_17_c2_aux_2 >> strip_tac >>
      `(!(X : (num,num) graph) Y h. h IN Graphs.hom X Y <=> is_gmor X Y h) /\
       (!(X : (num,num) graph) Y Z g h. Graphs.comp X Y Z g h = gmor_comp X g h)` by
        (rpt (pop_assum kall_tac) >> simp[Graphs_def]) >>
      qexistsl_tac [`bs`,`cs`] >> asm_rewrite_tac[])
  >- (simp_tac (srw_ss()) [g617_M_def] >> asm_rewrite_tac[])
  >- (irule fagt_2_17_aux_graphs >> asm_rewrite_tac[])
QED

(* Claim 6.17-c2 p139 l1 | deps: Thm 6.16, Def 6.1, Ex 6.2, Lem 6.5, Ex 6.13, 6.17-c1 | proof: own *)
Theorem fagt_6_17_c2:
  is_initial_pushout (tag_cat Graphs) g617_M
    (g617_graph {1}) (g617_graph {1;4})
    (g617_graph {1}, (g617_incl (g617_graph {1}), g617_graph {1;4}))
    (g617_bd {}) (g617_bd {4})
    (g617_bd {}, (g617_incl (g617_bd {}), g617_graph {1}))
    (g617_bd {}, (g617_incl (g617_bd {}), g617_bd {4}))
    (g617_bd {4}, (g617_incl (g617_bd {4}), g617_graph {1;4})) /\
  is_initial_pushout (tag_cat Graphs) g617_M
    (g617_graph {1;3}) (g617_graph {1;3;4})
    (g617_graph {1;3}, (g617_incl (g617_graph {1;3}), g617_graph {1;3;4}))
    (g617_bd {}) (g617_bd {4})
    (g617_bd {}, (g617_incl (g617_bd {}), g617_graph {1;3}))
    (g617_bd {}, (g617_incl (g617_bd {}), g617_bd {4}))
    (g617_bd {4}, (g617_incl (g617_bd {4}), g617_graph {1;3;4}))
Proof
  `4 INSERT {1n} = {1;4} /\ 4 INSERT {1n;3} = {1;3;4}` by
    (simp[EXTENSION] >> metis_tac[]) >>
  conj_tac
  >- (qspec_then `{1}` mp_tac fagt_6_17_c2_aux_3 >>
      asm_rewrite_tac[fagt_6_17_c2_aux_po_d] >> simp[])
  >- (qspec_then `{1;3}` mp_tac fagt_6_17_c2_aux_3 >>
      asm_rewrite_tac[fagt_6_17_c2_aux_po_k] >> simp[])
QED
