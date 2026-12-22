Theory graph3_18

Ancestors graph3_16c1 graph3_3 graph3_2 graph3_1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 3.18: the facts of the pushout (Kc,L,D,G) (l,k) (f,m) used below *)
Definition step_facts_def:
  step_facts (L : ('v,'e) graph) (Kc : ('v,'e) graph) (D : ('v,'e) graph)
             (G : ('v,'e) graph) (l : ('v,'v,'e,'e) gmor) k f m <=>
    wf_graph L /\ wf_graph Kc /\ wf_graph D /\ wf_graph G /\
    gmor_inj Kc L l /\ is_gmor Kc D k /\ is_gmor D G f /\ is_gmor L G m /\
    gmor_comp Kc f k = gmor_comp Kc m l /\
    (!z. z IN G.V ==> (?b. b IN L.V /\ m.fV b = z) \/ (?c. c IN D.V /\ f.fV c = z)) /\
    (!z. z IN G.E ==> (?b. b IN L.E /\ m.fE b = z) \/ (?c. c IN D.E /\ f.fE c = z)) /\
    (!c1 c2. c1 IN D.V /\ c2 IN D.V /\ f.fV c1 = f.fV c2 ==> c1 = c2) /\
    (!c1 c2. c1 IN D.E /\ c2 IN D.E /\ f.fE c1 = f.fE c2 ==> c1 = c2) /\
    (!b c. b IN L.V /\ c IN D.V /\ m.fV b = f.fV c ==>
           ?a. a IN Kc.V /\ l.fV a = b /\ k.fV a = c) /\
    (!b c. b IN L.E /\ c IN D.E /\ m.fE b = f.fE c ==>
           ?a. a IN Kc.E /\ l.fE a = b /\ k.fE a = c)
End

(* aux for 3.18: the facts carry over along an iso from the constructed pushout *)
Theorem fagt_3_18_aux_transfer:
  !(Kc : ('v,'e) graph) L D G l k f m D0 f0 m0 d.
    wf_graph Kc /\ wf_graph L /\ wf_graph D /\ wf_graph G /\
    gmor_inj Kc L l /\ is_gmor Kc D k /\ is_gmor D G f /\ is_gmor L G m /\
    gmor_comp Kc f k = gmor_comp Kc m l /\
    gpo Kc L D l k D0 f0 m0 /\ gmor_iso D0 G d /\
    gmor_comp D d f0 = f /\ gmor_comp L d m0 = m ==>
    step_facts L Kc D G l k f m
Proof
  rpt gen_tac >> strip_tac >>
  `is_gmor Kc L l` by fs[fagt_2_4_inj_def] >>
  `po_props Kc.V L.V D.V l.fV k.fV D0.V f0.fV m0.fV /\
   po_props Kc.E L.E D.E l.fE k.fE D0.E f0.fE m0.fE`
    by metis_tac[fagt_2_17_aux_gprops] >>
  `is_gmor D D0 f0 /\ is_gmor L D0 m0` by fs[gpo_def] >>
  `(!c. c IN D.V ==> f.fV c = d.fV (f0.fV c)) /\
   (!c. c IN D.E ==> f.fE c = d.fE (f0.fE c)) /\
   (!b. b IN L.V ==> m.fV b = d.fV (m0.fV b)) /\
   (!b. b IN L.E ==> m.fE b = d.fE (m0.fE b))`
    by (rpt (qpat_x_assum `gmor_comp _ d _ = _` (SUBST_ALL_TAC o SYM)) >>
        simp[gmor_comp_def, restrict_def]) >>
  `(!x y. x IN D0.V /\ y IN D0.V /\ d.fV x = d.fV y ==> x = y) /\
   (!x y. x IN D0.E /\ y IN D0.E /\ d.fE x = d.fE y ==> x = y) /\
   (!z. z IN G.V ==> ?x. x IN D0.V /\ d.fV x = z) /\
   (!z. z IN G.E ==> ?x. x IN D0.E /\ d.fE x = z)`
    by fs[fagt_2_4_iso_def, fagt_2_4_inj_def, fagt_2_4_surj_def] >>
  `(!c. c IN D.V ==> f0.fV c IN D0.V) /\ (!c. c IN D.E ==> f0.fE c IN D0.E) /\
   (!b. b IN L.V ==> m0.fV b IN D0.V) /\ (!b. b IN L.E ==> m0.fE b IN D0.E)`
    by fs[fagt_2_4_def] >>
  `(!a1 a2. a1 IN Kc.V /\ a2 IN Kc.V /\ l.fV a1 = l.fV a2 ==> a1 = a2) /\
   (!a1 a2. a1 IN Kc.E /\ a2 IN Kc.E /\ l.fE a1 = l.fE a2 ==> a1 = a2)`
    by fs[fagt_2_4_inj_def] >>
  qpat_x_assum `!a1 a2. a1 IN Kc.V /\ _ ==> _` (fn iv =>
  qpat_x_assum `!a1 a2. a1 IN Kc.E /\ _ ==> _` (fn ie =>
    qpat_x_assum `po_props Kc.V _ _ _ _ _ _ _`
      (strip_assume_tac o
       REWRITE_RULE [po_props_def, EQT_INTRO iv, EXISTS_UNIQUE_THM]) >>
    qpat_x_assum `po_props Kc.E _ _ _ _ _ _ _`
      (strip_assume_tac o
       REWRITE_RULE [po_props_def, EQT_INTRO ie, EXISTS_UNIQUE_THM]))) >>
  rpt (qpat_x_assum `BIJ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `!c. c IN D.V ==> h _ = _` kall_tac) >>
  rpt (qpat_x_assum `!c. c IN D.E ==> _ _ = INR c` kall_tac) >>
  rpt (qpat_x_assum `!b. b IN L.V /\ _ ==> _ = INL b` kall_tac) >>
  rpt (qpat_x_assum `!b. b IN L.E /\ _ ==> _ = INL b` kall_tac) >>
  rpt (qpat_x_assum `(!b. _) ==> _` kall_tac) >>
  REWRITE_TAC [step_facts_def] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
  metis_tac[]
QED

(* aux for 3.18: a Graphs pushout is iso to the constructed one *)
Theorem fagt_3_18_aux_gpo:
  !(Kc : ('v,'e) graph) L D G l k f m.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    is_pushout Graphs (Kc,L,D,G) (l,k) (f,m) ==>
    ?D0 f0 m0 d. gpo Kc L D l k D0 f0 m0 /\ gmor_iso D0 G d /\
                 gmor_comp D d f0 = f /\ gmor_comp L d m0 = m
Proof
  rpt gen_tac >> strip_tac >>
  `wf_graph Kc /\ wf_graph L /\ wf_graph D /\ wf_graph G /\
   is_gmor Kc L l /\ is_gmor Kc D k` by fs[fagt_2_16_def, Graphs_def] >>
  `?D0 f0 m0. gpo Kc L D l k D0 f0 m0` by metis_tac[fagt_2_17_aux_gex] >>
  `is_pushout Graphs (Kc,L,D,D0) (l,k) (f0,m0)`
    by metis_tac[fagt_2_17_aux_graphs] >>
  `wf_graph D0` by fs[gpo_def] >>
  qspecl_then [`Graphs`,`Kc`,`L`,`D`,`D0`,`G`,`l`,`k`,`f0`,`m0`,`f`,`m`]
    mp_tac (CONJUNCT1 fagt_2_20) >>
  simp[fagt_2_12_c2] >> strip_tac >>
  `gmor_iso D0 G d` by metis_tac[fagt_2_15] >>
  qexistsl_tac [`D0`,`f0`,`m0`,`d`] >> fs[Graphs_def]
QED

(* aux for 3.18: a GraphsTG pushout is iso to the constructed one *)
Theorem fagt_3_18_aux_tgpo:
  !TG (Kc : ('v,'e) graph) tK L tL D tD G tG l k f m.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    is_pushout (GraphsTG TG) ((Kc,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m) ==>
    wf_graph Kc /\ wf_graph L /\ wf_graph D /\ wf_graph G /\
    is_typed_gmor TG Kc tK L tL l /\ is_typed_gmor TG Kc tK D tD k /\
    is_typed_gmor TG D tD G tG f /\ is_typed_gmor TG L tL G tG m /\
    gmor_comp Kc f k = gmor_comp Kc m l /\
    ?D0 f0 m0 d. gpo Kc L D l k D0 f0 m0 /\ gmor_iso D0 G d /\
                 gmor_comp D d f0 = f /\ gmor_comp L d m0 = m
Proof
  rpt gen_tac >> strip_tac >>
  `wf_graph Kc /\ wf_graph L /\ wf_graph D /\ wf_graph G /\
   is_typed_graph TG G tG /\
   is_typed_gmor TG Kc tK L tL l /\ is_typed_gmor TG Kc tK D tD k /\
   is_typed_gmor TG D tD G tG f /\ is_typed_gmor TG L tL G tG m /\
   gmor_comp Kc f k = gmor_comp Kc m l`
    by fs[fagt_2_16_def, GraphsTG_def] >>
  simp[] >>
  `is_gmor Kc L l /\ is_gmor Kc D k` by fs[fagt_2_6_mor_def] >>
  `?D0 f0 m0. gpo Kc L D l k D0 f0 m0` by metis_tac[fagt_2_17_aux_gex] >>
  qabbrev_tac `tD0 = gmed L D D0 f0 m0 tD tL` >>
  `is_pushout (GraphsTG TG) ((Kc,tK),(L,tL),(D,tD),(D0,tD0)) (l,k) (f0,m0)`
    by (qunabbrev_tac `tD0` >> irule fagt_2_17_aux_tgpo >> simp[]) >>
  `wf_graph D0 /\ is_typed_graph TG D0 tD0`
    by fs[fagt_2_16_def, GraphsTG_def] >>
  qspecl_then [`GraphsTG TG`,`(Kc,tK)`,`(L,tL)`,`(D,tD)`,`(D0,tD0)`,`(G,tG)`,
               `l`,`k`,`f0`,`m0`,`f`,`m`]
    mp_tac (CONJUNCT1 fagt_2_20) >>
  simp[fagt_2_12_c3] >> strip_tac >>
  `gmor_iso D0 G d` by metis_tac[fagt_2_15] >>
  qexistsl_tac [`D0`,`f0`,`m0`,`d`] >> fs[GraphsTG_def]
QED

(* aux for 3.18 *)
Theorem fagt_3_18_aux_dpo:
  !L Kc R l r (G : ('v,'e) graph) m D k f H n g.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    dpo_step L Kc R l r G m D k f H n g ==> step_facts L Kc D G l k f m
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_3_2_def, fagt_3_1_def] >>
  qspecl_then [`Kc`,`L`,`D`,`G`,`l`,`k`,`f`,`m`] mp_tac fagt_3_18_aux_gpo >>
  simp[] >> strip_tac >>
  `wf_graph D /\ wf_graph G /\ is_gmor Kc D k /\ is_gmor D G f /\
   is_gmor L G m /\ gmor_comp Kc f k = gmor_comp Kc m l`
    by fs[fagt_2_16_def, Graphs_def] >>
  qspecl_then [`Kc`,`L`,`D`,`G`,`l`,`k`,`f`,`m`,`D0`,`f0`,`m0`,`d`]
    mp_tac fagt_3_18_aux_transfer >> simp[]
QED

(* aux for 3.18 *)
Theorem fagt_3_18_aux_tdpo:
  !TG L tL Kc tK R tR l r (G : ('v,'e) graph) tG m D tD k f H tH n g.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    tdpo_step TG L tL Kc tK R tR l r G tG m D tD k f H tH n g ==>
    step_facts L Kc D G l k f m /\
    is_typed_gmor TG L tL G tG m /\ is_typed_gmor TG D tD G tG f
Proof
  rpt gen_tac >> strip_tac >>
  fs[tdpo_step_def, is_tprod_def] >>
  qspecl_then [`TG`,`Kc`,`tK`,`L`,`tL`,`D`,`tD`,`G`,`tG`,`l`,`k`,`f`,`m`]
    mp_tac fagt_3_18_aux_tgpo >>
  simp[] >> strip_tac >> simp[] >>
  `is_gmor Kc D k /\ is_gmor D G f /\ is_gmor L G m`
    by fs[fagt_2_6_mor_def] >>
  qspecl_then [`Kc`,`L`,`D`,`G`,`l`,`k`,`f`,`m`,`D0`,`f0`,`m0`,`d`]
    mp_tac fagt_3_18_aux_transfer >> simp[]
QED

(* aux for 3.18: equal composites agree pointwise *)
Theorem fagt_3_18_aux_compeq:
  !(A : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor) g h k.
    gmor_comp A f g = gmor_comp A h k ==>
    (!a. a IN A.V ==> f.fV (g.fV a) = h.fV (k.fV a)) /\
    (!a. a IN A.E ==> f.fE (g.fE a) = h.fE (k.fE a))
Proof
  rpt gen_tac >> strip_tac >> conj_tac >> rpt strip_tac
  >- (first_x_assum (mp_tac o Q.AP_TERM `\x. x.fV a`) >>
      simp[gmor_comp_def, restrict_def])
  >> first_x_assum (mp_tac o Q.AP_TERM `\x. x.fE a`) >>
  simp[gmor_comp_def, restrict_def]
QED

(* aux for 3.18: a factorisation through an injective morphism, pointwise *)
Theorem fagt_3_18_aux_lift:
  !(L : ('v,'e) graph) D G (f : ('v,'v,'e,'e) gmor) m iv ie.
    wf_graph L /\ wf_graph D /\ is_gmor D G f /\ is_gmor L G m /\
    (!c1 c2. c1 IN D.V /\ c2 IN D.V /\ f.fV c1 = f.fV c2 ==> c1 = c2) /\
    (!x. x IN L.V ==> iv x IN D.V /\ f.fV (iv x) = m.fV x) /\
    (!x. x IN L.E ==> ie x IN D.E /\ f.fE (ie x) = m.fE x) ==>
    is_gmor L D <| fV := restrict L.V iv ; fE := restrict L.E ie |> /\
    gmor_comp L f <| fV := restrict L.V iv ; fE := restrict L.E ie |> = m
Proof
  rpt gen_tac >> strip_tac >>
  `!e. e IN L.E ==> L.s e IN L.V /\ L.t e IN L.V` by fs[fagt_2_1_def] >>
  `!e. e IN D.E ==> D.s e IN D.V /\ D.t e IN D.V` by fs[fagt_2_1_def] >>
  conj_tac
  >- (fs[fagt_2_4_def, restrict_def] >> metis_tac[]) >>
  fs[fagt_2_4_def] >>
  simp[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
  rw[]
QED

(* aux for 3.18: the morphism i through the context *)
Theorem fagt_3_18_aux_i:
  !L1 K1 D1 (G : ('v,'e) graph) l1 k1 f1 m1 L2 K2 D2 l2 k2 f2 m2.
    step_facts L1 K1 D1 G l1 k1 f1 m1 /\ step_facts L2 K2 D2 G l2 k2 f2 m2 /\
    (IMAGE m1.fV L1.V INTER IMAGE m2.fV L2.V) SUBSET
      IMAGE m2.fV (IMAGE l2.fV K2.V) /\
    (IMAGE m1.fE L1.E INTER IMAGE m2.fE L2.E) SUBSET
      IMAGE m2.fE (IMAGE l2.fE K2.E) ==>
    ?i. is_gmor L1 D2 i /\ gmor_comp L1 f2 i = m1
Proof
  rpt gen_tac >> strip_tac >> fs[step_facts_def] >>
  `(!a. a IN K2.V ==> f2.fV (k2.fV a) = m2.fV (l2.fV a)) /\
   (!a. a IN K2.E ==> f2.fE (k2.fE a) = m2.fE (l2.fE a))`
    by metis_tac[fagt_3_18_aux_compeq] >>
  `(!x. x IN L1.V ==> m1.fV x IN G.V) /\ (!x. x IN L1.E ==> m1.fE x IN G.E) /\
   (!a. a IN K2.V ==> k2.fV a IN D2.V) /\ (!a. a IN K2.E ==> k2.fE a IN D2.E)`
    by (qpat_x_assum `is_gmor L1 G m1` mp_tac >>
        qpat_x_assum `is_gmor K2 D2 k2` mp_tac >>
        REWRITE_TAC [fagt_2_4_def] >> rpt strip_tac >> res_tac) >>
  `!x. x IN L1.V ==> ?c. c IN D2.V /\ f2.fV c = m1.fV x`
    by (rpt strip_tac >> `m1.fV x IN G.V` by metis_tac[] >>
        Cases_on `?b. b IN L2.V /\ m2.fV b = m1.fV x`
        >- (fs[SUBSET_DEF] >>
            `m1.fV x IN IMAGE m2.fV (IMAGE l2.fV K2.V)` by metis_tac[IN_IMAGE] >>
            fs[] >> qexists_tac `k2.fV x''` >> metis_tac[])
        >> metis_tac[]) >>
  `!x. x IN L1.E ==> ?c. c IN D2.E /\ f2.fE c = m1.fE x`
    by (rpt strip_tac >> `m1.fE x IN G.E` by metis_tac[] >>
        Cases_on `?b. b IN L2.E /\ m2.fE b = m1.fE x`
        >- (fs[SUBSET_DEF] >>
            `m1.fE x IN IMAGE m2.fE (IMAGE l2.fE K2.E)` by metis_tac[IN_IMAGE] >>
            fs[] >> qexists_tac `k2.fE x''` >> metis_tac[])
        >> metis_tac[]) >>
  `?iv. !x. x IN L1.V ==> iv x IN D2.V /\ f2.fV (iv x) = m1.fV x`
    by (qexists_tac `\x. @c. c IN D2.V /\ f2.fV c = m1.fV x` >>
        BETA_TAC >> rpt gen_tac >> disch_tac >> SELECT_ELIM_TAC >> metis_tac[]) >>
  `?ie. !x. x IN L1.E ==> ie x IN D2.E /\ f2.fE (ie x) = m1.fE x`
    by (qexists_tac `\x. @c. c IN D2.E /\ f2.fE c = m1.fE x` >>
        BETA_TAC >> rpt gen_tac >> disch_tac >> SELECT_ELIM_TAC >> metis_tac[]) >>
  qexists_tac `<| fV := restrict L1.V iv ; fE := restrict L1.E ie |>` >>
  irule fagt_3_18_aux_lift >> simp[] >> metis_tac[]
QED

(* aux for 3.18: matches through the other context meet only the gluing part *)
Theorem fagt_3_18_aux_back:
  !L1 K1 D1 (G : ('v,'e) graph) l1 k1 f1 m1 L2 j m2.
    step_facts L1 K1 D1 G l1 k1 f1 m1 /\
    is_gmor L2 D1 j /\ gmor_comp L2 f1 j = m2 ==>
    (IMAGE m1.fV L1.V INTER IMAGE m2.fV L2.V) SUBSET
      IMAGE m1.fV (IMAGE l1.fV K1.V) /\
    (IMAGE m1.fE L1.E INTER IMAGE m2.fE L2.E) SUBSET
      IMAGE m1.fE (IMAGE l1.fE K1.E)
Proof
  rpt gen_tac >> strip_tac >> fs[step_facts_def] >>
  `(!b. b IN L2.V ==> m2.fV b = f1.fV (j.fV b) /\ j.fV b IN D1.V) /\
   (!b. b IN L2.E ==> m2.fE b = f1.fE (j.fE b) /\ j.fE b IN D1.E)`
    by (qpat_x_assum `gmor_comp _ _ _ = m2` (SUBST_ALL_TAC o SYM) >>
        fs[gmor_comp_def, restrict_def, fagt_2_4_def]) >>
  simp[SUBSET_DEF] >> rpt strip_tac >> metis_tac[]
QED

(* aux for 3.18: the characterisation, once for both cases *)
Theorem fagt_3_18_aux_core:
  !L1 K1 D1 (G : ('v,'e) graph) l1 k1 f1 m1 L2 K2 D2 l2 k2 f2 m2.
    step_facts L1 K1 D1 G l1 k1 f1 m1 /\ step_facts L2 K2 D2 G l2 k2 f2 m2 ==>
    ((IMAGE m1.fV L1.V INTER IMAGE m2.fV L2.V) SUBSET
       (IMAGE m1.fV (IMAGE l1.fV K1.V) INTER IMAGE m2.fV (IMAGE l2.fV K2.V)) /\
     (IMAGE m1.fE L1.E INTER IMAGE m2.fE L2.E) SUBSET
       (IMAGE m1.fE (IMAGE l1.fE K1.E) INTER IMAGE m2.fE (IMAGE l2.fE K2.E)) <=>
     ?i j. is_gmor L1 D2 i /\ is_gmor L2 D1 j /\
           gmor_comp L1 f2 i = m1 /\ gmor_comp L2 f1 j = m2)
Proof
  rpt gen_tac >> strip_tac >> eq_tac
  >- (strip_tac >>
      qspecl_then [`L1`,`K1`,`D1`,`G`,`l1`,`k1`,`f1`,`m1`,
                   `L2`,`K2`,`D2`,`l2`,`k2`,`f2`,`m2`]
        mp_tac fagt_3_18_aux_i >>
      impl_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >> strip_tac >>
      qspecl_then [`L2`,`K2`,`D2`,`G`,`l2`,`k2`,`f2`,`m2`,
                   `L1`,`K1`,`D1`,`l1`,`k1`,`f1`,`m1`]
        mp_tac fagt_3_18_aux_i >>
      impl_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >> strip_tac >>
      qexistsl_tac [`i`,`i'`] >> simp[]) >>
  strip_tac >>
  qspecl_then [`L1`,`K1`,`D1`,`G`,`l1`,`k1`,`f1`,`m1`,`L2`,`j`,`m2`]
    mp_tac fagt_3_18_aux_back >> simp[] >> strip_tac >>
  qspecl_then [`L2`,`K2`,`D2`,`G`,`l2`,`k2`,`f2`,`m2`,`L1`,`i`,`m1`]
    mp_tac fagt_3_18_aux_back >> simp[] >> strip_tac >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 3.18: a morphism through a typed context is typed *)
Theorem fagt_3_18_aux_ty:
  !TG (L : ('v,'e) graph) tL D tD G tG f m i.
    is_gmor L D i /\ gmor_comp L f i = m /\
    is_typed_gmor TG D tD G tG f /\ is_typed_gmor TG L tL G tG m ==>
    is_typed_gmor TG L tL D tD i
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `gmor_comp _ _ _ = m` (SUBST_ALL_TAC o SYM) >>
  fs[fagt_2_6_mor_def, gmor_comp_def, restrict_def] >>
  rw[] >> metis_tac[fagt_2_4_def]
QED

(* Fact 3.18 p49 l52 | deps: Def 3.1, Def 3.2, Def 3.15, Fact 2.17, Fact 3.3, Claim 3.16-c1 | proof: book *)
Theorem fagt_3_18:
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !L1 K1 R1 l1 r1 (G : ('v,'e) graph) m1 D1 k1 f1 H1 n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2.
     dpo_step L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 /\
     dpo_step L2 K2 R2 l2 r2 G m2 D2 k2 f2 H2 n2 g2 ==>
     (parallel_independent
        L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
        L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 <=>
      ?i j. i IN Graphs.hom L1 D2 /\ j IN Graphs.hom L2 D1 /\
            Graphs.comp L1 D2 G f2 i = m1 /\
            Graphs.comp L2 D1 G f1 j = m2)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !L1 K1 R1 l1 r1 (G : ('v,'e) graph) m1 D1 k1 f1 H n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 G' n2 g2.
     dpo_step L1 K1 R1 l1 r1 G m1 D1 k1 f1 H n1 g1 /\
     dpo_step L2 K2 R2 l2 r2 H m2 D2 k2 f2 G' n2 g2 ==>
     (sequential_independent
        L1 K1 R1 l1 r1 G m1 D1 k1 f1 H n1 g1
        L2 K2 R2 l2 r2 m2 D2 k2 f2 G' n2 g2 <=>
      ?i j. i IN Graphs.hom R1 D2 /\ j IN Graphs.hom L2 D1 /\
            Graphs.comp R1 D2 H f2 i = n1 /\
            Graphs.comp L2 D1 H g1 j = m2)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !TG L1 tL1 K1 tK1 R1 tR1 l1 r1 (G : ('v,'e) graph) tG m1 D1 tD1 k1 f1
    H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2.
     wf_graph TG /\
     tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 /\
     tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2 D2 tD2 k2 f2 H2 tH2 n2 g2 ==>
     (tparallel_independent TG
        L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
        L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 <=>
      ?i j. i IN (GraphsTG TG).hom (L1,tL1) (D2,tD2) /\
            j IN (GraphsTG TG).hom (L2,tL2) (D1,tD1) /\
            (GraphsTG TG).comp (L1,tL1) (D2,tD2) (G,tG) f2 i = m1 /\
            (GraphsTG TG).comp (L2,tL2) (D1,tD1) (G,tG) f1 j = m2)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !TG L1 tL1 K1 tK1 R1 tR1 l1 r1 (G : ('v,'e) graph) tG m1 D1 tD1 k1 f1
    H tH n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 G' tG' n2 g2.
     wf_graph TG /\
     tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H tH n1 g1 /\
     tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 H tH m2 D2 tD2 k2 f2 G' tG' n2 g2 ==>
     (tsequential_independent TG
        L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H tH n1 g1
        L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 G' tG' n2 g2 <=>
      ?i j. i IN (GraphsTG TG).hom (R1,tR1) (D2,tD2) /\
            j IN (GraphsTG TG).hom (L2,tL2) (D1,tD1) /\
            (GraphsTG TG).comp (R1,tR1) (D2,tD2) (H,tH) f2 i = n1 /\
            (GraphsTG TG).comp (L2,tL2) (D1,tD1) (H,tH) g1 j = m2))
Proof
  rpt conj_tac
  >- (rpt strip_tac >>
      `step_facts L1 K1 D1 G l1 k1 f1 m1 /\ step_facts L2 K2 D2 G l2 k2 f2 m2`
        by metis_tac[fagt_3_18_aux_dpo] >>
      qpat_x_assum `step_facts L1 _ _ _ _ _ _ _` (fn a =>
        qpat_x_assum `step_facts L2 _ _ _ _ _ _ _` (fn b =>
          assume_tac (MATCH_MP fagt_3_18_aux_core (CONJ a b)))) >>
      simp[fagt_3_15_def, Graphs_def])
  >- (rpt strip_tac >>
      `dpo_step R1 K1 L1 r1 l1 H n1 D1 k1 g1 G m1 f1`
        by metis_tac[fagt_3_3] >>
      `step_facts R1 K1 D1 H r1 k1 g1 n1 /\ step_facts L2 K2 D2 H l2 k2 f2 m2`
        by metis_tac[fagt_3_18_aux_dpo] >>
      qpat_x_assum `step_facts R1 _ _ _ _ _ _ _` (fn a =>
        qpat_x_assum `step_facts L2 _ _ _ _ _ _ _` (fn b =>
          assume_tac (MATCH_MP fagt_3_18_aux_core (CONJ a b)))) >>
      simp[fagt_3_15_sequential_def, Graphs_def])
  >- (rpt strip_tac >>
      imp_res_tac fagt_3_18_aux_tdpo >>
      qpat_x_assum `step_facts L1 _ _ _ _ _ _ _` (fn a =>
        qpat_x_assum `step_facts L2 _ _ _ _ _ _ _` (fn b =>
          assume_tac (MATCH_MP fagt_3_18_aux_core (CONJ a b)))) >>
      simp[fagt_3_15_tparallel_def, GraphsTG_def] >>
      eq_tac >> strip_tac
      >- (qexistsl_tac [`i`,`j`] >> simp[] >>
          metis_tac[fagt_3_18_aux_ty])
      >> metis_tac[fagt_2_6_mor_def])
  >> rpt strip_tac >>
  `tdpo_step TG R1 tR1 K1 tK1 L1 tL1 r1 l1 H tH n1 D1 tD1 k1 g1 G tG m1 f1`
    by metis_tac[fagt_3_3] >>
  imp_res_tac fagt_3_18_aux_tdpo >>
  qpat_x_assum `step_facts R1 _ _ _ _ _ _ _` (fn a =>
        qpat_x_assum `step_facts L2 _ _ _ _ _ _ _` (fn b =>
          assume_tac (MATCH_MP fagt_3_18_aux_core (CONJ a b)))) >>
  simp[fagt_3_15_tsequential_def, GraphsTG_def] >>
  eq_tac >> strip_tac
  >- (qexistsl_tac [`i`,`j`] >> simp[] >>
      metis_tac[fagt_3_18_aux_ty])
  >> metis_tac[fagt_2_6_mor_def]
QED
