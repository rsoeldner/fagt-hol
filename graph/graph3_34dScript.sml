Theory graph3_34d

Ancestors graph3_34b graph3_34a graph3_33t graph3_20 agraph11_17 agraph11_11 hlr6_1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 3.34: the typing of a graph restricted along a morphism *)
Theorem fagt_3_34_aux_15:
  !(TG : ('vt,'et) graph) (X : ('v,'e) graph) (Y : ('v,'e) graph) tY i.
    wf_graph X /\ is_gmor X Y i /\ is_typed_graph TG Y tY ==>
    is_typed_gmor TG X (gmor_comp X tY i) Y tY i /\
    (!a. a IN X.V ==> (gmor_comp X tY i).fV a = tY.fV (i.fV a)) /\
    (!a. a IN X.E ==> (gmor_comp X tY i).fE a = tY.fE (i.fE a))
Proof
  rpt gen_tac >> strip_tac >>
  `(!a. a IN X.V ==> (gmor_comp X tY i).fV a = tY.fV (i.fV a)) /\
   (!a. a IN X.E ==> (gmor_comp X tY i).fE a = tY.fE (i.fE a)) /\
   (!a. a NOTIN X.V ==> (gmor_comp X tY i).fV a = ARB) /\
   (!a. a NOTIN X.E ==> (gmor_comp X tY i).fE a = ARB)` by
    simp[gmor_comp_def, restrict_def] >>
  asm_rewrite_tac[fagt_2_6_mor_def, fagt_2_6_def] >>
  fs[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def] >> metis_tac[]
QED

(* aux for 3.34: a left inverse, elementwise *)
Theorem fagt_3_34_aux_16:
  !(X : ('v,'e) graph) (g : ('v,'v,'e,'e) gmor) (h : ('v,'v,'e,'e) gmor).
    gmor_comp X g h = gmor_id X ==>
    (!a. a IN X.V ==> g.fV (h.fV a) = a) /\ (!a. a IN X.E ==> g.fE (h.fE a) = a)
Proof
  simp[gmor_comp_def, gmor_id_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 3.34: initial pushouts over injective morphisms in the tagged category of typed graphs *)
Theorem fagt_3_34_aux_17:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('vt,'et) graph) (A : ('v,'e) graph # ('v,'vt,'e,'et) gmor) A' f.
    wf_graph TG /\ mono (GraphsTG TG) A A' f ==>
    ?B0 C0 b0 u0 c0.
      is_initial_pushout (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG)) A A' (A,(f,A'))
        B0 C0 b0 u0 c0
Proof
  strip_tac >> rpt gen_tac >>
  PairCases_on `A` >> PairCases_on `A'` >> strip_tac >>
  `wf_graph A0 /\ is_typed_graph TG A0 A1 /\ wf_graph A'0 /\ is_typed_graph TG A'0 A'1` by
    (qpat_x_assum `mono _ _ _ _` mp_tac >> simp[fagt_A_12_def, GraphsTG_def]) >>
  `is_typed_gmor TG A0 A1 A'0 A'1 f /\ gmor_inj A0 A'0 f` by metis_tac[fagt_2_15_aux_19] >>
  qspecl_then [`A0`,`A'0`,`f`] mp_tac fagt_3_34_aux_5 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `B = gbd A0 A'0 f` >> qabbrev_tac `Cc = gctx A0 A'0 f` >>
  qabbrev_tac `u = gbu A0 A'0 f` >>
  `is_gmor B A0 (gmor_id B) /\ is_gmor Cc A'0 (gmor_id Cc)` by
    (qpat_x_assum `gmor_inj B _ _` mp_tac >> qpat_x_assum `gmor_inj Cc _ _` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  qspecl_then [`TG`,`B`,`A0`,`A1`,`gmor_id B`] mp_tac fagt_3_34_aux_15 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`TG`,`Cc`,`A'0`,`A'1`,`gmor_id Cc`] mp_tac fagt_3_34_aux_15 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `tB = gmor_comp B A1 (gmor_id B)` >>
  qabbrev_tac `tC = gmor_comp Cc A'1 (gmor_id Cc)` >>
  `is_typed_graph TG B tB /\ is_typed_graph TG Cc tC` by
    (qpat_x_assum `is_typed_gmor TG B _ _ _ _` mp_tac >>
     qpat_x_assum `is_typed_gmor TG Cc _ _ _ _` mp_tac >>
     rewrite_tac[fagt_2_6_mor_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  qspecl_then [`A0`,`A'0`,`f`] strip_assume_tac fagt_3_34_aux_2 >>
  qspec_then `B` strip_assume_tac fagt_3_34_aux_4 >>
  qspec_then `Cc` strip_assume_tac fagt_3_34_aux_4 >>
  `(!a. a IN A0.V ==> A'1.fV (f.fV a) = A1.fV a) /\
   (!a. a IN A0.E ==> A'1.fE (f.fE a) = A1.fE a)` by
    (qpat_x_assum `is_typed_gmor TG A0 A1 A'0 A'1 f` mp_tac >>
     rewrite_tac[fagt_2_6_mor_def] >> rpt strip_tac >> res_tac) >>
  `(!a. a IN B.V ==> a IN A0.V /\ u.fV a IN Cc.V) /\ (!e. e NOTIN B.E)` by
    (qpat_x_assum `is_gmor B A0 _` mp_tac >> qpat_x_assum `is_gmor B Cc u` mp_tac >>
     rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
  `is_typed_gmor TG B tB Cc tC u` by
    (asm_rewrite_tac[fagt_2_6_mor_def] >> metis_tac[]) >>
  qexistsl_tac [`(B,tB)`,`(Cc,tC)`,`((B,tB),(gmor_id B,(A0,A1)))`,
                `((B,tB),(u,(Cc,tC)))`,`((Cc,tC),(gmor_id Cc,(A'0,A'1)))`] >>
  `(!(X : ('v,'e) graph # ('v,'vt,'e,'et) gmor) Y h.
      h IN (GraphsTG TG).hom X Y <=> is_typed_gmor TG (FST X) (SND X) (FST Y) (SND Y) h) /\
   (!(X : ('v,'e) graph # ('v,'vt,'e,'et) gmor)
      (Y : ('v,'e) graph # ('v,'vt,'e,'et) gmor)
      (Z : ('v,'e) graph # ('v,'vt,'e,'et) gmor) g h.
      (GraphsTG TG).comp X Y Z g h = gmor_comp (FST X) g h)` by
    simp[GraphsTG_def] >>
  irule fagt_11_17_aux_tag >> rpt conj_tac
  >- (rpt gen_tac >> PairCases_on `D` >> PairCases_on `E` >>
      simp_tac (srw_ss()) [tag_mono_def] >> strip_tac >>
      `wf_graph D0 /\ is_typed_graph TG D0 D1` by
        (qpat_x_assum `mono _ (D0,D1) _ m` mp_tac >> rpt (pop_assum kall_tac) >>
         simp[fagt_A_12_def, GraphsTG_def]) >>
      `is_typed_gmor TG D0 D1 A0 A1 m /\ gmor_inj D0 A0 m` by metis_tac[fagt_2_15_aux_19] >>
      `is_pushout Graphs (D0,A0,E0,A'0) (m,v) (n,f)` by
        (qspecl_then [`TG`,`(D0,D1)`,`(A0,A1)`,`(E0,E1)`,`(A'0,A'1)`,`m`,`v`,`n`,`f`]
           mp_tac fagt_3_33_aux_18 >> asm_rewrite_tac[] >> simp[]) >>
      `wf_graph E0 /\ is_typed_graph TG E0 E1 /\ is_typed_gmor TG D0 D1 E0 E1 v /\
       is_typed_gmor TG E0 E1 A'0 A'1 n` by
        (qpat_x_assum `is_pushout (GraphsTG TG) _ _ _` mp_tac >>
         rpt (pop_assum kall_tac) >> simp[fagt_2_16_def, GraphsTG_def]) >>
      qspecl_then [`A0`,`A'0`,`f`,`D0`,`E0`,`m`,`v`,`n`] mp_tac fagt_3_34_aux_9 >>
      impl_tac >- asm_rewrite_tac[] >>
      map_every (fn q => qpat_assum q (fn th =>
        rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]))
        [`Abbrev (B = _)`,`Abbrev (Cc = _)`,`Abbrev (u = _)`] >>
      strip_tac >>
      `is_gmor B D0 bs /\ is_gmor Cc E0 cs` by
        (qpat_x_assum `gmor_inj B D0 bs` mp_tac >> qpat_x_assum `gmor_inj Cc E0 cs` mp_tac >>
         rewrite_tac[fagt_2_4_inj_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
      drule fagt_3_34_aux_16 >>
      qpat_x_assum `gmor_comp B m bs = _` (fn th => assume_tac th >> mp_tac th) >>
      disch_then (strip_assume_tac o MATCH_MP fagt_3_34_aux_16) >> strip_tac >>
      `(!a. a IN D0.V ==> A1.fV (m.fV a) = D1.fV a) /\
       (!a. a IN D0.E ==> A1.fE (m.fE a) = D1.fE a) /\
       (!a. a IN E0.V ==> A'1.fV (n.fV a) = E1.fV a) /\
       (!a. a IN E0.E ==> A'1.fE (n.fE a) = E1.fE a)` by
        (qpat_x_assum `is_typed_gmor TG D0 D1 A0 A1 m` mp_tac >>
         qpat_x_assum `is_typed_gmor TG E0 E1 A'0 A'1 n` mp_tac >>
         rewrite_tac[fagt_2_6_mor_def] >> rpt strip_tac >> res_tac) >>
      `(!a. a IN B.V ==> bs.fV a IN D0.V) /\
       (!a. a IN Cc.V ==> cs.fV a IN E0.V) /\ (!a. a IN Cc.E ==> cs.fE a IN E0.E)` by
        (qpat_x_assum `is_gmor B D0 bs` mp_tac >> qpat_x_assum `is_gmor Cc E0 cs` mp_tac >>
         rewrite_tac[fagt_2_4_def] >> rpt strip_tac >> res_tac) >>
      `is_typed_gmor TG B tB D0 D1 bs /\ is_typed_gmor TG Cc tC E0 E1 cs` by
        (asm_rewrite_tac[fagt_2_6_mor_def] >> metis_tac[]) >>
      qexistsl_tac [`bs`,`cs`] >> asm_rewrite_tac[] >> rpt conj_tac
      >- metis_tac[fagt_2_15_aux_19]
      >- metis_tac[fagt_2_15_aux_19]
      >- (irule fagt_3_33_aux_22 >> asm_rewrite_tac[])
      >- (rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[] >>
          fs[fagt_2_6_mor_def])
      >- (rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[] >>
          fs[fagt_2_6_mor_def]))
  >- (simp_tac (srw_ss()) [tag_mono_def] >> metis_tac[fagt_2_15_aux_19])
  >- (irule fagt_3_33_aux_22 >> asm_rewrite_tac[] >>
      simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >>
      qspecl_then [`A0`,`A'0`,`f`] mp_tac fagt_3_34_aux_6 >>
      simp_tac bool_ss [Abbr `B`, Abbr `Cc`, Abbr `u`] >> asm_rewrite_tac[])
QED
