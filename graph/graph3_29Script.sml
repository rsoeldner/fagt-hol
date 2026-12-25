Theory graph3_29

Ancestors graph3_27u1 hlr4_6t hlr6_28a hlr5_2 hlr5_1 hlr6_2c2 graph3_34d graph3_34a graph3_33t graph3_20 agraph11_17 agraph11_11 hlr6_16 hlr6_19u1 hlr6_12 hlr6_9 hlr6_7 hlr6_6u1 hlr6_4 hlr6_1 hlr4_4 graph2_2 graph2_1 catA_1b catA_1 pred_set

(* aux for 3.29: initial pushouts over every morphism in the tagged category of typed graphs *)
Theorem fagt_3_29_aux_tg:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('vt,'et) graph) (A : ('v,'e) graph # ('v,'vt,'e,'et) gmor) A' f.
    wf_graph TG /\ A IN (GraphsTG TG).obj /\ A' IN (GraphsTG TG).obj /\
    f IN (GraphsTG TG).hom A A' ==>
    ?B0 C0 b0 u0 c0.
      is_initial_pushout (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG)) A A' (A,(f,A'))
        B0 C0 b0 u0 c0
Proof
  strip_tac >> rpt gen_tac >>
  PairCases_on `A` >> PairCases_on `A'` >> strip_tac >>
  `wf_graph A0 /\ is_typed_graph TG A0 A1 /\ wf_graph A'0 /\ is_typed_graph TG A'0 A'1 /\
   is_typed_gmor TG A0 A1 A'0 A'1 f` by
    (ntac 3 (pop_assum mp_tac) >> simp[GraphsTG_def]) >>
  `is_gmor A0 A'0 f` by fs[fagt_2_6_mor_def] >>
  qspecl_then [`A0`,`A'0`,`f`] mp_tac fagt_6_2_c2_aux_1 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `B = gbd2 A0 A'0 f` >> qabbrev_tac `Cc = gctx2 A0 A'0 f` >>
  qabbrev_tac `u = gbu2 A0 A'0 f` >>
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
  qspecl_then [`A0`,`A'0`,`f`] strip_assume_tac fagt_6_2_c2_aux_3 >>
  qspec_then `B` strip_assume_tac fagt_3_34_aux_4 >>
  qspec_then `Cc` strip_assume_tac fagt_3_34_aux_4 >>
  `(!a. a IN A0.V ==> A'1.fV (f.fV a) = A1.fV a) /\
   (!a. a IN A0.E ==> A'1.fE (f.fE a) = A1.fE a)` by
    (qpat_x_assum `is_typed_gmor TG A0 A1 A'0 A'1 f` mp_tac >>
     rewrite_tac[fagt_2_6_mor_def] >> rpt strip_tac >> res_tac) >>
  `(!a. a IN B.V ==> a IN A0.V /\ u.fV a IN Cc.V /\ u.fV a = f.fV a) /\
   (!e. e IN B.E ==> e IN A0.E /\ u.fE e IN Cc.E /\ u.fE e = f.fE e)` by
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
      qspecl_then [`A0`,`A'0`,`f`,`D0`,`E0`,`m`,`v`,`n`] mp_tac fagt_6_2_c2_aux_5 >>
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
      `(!a. a IN B.V ==> bs.fV a IN D0.V) /\ (!a. a IN B.E ==> bs.fE a IN D0.E) /\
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
      qspecl_then [`A0`,`A'0`,`f`] mp_tac fagt_6_2_c2_aux_4 >>
      simp_tac bool_ss [Abbr `B`, Abbr `Cc`, Abbr `u`] >> asm_rewrite_tac[])
QED

(* aux for 3.29: Thm 6.16 on the tagged category of an adhesive category, M = tagged monos, M' = all morphisms *)
Theorem fagt_3_29_aux_1:
  !(C : ('o,'m) cat) ts G0 D Gn d0 dn G0' k0 Gn' kn B Cc b0 u c0.
    is_category C /\ is_adhesive_category C /\
    (!X Y h. X IN (tag_cat C).obj /\ Y IN (tag_cat C).obj /\ h IN (tag_cat C).hom X Y ==>
       ?B0 C0 b1 u0 c1.
         is_initial_pushout (tag_cat C) (tag_mono C) X Y h B0 C0 b1 u0 c1) /\
    is_extension_over (tag_cat C) (tag_mono C) ts G0 D Gn d0 dn G0' k0 Gn' kn /\
    is_initial_pushout (tag_cat C) (tag_mono C) G0 G0' k0 B Cc b0 u c0 ==>
    derived_span (tag_cat C) (tag_mono C) ts G0 D Gn d0 dn /\
    is_extension_diagram (tag_cat C) (tag_mono C) (MAP FST ts) G0 G0' k0 Gn Gn' kn /\
    is_consistent (tag_cat C) (tag_mono C) ts G0 D Gn d0 dn G0' k0 /\
    ?b D' h l' r' c cn.
      b IN (tag_cat C).hom B D /\ b IN tag_mono C /\
      (tag_cat C).comp B D G0 d0 b = b0 /\
      is_pushout (tag_cat C) (D,G0,D',G0') (d0,h) (l',k0) /\
      is_pushout (tag_cat C) (D,Gn,D',Gn') (dn,h) (r',kn) /\
      is_initial_pushout (tag_cat C) (tag_mono C) D D' h B Cc b u c /\
      is_initial_pushout (tag_cat C) (tag_mono C) Gn Gn' kn B Cc
        ((tag_cat C).comp B D Gn dn b) u cn
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`tag_cat C`,`tag_mono C`,`UNIV`,`ts`,`G0`,`D`,`Gn`,`d0`,`dn`,
               `G0'`,`k0`,`Gn'`,`kn`,`B`,`Cc`,`b0`,`u`,`c0`] mp_tac fagt_6_16 >>
  impl_tac
  >- (simp[fagt_11_11_aux_3, fagt_3_20_aux_2, fagt_6_6_u1_def, fagt_6_6_u1_pb_def] >>
      metis_tac[]) >>
  simp[] >> metis_tac[]
QED

(* aux for 3.29: items 1-3 on the tagged category of an adhesive category with initial pushouts *)
Theorem fagt_3_29_aux_2:
  !(C : ('o,'m) cat) ts G0 D Gn d0 dn G0' k0 Gn' kn B Cc b0 u c0.
    is_category C /\ is_adhesive_category C /\
    (!X Y h. X IN (tag_cat C).obj /\ Y IN (tag_cat C).obj /\ h IN (tag_cat C).hom X Y ==>
       ?B0 C0 b1 u0 c1.
         is_initial_pushout (tag_cat C) (tag_mono C) X Y h B0 C0 b1 u0 c1) /\
    is_extension_over (tag_cat C) (tag_mono C) ts G0 D Gn d0 dn G0' k0 Gn' kn /\
    is_initial_pushout (tag_cat C) (tag_mono C) G0 G0' k0 B Cc b0 u c0 ==>
    is_extension_diagram (tag_cat C) (tag_mono C) (MAP FST ts) G0 G0' k0 Gn Gn' kn /\
    is_consistent (tag_cat C) (tag_mono C) ts G0 D Gn d0 dn G0' k0 /\
    derived_span (tag_cat C) (tag_mono C) ts G0 D Gn d0 dn /\
    ?b D' h l' r' c cn.
      is_direct_trans (tag_cat C) (tag_mono C) (G0,D,Gn,d0,dn) (G0',D',Gn')
        (k0,h,kn,l',r') /\
      is_pushout (tag_cat C) (D,G0,D',G0') (d0,h) (l',k0) /\
      is_pushout (tag_cat C) (D,Gn,D',Gn') (dn,h) (r',kn) /\
      b IN (tag_cat C).hom B D /\ b IN tag_mono C /\
      (tag_cat C).comp B D G0 d0 b = b0 /\
      is_pushout (tag_cat C) (B,D,Cc,D') (b,u) (c,h) /\
      is_pushout (tag_cat C) (B,Gn,Cc,Gn') ((tag_cat C).comp B D Gn dn b,u) (cn,kn) /\
      is_initial_pushout (tag_cat C) (tag_mono C) D D' h B Cc b u c /\
      is_initial_pushout (tag_cat C) (tag_mono C) Gn Gn' kn B Cc
        ((tag_cat C).comp B D Gn dn b) u cn
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_3_29_aux_1 >> strip_tac >> asm_rewrite_tac[] >>
  `is_category (tag_cat C) /\ is_adhesive_hlr_category (tag_cat C) (tag_mono C)`
    by simp[fagt_11_11_aux_3, fagt_3_20_aux_2] >>
  `G0 IN (tag_cat C).obj` by fs[fagt_6_1_def] >>
  `is_weak_adhesive_hlr_category (tag_cat C) (tag_mono C)` by
    metis_tac[fagt_6_4_aux_adh_weak] >>
  `(tag_cat C).id G0 IN tag_mono C` by
    (qpat_x_assum `is_initial_pushout _ _ G0 G0' k0 B Cc b0 u c0`
       (strip_assume_tac o REWRITE_RULE [fagt_6_1_def]) >>
     metis_tac[fagt_6_16_aux_id_M]) >>
  `d0 IN tag_mono C /\ dn IN tag_mono C` by
    metis_tac[fagt_6_28_aux_span_M, fagt_6_4_aux_adh_weak] >>
  qexistsl_tac [`b`,`D'`,`h`,`l'`,`r'`,`c`,`cn`] >> asm_rewrite_tac[] >>
  fs[fagt_6_1_def, fagt_5_2_def, fagt_5_1_def, fagt_A_17_def]
QED

(* aux for 3.29: the hypothesis of Thm 6.16 on initial pushouts, for the tagged category of typed graphs *)
Theorem fagt_3_29_aux_tg2:
  !(TG : ('v,'e) graph).
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG ==>
    !(X : ('v,'e) graph # ('v,'v,'e,'e) gmor) Y h.
      X IN (tag_cat (GraphsTG TG)).obj /\ Y IN (tag_cat (GraphsTG TG)).obj /\
      h IN (tag_cat (GraphsTG TG)).hom X Y ==>
      ?B0 C0 b1 u0 c1.
        is_initial_pushout (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
          X Y h B0 C0 b1 u0 c1
Proof
  rpt strip_tac >> fs[fagt_11_11_aux_1] >> rw[] >>
  metis_tac[fagt_3_29_aux_tg]
QED

(* Thm 3.29 p57 l3 | deps: Def 3.27-u1, Def 3.1, Def 3.2, Thm 4.6, Def 6.1, Def 6.7, Def 6.9, Def 6.12, Thm 6.16, Claim 6.2-c2 | proof: own *)
Theorem fagt_3_29:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  (!ts (G0 : ('v,'e) graph) D Gn d0 dn G0' k0 Gn' kn B Cc b0 u c0.
     is_extension_over (tag_cat Graphs) (tag_mono Graphs) ts G0 D Gn d0 dn G0' k0 Gn' kn /\
     g_boundary_context G0 G0' k0 B Cc b0 u c0 ==>
     g_extension_diagram (MAP FST ts) G0 G0' k0 Gn Gn' kn /\
     g_consistent ts G0 D Gn d0 dn G0' k0 /\
     derived_span (tag_cat Graphs) (tag_mono Graphs) ts G0 D Gn d0 dn /\
     ?b D' h l' r' c cn.
       is_direct_trans (tag_cat Graphs) (tag_mono Graphs) (G0,D,Gn,d0,dn) (G0',D',Gn')
         (k0,h,kn,l',r') /\
       is_pushout (tag_cat Graphs) (D,G0,D',G0') (d0,h) (l',k0) /\
       is_pushout (tag_cat Graphs) (D,Gn,D',Gn') (dn,h) (r',kn) /\
       b IN (tag_cat Graphs).hom B D /\ b IN tag_mono Graphs /\
       (tag_cat Graphs).comp B D G0 d0 b = b0 /\
       is_pushout (tag_cat Graphs) (B,D,Cc,D') (b,u) (c,h) /\
       is_pushout (tag_cat Graphs) (B,Gn,Cc,Gn') ((tag_cat Graphs).comp B D Gn dn b,u) (cn,kn) /\
       g_boundary_context D D' h B Cc b u c /\
       g_boundary_context Gn Gn' kn B Cc ((tag_cat Graphs).comp B D Gn dn b) u cn) /\
  (!(TG : ('v,'e) graph) ts (G0 : ('v,'e) graph # ('v,'v,'e,'e) gmor) D Gn d0 dn G0' k0
     Gn' kn B Cc b0 u c0.
     wf_graph TG /\
     is_extension_over (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
       ts G0 D Gn d0 dn G0' k0 Gn' kn /\
     tg_boundary_context TG G0 G0' k0 B Cc b0 u c0 ==>
     tg_extension_diagram TG (MAP FST ts) G0 G0' k0 Gn Gn' kn /\
     tg_consistent TG ts G0 D Gn d0 dn G0' k0 /\
     derived_span (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG)) ts G0 D Gn d0 dn /\
     ?b D' h l' r' c cn.
       is_direct_trans (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
         (G0,D,Gn,d0,dn) (G0',D',Gn') (k0,h,kn,l',r') /\
       is_pushout (tag_cat (GraphsTG TG)) (D,G0,D',G0') (d0,h) (l',k0) /\
       is_pushout (tag_cat (GraphsTG TG)) (D,Gn,D',Gn') (dn,h) (r',kn) /\
       b IN (tag_cat (GraphsTG TG)).hom B D /\ b IN tag_mono (GraphsTG TG) /\
       (tag_cat (GraphsTG TG)).comp B D G0 d0 b = b0 /\
       is_pushout (tag_cat (GraphsTG TG)) (B,D,Cc,D') (b,u) (c,h) /\
       is_pushout (tag_cat (GraphsTG TG)) (B,Gn,Cc,Gn')
         ((tag_cat (GraphsTG TG)).comp B D Gn dn b,u) (cn,kn) /\
       tg_boundary_context TG D D' h B Cc b u c /\
       tg_boundary_context TG Gn Gn' kn B Cc ((tag_cat (GraphsTG TG)).comp B D Gn dn b) u cn)
Proof
  strip_tac >> conj_tac >> rpt gen_tac >> strip_tac >>
  fs[fagt_3_27_u1_def, fagt_3_27_u1_boundary_def, fagt_3_27_u1_consistent_def,
     fagt_3_27_u1_typed_def, fagt_3_27_u1_tboundary_def, fagt_3_27_u1_tconsistent_def]
  >- (`is_category (Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat) /\
       is_adhesive_category (Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat)`
        by simp[fagt_2_12_c2, fagt_4_6] >>
      irule fagt_3_29_aux_2 >> asm_rewrite_tac[] >>
      metis_tac[fagt_6_2_c2]) >>
  `is_category (GraphsTG TG : (('v,'v,'e,'e) gmor,
                               ('v,'e) graph # ('v,'v,'e,'e) gmor) cat) /\
   is_adhesive_category (GraphsTG TG : (('v,'v,'e,'e) gmor,
                               ('v,'e) graph # ('v,'v,'e,'e) gmor) cat)`
    by simp[fagt_2_12_c3, fagt_4_6] >>
  qspec_then `TG` mp_tac fagt_3_29_aux_tg2 >> asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`GraphsTG TG`,`ts`,`G0`,`D`,`Gn`,`d0`,`dn`,`G0'`,`k0`,`Gn'`,`kn`,
               `B`,`Cc`,`b0`,`u`,`c0`] mp_tac fagt_3_29_aux_2 >>
  impl_tac >- asm_rewrite_tac[] >> simp[]
QED
