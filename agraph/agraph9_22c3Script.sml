Theory agraph9_22c3

Ancestors algB_11on agraph9_22u3 hlr7_18c1 agraph4_11c10b agraph8_16 agraph8_12 hlr4_26c3 hlr4_1b hlr5_27 hlr4_11c6 agraph4_11c9 agraph4_11c8 agraph8_10 agraph8_8 agraph8_7
  agraph8_6 agraph8_4 agraph8_1 algB_11c1 algB_11 algB_8 algB_7 catA_1b catA_1 graph2_2b graph2_2 pred_set

(* aux for 9.22-c3: graph nodes V, att-edges E from v to d, no graph edges, data nodes of D *)
Definition g9c3_def:
  g9c3 Sd (D : ('d,'o,'s) alg) (v : 'vg) (d : 'd) (V : 'vg set) (E : 'ena set) =
    ((<| VG := V ; EG := ({} : 'eg set) ; VD := BIGUNION (IMAGE D.carrier Sd) ;
         ENA := E ; EEA := ({} : 'eea set) ;
         sourceG := (\e. v) ; targetG := (\e. v) ; sourceNA := (\e. v) ;
         targetNA := (\e. d) ; sourceEA := (\e. ARB) ; targetEA := (\e. d) |>), D)
End

(* aux for 9.22-c3: the typing, nodes to the source of att, edges to att, data to zc of their sort *)
Definition t9c3_def:
  t9c3 zc Sd (D : ('d,'o,'s) alg) (TG : ('eea,'eg,'ena,'s,'vg) egraph) att
       (V : 'vg set) (E : 'ena set) =
    (<| fVG := (\x. if x IN V then TG.sourceNA att else ARB) ;
        fVD := (\x. if x IN BIGUNION (IMAGE D.carrier Sd)
                    then zc (@s. s IN Sd /\ x IN D.carrier s) else ARB) ;
        fEG := (\e : 'eg. ARB) ;
        fENA := (\e. if e IN E then att else ARB) ;
        fEEA := (\e : 'eea. ARB) |>,
     (\s x. if x IN D.carrier s then zc s else ARB))
End

(* aux for 9.22-c3: inclusion on nodes, f on att-edges, identity on data *)
Definition m9c3_def:
  m9c3 Sd (D : ('d,'o,'s) alg) (V : 'vg set) (E : 'ena set) (f : 'ena -> 'ena) =
    (<| fVG := (\x. if x IN V then x else ARB) ;
        fVD := (\x. if x IN BIGUNION (IMAGE D.carrier Sd) then x else ARB) ;
        fEG := (\e : 'eg. ARB) ;
        fENA := (\e. if e IN E then f e else ARB) ;
        fEEA := (\e : 'eea. ARB) |>,
     (\s x. if x IN D.carrier s then x else ARB))
End

(* aux for 9.22-c3: the hypotheses on the data and the type graph *)
Definition h9c3_def:
  h9c3 SIG Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) (D : ('d,'o,'s) alg) s0 d att <=>
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\ is_alg SIG D /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D.carrier s1) (D.carrier s2)) /\
    s0 IN Sd /\ d IN D.carrier s0 /\ att IN TG.ENA /\ TG.targetNA att = zc s0
End

(* aux for 9.22-c3: the typed graph with nodes V and att-edges E *)
Definition o9c3_def:
  o9c3 zc Sd D TG att v d V E = (g9c3 Sd D v d V E, t9c3 zc Sd D TG att V E)
End

(* aux for 9.22-c3: the sort of a data node is unique *)
Theorem fagt_9_22_c3_aux_sel:
  !Sd (D : ('d,'o,'s) alg) s x.
    s IN Sd /\ x IN D.carrier s /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D.carrier s1) (D.carrier s2)) ==>
    (@s'. s' IN Sd /\ x IN D.carrier s') = s
Proof
  rpt strip_tac >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> CCONTR_TAC >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 9.22-c3: the graphs are typed attributed graphs *)
Theorem fagt_9_22_c3_aux_obj:
  !SIG Sd zc TG D s0 d att v V E.
    h9c3 SIG Sd zc TG D s0 d att /\ (E = {} \/ v IN V) ==>
    o9c3 zc Sd D TG att v d V E IN (AGraphs_ATG SIG Sd zc TG).obj
Proof
  rpt gen_tac >> simp[h9c3_def, o9c3_def] >> strip_tac >>
  `is_attr_graph SIG Sd TG (final_alg_on zc SIG)` by fs[fagt_8_7_atg_def] >>
  `is_alg SIG (final_alg_on zc SIG)` by metis_tac[final_alg_on_is_alg] >>
  `is_hom SIG D (final_alg_on zc SIG) (\s x. if x IN D.carrier s then zc s else ARB)` by
    metis_tac[final_alg_on_hom] >>
  `Sd SUBSET SIG.sorts /\ wf_egraph TG /\
   TG.VD = BIGUNION (IMAGE (final_alg_on zc SIG).carrier Sd)` by fs[fagt_8_4_def] >>
  `TG.sourceNA att IN TG.VG` by fs[fagt_8_1_def] >>
  `!x s. s IN Sd /\ x IN D.carrier s ==> (@s'. s' IN Sd /\ x IN D.carrier s') = s` by
    (rpt strip_tac >> irule fagt_9_22_c3_aux_sel >> ASM_REWRITE_TAC []) >>
  `!s. s IN Sd ==> (final_alg_on zc SIG).carrier s = {zc s}` by
    fs[final_alg_on_carrier, SUBSET_DEF] >>
  `!s. s IN Sd ==> zc s IN TG.VD` by
    (rw[] >> simp[PULL_EXISTS] >> qexists_tac `s` >> simp[]) >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> zc s1 <> zc s2` by
    (`INJ zc SIG.sorts UNIV` by fs[fagt_8_7_atg_def] >>
     fs[INJ_DEF, SUBSET_DEF] >> metis_tac[]) >>
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def,
       fagt_8_1_def, fagt_8_1_egmor_def, g9c3_def, t9c3_def] >>
  rw[] >> fs[PULL_EXISTS] >>
  TRY (qexists_tac `s0` >> simp[] >> NO_TAC) >>
  fs[fagt_8_1_def, PULL_EXISTS] >>
  TRY (rw[] >> NO_TAC) >>
  TRY (metis_tac[] >> NO_TAC) >>
  rw[] >> fs[SUBSET_DEF] >>
  rename1 `v1 IN D.carrier s1` >> qexists_tac `s1` >>
  `(@s. s IN Sd /\ v1 IN D.carrier s) = s1` by metis_tac[] >> simp[]
QED

(* aux for 9.22-c3: identities are the inclusion morphisms *)
Theorem fagt_9_22_c3_aux_id:
  !SIG Sd D v d V E.
    (AGraphs SIG Sd).id (g9c3 Sd D v d V E) = m9c3 Sd D V E I
Proof
  simp[fagt_8_6_def, egmor_id_def, m9c3_def, g9c3_def, egmor_component_equality,
       FUN_EQ_THM]
QED

(* aux for 9.22-c3: composites of inclusion morphisms *)
Theorem fagt_9_22_c3_aux_comp:
  !SIG Sd D v d V1 E1 V2 E2 Q R f g.
    V1 SUBSET V2 /\ (!e. e IN E1 ==> f e IN E2) ==>
    (AGraphs SIG Sd).comp (g9c3 Sd D v d V1 E1) Q R (m9c3 Sd D V2 E2 g) (m9c3 Sd D V1 E1 f) =
    m9c3 Sd D V1 E1 (g o f)
Proof
  rpt strip_tac >>
  simp[fagt_8_6_def, egmor_comp_def, m9c3_def, g9c3_def, egmor_component_equality,
       FUN_EQ_THM] >> rw[] >> fs[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 9.22-c3: the inclusion morphisms are morphisms of AGraphs_ATG *)
Theorem fagt_9_22_c3_aux_hom:
  !SIG Sd zc TG D s0 d att v V E V' E' f.
    h9c3 SIG Sd zc TG D s0 d att /\ (E = {} \/ v IN V) /\ (E' = {} \/ v IN V') /\
    V SUBSET V' /\ (!e. e IN E ==> f e IN E') ==>
    (o9c3 zc Sd D TG att v d V E, (m9c3 Sd D V E f, o9c3 zc Sd D TG att v d V' E')) IN
      (AGraphs_ATG SIG Sd zc TG).hom (o9c3 zc Sd D TG att v d V E) (o9c3 zc Sd D TG att v d V' E')
Proof
  rpt gen_tac >> strip_tac >>
  `o9c3 zc Sd D TG att v d V E IN (AGraphs_ATG SIG Sd zc TG).obj /\
   o9c3 zc Sd D TG att v d V' E' IN (AGraphs_ATG SIG Sd zc TG).obj` by
    metis_tac[fagt_9_22_c3_aux_obj] >>
  `is_alg SIG D /\ s0 IN Sd /\ d IN D.carrier s0` by fs[h9c3_def] >>
  `is_hom SIG D D (\s x. if x IN D.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  ntac 2 (pop_assum mp_tac) >> ntac 3 (pop_assum mp_tac) >> ntac 2 (pop_assum mp_tac) >>
  simp[fagt_8_8_def, fagt_A_5_def, o9c3_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  rpt strip_tac >>
  simp[fagt_8_1_egmor_def, egmor_comp_def, t9c3_def, m9c3_def, g9c3_def,
       egmor_component_equality, FUN_EQ_THM, PULL_EXISTS] >>
  rw[] >> gvs[SUBSET_DEF, g9c3_def] >> metis_tac[]
QED

(* aux for 9.22-c3: the morphism of AGraphs_ATG given by m9c3 *)
Definition mor9c3_def:
  mor9c3 zc Sd D TG att v d V E V' E' f =
    (o9c3 zc Sd D TG att v d V E, (m9c3 Sd D V E f, o9c3 zc Sd D TG att v d V' E'))
End

(* aux for 9.22-c3: with no att-edges the edge map does not matter *)
Theorem fagt_9_22_c3_aux_noedge:
  !Sd D V f. m9c3 Sd D V {} f = m9c3 Sd D V {} I
Proof
  simp[m9c3_def]
QED

(* aux for 9.22-c3: identities of AGraphs_ATG on the graphs *)
Theorem fagt_9_22_c3_aux_sid:
  !SIG Sd zc TG D att v d V E.
    (AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d V E) =
    mor9c3 zc Sd D TG att v d V E V E I
Proof
  simp[fagt_8_8_def, fagt_A_5_def, mor9c3_def] >>
  simp[o9c3_def, fagt_9_22_c3_aux_id]
QED

(* aux for 9.22-c3: composites in AGraphs_ATG of the morphisms *)
Theorem fagt_9_22_c3_aux_scomp:
  !SIG Sd zc TG D att v d V1 E1 V2 E2 V3 E3 f g.
    V1 SUBSET V2 /\ (!e. e IN E1 ==> f e IN E2) ==>
    (AGraphs_ATG SIG Sd zc TG).comp (o9c3 zc Sd D TG att v d V1 E1) (o9c3 zc Sd D TG att v d V2 E2)
      (o9c3 zc Sd D TG att v d V3 E3)
      (mor9c3 zc Sd D TG att v d V2 E2 V3 E3 g) (mor9c3 zc Sd D TG att v d V1 E1 V2 E2 f) =
    mor9c3 zc Sd D TG att v d V1 E1 V3 E3 (g o f)
Proof
  rpt strip_tac >> simp[fagt_8_8_def, fagt_A_5_def, mor9c3_def] >>
  simp[o9c3_def] >> irule fagt_9_22_c3_aux_comp >> simp[]
QED

(* aux for 9.22-c3: the morphism depends on the edge map only on E *)
Theorem fagt_9_22_c3_aux_ext:
  !zc Sd D TG att v d V E V' E' f g.
    (!e. e IN E ==> f e = g e) ==>
    mor9c3 zc Sd D TG att v d V E V' E' f = mor9c3 zc Sd D TG att v d V E V' E' g
Proof
  rw[mor9c3_def, m9c3_def, egmor_component_equality, FUN_EQ_THM] >> rw[]
QED

(* aux for 9.22-c3: an isomorphism between the graphs is bijective on att-edges *)
Theorem fagt_9_22_c3_aux_iso:
  !SIG Sd zc TG D att v d V E V' E' f.
    INJ zc SIG.sorts UNIV /\
    iso (AGraphs_ATG SIG Sd zc TG) (o9c3 zc Sd D TG att v d V E) (o9c3 zc Sd D TG att v d V' E')
      (mor9c3 zc Sd D TG att v d V E V' E' f) ==>
    BIJ (\e. if e IN E then f e else ARB) E E'
Proof
  rpt gen_tac >> simp[o9c3_def, mor9c3_def] >> strip_tac >>
  drule_all fagt_4_11_c10_aux_27 >> strip_tac >>
  drule fagt_4_11_c10_aux_30 >> strip_tac >>
  imp_res_tac fagt_4_11_c10_aux_38 >>
  fs[m9c3_def, g9c3_def]
QED

(* aux for 9.22-c3: a cone over the square (2) factors through the empty graph *)
Theorem fagt_9_22_c3_aux_pbmed:
  !SIG Sd zc TG D s0 d att v V1 E1 V2 E2 f XG hm km.
    h9c3 SIG Sd zc TG D s0 d att /\ V1 SUBSET V2 /\ (!e. e IN E1 ==> f e IN E2) /\
    hm IN (AGraphs SIG Sd).hom XG (g9c3 Sd D v d {} {}) /\
    km IN (AGraphs SIG Sd).hom XG (g9c3 Sd D v d V1 E1) /\
    (AGraphs SIG Sd).comp XG (g9c3 Sd D v d V1 E1) (g9c3 Sd D v d V2 E2)
      (m9c3 Sd D V1 E1 f) km =
    (AGraphs SIG Sd).comp XG (g9c3 Sd D v d {} {}) (g9c3 Sd D v d V2 E2)
      (m9c3 Sd D {} {} I) hm ==>
    (AGraphs SIG Sd).comp XG (g9c3 Sd D v d {} {}) (g9c3 Sd D v d V1 E1)
      (m9c3 Sd D {} {} I) hm = km
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_8_12_aux_commpt >> strip_tac >>
  imp_res_tac fagt_8_12_aux_homarb >>
  qspecl_then [`SIG`,`Sd`,`XG`,`g9c3 Sd D v d {} {}`,`g9c3 Sd D v d V1 E1`,
               `m9c3 Sd D {} {} I`,`hm`,`km`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (fn th => REWRITE_TAC [th]) >>
  qpat_x_assum `hm IN _` mp_tac >> qpat_x_assum `km IN _` mp_tac >>
  rpt (qpat_x_assum `!v. _` mp_tac) >> rpt (qpat_x_assum `!s x. _` mp_tac) >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def,
       g9c3_def, m9c3_def, PULL_EXISTS] >>
  rpt strip_tac >> rw[] >> metis_tac[]
QED

(* aux for 9.22-c3: mor9c3 is a morphism of AGraphs_ATG *)
Theorem fagt_9_22_c3_aux_mhom:
  !SIG Sd zc TG D s0 d att v V E V' E' f.
    h9c3 SIG Sd zc TG D s0 d att /\ (E = {} \/ v IN V) /\ (E' = {} \/ v IN V') /\
    V SUBSET V' /\ (!e. e IN E ==> f e IN E') ==>
    mor9c3 zc Sd D TG att v d V E V' E' f IN
      (AGraphs_ATG SIG Sd zc TG).hom (o9c3 zc Sd D TG att v d V E) (o9c3 zc Sd D TG att v d V' E')
Proof
  rpt strip_tac >> REWRITE_TAC [mor9c3_def] >> irule fagt_9_22_c3_aux_hom >>
  metis_tac[]
QED

(* aux for 9.22-c3: with no att-edges in the source the edge map does not matter *)
Theorem fagt_9_22_c3_aux_mnoedge:
  !zc Sd D TG att v d V V' E' f.
    mor9c3 zc Sd D TG att v d V {} V' E' f = mor9c3 zc Sd D TG att v d V {} V' E' I
Proof
  rpt gen_tac >> irule fagt_9_22_c3_aux_ext >> simp[]
QED

(* aux for 9.22-c3: inclusions injective on att-edges are in M *)
Theorem fagt_9_22_c3_aux_M:
  !SIG Sd zc TG D s0 d att v V E V' E' f.
    h9c3 SIG Sd zc TG D s0 d att /\ (E = {} \/ v IN V) /\ (E' = {} \/ v IN V') /\
    V SUBSET V' /\ INJ f E E' ==>
    mor9c3 zc Sd D TG att v d V E V' E' f IN agraphs_atg_M SIG Sd zc TG
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by fs[h9c3_def, fagt_8_7_atg_def] >>
  `mor9c3 zc Sd D TG att v d V E V' E' f IN
     (AGraphs_ATG SIG Sd zc TG).hom (o9c3 zc Sd D TG att v d V E) (o9c3 zc Sd D TG att v d V' E')` by
    (irule fagt_9_22_c3_aux_mhom >> fs[INJ_DEF] >> metis_tac[]) >>
  pop_assum mp_tac >> simp[mor9c3_def, o9c3_def, fagt_4_11_c8_aux_hom] >> strip_tac >>
  simp[fagt_8_16_aux_10, atg_M_def, fagt_8_10_typed_def, fagt_8_10_def] >>
  fs[fagt_8_7_mor_def] >>
  simp[m9c3_def, g9c3_def, INJ_DEF, BIJ_DEF, SURJ_DEF] >> fs[INJ_DEF, SUBSET_DEF] >>
  rw[] >> TRY (qexists_tac `x` >> simp[] >> NO_TAC) >> metis_tac[NOT_IN_EMPTY]
QED

(* aux for 9.22-c3: the morphisms are in M'_3 *)
Theorem fagt_9_22_c3_aux_M3:
  !SIG Sd zc TG D s0 d att v V E V' E' f.
    h9c3 SIG Sd zc TG D s0 d att /\ (E = {} \/ v IN V) /\ (E' = {} \/ v IN V') /\
    V SUBSET V' /\ (!e. e IN E ==> f e IN E') ==>
    mor9c3 zc Sd D TG att v d V E V' E' f IN agM3p SIG Sd zc TG
Proof
  rpt gen_tac >> strip_tac >>
  `mor9c3 zc Sd D TG att v d V E V' E' f IN
     (AGraphs_ATG SIG Sd zc TG).hom (o9c3 zc Sd D TG att v d V E) (o9c3 zc Sd D TG att v d V' E')` by
    (irule fagt_9_22_c3_aux_mhom >> metis_tac[]) >>
  pop_assum mp_tac >>
  simp[agM3p_def, mor9c3_def, o9c3_def, m9c3_def, g9c3_def, INJ_DEF] >>
  fs[SUBSET_DEF]
QED

(* aux for 9.22-c3: the square (2) is a pullback *)
Theorem fagt_9_22_c3_aux_pb:
  !SIG Sd zc TG D s0 d att v a1 a2.
    h9c3 SIG Sd zc TG D s0 d att ==>
    is_pullback (AGraphs_ATG SIG Sd zc TG)
      (o9c3 zc Sd D TG att v d {} {}, o9c3 zc Sd D TG att v d {} {},
       o9c3 zc Sd D TG att v d {v} {a1; a2}, o9c3 zc Sd D TG att v d {v} {a1})
      (mor9c3 zc Sd D TG att v d {v} {a1; a2} {v} {a1} (K a1),
       mor9c3 zc Sd D TG att v d {} {} {v} {a1} I)
      ((AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {}),
       mor9c3 zc Sd D TG att v d {} {} {v} {a1; a2} I)
Proof
  rpt gen_tac >> strip_tac >>
  `!V E. (E = {} \/ v IN V) ==> o9c3 zc Sd D TG att v d V E IN (AGraphs_ATG SIG Sd zc TG).obj` by
    metis_tac[fagt_9_22_c3_aux_obj] >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `!V E V' E' f. (E = {} \/ v IN V) /\ (E' = {} \/ v IN V') /\ V SUBSET V' /\
       (!e. e IN E ==> f e IN E') ==>
       mor9c3 zc Sd D TG att v d V E V' E' f IN
       (AGraphs_ATG SIG Sd zc TG).hom (o9c3 zc Sd D TG att v d V E) (o9c3 zc Sd D TG att v d V' E')` by
    (rpt strip_tac >> irule fagt_9_22_c3_aux_mhom >> metis_tac[]) >>
  `(AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {}) IN
     (AGraphs_ATG SIG Sd zc TG).hom (o9c3 zc Sd D TG att v d {} {}) (o9c3 zc Sd D TG att v d {} {})` by
    fs[fagt_2_10_def] >>
  `!X y. X IN (AGraphs_ATG SIG Sd zc TG).obj /\
         y IN (AGraphs_ATG SIG Sd zc TG).hom X (o9c3 zc Sd D TG att v d {} {}) ==>
         (AGraphs_ATG SIG Sd zc TG).comp X (o9c3 zc Sd D TG att v d {} {}) (o9c3 zc Sd D TG att v d {} {})
           ((AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {})) y = y` by
    (rpt strip_tac >> fs[fagt_2_10_def]) >>
  simp[fagt_2_22_def] >> conj_tac
  >- (simp[fagt_9_22_c3_aux_sid, fagt_9_22_c3_aux_scomp] >>
      irule fagt_9_22_c3_aux_ext >> simp[]) >>
  rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `h` >> simp[] >>
      qpat_x_assum `h IN _` (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_8_8_def, fagt_A_5_def]) >>
      qpat_x_assum `k IN _` (strip_assume_tac o SIMP_RULE (srw_ss()) [fagt_8_8_def, fagt_A_5_def]) >>
      gvs[] >>
      qpat_x_assum `_ = _` mp_tac >>
      simp[fagt_8_8_def, fagt_A_5_def, mor9c3_def] >> simp[o9c3_def] >> strip_tac >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`D`,`s0`,`d`,`att`,`v`,`{v}`,`{a1; a2}`,`{v}`,`{a1}`,
                   `K a1`,`FST X`,`m`,`m'`] mp_tac fagt_9_22_c3_aux_pbmed >>
      impl_tac
      >- (simp[SUBSET_DEF] >> fs[o9c3_def] >>
          qpat_x_assum `(AGraphs_ATG SIG Sd zc TG).comp X _ _ _ _ = _` mp_tac >>
          simp[fagt_8_8_def, fagt_A_5_def, mor9c3_def, o9c3_def]) >>
      simp[]) >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 9.22-c3: a pushout along an identity of an M-graph inclusion is an isomorphism *)
Theorem fagt_9_22_c3_aux_poiso:
  !SIG Sd zc TG D s0 d att v V E V' E' f E0 g h.
    h9c3 SIG Sd zc TG D s0 d att /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (E0,E0,o9c3 zc Sd D TG att v d V E,o9c3 zc Sd D TG att v d V' E')
      ((AGraphs_ATG SIG Sd zc TG).id E0, g) (mor9c3 zc Sd D TG att v d V E V' E' f, h) ==>
    BIJ (\e. if e IN E then f e else ARB) E E'
Proof
  rpt strip_tac >>
  `E0 IN (AGraphs_ATG SIG Sd zc TG).obj` by fs[fagt_2_16_def] >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `iso (AGraphs_ATG SIG Sd zc TG) E0 E0 ((AGraphs_ATG SIG Sd zc TG).id E0)` by
    metis_tac[fagt_7_18_c1_aux_iso_id] >>
  drule_all fagt_4_26_c3_aux_2 >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by fs[h9c3_def, fagt_8_7_atg_def] >>
  irule fagt_9_22_c3_aux_iso >> metis_tac[]
QED

(* aux for 9.22-c3: the data algebra of a typed attributed graph has disjoint carriers on Sd *)
Theorem fagt_9_22_c3_aux_disj:
  !SIG Sd zc TG G (D : ('s,'o,'s) alg) t.
    INJ zc SIG.sorts UNIV /\ ((G,D),t) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    !s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D.carrier s1) (D.carrier s2)
Proof
  rpt gen_tac >> simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  strip_tac >> rpt strip_tac >> simp[DISJOINT_DEF, EXTENSION] >> CCONTR_TAC >> fs[] >>
  `SND t s1 x IN (final_alg_on zc SIG).carrier s1 /\ SND t s2 x IN (final_alg_on zc SIG).carrier s2` by
    fs[fagt_B_8_def] >>
  `(FST t).fVD x = SND t s1 x /\ (FST t).fVD x = SND t s2 x` by metis_tac[] >>
  `Sd SUBSET SIG.sorts` by fs[fagt_8_4_def] >>
  `s1 IN SIG.sorts /\ s2 IN SIG.sorts` by fs[SUBSET_DEF] >>
  fs[final_alg_on_carrier] >> fs[INJ_DEF] >> metis_tac[]
QED

(* Claim 9.22-c3 p198 l36 | deps: Def 5.27, Def 9.20, Def 8.10, Fact 8.12, Fact 8.14 | proof: book *)
Theorem fagt_9_22_c3:
  !SIG Sd zc TG D s0 d att v a1 a2.
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\ is_alg SIG D /\
    (?G t. ((G,D),t) IN (AGraphs_ATG SIG Sd zc TG).obj) /\
    s0 IN Sd /\ d IN D.carrier s0 /\ att IN TG.ENA /\ TG.targetNA att = zc s0 /\ a1 <> a2 ==>
    let C = AGraphs_ATG SIG Sd zc TG;
        E0 = o9c3 zc Sd D TG att v d {} {};
        Cg = o9c3 zc Sd D TG att v d {v} {a1};
        Dg = o9c3 zc Sd D TG att v d {v} {a1; a2};
        Fg = o9c3 zc Sd D TG att v d {v} {a1};
        l = mor9c3 zc Sd D TG att v d {} {} {v} {a1} I;
        s = mor9c3 zc Sd D TG att v d {} {} {v} {a1; a2} I;
        vv = mor9c3 zc Sd D TG att v d {} {} {v} {a1} I;
        u = mor9c3 zc Sd D TG att v d {v} {a1} {v} {a1; a2} I;
        w = mor9c3 zc Sd D TG att v d {v} {a1; a2} {v} {a1} (K a1)
    in
      l IN agraphs_atg_M SIG Sd zc TG /\ w IN agM3p SIG Sd zc TG /\
      is_pushout C (E0,E0,Cg,Fg) (C.comp E0 E0 E0 (C.id E0) (C.id E0), l)
        (C.comp Cg Dg Fg w u, vv) /\
      is_pullback C (E0,E0,Dg,Fg) (w,vv) (C.id E0, s) /\
      ~is_pushout C (E0,E0,Cg,Dg) (C.id E0, l) (u, s) /\
      ~is_pushout C (E0,E0,Dg,Fg) (C.id E0, s) (w, vv) /\
      ~has_M_Mprime_po_pb_decomp C (agraphs_atg_M SIG Sd zc TG) (agM3p SIG Sd zc TG)
Proof
  rpt gen_tac >> strip_tac >>
  `h9c3 SIG Sd zc TG D s0 d att` by
    (`INJ zc SIG.sorts UNIV` by fs[fagt_8_7_atg_def] >>
     simp[h9c3_def] >> metis_tac[fagt_9_22_c3_aux_disj]) >>
  simp_tac bool_ss [LET_THM] >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by
    metis_tac[fagt_4_11_c9_aux_cat, fagt_9_22_c3_aux_obj] >>
  `!V E. (E = {} \/ v IN V) ==> o9c3 zc Sd D TG att v d V E IN (AGraphs_ATG SIG Sd zc TG).obj` by
    metis_tac[fagt_9_22_c3_aux_obj] >>
  `!V E V' E' f. (E = {} \/ v IN V) /\ (E' = {} \/ v IN V') /\ V SUBSET V' /\
       (!e. e IN E ==> f e IN E') ==>
       mor9c3 zc Sd D TG att v d V E V' E' f IN
       (AGraphs_ATG SIG Sd zc TG).hom (o9c3 zc Sd D TG att v d V E) (o9c3 zc Sd D TG att v d V' E')` by
    (rpt strip_tac >> irule fagt_9_22_c3_aux_mhom >> metis_tac[]) >>
  `mor9c3 zc Sd D TG att v d {} {} {v} {a1} I IN agraphs_atg_M SIG Sd zc TG` by
    (irule fagt_9_22_c3_aux_M >> simp[] >> metis_tac[]) >>
  `mor9c3 zc Sd D TG att v d {v} {a1; a2} {v} {a1} (K a1) IN agM3p SIG Sd zc TG` by
    (irule fagt_9_22_c3_aux_M3 >> simp[] >> metis_tac[]) >>
  `is_pullback (AGraphs_ATG SIG Sd zc TG)
      (o9c3 zc Sd D TG att v d {} {}, o9c3 zc Sd D TG att v d {} {},
       o9c3 zc Sd D TG att v d {v} {a1; a2}, o9c3 zc Sd D TG att v d {v} {a1})
      (mor9c3 zc Sd D TG att v d {v} {a1; a2} {v} {a1} (K a1),
       mor9c3 zc Sd D TG att v d {} {} {v} {a1} I)
      ((AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {}),
       mor9c3 zc Sd D TG att v d {} {} {v} {a1; a2} I)` by
    metis_tac[fagt_9_22_c3_aux_pb] >>
  `(AGraphs_ATG SIG Sd zc TG).comp (o9c3 zc Sd D TG att v d {v} {a1})
      (o9c3 zc Sd D TG att v d {v} {a1; a2}) (o9c3 zc Sd D TG att v d {v} {a1})
      (mor9c3 zc Sd D TG att v d {v} {a1; a2} {v} {a1} (K a1))
      (mor9c3 zc Sd D TG att v d {v} {a1} {v} {a1; a2} I) =
    (AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {v} {a1})` by
    (simp[fagt_9_22_c3_aux_scomp, fagt_9_22_c3_aux_sid] >>
     irule fagt_9_22_c3_aux_ext >> simp[]) >>
  `(AGraphs_ATG SIG Sd zc TG).comp (o9c3 zc Sd D TG att v d {} {}) (o9c3 zc Sd D TG att v d {} {})
      (o9c3 zc Sd D TG att v d {} {}) ((AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {}))
      ((AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {})) =
    (AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {})` by
    (simp[fagt_9_22_c3_aux_scomp, fagt_9_22_c3_aux_sid] >>
     irule fagt_9_22_c3_aux_ext >> simp[]) >>
  `is_pushout (AGraphs_ATG SIG Sd zc TG)
      (o9c3 zc Sd D TG att v d {} {}, o9c3 zc Sd D TG att v d {} {},
       o9c3 zc Sd D TG att v d {v} {a1}, o9c3 zc Sd D TG att v d {v} {a1})
      ((AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {}),
       mor9c3 zc Sd D TG att v d {} {} {v} {a1} I)
      ((AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {v} {a1}),
       mor9c3 zc Sd D TG att v d {} {} {v} {a1} I)` by
    (irule fagt_4_11_c6_aux_po >> simp[]) >>
  `~is_pushout (AGraphs_ATG SIG Sd zc TG)
      (o9c3 zc Sd D TG att v d {} {}, o9c3 zc Sd D TG att v d {} {},
       o9c3 zc Sd D TG att v d {v} {a1}, o9c3 zc Sd D TG att v d {v} {a1; a2})
      ((AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {}),
       mor9c3 zc Sd D TG att v d {} {} {v} {a1} I)
      (mor9c3 zc Sd D TG att v d {v} {a1} {v} {a1; a2} I,
       mor9c3 zc Sd D TG att v d {} {} {v} {a1; a2} I)` by
    (strip_tac >> drule_all fagt_9_22_c3_aux_poiso >>
     simp[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
  `~is_pushout (AGraphs_ATG SIG Sd zc TG)
      (o9c3 zc Sd D TG att v d {} {}, o9c3 zc Sd D TG att v d {} {},
       o9c3 zc Sd D TG att v d {v} {a1; a2}, o9c3 zc Sd D TG att v d {v} {a1})
      ((AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {}),
       mor9c3 zc Sd D TG att v d {} {} {v} {a1; a2} I)
      (mor9c3 zc Sd D TG att v d {v} {a1; a2} {v} {a1} (K a1),
       mor9c3 zc Sd D TG att v d {} {} {v} {a1} I)` by
    (strip_tac >> drule_all fagt_9_22_c3_aux_poiso >>
     simp[BIJ_DEF, INJ_DEF] >> metis_tac[]) >>
  ASM_REWRITE_TAC [] >>
  simp[fagt_5_27_def] >>
  qexistsl_tac [`o9c3 zc Sd D TG att v d {} {}`, `o9c3 zc Sd D TG att v d {} {}`,
                `o9c3 zc Sd D TG att v d {v} {a1}`, `o9c3 zc Sd D TG att v d {v} {a1; a2}`,
                `o9c3 zc Sd D TG att v d {} {}`, `o9c3 zc Sd D TG att v d {v} {a1}`,
                `(AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {})`,
                `mor9c3 zc Sd D TG att v d {} {} {v} {a1} I`,
                `(AGraphs_ATG SIG Sd zc TG).id (o9c3 zc Sd D TG att v d {} {})`,
                `mor9c3 zc Sd D TG att v d {} {} {v} {a1; a2} I`,
                `mor9c3 zc Sd D TG att v d {v} {a1} {v} {a1; a2} I`,
                `mor9c3 zc Sd D TG att v d {} {} {v} {a1} I`,
                `mor9c3 zc Sd D TG att v d {v} {a1; a2} {v} {a1} (K a1)`] >>
  ASM_REWRITE_TAC [] >>
  simp[fagt_9_22_c3_aux_scomp, fagt_9_22_c3_aux_sid] >>
  rpt conj_tac >> TRY (first_x_assum irule >> simp[] >> NO_TAC) >>
  TRY (irule fagt_9_22_c3_aux_ext >> simp[] >> NO_TAC) >>
  fs[fagt_2_10_def]
QED
