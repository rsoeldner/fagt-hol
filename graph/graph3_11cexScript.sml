Theory graph3_11cex

Ancestors graph3_11 graph3_2 graph3_1 graph2_3 graph2_2 graph2_1 pred_set

(* aux for 3.11: the graph with one edge from T to F *)
Definition cx311_L_def:
  cx311_L = (<| V := UNIV ; E := UNIV ; s := (\e. T) ; t := (\e. F) |>
             : (unit,bool) graph)
End

(* aux for 3.11: the empty graph *)
Definition cx311_K_def:
  cx311_K = (<| V := {} ; E := {} ; s := (\e. T) ; t := (\e. F) |>
             : (unit,bool) graph)
End

(* aux for 3.11: one node with a loop *)
Definition cx311_G_def:
  cx311_G = (<| V := {T} ; E := UNIV ; s := (\e. T) ; t := (\e. T) |>
             : (unit,bool) graph)
End

(* aux for 3.11: the empty morphism *)
Definition cx311_z_def:
  cx311_z = (<| fV := (\v. ARB) ; fE := (\e. ARB) |>
             : (unit,unit,bool,bool) gmor)
End

(* aux for 3.11: the morphism that collapses the edge to the loop *)
Definition cx311_m_def:
  cx311_m = (<| fV := (\v. T) ; fE := (\e. ()) |>
             : (unit,unit,bool,bool) gmor)
End

(* aux for 3.11: a morphism out of the one-edge graph is fixed by its target *)
Theorem fagt_3_11_aux_cex_1:
  !(X : (unit,bool) graph) h k.
    is_gmor cx311_L X h /\ is_gmor cx311_L X k ==> h = k
Proof
  rpt strip_tac >> fs[fagt_2_4_def, cx311_L_def] >>
  `h.fE () = () /\ k.fE () = ()` by simp[] >>
  simp[gmor_component_equality, FUN_EQ_THM] >> Cases >> metis_tac[]
QED

(* aux for 3.11: composing with the identity *)
Theorem fagt_3_11_aux_cex_2:
  !G X (k : ('v,'v,'e,'e) gmor).
    is_gmor G X k ==> gmor_comp G k (gmor_id G) = k
Proof
  rw[fagt_2_4_def, gmor_comp_def, gmor_id_def, restrict_def,
     gmor_component_equality, FUN_EQ_THM] >> rw[]
QED

(* aux for 3.11: the objects and morphisms of the counterexamples *)
Theorem fagt_3_11_aux_cex_3:
  wf_graph cx311_L /\ wf_graph cx311_K /\ wf_graph cx311_G /\
  gmor_inj cx311_K cx311_L cx311_z /\ gmor_inj cx311_K cx311_K cx311_z /\
  is_gmor cx311_K cx311_G cx311_z /\ is_gmor cx311_L cx311_G cx311_m /\
  is_gmor cx311_L cx311_L (gmor_id cx311_L) /\
  is_gmor cx311_G cx311_G (gmor_id cx311_G) /\
  is_prod cx311_L cx311_K cx311_K cx311_z cx311_z /\
  (!X k. is_gmor cx311_K X k <=> k = cx311_z) /\
  (!X g. gmor_comp cx311_K g cx311_z = cx311_z)
Proof
  simp[fagt_3_1_def, fagt_2_1_def, fagt_2_4_def, fagt_2_4_inj_def,
       cx311_L_def, cx311_K_def, cx311_G_def, cx311_z_def, cx311_m_def,
       gmor_id_def, gmor_comp_def, restrict_def,
       gmor_component_equality, FUN_EQ_THM]
QED

(* aux for 3.11: the loop is a pushout along the collapsing match *)
Theorem fagt_3_11_aux_cex_4:
  is_pushout Graphs (cx311_K,cx311_L,cx311_G,cx311_G)
    (cx311_z,cx311_z) (gmor_id cx311_G,cx311_m)
Proof
  strip_assume_tac fagt_3_11_aux_cex_3 >>
  simp[fagt_2_16_def, Graphs_def, fagt_2_4_inj_def] >>
  rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `k` >> simp[] >> conj_tac
      >- (irule fagt_3_11_aux_cex_1 >> qexists_tac `X` >> simp[] >>
          rewrite_tac[gmor_comp_def] >> irule fagt_2_5 >> metis_tac[])
      >- metis_tac[fagt_3_11_aux_cex_2])
  >- metis_tac[fagt_3_11_aux_cex_2]
QED

(* aux for 3.11: the one-edge graph is a context graph of its identity match *)
Theorem fagt_3_11_aux_cex_5:
  is_pushout Graphs (cx311_K,cx311_L,cx311_L,cx311_L)
    (cx311_z,cx311_z) (gmor_id cx311_L,gmor_id cx311_L)
Proof
  strip_assume_tac fagt_3_11_aux_cex_3 >>
  simp[fagt_2_16_def, Graphs_def, fagt_2_4_inj_def] >>
  rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >>
  `h = k` by metis_tac[fagt_3_11_aux_cex_1] >>
  metis_tac[fagt_3_11_aux_cex_2]
QED

(* aux for 3.11: so is the empty graph *)
Theorem fagt_3_11_aux_cex_6:
  is_pushout Graphs (cx311_K,cx311_L,cx311_K,cx311_L)
    (cx311_z,cx311_z) (cx311_z,gmor_id cx311_L)
Proof
  strip_assume_tac fagt_3_11_aux_cex_3 >>
  simp[fagt_2_16_def, Graphs_def, fagt_2_4_inj_def] >>
  rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >>
  metis_tac[fagt_3_11_aux_cex_2]
QED

(* aux for 3.11: without INFINITE a context graph need not give the gluing condition *)
Theorem fagt_3_11_aux_cex_ident:
  ~(!L K R l r (G : (unit,bool) graph) m.
      is_prod L K R l r /\ wf_graph G /\ is_gmor L G m ==>
      (?D k f. is_pushout Graphs (K,L,D,G) (l,k) (f,m)) ==>
      gluing_condition L K R l r G m)
Proof
  strip_tac >>
  first_x_assum (qspecl_then [`cx311_L`,`cx311_K`,`cx311_K`,`cx311_z`,
                              `cx311_z`,`cx311_G`,`cx311_m`] mp_tac) >>
  simp[fagt_3_11_aux_cex_3] >> conj_tac
  >- metis_tac[fagt_3_11_aux_cex_4]
  >- (simp[fagt_3_9_def, identification_points_def, gluing_points_def,
           cx311_L_def, cx311_K_def, cx311_m_def, SUBSET_DEF] >>
      ntac 3 disj2_tac >> disj1_tac >> qexistsl_tac [`T`,`F`] >> simp[])
QED

(* aux for 3.11: without INFINITE the context graph is not unique up to isomorphism *)
Theorem fagt_3_11_aux_cex_uniq:
  ~(!L K R l r (G : (unit,bool) graph) m D k f D' k' f'.
      is_prod L K R l r /\ wf_graph G /\ is_gmor L G m /\
      is_pushout Graphs (K,L,D,G) (l,k) (f,m) /\
      is_pushout Graphs (K,L,D',G) (l,k') (f',m) ==>
      ?i. gmor_iso D D' i /\ gmor_comp K i k = k' /\
          gmor_comp D f' i = f)
Proof
  strip_tac >>
  first_x_assum (qspecl_then [`cx311_L`,`cx311_K`,`cx311_K`,`cx311_z`,
       `cx311_z`,`cx311_L`,`gmor_id cx311_L`,`cx311_L`,`cx311_z`,
       `gmor_id cx311_L`,`cx311_K`,`cx311_z`,`cx311_z`] mp_tac) >>
  simp[fagt_3_11_aux_cex_3, fagt_3_11_aux_cex_5, fagt_3_11_aux_cex_6] >>
  simp[fagt_2_4_iso_def, fagt_2_4_inj_def, fagt_2_4_def,
       cx311_L_def, cx311_K_def]
QED

(* aux for 3.11: the typings of the counterexamples over the loop *)
Theorem fagt_3_11_aux_cex_7:
  is_typed_graph cx311_G cx311_L cx311_m /\
  is_typed_graph cx311_G cx311_K cx311_z /\
  is_typed_graph cx311_G cx311_G (gmor_id cx311_G) /\
  is_typed_gmor cx311_G cx311_K cx311_z cx311_L cx311_m cx311_z /\
  is_typed_gmor cx311_G cx311_K cx311_z cx311_K cx311_z cx311_z /\
  is_typed_gmor cx311_G cx311_K cx311_z cx311_G (gmor_id cx311_G) cx311_z /\
  is_typed_gmor cx311_G cx311_L cx311_m cx311_G (gmor_id cx311_G) cx311_m /\
  is_typed_gmor cx311_G cx311_L cx311_m cx311_L cx311_m (gmor_id cx311_L) /\
  is_typed_gmor cx311_G cx311_G (gmor_id cx311_G) cx311_G (gmor_id cx311_G)
    (gmor_id cx311_G) /\
  is_tprod cx311_G cx311_L cx311_m cx311_K cx311_z cx311_K cx311_z
    cx311_z cx311_z
Proof
  simp[is_tprod_def, fagt_2_6_def, fagt_2_6_mor_def, fagt_3_11_aux_cex_3] >>
  simp[cx311_L_def, cx311_K_def, cx311_G_def, cx311_m_def, gmor_id_def,
       restrict_def]
QED

(* aux for 3.11: the three pushouts in GraphsTG over the loop *)
Theorem fagt_3_11_aux_cex_8:
  is_pushout (GraphsTG cx311_G)
    ((cx311_K,cx311_z),(cx311_L,cx311_m),
     (cx311_G,gmor_id cx311_G),(cx311_G,gmor_id cx311_G))
    (cx311_z,cx311_z) (gmor_id cx311_G,cx311_m) /\
  is_pushout (GraphsTG cx311_G)
    ((cx311_K,cx311_z),(cx311_L,cx311_m),
     (cx311_L,cx311_m),(cx311_L,cx311_m))
    (cx311_z,cx311_z) (gmor_id cx311_L,gmor_id cx311_L) /\
  is_pushout (GraphsTG cx311_G)
    ((cx311_K,cx311_z),(cx311_L,cx311_m),
     (cx311_K,cx311_z),(cx311_L,cx311_m))
    (cx311_z,cx311_z) (cx311_z,gmor_id cx311_L)
Proof
  strip_assume_tac fagt_3_11_aux_cex_3 >>
  strip_assume_tac fagt_3_11_aux_cex_7 >>
  simp[fagt_2_16_def, GraphsTG_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> simp[EXISTS_UNIQUE_THM] >>
  `is_gmor cx311_L (FST X) h` by fs[fagt_2_6_mor_def]
  >- (`is_gmor cx311_G (FST X) k` by fs[fagt_2_6_mor_def] >> conj_tac
      >- (qexists_tac `k` >> simp[] >> conj_tac
          >- (irule fagt_3_11_aux_cex_1 >> qexists_tac `FST X` >> simp[] >>
              rewrite_tac[gmor_comp_def] >> irule fagt_2_5 >> metis_tac[])
          >- metis_tac[fagt_3_11_aux_cex_2])
      >- metis_tac[fagt_3_11_aux_cex_2, fagt_2_6_mor_def])
  >- (`is_gmor cx311_L (FST X) k` by fs[fagt_2_6_mor_def] >>
      `h = k` by metis_tac[fagt_3_11_aux_cex_1] >>
      metis_tac[fagt_3_11_aux_cex_2, fagt_2_6_mor_def])
  >- (`k = cx311_z` by metis_tac[fagt_2_6_mor_def] >>
      metis_tac[fagt_3_11_aux_cex_2, fagt_2_6_mor_def])
QED

(* aux for 3.11: the same failure in GraphsTG, typed over the loop *)
Theorem fagt_3_11_aux_cex_tident:
  ~(!TG L tL K tK R tR l r (G : (unit,bool) graph)
      (tG : (unit,unit,bool,bool) gmor) m.
      wf_graph TG /\ is_tprod TG L tL K tK R tR l r /\
      is_typed_graph TG G tG /\ wf_graph G /\
      is_typed_gmor TG L tL G tG m ==>
      (?D tD k f. is_pushout (GraphsTG TG)
                    ((K,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m)) ==>
      tgluing_condition TG L tL K tK R tR l r G tG m)
Proof
  strip_tac >>
  first_x_assum (qspecl_then [`cx311_G`,`cx311_L`,`cx311_m`,`cx311_K`,
       `cx311_z`,`cx311_K`,`cx311_z`,`cx311_z`,`cx311_z`,`cx311_G`,
       `gmor_id cx311_G`,`cx311_m`] mp_tac) >>
  simp[fagt_3_11_aux_cex_3, fagt_3_11_aux_cex_7] >> conj_tac
  >- metis_tac[fagt_3_11_aux_cex_8]
  >- (simp[tgluing_condition_def, identification_points_def,
           gluing_points_def, cx311_L_def, cx311_K_def, cx311_m_def,
           SUBSET_DEF] >>
      ntac 3 disj2_tac >> disj1_tac >> qexistsl_tac [`T`,`F`] >> simp[])
QED

(* aux for 3.11: the same failure of uniqueness in GraphsTG *)
Theorem fagt_3_11_aux_cex_tuniq:
  ~(!TG L tL K tK R tR l r (G : (unit,bool) graph)
      (tG : (unit,unit,bool,bool) gmor) m D tD k f D' tD' k' f'.
      wf_graph TG /\ is_tprod TG L tL K tK R tR l r /\
      is_typed_graph TG G tG /\ wf_graph G /\
      is_typed_gmor TG L tL G tG m /\
      is_pushout (GraphsTG TG) ((K,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m) /\
      is_pushout (GraphsTG TG) ((K,tK),(L,tL),(D',tD'),(G,tG)) (l,k') (f',m) ==>
      ?i. is_typed_gmor TG D tD D' tD' i /\ gmor_iso D D' i /\
          gmor_comp K i k = k' /\ gmor_comp D f' i = f)
Proof
  strip_tac >>
  first_x_assum (qspecl_then [`cx311_G`,`cx311_L`,`cx311_m`,`cx311_K`,
       `cx311_z`,`cx311_K`,`cx311_z`,`cx311_z`,`cx311_z`,`cx311_L`,
       `cx311_m`,`gmor_id cx311_L`,`cx311_L`,`cx311_m`,`cx311_z`,
       `gmor_id cx311_L`,`cx311_K`,`cx311_z`,`cx311_z`,`cx311_z`] mp_tac) >>
  simp[fagt_3_11_aux_cex_3, fagt_3_11_aux_cex_7, fagt_3_11_aux_cex_8] >>
  simp[fagt_2_4_iso_def, fagt_2_4_inj_def, fagt_2_4_def,
       cx311_L_def, cx311_K_def]
QED
