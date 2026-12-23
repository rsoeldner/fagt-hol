Theory agraph8_11c2

Ancestors agraph8_11c3 agraph8_11c4 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 catA_1 algB_8 algB_7 algB_1 pred_set

(* aux for 8.11-c2 *)
Theorem fagt_8_11_c2_aux_setinv:
  BIJ f Q0 U ==>
  (!y. y IN U ==> set_inv Q0 U f y IN Q0 /\ f (set_inv Q0 U f y) = y) /\
  (!x. x IN Q0 ==> set_inv Q0 U f (f x) = x) /\
  (!y. y NOTIN U ==> set_inv Q0 U f y = ARB)
Proof
  strip_tac >> fs[BIJ_DEF, INJ_DEF, SURJ_DEF] >> rpt conj_tac >>
  rpt strip_tac >> simp[set_inv_def]
  >- (SELECT_ELIM_TAC >> metis_tac[])
  >- (SELECT_ELIM_TAC >> metis_tac[])
  >- (`f x IN U` by res_tac >> simp[] >> SELECT_ELIM_TAC >> metis_tac[])
QED

(* aux for 8.11-c2 *)
Theorem fagt_8_11_c2_aux_idr:
  !SIG Sd A B g.
    g IN (AGraphs SIG Sd).hom A B ==>
    (AGraphs SIG Sd).comp A A B g ((AGraphs SIG Sd).id A) = g
Proof
  rpt strip_tac >> Cases_on `g` >> rename1 `(q,r)` >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def,
     egmor_comp_def, egmor_id_def] >>
  simp[pairTheory.PAIR_EQ] >> conj_tac
  >- (simp[egmor_component_equality, FUN_EQ_THM] >> rw[] >> fs[])
  >- (simp[FUN_EQ_THM] >> rw[] >> fs[])
QED

(* aux for 8.11-c2 *)
Theorem fagt_8_11_c2_aux_bijall:
  is_alg SIG A /\ is_alg SIG B /\
  (!s. s IN SIG.sorts ==> BIJ (h s) (A.carrier s) (B.carrier s)) ==>
  (!s. BIJ (h s) (A.carrier s) (B.carrier s))
Proof
  rpt strip_tac >> Cases_on `s IN SIG.sorts` >> simp[] >>
  fs[fagt_B_7_def] >> metis_tac[BIJ_EMPTY]
QED

(* aux for 8.11-c2 *)
Theorem fagt_8_11_c2_aux_inv:
  !SIG Sd G1 A G2 B fG fD.
    (G1,A) IN (AGraphs SIG Sd).obj /\ (G2,B) IN (AGraphs SIG Sd).obj /\
    is_M_attr_mor SIG Sd (G1,A) (G2,B) (fG,fD) /\
    BIJ fG.fVG G1.VG G2.VG /\ BIJ fG.fVD G1.VD G2.VD /\
    BIJ fG.fEG G1.EG G2.EG /\ BIJ fG.fENA G1.ENA G2.ENA /\
    BIJ fG.fEEA G1.EEA G2.EEA ==>
    iso (AGraphs SIG Sd) (G1,A) (G2,B) (fG,fD)
Proof
  rpt strip_tac >>
  `is_attr_graph SIG Sd G1 A /\ is_attr_graph SIG Sd G2 B` by fs[fagt_8_6_def] >>
  `wf_egraph G1 /\ wf_egraph G2` by fs[fagt_8_4_def] >>
  `is_egmor G1 G2 fG /\ is_hom SIG A B fD /\
   (!s x. s IN Sd /\ x IN A.carrier s ==> fG.fVD x = fD s x)` by
    fs[fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  `!s. BIJ (fD s) (A.carrier s) (B.carrier s)` by
    (irule fagt_8_11_c2_aux_bijall >> qexists_tac `SIG` >>
     fs[fagt_8_10_def, fagt_B_8_def]) >>
  `is_egmor G2 G1 (egmor_inv G1 G2 fG)` by (irule fagt_8_11_c3 >> simp[]) >>
  `is_hom SIG B A (alg_inv A B fD)` by (drule_all fagt_8_11_c4 >> simp[]) >>
  `(!s y. y IN B.carrier s ==>
          alg_inv A B fD s y IN A.carrier s /\ fD s (alg_inv A B fD s y) = y) /\
   (!s x. x IN A.carrier s ==> alg_inv A B fD s (fD s x) = x)` by
    (irule fagt_8_11_c4_aux_inv >> simp[]) >>
  `!s x. s IN Sd /\ x IN A.carrier s ==> x IN G1.VD` by
    (fs[fagt_8_4_def] >> metis_tac[IN_BIGUNION_IMAGE]) >>
  `!s y. s IN Sd /\ y IN B.carrier s ==> y IN G2.VD` by
    (fs[fagt_8_4_def] >> metis_tac[IN_BIGUNION_IMAGE]) >>
  `!f' Q0 U. BIJ f' Q0 U ==>
     (!y. y IN U ==> set_inv Q0 U f' y IN Q0 /\ f' (set_inv Q0 U f' y) = y) /\
     (!x. x IN Q0 ==> set_inv Q0 U f' (f' x) = x) /\
     (!y. y NOTIN U ==> set_inv Q0 U f' y = ARB)` by
    metis_tac[fagt_8_11_c2_aux_setinv] >>
  `(fG,fD) IN (AGraphs SIG Sd).hom (G1,A) (G2,B)` by fs[fagt_8_10_def] >>
  `(egmor_inv G1 G2 fG, alg_inv A B fD) IN (AGraphs SIG Sd).hom (G2,B) (G1,A)` by
    (simp[fagt_8_6_def, fagt_8_4_mor_def] >> rpt strip_tac >>
     simp[egmor_inv_def] >>
     `alg_inv A B fD s x IN A.carrier s /\ fD s (alg_inv A B fD s x) = x` by
       metis_tac[] >>
     `alg_inv A B fD s x IN G1.VD` by metis_tac[] >>
     `fG.fVD (alg_inv A B fD s x) = x` by metis_tac[] >>
     `x IN G2.VD` by metis_tac[] >>
     `set_inv G1.VD G2.VD fG.fVD x IN G1.VD /\
      fG.fVD (set_inv G1.VD G2.VD fG.fVD x) = x` by
       (qpat_assum `BIJ fG.fVD _ _` (mp_tac o MATCH_MP fagt_8_11_c2_aux_setinv) >>
        strip_tac >> first_x_assum (qspec_then `x` mp_tac) >> simp[]) >>
     `set_inv G1.VD G2.VD fG.fVD x = alg_inv A B fD s x` by
       (qpat_x_assum `BIJ fG.fVD _ _` (strip_assume_tac o REWRITE_RULE [BIJ_DEF, INJ_DEF]) >>
        metis_tac[]) >>
     metis_tac[]) >>
  qpat_assum `BIJ fG.fVG _ _` (strip_assume_tac o MATCH_MP fagt_8_11_c2_aux_setinv) >>
  qpat_assum `BIJ fG.fEG _ _` (strip_assume_tac o MATCH_MP fagt_8_11_c2_aux_setinv) >>
  qpat_assum `BIJ fG.fENA _ _` (strip_assume_tac o MATCH_MP fagt_8_11_c2_aux_setinv) >>
  qpat_assum `BIJ fG.fEEA _ _` (strip_assume_tac o MATCH_MP fagt_8_11_c2_aux_setinv) >>
  qpat_assum `BIJ fG.fVD _ _` (strip_assume_tac o MATCH_MP fagt_8_11_c2_aux_setinv) >>
  simp[fagt_A_9_def] >> qexists_tac `(egmor_inv G1 G2 fG, alg_inv A B fD)` >>
  simp[] >> conj_tac
  >- (simp[fagt_8_6_def, egmor_comp_def, egmor_id_def, pairTheory.PAIR_EQ] >>
      conj_tac
      >- (simp[egmor_component_equality, FUN_EQ_THM, egmor_inv_def] >>
          rw[] >> gvs[egmor_inv_def])
      >- (simp[FUN_EQ_THM] >> rw[] >> gvs[egmor_inv_def]))
  >- (simp[fagt_8_6_def, egmor_comp_def, egmor_id_def, pairTheory.PAIR_EQ] >>
      conj_tac
      >- (simp[egmor_component_equality, FUN_EQ_THM, egmor_inv_def] >>
          rw[] >> gvs[egmor_inv_def])
      >- (simp[FUN_EQ_THM] >> rw[] >> gvs[egmor_inv_def]))
QED

(* aux for 8.11-c2 *)
Theorem fagt_8_11_c2_aux_untyped:
  !(SIG : ('s,'o) alg_sig) Sd P Q f.
    is_M_attr_mor SIG Sd P Q f /\
    BIJ (FST f).fVG (FST P).VG (FST Q).VG /\ BIJ (FST f).fVD (FST P).VD (FST Q).VD /\
    BIJ (FST f).fEG (FST P).EG (FST Q).EG /\ BIJ (FST f).fENA (FST P).ENA (FST Q).ENA /\
    BIJ (FST f).fEEA (FST P).EEA (FST Q).EEA ==>
    iso (AGraphs SIG Sd) P Q f
Proof
  rpt strip_tac >>
  Cases_on `P` >> Cases_on `Q` >> Cases_on `f` >> gvs[] >>
  `(q,r) IN (AGraphs SIG Sd).obj /\ (q',r') IN (AGraphs SIG Sd).obj` by
    fs[fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  irule fagt_8_11_c2_aux_inv >> simp[]
QED

(* Claim 8.11-c2 p177 l22 | deps: Def 8.4, Def 8.7, Def 8.10, Claim 8.11-c3, Claim 8.11-c4 | proof: own *)
Theorem fagt_8_11_c2:
  (!(SIG : ('s,'o) alg_sig) Sd P Q f.
    is_M_attr_mor SIG Sd P Q f /\
    BIJ (FST f).fVG (FST P).VG (FST Q).VG /\ BIJ (FST f).fVD (FST P).VD (FST Q).VD /\
    BIJ (FST f).fEG (FST P).EG (FST Q).EG /\ BIJ (FST f).fENA (FST P).ENA (FST Q).ENA /\
    BIJ (FST f).fEEA (FST P).EEA (FST Q).EEA ==>
    iso (AGraphs SIG Sd) P Q f) /\
  (!(SIG : ('s,'o) alg_sig) Sd zc TG AG1 t1 AG2 t2 f.
    is_M_typed_mor SIG Sd zc TG AG1 t1 AG2 t2 f /\
    BIJ (FST f).fVG (FST AG1).VG (FST AG2).VG /\ BIJ (FST f).fVD (FST AG1).VD (FST AG2).VD /\
    BIJ (FST f).fEG (FST AG1).EG (FST AG2).EG /\ BIJ (FST f).fENA (FST AG1).ENA (FST AG2).ENA /\
    BIJ (FST f).fEEA (FST AG1).EEA (FST AG2).EEA ==>
    iso (AGraphs_ATG SIG Sd zc TG) (AG1,t1) (AG2,t2) ((AG1,t1),(f,(AG2,t2))))
Proof
  conj_tac
  >- metis_tac[fagt_8_11_c2_aux_untyped]
  >- (rpt strip_tac >>
      `is_M_attr_mor SIG Sd AG1 AG2 f /\ is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG2 t2 f` by
        fs[fagt_8_10_typed_def] >>
      `iso (AGraphs SIG Sd) AG1 AG2 f` by
        (irule fagt_8_11_c2_aux_untyped >> simp[]) >>
      fs[fagt_A_9_def] >>
      `t1 = (AGraphs SIG Sd).comp AG1 AG2 (TG,final_alg_on zc SIG) t2 f /\
       t2 IN (AGraphs SIG Sd).hom AG2 (TG,final_alg_on zc SIG) /\
       t1 IN (AGraphs SIG Sd).hom AG1 (TG,final_alg_on zc SIG) /\
       f IN (AGraphs SIG Sd).hom AG1 AG2` by
        fs[fagt_8_7_mor_def, fagt_8_7_def] >>
      `(AGraphs SIG Sd).comp AG2 AG1 (TG,final_alg_on zc SIG) t1 j = t2` by
        (pop_assum kall_tac >>
         `(AGraphs SIG Sd).comp AG2 AG1 (TG,final_alg_on zc SIG)
             ((AGraphs SIG Sd).comp AG1 AG2 (TG,final_alg_on zc SIG) t2 f) j =
          (AGraphs SIG Sd).comp AG2 AG2 (TG,final_alg_on zc SIG) t2
             ((AGraphs SIG Sd).comp AG2 AG1 AG2 f j)` by
           metis_tac[fagt_8_11_c1_aux_comp_assoc] >>
         metis_tac[fagt_8_11_c2_aux_idr]) >>
      simp[fagt_A_9_def, fagt_8_8_def, fagt_A_5_def] >>
      qpat_x_assum `t1 = _` (SUBST_ALL_TAC o GSYM) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      simp[PULL_EXISTS] >> qexists_tac `j` >> gvs[])
QED
