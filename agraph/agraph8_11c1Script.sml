Theory agraph8_11c1

Ancestors agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 catA_3 catA_1 algB_11 algB_9 algB_8 algB_7 algB_1 pred_set list

(* aux for 8.11-c1 *)
Theorem fagt_8_11_c1_aux_inj_comp:
  !f g S T U.
    INJ f S T /\ INJ g T U ==>
    INJ (\x. if x IN S then g (f x) else ARB) S U
Proof
  rpt strip_tac >>
  fs[pred_setTheory.INJ_DEF] >> metis_tac[]
QED

(* aux for 8.11-c1 *)
Theorem fagt_8_11_c1_aux_bij_comp:
  !f g S T U.
    BIJ f S T /\ BIJ g T U ==>
    BIJ (\x. if x IN S then g (f x) else ARB) S U
Proof
  rpt strip_tac >>
  fs[pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF,
     pred_setTheory.SURJ_DEF] >> metis_tac[]
QED

(* aux for 8.11-c1 *)
Theorem fagt_8_11_c1_aux_egmor:
  !G1 G2 G3 g f.
    wf_egraph G1 /\ wf_egraph G2 /\ wf_egraph G3 /\
    is_egmor G2 G3 g /\ is_egmor G1 G2 f ==>
    is_egmor G1 G3 (egmor_comp G1 g f)
Proof
  rpt strip_tac >>
  fs[fagt_8_1_def, fagt_8_1_egmor_def, egmor_comp_def] >>
  metis_tac[]
QED

(* aux for 8.11-c1 *)
Theorem fagt_8_11_c1_aux_hom:
  !SIG A B C g f.
    is_hom SIG B C g /\ is_hom SIG A B f ==>
    is_hom SIG A C (\s x. if x IN A.carrier s then g s (f s x) else ARB)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_hom SIG B C g`
    (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  qpat_x_assum `is_hom SIG A B f`
    (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  PURE_REWRITE_TAC [fagt_B_8_def] >>
  rpt conj_tac
  >- fs[]
  >- fs[]
  >- (rpt strip_tac >> rw[] >> metis_tac[])
  >- (rpt strip_tac >> rw[])
  >- (rpt strip_tac >>
      fs[fagt_B_7_def] >>
      `A.opfn op args IN A.carrier s` by metis_tac[] >>
      `!i. i < LENGTH w ==> f (EL i w) (EL i args) IN B.carrier (EL i w)` by
        metis_tac[] >>
      `LENGTH (GENLIST (\i. f (EL i w) (EL i args)) (LENGTH w)) = LENGTH w` by
        rw[LENGTH_GENLIST] >>
      `f s (A.opfn op args) =
       B.opfn op (GENLIST (\i. f (EL i w) (EL i args)) (LENGTH w))` by
        metis_tac[] >>
      qpat_x_assum
        `!w s op args.
           op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
           (!i. i < LENGTH w ==> EL i args IN B.carrier (EL i w)) ==>
           g s (B.opfn op args) =
           C.opfn op (GENLIST (\i. g (EL i w) (EL i args)) (LENGTH w))`
        (qspecl_then [`w`,`s`,`op`,
          `GENLIST (\i. f (EL i w) (EL i args)) (LENGTH w)`] mp_tac) >>
      impl_tac >- (rw[EL_GENLIST, LENGTH_GENLIST] >> metis_tac[]) >>
      strip_tac >>
      rw[] >> AP_TERM_TAC >>
      rw[GENLIST_FUN_EQ, EL_GENLIST] >> metis_tac[])
QED

(* aux for 8.11-c1 *)
Theorem fagt_8_11_c1_aux_1:
  !SIG Sd P Q R f g.
    is_M_attr_mor SIG Sd P Q f /\ is_M_attr_mor SIG Sd Q R g ==>
    is_M_attr_mor SIG Sd P R ((AGraphs SIG Sd).comp P Q R g f)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_M_attr_mor SIG Sd P Q f`
    (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  qpat_x_assum `is_M_attr_mor SIG Sd Q R g`
    (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  fs[fagt_8_4_def] >>
  `is_attr_graph SIG Sd (FST P) (SND P)` by metis_tac[fagt_8_4_def] >>
  `is_attr_graph SIG Sd (FST Q) (SND Q)` by metis_tac[fagt_8_4_def] >>
  `is_attr_graph SIG Sd (FST R) (SND R)` by metis_tac[fagt_8_4_def] >>
  `is_egmor (FST P) (FST R)
     (egmor_comp (FST P) (FST g) (FST f))` by
    metis_tac[fagt_8_11_c1_aux_egmor] >>
  `is_hom SIG (SND P) (SND R)
     (\s x. if x IN (SND P).carrier s then (SND g) s ((SND f) s x) else ARB)` by
    metis_tac[fagt_8_11_c1_aux_hom] >>
  qpat_x_assum `is_hom SIG (SND P) (SND Q) (SND f)`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_B_8_def] th)) >>
  qpat_x_assum `is_hom SIG (SND Q) (SND R) (SND g)`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_B_8_def] th)) >>
  `!s x. s IN Sd /\ x IN (SND P).carrier s ==>
     (egmor_comp (FST P) (FST g) (FST f)).fVD x =
     (if x IN (SND P).carrier s then (SND g) s ((SND f) s x) else ARB)` by
    (rpt strip_tac >>
     `x IN (FST P).VD` by
       metis_tac[pred_setTheory.IN_BIGUNION, pred_setTheory.IN_IMAGE] >>
     fs[egmor_comp_def] >> metis_tac[]) >>
  rw[fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def, egmor_comp_def] >>
  fs[fagt_8_1_def, fagt_8_1_egmor_def] >>
  metis_tac[fagt_8_11_c1_aux_inj_comp, fagt_8_11_c1_aux_bij_comp]
QED

(* aux for 8.11-c1 *)
Theorem fagt_8_11_c1_aux_cancel:
  !g f f' D S T.
    INJ g S T /\
    (!x. x IN D ==> f x IN S) /\
    (!x. x IN D ==> f' x IN S) /\
    (!x. ~(x IN D) ==> f x = ARB) /\
    (!x. ~(x IN D) ==> f' x = ARB) /\
    (!x. (if x IN D then g (f x) else ARB) =
         (if x IN D then g (f' x) else ARB)) ==>
    f = f'
Proof
  rpt strip_tac >>
  fs[FUN_EQ_THM, pred_setTheory.INJ_DEF] >>
  metis_tac[]
QED

(* aux for 8.11-c1 *)
Theorem fagt_8_11_c1_aux_cancel_hom:
  !SIG A P Q h f f'.
    is_alg SIG A /\
    (!s. s IN SIG.sorts ==> BIJ (h s) (P.carrier s) (Q.carrier s)) /\
    (!s x. x IN A.carrier s ==> f s x IN P.carrier s) /\
    (!s x. x IN A.carrier s ==> f' s x IN P.carrier s) /\
    (!s x. ~(x IN A.carrier s) ==> f s x = ARB) /\
    (!s x. ~(x IN A.carrier s) ==> f' s x = ARB) /\
    (!s x. (if x IN A.carrier s then h s (f s x) else ARB) =
           (if x IN A.carrier s then h s (f' s x) else ARB)) ==>
    f = f'
Proof
  rpt strip_tac >>
  fs[FUN_EQ_THM, fagt_B_7_def, pred_setTheory.BIJ_DEF,
     pred_setTheory.INJ_DEF] >>
  rpt strip_tac >>
  Cases_on `x IN SIG.sorts`
  >- (Cases_on `x' IN A.carrier x`
      >- (fs[] >> metis_tac[])
      >- fs[])
  >- (last_x_assum (qspec_then `x` mp_tac) >>
      fs[boolTheory.IN_DEF] >> strip_tac >>
      first_x_assum (qspec_then `x'` mp_tac) >>
      strip_tac >> fs[boolTheory.IN_DEF] >> metis_tac[])
QED

(* aux for 8.11-c1 *)
Theorem fagt_8_11_c1_aux_inj_vd:
  !SIG Sd P Q f.
    is_M_attr_mor SIG Sd P Q f ==>
    INJ (FST f).fVD (FST P).VD (FST Q).VD
Proof
  rpt strip_tac >>
  qpat_x_assum `is_M_attr_mor SIG Sd P Q f`
    (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def,
     fagt_8_1_egmor_def] >>
  PURE_REWRITE_TAC [pred_setTheory.INJ_DEF] >>
  conj_tac
  >- metis_tac[]
  >- (rpt strip_tac >>
      qpat_x_assum `x IN BIGUNION (IMAGE (SND P).carrier Sd)`
        (Q.X_CHOOSE_THEN `s1` strip_assume_tac o
         REWRITE_RULE [pred_setTheory.IN_BIGUNION_IMAGE]) >>
      qpat_x_assum `y IN BIGUNION (IMAGE (SND P).carrier Sd)`
        (Q.X_CHOOSE_THEN `s2` strip_assume_tac o
         REWRITE_RULE [pred_setTheory.IN_BIGUNION_IMAGE]) >>
      Cases_on `s1 = s2`
      >- (fs[pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF,
             pred_setTheory.SUBSET_DEF] >>
          metis_tac[])
      >- (fs[pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF,
             pred_setTheory.DISJOINT_ALT, pred_setTheory.SUBSET_DEF] >>
          metis_tac[]))
QED

(* aux for 8.11-c1 *)
Theorem fagt_8_11_c1_aux_mono_attr:
  !SIG Sd P Q f.
    is_M_attr_mor SIG Sd P Q f ==>
    mono (AGraphs SIG Sd) P Q f
Proof
  rpt strip_tac >>
  qpat_x_assum `is_M_attr_mor SIG Sd P Q f`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_8_10_def] th)) >>
  `INJ (FST f).fVD (FST P).VD (FST Q).VD` by
    metis_tac[fagt_8_11_c1_aux_inj_vd] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  rw[fagt_A_12_def] >>
  rpt strip_tac >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, egmor_comp_def,
     fagt_8_1_egmor_def, fagt_8_1_def, fagt_B_8_def] >>
  Cases_on `f'` >> Cases_on `g` >>
  PURE_REWRITE_TAC [pairTheory.PAIR_EQ, egmor_component_equality] >>
  rpt conj_tac
  >- (rw[FUN_EQ_THM] >>
      rpt strip_tac >>
      Cases_on `x IN (FST A).VG`
      >- (fs[FUN_EQ_THM, pred_setTheory.INJ_DEF] >> metis_tac[])
      >- fs[])
  >- (rw[FUN_EQ_THM] >>
      rpt strip_tac >>
      Cases_on `x IN (FST A).VD`
      >- (fs[FUN_EQ_THM, pred_setTheory.INJ_DEF] >> metis_tac[])
      >- fs[])
  >- (rw[FUN_EQ_THM] >>
      rpt strip_tac >>
      Cases_on `x IN (FST A).EG`
      >- (fs[FUN_EQ_THM, pred_setTheory.INJ_DEF] >> metis_tac[])
      >- fs[])
  >- (rw[FUN_EQ_THM] >>
      rpt strip_tac >>
      Cases_on `x IN (FST A).ENA`
      >- (fs[FUN_EQ_THM, pred_setTheory.INJ_DEF] >> metis_tac[])
      >- fs[])
  >- (rw[FUN_EQ_THM] >>
      rpt strip_tac >>
      Cases_on `x IN (FST A).EEA`
      >- (fs[FUN_EQ_THM, pred_setTheory.INJ_DEF] >> metis_tac[])
      >- fs[])
  >- (PURE_REWRITE_TAC [FUN_EQ_THM] >>
      Q.X_GEN_TAC `s` >>
      PURE_REWRITE_TAC [FUN_EQ_THM] >>
      Q.X_GEN_TAC `x` >>
      Cases_on `s IN SIG.sorts`
      >- (Cases_on `x IN (SND A).carrier s`
          >- (fs[FUN_EQ_THM, pairTheory.FST, pairTheory.SND] >>
              qpat_assum `∀s. s ∈ SIG.sorts ⇒ BIJ (SND f s) ((SND P).carrier s) ((SND Q).carrier s)`
                (fn th => assume_tac (REWRITE_RULE
                  [pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF]
                  (Q.SPEC `s` th))) >>
              qpat_assum `∀s x. x ∈ (SND A).carrier s ⇒ r s x ∈ (SND P).carrier s`
                (fn th => assume_tac (Q.SPECL [`s`, `x`] th)) >>
              qpat_assum `∀s x. x ∈ (SND A).carrier s ⇒ r' s x ∈ (SND P).carrier s`
                (fn th => assume_tac (Q.SPECL [`s`, `x`] th)) >>
              metis_tac[])
          >- fs[])
      >- fs[fagt_B_7_def, pairTheory.FST, pairTheory.SND])
QED

(* aux for 8.11-c1 *)
Theorem fagt_8_11_c1_aux_comp_assoc:
  !SIG Sd A B C D f g h.
    f IN (AGraphs SIG Sd).hom A B /\
    g IN (AGraphs SIG Sd).hom B C /\
    h IN (AGraphs SIG Sd).hom C D ==>
    (AGraphs SIG Sd).comp A B D ((AGraphs SIG Sd).comp B C D h g) f =
    (AGraphs SIG Sd).comp A C D h ((AGraphs SIG Sd).comp A B C g f)
Proof
  rpt strip_tac >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def,
     fagt_B_8_def, egmor_comp_def, FUN_EQ_THM,
     pairTheory.FST, pairTheory.SND] >>
  metis_tac[]
QED

(* Claim 8.11-c1 p177 l20 | deps: Def 8.4, Def 8.6, Def 8.8, Def 8.10 | proof: book *)
Theorem fagt_8_11_c1:
  (!(SIG : ('s,'o) alg_sig) Sd P Q f.
    is_M_attr_mor SIG Sd P Q f ==>
    mono (AGraphs SIG Sd) P Q f) /\
  (!(SIG : ('s,'o) alg_sig) Sd zc TG AG1 t1 AG2 t2 f.
    is_M_typed_mor SIG Sd zc TG AG1 t1 AG2 t2 f ==>
    mono (AGraphs_ATG SIG Sd zc TG) (AG1,t1) (AG2,t2)
      ((AG1,t1),(f,(AG2,t2)))) /\
  (!(SIG : ('s,'o) alg_sig) Sd P Q R f g.
    is_M_attr_mor SIG Sd P Q f /\ is_M_attr_mor SIG Sd Q R g ==>
    is_M_attr_mor SIG Sd P R ((AGraphs SIG Sd).comp P Q R g f)) /\
  (!(SIG : ('s,'o) alg_sig) Sd zc TG AG1 t1 AG2 t2 AG3 t3 f g.
    is_M_typed_mor SIG Sd zc TG AG1 t1 AG2 t2 f /\
    is_M_typed_mor SIG Sd zc TG AG2 t2 AG3 t3 g ==>
    is_M_typed_mor SIG Sd zc TG AG1 t1 AG3 t3
      ((AGraphs SIG Sd).comp AG1 AG2 AG3 g f))
Proof
  rpt conj_tac
  >- metis_tac[fagt_8_11_c1_aux_mono_attr]
  >- (rpt strip_tac >>
      qpat_x_assum `is_M_typed_mor SIG Sd zc TG AG1 t1 AG2 t2 f`
        (strip_assume_tac o REWRITE_RULE [fagt_8_10_typed_def]) >>
      qpat_x_assum `is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG2 t2 f`
        (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def]) >>
      qpat_x_assum `is_typed_attr_graph SIG Sd zc TG AG1 t1`
        (strip_assume_tac o REWRITE_RULE [fagt_8_7_def]) >>
      qpat_x_assum `is_typed_attr_graph SIG Sd zc TG AG2 t2`
        (strip_assume_tac o REWRITE_RULE [fagt_8_7_def]) >>
      `mono (AGraphs SIG Sd) AG1 AG2 f` by
        metis_tac[fagt_8_11_c1_aux_mono_attr] >>
      qpat_x_assum `mono (AGraphs SIG Sd) AG1 AG2 f`
        (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
      rw[fagt_A_12_def] >>
      rw[fagt_8_8_def] >>
      rw[fagt_A_5_def] >>
      rpt strip_tac >>
      fs[fagt_8_8_def, fagt_A_5_def, pairTheory.FST, pairTheory.SND] >>
      metis_tac[pairTheory.FST, pairTheory.SND])
  >- (rpt strip_tac >> metis_tac[fagt_8_11_c1_aux_1])
  >- (rpt strip_tac >>
      qpat_x_assum `is_M_typed_mor SIG Sd zc TG AG1 t1 AG2 t2 f`
        (strip_assume_tac o REWRITE_RULE [fagt_8_10_typed_def]) >>
      qpat_x_assum `is_M_typed_mor SIG Sd zc TG AG2 t2 AG3 t3 g`
        (strip_assume_tac o REWRITE_RULE [fagt_8_10_typed_def]) >>
      qpat_x_assum `is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG2 t2 f`
        (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def]) >>
      qpat_x_assum `is_typed_attr_gmor SIG Sd zc TG AG2 t2 AG3 t3 g`
        (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def]) >>
      qpat_x_assum `is_typed_attr_graph SIG Sd zc TG AG3 t3`
        (strip_assume_tac o REWRITE_RULE [fagt_8_7_def]) >>
      `is_M_attr_mor SIG Sd AG1 AG3
          ((AGraphs SIG Sd).comp AG1 AG2 AG3 g f)` by
        metis_tac[fagt_8_11_c1_aux_1] >>
      `(AGraphs SIG Sd).comp AG1 AG3 (TG,final_alg_on zc SIG) t3
          ((AGraphs SIG Sd).comp AG1 AG2 AG3 g f) =
       (AGraphs SIG Sd).comp AG1 AG2 (TG,final_alg_on zc SIG)
          ((AGraphs SIG Sd).comp AG2 AG3 (TG,final_alg_on zc SIG) t3 g) f` by
        metis_tac[fagt_8_11_c1_aux_comp_assoc] >>
      fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def,
         fagt_8_10_def] >>
      metis_tac[])
QED
