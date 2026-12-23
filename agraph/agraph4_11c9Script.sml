Theory agraph4_11c9

Ancestors agraph4_11c8 agraph8_14 agraph8_12 agraph8_11c1 agraph8_11c2 agraph8_10 agraph8_8 agraph8_7
  agraph8_6 agraph8_4 agraph8_1 hlr4_11c1 hlr4_4 catA_1b catA_1 graph2_2b graph2_2 pred_set

(* aux for 4.11-c9: a pushout along an M-morphism in AGraphs_ATG, with f' in M *)
Theorem fagt_4_11_c9_aux_po_ex:
  !(SIG : ('o,'s) alg_sig) Sd (TG : ('eea,'eg,'ena,'s,'vg) egraph)
    (AG0 : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) t0 AG1 t1 AG2 t2 f g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_M_typed_mor SIG Sd TG AG0 t0 AG1 t1 f /\
    is_typed_attr_gmor SIG Sd TG AG0 t0 AG2 t2 g ==>
    ?AG3 t3 f' g'.
      is_pushout (AGraphs_ATG SIG Sd TG)
        ((AG0,t0),(AG1,t1),(AG2,t2),(AG3,t3))
        (((AG0,t0),(f,(AG1,t1))), ((AG0,t0),(g,(AG2,t2))))
        (((AG2,t2),(f',(AG3,t3))), ((AG1,t1),(g',(AG3,t3)))) /\
      is_M_typed_mor SIG Sd TG AG2 t2 AG3 t3 f'
Proof
  rpt strip_tac >>
  `is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def] >>
  `?AG3 f' g'. apo AG0 AG1 AG2 f g AG3 f' g'` by
    metis_tac[CONJUNCT1 fagt_8_12] >>
  `is_M_attr_mor SIG Sd AG2 AG3 f'` by
    metis_tac[CONJUNCT1 (CONJUNCT2 fagt_8_12)] >>
  drule_all fagt_8_12_aux_typed >> strip_tac >>
  `?t3. t3 IN (AGraphs SIG Sd).hom AG3 (TG, final_alg SIG) /\
        (AGraphs SIG Sd).comp AG1 AG3 (TG, final_alg SIG) t3 g' = t1 /\
        (AGraphs SIG Sd).comp AG2 AG3 (TG, final_alg SIG) t3 f' = t2` by
    metis_tac[EXISTS_UNIQUE_THM] >>
  qexistsl_tac [`AG3`,`t3`,`f'`,`g'`] >>
  conj_tac >- metis_tac[] >>
  simp[fagt_8_10_typed_def] >>
  fs[fagt_8_10_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 4.11-c9: AGraphs_ATG is a category as soon as it has an object *)
Theorem fagt_4_11_c9_aux_cat:
  !(SIG : ('o,'s) alg_sig) Sd (TG : ('eea,'eg,'ena,'s,'vg) egraph) A.
    A IN (AGraphs_ATG SIG Sd TG).obj ==> is_category (AGraphs_ATG SIG Sd TG)
Proof
  rpt strip_tac >> simp[fagt_8_8_def] >> irule agraph11_3Theory.fagt_11_3_aux_slice >>
  conj_tac >- simp[fagt_8_12_aux_cat] >>
  fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 4.11-c9: an M-morphism composed with an isomorphism stays in M *)
Theorem fagt_4_11_c9_aux_iso_M:
  !(SIG : ('o,'s) alg_sig) Sd TG P Q R x g.
    iso (AGraphs_ATG SIG Sd TG) P Q x /\ g IN atg_M SIG Sd TG /\
    g IN (AGraphs_ATG SIG Sd TG).hom Q R ==>
    (AGraphs_ATG SIG Sd TG).comp P Q R g x IN atg_M SIG Sd TG
Proof
  rpt strip_tac >>
  `?Pg Pt. P = (Pg,Pt)` by metis_tac[pairTheory.pair_CASES] >>
  `?Qg Qt. Q = (Qg,Qt)` by metis_tac[pairTheory.pair_CASES] >>
  `?Rg Rt. R = (Rg,Rt)` by metis_tac[pairTheory.pair_CASES] >>
  gvs[] >>
  `?m. x = ((Pg,Pt),(m,(Qg,Qt))) /\ is_M_typed_mor SIG Sd TG Pg Pt Qg Qt m` by
    metis_tac[fagt_4_11_c8_aux_slice_iso] >>
  `?n. g = ((Qg,Qt),(n,(Rg,Rt))) /\ is_M_typed_mor SIG Sd TG Qg Qt Rg Rt n` by
    metis_tac[fagt_4_11_c8_aux_M] >>
  gvs[fagt_4_11_c8_aux_memM_comp] >>
  metis_tac[fagt_8_11_c1]
QED

(* aux for 4.11-c9: an M-morphism followed by an isomorphism stays in M *)
Theorem fagt_4_11_c9_aux_M_iso:
  !(SIG : ('o,'s) alg_sig) Sd TG P Q R y f.
    iso (AGraphs_ATG SIG Sd TG) Q R y /\ f IN atg_M SIG Sd TG /\
    f IN (AGraphs_ATG SIG Sd TG).hom P Q ==>
    (AGraphs_ATG SIG Sd TG).comp P Q R y f IN atg_M SIG Sd TG
Proof
  rpt strip_tac >>
  `?Pg Pt. P = (Pg,Pt)` by metis_tac[pairTheory.pair_CASES] >>
  `?Qg Qt. Q = (Qg,Qt)` by metis_tac[pairTheory.pair_CASES] >>
  `?Rg Rt. R = (Rg,Rt)` by metis_tac[pairTheory.pair_CASES] >>
  gvs[] >>
  `?n. y = ((Qg,Qt),(n,(Rg,Rt))) /\ is_M_typed_mor SIG Sd TG Qg Qt Rg Rt n` by
    metis_tac[fagt_4_11_c8_aux_slice_iso] >>
  `?m. f = ((Pg,Pt),(m,(Qg,Qt))) /\ is_M_typed_mor SIG Sd TG Pg Pt Qg Qt m` by
    metis_tac[fagt_4_11_c8_aux_M] >>
  gvs[fagt_4_11_c8_aux_memM_comp] >>
  metis_tac[fagt_8_11_c1]
QED

(* aux for 4.11-c9: the pushout along m in M exists, with the opposite side in M *)
Theorem fagt_4_11_c9_aux_po_core:
  !(SIG : ('o,'s) alg_sig) Sd (TG : ('eea,'eg,'ena,'s,'vg) egraph) A B Cc m f.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    A IN (AGraphs_ATG SIG Sd TG).obj /\ B IN (AGraphs_ATG SIG Sd TG).obj /\
    Cc IN (AGraphs_ATG SIG Sd TG).obj /\
    m IN (AGraphs_ATG SIG Sd TG).hom A B /\ m IN atg_M SIG Sd TG /\
    f IN (AGraphs_ATG SIG Sd TG).hom A Cc ==>
    ?D f' g'. is_pushout (AGraphs_ATG SIG Sd TG) (A,B,Cc,D) (m,f) (f',g') /\
              f' IN atg_M SIG Sd TG
Proof
  rpt strip_tac >>
  `?A0 t0. A = (A0,t0)` by metis_tac[pairTheory.pair_CASES] >>
  `?B0 t1. B = (B0,t1)` by metis_tac[pairTheory.pair_CASES] >>
  `?C0 t2. Cc = (C0,t2)` by metis_tac[pairTheory.pair_CASES] >>
  gvs[] >>
  `?m0. m = ((A0,t0),(m0,(B0,t1))) /\ is_M_typed_mor SIG Sd TG A0 t0 B0 t1 m0` by
    metis_tac[fagt_4_11_c8_aux_M] >>
  `?f0. f = ((A0,t0),(f0,(C0,t2))) /\ is_typed_attr_gmor SIG Sd TG A0 t0 C0 t2 f0` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  gvs[] >>
  drule_all fagt_4_11_c9_aux_po_ex >> strip_tac >>
  qexistsl_tac [`(AG3,t3)`,`((C0,t2),(f',(AG3,t3)))`,`((B0,t1),(g',(AG3,t3)))`] >>
  simp[fagt_4_11_c8_aux_memM] >> metis_tac[]
QED

(* aux for 4.11-c9: any pushout along m in M has its opposite side in M *)
Theorem fagt_4_11_c9_aux_po_close:
  !(SIG : ('o,'s) alg_sig) Sd (TG : ('eea,'eg,'ena,'s,'vg) egraph) A B Cc D m f n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs_ATG SIG Sd TG) (A,B,Cc,D) (m,f) (n,g) /\
    m IN atg_M SIG Sd TG ==>
    n IN atg_M SIG Sd TG
Proof
  rpt strip_tac >>
  `A IN (AGraphs_ATG SIG Sd TG).obj /\ B IN (AGraphs_ATG SIG Sd TG).obj /\
   Cc IN (AGraphs_ATG SIG Sd TG).obj /\ D IN (AGraphs_ATG SIG Sd TG).obj /\
   m IN (AGraphs_ATG SIG Sd TG).hom A B /\ f IN (AGraphs_ATG SIG Sd TG).hom A Cc /\
   n IN (AGraphs_ATG SIG Sd TG).hom Cc D` by
    (qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     ASM_REWRITE_TAC []) >>
  `is_category (AGraphs_ATG SIG Sd TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  drule_all fagt_4_11_c9_aux_po_core >> strip_tac >>
  qspecl_then [`AGraphs_ATG SIG Sd TG`,`A`,`B`,`Cc`,`D'`,`D`,`m`,`f`,`f'`,`g'`,`n`,`g`]
    mp_tac (CONJUNCT1 fagt_A_18_c1) >>
  impl_tac >- simp[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `f' IN (AGraphs_ATG SIG Sd TG).hom Cc D'` by
    (qpat_x_assum `is_pushout _ (A,B,Cc,D') _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     ASM_REWRITE_TAC []) >>
  `(AGraphs_ATG SIG Sd TG).comp Cc D' D x f' = n` by metis_tac[] >>
  `(AGraphs_ATG SIG Sd TG).comp Cc D' D x f' IN atg_M SIG Sd TG` by
    (irule fagt_4_11_c9_aux_M_iso >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 4.11-c9: the pullback along f in M exists, with the opposite side f' in M *)
Theorem fagt_4_11_c9_aux_pb_core:
  !(SIG : ('o,'s) alg_sig) Sd (TG : ('eea,'eg,'ena,'s,'vg) egraph) B Cc D f g.
    B IN (AGraphs_ATG SIG Sd TG).obj /\ Cc IN (AGraphs_ATG SIG Sd TG).obj /\
    D IN (AGraphs_ATG SIG Sd TG).obj /\
    f IN (AGraphs_ATG SIG Sd TG).hom Cc D /\ f IN atg_M SIG Sd TG /\
    g IN (AGraphs_ATG SIG Sd TG).hom B D ==>
    ?A f' g'. is_pullback (AGraphs_ATG SIG Sd TG) (A,B,Cc,D) (f,g) (f',g') /\
              f' IN atg_M SIG Sd TG
Proof
  rpt strip_tac >>
  `?B0 t1. B = (B0,t1)` by metis_tac[pairTheory.pair_CASES] >>
  `?C0 t2. Cc = (C0,t2)` by metis_tac[pairTheory.pair_CASES] >>
  `?D0 t3. D = (D0,t3)` by metis_tac[pairTheory.pair_CASES] >>
  gvs[] >>
  `?m0. f = ((C0,t2),(m0,(D0,t3))) /\ is_M_typed_mor SIG Sd TG C0 t2 D0 t3 m0` by
    metis_tac[fagt_4_11_c8_aux_M] >>
  `?g0. g = ((B0,t1),(g0,(D0,t3))) /\ is_typed_attr_gmor SIG Sd TG B0 t1 D0 t3 g0` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  gvs[] >>
  mp_tac (CONJUNCT2 fagt_8_14) >>
  disch_then (qspecl_then [`SIG`,`Sd`,`TG`,`B0`,`t1`,`C0`,`t2`,`D0`,`t3`,`m0`,`g0`] mp_tac) >>
  impl_tac >- fs[fagt_8_10_typed_def] >>
  strip_tac >>
  qexistsl_tac [`(AG0,t0)`,`((AG0,t0),(f,(B0,t1)))`,`((AG0,t0),(g,(C0,t2)))`] >>
  conj_tac >- ASM_REWRITE_TAC [] >>
  simp[fagt_4_11_c8_aux_memM, fagt_8_10_typed_def] >> metis_tac[]
QED

(* aux for 4.11-c9: any pullback along f in M has its opposite side f' in M *)
Theorem fagt_4_11_c9_aux_pb_close:
  !(SIG : ('o,'s) alg_sig) Sd (TG : ('eea,'eg,'ena,'s,'vg) egraph) A B Cc D f g f' g'.
    is_pullback (AGraphs_ATG SIG Sd TG) (A,B,Cc,D) (f,g) (f',g') /\
    f IN atg_M SIG Sd TG ==>
    f' IN atg_M SIG Sd TG
Proof
  rpt strip_tac >>
  `A IN (AGraphs_ATG SIG Sd TG).obj /\ B IN (AGraphs_ATG SIG Sd TG).obj /\
   Cc IN (AGraphs_ATG SIG Sd TG).obj /\ D IN (AGraphs_ATG SIG Sd TG).obj /\
   f IN (AGraphs_ATG SIG Sd TG).hom Cc D /\ g IN (AGraphs_ATG SIG Sd TG).hom B D /\
   f' IN (AGraphs_ATG SIG Sd TG).hom A B` by
    (qpat_x_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
     ASM_REWRITE_TAC []) >>
  `is_category (AGraphs_ATG SIG Sd TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  qspecl_then [`SIG`,`Sd`,`TG`,`B`,`Cc`,`D`,`f`,`g`] mp_tac fagt_4_11_c9_aux_pb_core >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`A2`,`f2`,`g2`] strip_assume_tac) >>
  `f2 IN (AGraphs_ATG SIG Sd TG).hom A2 B` by
    (qpat_x_assum `is_pullback _ (A2,B,Cc,D) _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
     ASM_REWRITE_TAC []) >>
  qspecl_then [`AGraphs_ATG SIG Sd TG`,`A2`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f2`,`g2`,`f'`,`g'`]
    mp_tac (CONJUNCT1 fagt_2_27) >>
  impl_tac >- simp[] >>
  strip_tac >>
  `(AGraphs_ATG SIG Sd TG).comp A A2 B f2 d IN atg_M SIG Sd TG` by
    (irule fagt_4_11_c9_aux_iso_M >> metis_tac[]) >>
  metis_tac[]
QED

(* Claim 4.11-c9 p87 l31 | deps: Def 4.9, Def 8.10, Fact 8.12, Fact 8.14, Claim 4.11-c8 | proof: own *)
Theorem fagt_4_11_c9:
  !(SIG : ('o,'s) alg_sig) Sd (TG : ('eea,'eg,'ena,'s,'vg) egraph).
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) ==>
    (!A B Cc m f.
       A IN (AGraphs_ATG SIG Sd TG).obj /\ B IN (AGraphs_ATG SIG Sd TG).obj /\
       Cc IN (AGraphs_ATG SIG Sd TG).obj /\
       m IN (AGraphs_ATG SIG Sd TG).hom A B /\
       f IN (AGraphs_ATG SIG Sd TG).hom A Cc /\
       (m IN atg_M SIG Sd TG \/ f IN atg_M SIG Sd TG) ==>
       ?D f' g'. is_pushout (AGraphs_ATG SIG Sd TG) (A,B,Cc,D) (m,f) (f',g')) /\
    (!B Cc D f g.
       B IN (AGraphs_ATG SIG Sd TG).obj /\ Cc IN (AGraphs_ATG SIG Sd TG).obj /\
       D IN (AGraphs_ATG SIG Sd TG).obj /\
       f IN (AGraphs_ATG SIG Sd TG).hom Cc D /\
       g IN (AGraphs_ATG SIG Sd TG).hom B D /\
       (f IN atg_M SIG Sd TG \/ g IN atg_M SIG Sd TG) ==>
       ?A f' g'. is_pullback (AGraphs_ATG SIG Sd TG) (A,B,Cc,D) (f,g) (f',g')) /\
    (!A B Cc D m f n g.
       is_pushout (AGraphs_ATG SIG Sd TG) (A,B,Cc,D) (m,f) (n,g) /\
       (m IN atg_M SIG Sd TG \/ f IN atg_M SIG Sd TG) ==>
       (m IN atg_M SIG Sd TG ==> n IN atg_M SIG Sd TG) /\
       (f IN atg_M SIG Sd TG ==> g IN atg_M SIG Sd TG)) /\
    (!A B Cc D f g f' g'.
       is_pullback (AGraphs_ATG SIG Sd TG) (A,B,Cc,D) (f,g) (f',g') /\
       (f IN atg_M SIG Sd TG \/ g IN atg_M SIG Sd TG) ==>
       (f IN atg_M SIG Sd TG ==> f' IN atg_M SIG Sd TG) /\
       (g IN atg_M SIG Sd TG ==> g' IN atg_M SIG Sd TG))
Proof
  rpt gen_tac >> strip_tac >> rpt conj_tac
  >- (rpt strip_tac
      >- (qspecl_then [`SIG`,`Sd`,`TG`,`A`,`B`,`Cc`,`m`,`f`] mp_tac fagt_4_11_c9_aux_po_core >>
          impl_tac >- simp[] >> metis_tac[])
      >> (`f IN (AGraphs_ATG SIG Sd TG).hom A Cc` by simp[] >>
          qspecl_then [`SIG`,`Sd`,`TG`,`A`,`Cc`,`B`,`f`,`m`] mp_tac fagt_4_11_c9_aux_po_core >>
          impl_tac >- simp[] >> strip_tac >>
          qexistsl_tac [`D`,`g'`,`f'`] >>
          metis_tac[fagt_4_11_c1_aux_po_swap]))
  >- (rpt strip_tac
      >- (qspecl_then [`SIG`,`Sd`,`TG`,`B`,`Cc`,`D`,`f`,`g`] mp_tac fagt_4_11_c9_aux_pb_core >>
          impl_tac >- simp[] >> metis_tac[])
      >> (qspecl_then [`SIG`,`Sd`,`TG`,`Cc`,`B`,`D`,`g`,`f`] mp_tac fagt_4_11_c9_aux_pb_core >>
          impl_tac >- simp[] >> strip_tac >>
          qexistsl_tac [`A`,`g'`,`f'`] >> metis_tac[fagt_2_27_aux_5]))
  >- (rpt strip_tac
      >- metis_tac[fagt_4_11_c9_aux_po_close]
      >> (`is_pushout (AGraphs_ATG SIG Sd TG) (A,Cc,B,D) (f,m) (g,n)` by
            metis_tac[fagt_4_11_c1_aux_po_swap] >>
          metis_tac[fagt_4_11_c9_aux_po_close]))
  >> (rpt strip_tac
      >- metis_tac[fagt_4_11_c9_aux_pb_close]
      >> (`is_pullback (AGraphs_ATG SIG Sd TG) (A,Cc,B,D) (g,f) (g',f')` by
            metis_tac[fagt_2_27_aux_5] >>
          metis_tac[fagt_4_11_c9_aux_pb_close]))
QED
