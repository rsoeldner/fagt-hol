Theory agraph12_16c2

Ancestors agraph12_22a agraph12_15 agraph12_2c5 agraph12_2c2 agraph4_11c9 agraph4_11c8 agraph9_2 agraph9_1 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_8 algB_7 algB_1 graph2_2 catA_1 pred_set

(* aux for 12.16-c2: finitely many assignments from a finite set into a finite set *)
Theorem fagt_12_16_c2_aux_1:
  !(X : 'a set). FINITE X ==> !(A : 'b set). FINITE A ==>
    FINITE {f | (!x. x IN X ==> f x IN A) /\ (!x. x NOTIN X ==> f x = ARB)}
Proof
  Induct_on `FINITE X` >> rpt strip_tac
  >- (`{f | (!x. x IN {} ==> f x IN A) /\ (!x. x NOTIN {} ==> f x = ARB)} =
       {(\x. ARB)}` by (simp[EXTENSION, FUN_EQ_THM] >> metis_tac[]) >>
      simp[])
  >- (first_x_assum drule >> strip_tac >>
      `FINITE (IMAGE (\(a,f). (e =+ a) f) (A CROSS
         {f | (!x. x IN X ==> f x IN A) /\ (!x. x NOTIN X ==> f x = ARB)}))`
        by (irule IMAGE_FINITE >> irule FINITE_CROSS >> metis_tac[]) >>
      irule SUBSET_FINITE_I >> qexists_tac `IMAGE (\(a,f). (e =+ a) f) (A CROSS {f | (!x. x IN X ==> f x IN A) /\ (!x. x NOTIN X ==> f x = ARB)})` >> conj_tac >- first_assum ACCEPT_TAC >>
      rw[SUBSET_DEF] >> simp[PULL_EXISTS, pairTheory.EXISTS_PROD] >>
      qexistsl_tac [`x e`, `(e =+ ARB) x`] >>
      rw[FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw[] >>
      gvs[] >> metis_tac[])
QED

(* aux for 12.16-c2: part (i), finitely many homomorphisms out of a term algebra over finitely many variables *)
Theorem fagt_12_16_c2_aux_2:
  !(SIG : ('o,'s) alg_sig) (X : 's -> 'x set) (A : ('a,'o,'s) alg).
    wf_sig SIG /\ FINITE {(s,x) | x IN X s} /\
    (!s. X s <> {} ==> FINITE (A.carrier s)) ==>
    FINITE {h | is_hom SIG (term_alg SIG X) A h}
Proof
  rpt strip_tac >>
  qabbrev_tac `Z = {(s,x) | x IN X s}` >>
  qabbrev_tac `B = ARB INSERT BIGUNION (IMAGE A.carrier (IMAGE FST Z))` >>
  `FINITE B` by
    (simp[Abbr `B`, PULL_EXISTS] >> simp[Abbr `Z`, PULL_EXISTS] >>
     rpt strip_tac >> first_x_assum irule >> simp[EXTENSION] >> metis_tac[]) >>
  `FINITE {f | (!z. z IN Z ==> f z IN B) /\ (!z. z NOTIN Z ==> f z = ARB)}` by
    (irule fagt_12_16_c2_aux_1 >> simp[]) >>
  `INJ (\h (s,x). if x IN X s then h s (TVar s x) else ARB)
       {h | is_hom SIG (term_alg SIG X) A h}
       {f | (!z. z IN Z ==> f z IN B) /\ (!z. z NOTIN Z ==> f z = ARB)}`
    suffices_by metis_tac[FINITE_INJ] >>
  simp[INJ_DEF] >> conj_tac
  >- (qx_gen_tac `h` >> rpt strip_tac >> PairCases_on `z` >> gvs[Abbr `Z`] >>
      Cases_on `TVar z0 z1 IN (term_alg SIG X).carrier z0`
      >- (simp[Abbr `B`, PULL_EXISTS] >> disj2_tac >>
          qexistsl_tac [`z0`,`z1`] >> fs[fagt_B_8_def])
      >- (`h z0 (TVar z0 z1) = ARB` by fs[fagt_B_8_def] >> simp[Abbr `B`]))
  >- (qx_genl_tac [`h1`,`h2`] >> rpt strip_tac >>
      `!s v. v IN X s ==> h1 s (TVar s v) = h2 s (TVar s v)` by
        (rpt strip_tac >>
         qpat_x_assum `_ = _` (fn th => mp_tac (Q.AP_THM (Q.AP_THM th `s`) `v`)) >>
         simp[]) >>
      `h1 = b16_bar SIG X A (\s v. h1 s (TVar s v)) /\
       h2 = b16_bar SIG X A (\s v. h1 s (TVar s v))` suffices_by metis_tac[] >>
      conj_tac >> irule fagt_B_16_aux_uniq >> simp[])
QED

(* aux for 12.16-c2: the same for an isomorphic copy of the term algebra *)
Theorem fagt_12_16_c2_aux_3:
  !(SIG : ('o,'s) alg_sig) (X : 's -> 'x set) (TX : ('b,'o,'s) alg) iX (A : ('a,'o,'s) alg).
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    FINITE {(s,x) | x IN X s} /\
    (!s. X s <> {} ==> FINITE (A.carrier s)) ==>
    FINITE {h | is_hom SIG TX A h}
Proof
  rpt strip_tac >>
  `FINITE {h | is_hom SIG (term_alg SIG X) A h}` by
    (irule fagt_12_16_c2_aux_2 >> simp[]) >>
  `INJ (\h s t. if t IN (term_alg SIG X).carrier s then h s (iX s t) else ARB)
       {h | is_hom SIG TX A h} {h | is_hom SIG (term_alg SIG X) A h}`
    suffices_by metis_tac[FINITE_INJ] >>
  simp[INJ_DEF] >> conj_tac
  >- (rpt strip_tac >> irule fagt_8_11_c1_aux_hom >> metis_tac[])
  >- (qx_genl_tac [`h1`,`h2`] >> rpt strip_tac >> simp[FUN_EQ_THM] >> qx_genl_tac [`s`,`b`] >>
      Cases_on `b IN TX.carrier s`
      >- (`?t. t IN (term_alg SIG X).carrier s /\ iX s t = b` by
            (qpat_x_assum `!s. BIJ _ _ _` (qspec_then `s` mp_tac) >>
             simp[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
          qpat_x_assum `(\s t. _) = _` (mp_tac o SIMP_RULE std_ss [FUN_EQ_THM]) >>
          disch_then (qspecl_then [`s`,`t`] mp_tac) >> gvs[])
      >- fs[fagt_B_8_def])
QED

(* aux for 12.16-c2: the item set is finite exactly when its four parts are *)
Theorem fagt_12_16_c2_aux_4:
  !G. FINITE (f1215_items G) <=>
      FINITE G.VG /\ FINITE G.EG /\ FINITE G.ENA /\ FINITE G.EEA
Proof
  rw[f1215_items_def, INJECTIVE_IMAGE_FINITE] >> metis_tac[]
QED

(* aux for 12.16-c2: a morphism of AGraphs_ATG, unpacked *)
Theorem fagt_12_16_c2_aux_5:
  !SIG Sd zc TG P A tP G D tG M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG) ==>
    ?qG qD.
      M = (((P,A),tP),((qG,qD),((G,D),tG))) /\
      is_egmor P G qG /\ is_hom SIG A D qD /\
      P.VD = BIGUNION (IMAGE A.carrier Sd) /\
      (!s x. s IN Sd /\ x IN A.carrier s ==> qG.fVD x = qD s x)
Proof
  rpt gen_tac >> simp[fagt_12_2_c2_aux_hom] >> strip_tac >>
  PairCases_on `m` >> gvs[] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def]
QED

(* aux for 12.16-c2: finitely many morphisms between finite graphs when the data part has finitely many homomorphisms *)
Theorem fagt_12_16_c2_aux_6:
  !SIG Sd zc TG P A tP G D tG.
    FINITE P.VG /\ FINITE P.EG /\ FINITE P.ENA /\ FINITE P.EEA /\
    FINITE G.VG /\ FINITE G.EG /\ FINITE G.ENA /\ FINITE G.EEA /\
    FINITE {h | is_hom SIG A D h} ==>
    FINITE ((AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG))
Proof
  rpt strip_tac >>
  qabbrev_tac `FV = {f | (!x. x IN P.VG ==> f x IN G.VG) /\ (!x. x NOTIN P.VG ==> f x = ARB)}` >>
  qabbrev_tac `FE = {f | (!x. x IN P.EG ==> f x IN G.EG) /\ (!x. x NOTIN P.EG ==> f x = ARB)}` >>
  qabbrev_tac `FN = {f | (!x. x IN P.ENA ==> f x IN G.ENA) /\ (!x. x NOTIN P.ENA ==> f x = ARB)}` >>
  qabbrev_tac `FA = {f | (!x. x IN P.EEA ==> f x IN G.EEA) /\ (!x. x NOTIN P.EEA ==> f x = ARB)}` >>
  `FINITE FV /\ FINITE FE /\ FINITE FN /\ FINITE FA` by
    (unabbrev_all_tac >> rpt conj_tac >> irule fagt_12_16_c2_aux_1 >> simp[]) >>
  `FINITE ({h | is_hom SIG A D h} CROSS (FV CROSS (FE CROSS (FN CROSS FA))))` by
    simp[FINITE_CROSS] >>
  `INJ (\M. (SND (FST (SND M)), (FST (FST (SND M))).fVG, (FST (FST (SND M))).fEG,
             (FST (FST (SND M))).fENA, (FST (FST (SND M))).fEEA))
       ((AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG))
       ({h | is_hom SIG A D h} CROSS (FV CROSS (FE CROSS (FN CROSS FA))))`
    suffices_by metis_tac[FINITE_INJ] >>
  simp[INJ_DEF] >> conj_tac
  >- (rpt strip_tac >> drule fagt_12_16_c2_aux_5 >> strip_tac >> gvs[] >>
      fs[fagt_8_1_egmor_def] >> unabbrev_all_tac >> simp[])
  >- (qx_genl_tac [`M1`,`M2`] >> strip_tac >>
      qpat_x_assum `M1 IN _` (strip_assume_tac o MATCH_MP fagt_12_16_c2_aux_5) >>
      qpat_x_assum `M2 IN _` (strip_assume_tac o MATCH_MP fagt_12_16_c2_aux_5) >>
      gvs[] >> simp[egmor_component_equality, FUN_EQ_THM] >> strip_tac >> qx_gen_tac `v` >>
      Cases_on `v IN P.VD`
      >- (gvs[] >> metis_tac[])
      >- (`qG.fVD v = ARB /\ qG'.fVD v = ARB` suffices_by simp[] >>
          rpt (qpat_x_assum `is_egmor _ _ _`
                 (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
          conj_tac >> first_x_assum irule >> first_assum ACCEPT_TAC))
QED

(* aux for 12.16-c2: a pushout along M keeps the carriers of the data algebra finite *)
Theorem fagt_12_16_c2_aux_7:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) A B Cc Dd m f n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,Dd) (m,f) (n,g) /\
    m IN atg_M SIG Sd zc TG ==>
    !s. FINITE ((SND (FST Cc)).carrier s) <=> FINITE ((SND (FST Dd)).carrier s)
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[atg_M_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `n IN atg_M SIG Sd zc TG` by metis_tac[fagt_4_11_c9_aux_po_cl] >>
  `n IN (AGraphs_ATG SIG Sd zc TG).hom Cc Dd` by fs[fagt_2_16_def] >>
  `?P A1 tP Q A2 tQ. Cc = ((P,A1),tP) /\ Dd = ((Q,A2),tQ)` by metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `?n0. n = (((P,A1),tP),(n0,((Q,A2),tQ)))` by metis_tac[fagt_4_11_c8_aux_M] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  drule fagt_12_2_c5_aux_fromM >> strip_tac >> gen_tac >>
  rewrite_tac[pairTheory.FST, pairTheory.SND] >>
  metis_tac[FINITE_BIJ, BIJ_DEF, FINITE_INJ]
QED

(* aux for 12.16-c2: a direct transformation with a finite right-hand side keeps the graph items finite and the data carriers finite *)
Theorem fagt_12_16_c2_aux_8:
  !SIG Sd zc TG A0 (GL : ('eea,'eg,'ena,'s,'vg) egraph) tL GK tK GR tR l r G m D kk f H n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    attr_dpo_step (SIG : ('o,'s) alg_sig) Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r G m D kk f H n g /\
    FINITE (f1215_items GR) /\ FINITE (f1215_items (FST (FST G))) ==>
    FINITE (f1215_items (FST (FST H))) /\
    (!s. FINITE ((SND (FST G)).carrier s) <=> FINITE ((SND (FST H)).carrier s))
Proof
  rpt gen_tac >> strip_tac >> reverse conj_tac
  >- (fs[fagt_9_2_def, fagt_9_1_def] >>
      `(((GK,A0),tK),(l,((GL,A0),tL))) IN atg_M SIG Sd zc TG /\
       (((GK,A0),tK),(r,((GR,A0),tR))) IN atg_M SIG Sd zc TG` by
        (simp[atg_M_def] >> metis_tac[]) >>
      metis_tac[fagt_12_16_c2_aux_7]) >>
  `?AG tG AD tD AH tH. G = (AG,tG) /\ D = (AD,tD) /\ H = (AH,tH)` by
    metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  fs[fagt_9_2_def, fagt_9_1_def] >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `kk IN (AGraphs_ATG SIG Sd zc TG).hom ((GK,A0),tK) (AD,tD) /\
   f IN (AGraphs_ATG SIG Sd zc TG).hom (AD,tD) (AG,tG) /\
   g IN (AGraphs_ATG SIG Sd zc TG).hom (AD,tD) (AH,tH) /\
   (((GR,A0),tR),n,AH,tH) IN (AGraphs_ATG SIG Sd zc TG).hom ((GR,A0),tR) (AH,tH)` by
    (rpt (qpat_x_assum `is_pushout _ _ _ _`
            (strip_assume_tac o REWRITE_RULE [fagt_2_16_def])) >>
     asm_rewrite_tac[]) >>
  rpt (qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `_ IN (AGraphs_ATG _ _ _ _).hom _ _`
         (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz, pairTheory.PAIR_EQ]))) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  rename1 `is_typed_attr_gmor _ _ _ _ (GK,A0) tK AD tD k0` >>
  rename1 `is_typed_attr_gmor _ _ _ _ AD tD AG tG f0` >>
  rename1 `is_typed_attr_gmor _ _ _ _ AD tD AH tH g0` >>
  rename1 `is_typed_attr_gmor _ _ _ _ (GR,A0) tR AH tH n0` >>
  rename1 `is_typed_attr_gmor _ _ _ _ (GL,A0) tL AG tG m0` >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,A0)`,`tK`,`(GL,A0)`,`tL`,`AD`,`tD`,`l`,`k0`,
               `AG`,`tG`,`f0`,`m0`] mp_tac fagt_12_22_aux_6 >>
  impl_tac >- asm_rewrite_tac[] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,A0)`,`tK`,`(GR,A0)`,`tR`,`AD`,`tD`,`r`,`k0`,
               `AH`,`tH`,`g0`,`n0`] mp_tac fagt_12_22_aux_6 >>
  impl_tac >- asm_rewrite_tac[] >>
  rpt (qpat_x_assum `is_pushout _ _ _ _` kall_tac) >>
  rewrite_tac[pairTheory.FST, pairTheory.SND] >> rpt strip_tac >>
  `f0 IN (AGraphs SIG Sd).hom AD AG` by fs[fagt_8_7_mor_def] >>
  `FINITE (f1215_items (FST AD))` by
    (`INJ (f1215_img (FST f0)) (f1215_items (FST AD)) (f1215_items (FST AG))`
       suffices_by metis_tac[FINITE_INJ, pairTheory.FST] >>
     simp[INJ_DEF] >> metis_tac[fagt_12_22_aux_5]) >>
  irule SUBSET_FINITE_I >>
  qexists_tac `IMAGE (f1215_img (FST n0)) (f1215_items GR) UNION
               IMAGE (f1215_img (FST g0)) (f1215_items (FST AD))` >>
  conj_tac >- asm_simp_tac std_ss [FINITE_UNION, IMAGE_FINITE] >>
  simp[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 12.16-c2: every derivable graph has finitely many graph items, and its data carriers are finite where those of the start graph are *)
Theorem fagt_12_16_c2_aux_9:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Mp P pl NACp k0 G0 k G.
    f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G ==>
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    (!Alg GL tL GK tK GR tR l r.
       (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P ==> FINITE (f1215_items GR)) /\
    FINITE (f1215_items (FST (FST G0))) ==>
    FINITE (f1215_items (FST (FST G))) /\
    (!s. FINITE ((SND (FST G0)).carrier s) <=> FINITE ((SND (FST G)).carrier s))
Proof
  ho_match_mp_tac f1215_derivable_ind >> rpt conj_tac >> rpt gen_tac
  >- simp[]
  >- (strip_tac >> strip_tac >>
      qpat_x_assum `_ ==> _` mp_tac >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      fs[f1215_step_def] >>
      rename1 `attr_dpo_step _ _ _ _ A1 (GL,tL) (GK,tK) (GR,tR) l r G m D kk f H1 n g` >>
      `FINITE (f1215_items GR)` by metis_tac[] >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A1`,`GL`,`tL`,`GK`,`tK`,`GR`,`tR`,`l`,`r`,
                   `G`,`m`,`D`,`kk`,`f`,`H1`,`n`,`g`] mp_tac fagt_12_16_c2_aux_8 >>
      impl_tac >- asm_rewrite_tac[] >> metis_tac[])
  >- (strip_tac >> strip_tac >> fs[])
QED

(* aux for 12.16-c2: finitely many graph items give a finite graph in the sense of Def 12.15 *)
Theorem fagt_12_16_c2_aux_10:
  !TG G. FINITE (f1215_items (FST (FST G))) ==> f1215_fin_graph TG G
Proof
  rw[f1215_fin_graph_def] >> irule SUBSET_FINITE_I >>
  qexists_tac `f1215_items (FST (FST G))` >>
  simp[SUBSET_DEF, f1215_item_in_def]
QED

(* aux for 12.16-c2: part (ii) with the graph items as one set *)
Theorem fagt_12_16_c2_aux_11:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) P G0 Mp pl k0 NACp del.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     wf_sig DSIG /\ is_typed_attr_grammar ((DSIG,Sd,zc,TG,P),G0) /\
     FINITE (f1215_items (FST (FST G0))) /\
     (!Alg GL tL GK tK GR tR l r.
        (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P ==>
        FINITE (f1215_items GL) /\ FINITE (f1215_items GK) /\ FINITE (f1215_items GR) /\
        ?(X : 's -> 'x set) iX.
          is_hom DSIG (term_alg DSIG X) Alg iX /\
          (!s. BIJ (iX s) ((term_alg DSIG X).carrier s) (Alg.carrier s)) /\
          FINITE {(s,x) | x IN X s} /\
          (!s. X s <> {} ==> FINITE ((SND (FST G0)).carrier s))) ==>
     f1215_finitary ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp del
Proof
  rpt gen_tac >> strip_tac >> simp[f1215_finitary_def] >>
  conj_tac >- (irule fagt_12_16_c2_aux_10 >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  drule fagt_12_16_c2_aux_9 >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> strip_tac >>
  conj_tac >- (irule fagt_12_16_c2_aux_10 >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  qpat_x_assum `!Alg GL tL GK tK GR tR l r. _` drule >> strip_tac >>
  rename1 `is_hom DSIG (term_alg DSIG X) A1 iX` >>
  irule SUBSET_FINITE_I >>
  qexists_tac `(AGraphs_ATG DSIG Sd zc TG).hom ((GL,A1),tL) G` >>
  reverse conj_tac >- simp[SUBSET_DEF] >>
  `?GG DD tG. G = ((GG,DD),tG)` by metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  irule fagt_12_16_c2_aux_6 >> fs[fagt_12_16_c2_aux_4] >>
  irule fagt_12_16_c2_aux_3 >> simp[] >>
  qexistsl_tac [`X`,`iX`] >> simp[] >> metis_tac[]
QED

(* Claim 12.16-c2 p251 l35 | deps: Def 12.15, Fact B.16, Fact 8.12, Lem 12.22 | proof: own *)
Theorem fagt_12_16_c2:
  (* i *)
  (!(SIG : ('o,'s) alg_sig) (X : 's -> 'x set) (A : ('a,'o,'s) alg).
     wf_sig SIG /\ FINITE {(s,x) | x IN X s} /\
     (!s. X s <> {} ==> FINITE (A.carrier s)) ==>
     FINITE {h | is_hom SIG (term_alg SIG X) A h} /\
     (!h. is_hom SIG (term_alg SIG X) A h ==>
          h = b16_bar SIG X A (\s x. h s (TVar s x))) /\
     (!asg. is_alg SIG A /\ (!s x. x IN X s ==> asg s x IN A.carrier s) ==>
            is_hom SIG (term_alg SIG X) A (b16_bar SIG X A asg) /\
            (!s x. x IN X s ==> b16_bar SIG X A asg s (TVar s x) = asg s x))) /\
  (* ii *)
  (!(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
    P GG0 A tG0 Mp pl k0 NACp del.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     wf_sig DSIG /\
     is_typed_attr_grammar ((DSIG,Sd,zc,TG,P),((GG0,A),tG0)) /\
     FINITE GG0.VG /\ FINITE GG0.EG /\ FINITE GG0.ENA /\ FINITE GG0.EEA /\
     (!Alg GL tL GK tK GR tR l r.
        (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P ==>
        FINITE GL.VG /\ FINITE GL.EG /\ FINITE GL.ENA /\ FINITE GL.EEA /\
        FINITE GK.VG /\ FINITE GK.EG /\ FINITE GK.ENA /\ FINITE GK.EEA /\
        FINITE GR.VG /\ FINITE GR.EG /\ FINITE GR.ENA /\ FINITE GR.EEA /\
        ?(X : 's -> 'x set) iX.
          is_hom DSIG (term_alg DSIG X) Alg iX /\
          (!s. BIJ (iX s) ((term_alg DSIG X).carrier s) (Alg.carrier s)) /\
          FINITE {(s,x) | x IN X s} /\
          (!s. X s <> {} ==> FINITE (A.carrier s))) ==>
     f1215_finitary ((DSIG,Sd,zc,TG,P),((GG0,A),tG0)) Mp pl k0 NACp del)
Proof
  conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt conj_tac
      >- (irule fagt_12_16_c2_aux_2 >> simp[])
      >- (rpt strip_tac >> irule fagt_B_16_aux_uniq >> simp[])
      >- (rpt gen_tac >> strip_tac >> qspecl_then [`SIG`,`X`,`A`,`asg`] mp_tac fagt_B_16_aux_hom >>
          simp[] >> strip_tac >> rpt strip_tac >>
          metis_tac[cj 1 fagt_B_16])) >>
  rpt gen_tac >> strip_tac >>
  irule fagt_12_16_c2_aux_11 >> simp[fagt_12_16_c2_aux_4] >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >> simp[] >>
  qexistsl_tac [`X`,`iX`] >> simp[]
QED
