Theory agraph12_22a

Ancestors agraph12_15 agraph11_3 agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c8 graph2_3 graph2_2 catA_1b catA_1 pred_set

(* aux for 12.22: a set isomorphic to a pushout of sets along an injection is covered, with one leg injective and overlap only on the interface *)
Theorem fagt_12_22_aux_2:
  !A B C f g D f' g'.
    spo A B C f g D f' g' ==>
    !X (j : 'a -> 'a) i fX gX.
    (!a1 a2. a1 IN A /\ a2 IN A /\ f a1 = f a2 ==> a1 = a2) /\
    (!y. y IN X ==> i y IN D /\ j (i y) = y) /\
    (!x. x IN D ==> i (j x) = x) /\
    (!c. c IN C ==> fX c = j (f' c)) /\
    (!b. b IN B ==> gX b = j (g' b)) ==>
    (!y. y IN X ==> (?b. b IN B /\ gX b = y) \/ (?c. c IN C /\ fX c = y)) /\
    (!c1 c2. c1 IN C /\ c2 IN C /\ fX c1 = fX c2 ==> c1 = c2) /\
    (!b c. b IN B /\ c IN C /\ gX b = fX c ==> ?a. a IN A /\ f a = b)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule fagt_8_12_aux_spo >> strip_tac >>
  rpt conj_tac
  >- (rpt strip_tac >> `i y IN D /\ j (i y) = y` by metis_tac[] >> metis_tac[])
  >- (rpt strip_tac >> `f' c1 = f' c2` by metis_tac[] >>
      drule_all spo_inj_f' >> simp[])
  >> rpt strip_tac >> `g' b = f' c` by metis_tac[] >>
  drule_all spo_props_3 >> metis_tac[]
QED

(* aux for 12.22: composition in AGraphs acts on items by composing the images *)
Theorem fagt_12_22_aux_3:
  !SIG Sd P Q R a b c x.
    (AGraphs SIG Sd).comp P Q R a b = c /\ x IN f1215_items (FST P) ==>
    f1215_img (FST a) (f1215_img (FST b) x) = f1215_img (FST c) x
Proof
  rw[fagt_8_6_def] >> fs[f1215_items_def] >>
  simp[f1215_img_def, egmor_comp_def]
QED

(* aux for 12.22: composition in AGraphs, pointwise on the graph components *)
Theorem fagt_12_22_aux_pt:
  !SIG Sd P Q R a b c.
    (AGraphs SIG Sd).comp P Q R a b = c ==>
    (!v. v IN (FST P).VG ==> (FST c).fVG v = (FST a).fVG ((FST b).fVG v)) /\
    (!v. v IN (FST P).EG ==> (FST c).fEG v = (FST a).fEG ((FST b).fEG v)) /\
    (!v. v IN (FST P).ENA ==> (FST c).fENA v = (FST a).fENA ((FST b).fENA v)) /\
    (!v. v IN (FST P).EEA ==> (FST c).fEEA v = (FST a).fEEA ((FST b).fEEA v))
Proof
  rw[fagt_8_6_def] >> simp[egmor_comp_def]
QED

(* aux for 12.22: a composition that is an identity, pointwise on the graph components *)
Theorem fagt_12_22_aux_ptid:
  !SIG Sd P Q a b.
    (AGraphs SIG Sd).comp P Q P a b = (AGraphs SIG Sd).id P ==>
    (!v. v IN (FST P).VG ==> (FST a).fVG ((FST b).fVG v) = v) /\
    (!v. v IN (FST P).EG ==> (FST a).fEG ((FST b).fEG v) = v) /\
    (!v. v IN (FST P).ENA ==> (FST a).fENA ((FST b).fENA v) = v) /\
    (!v. v IN (FST P).EEA ==> (FST a).fEEA ((FST b).fEEA v) = v)
Proof
  rpt gen_tac >> strip_tac >> drule fagt_12_22_aux_pt >>
  simp[fagt_8_6_def, egmor_id_def]
QED

(* aux for 12.22: a morphism of AGraphs maps items to items *)
Theorem fagt_12_22_aux_5:
  !SIG Sd P Q f x.
    f IN (AGraphs SIG Sd).hom P Q /\ x IN f1215_items (FST P) ==>
    f1215_img (FST f) x IN f1215_items (FST Q)
Proof
  rw[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >>
  fs[f1215_items_def] >> simp[f1215_img_def]
QED

(* aux for 12.22: a pushout in AGraphs_ATG along M is isomorphic to the componentwise construction *)
Theorem fagt_12_22_aux_4:
  !SIG Sd zc TG (AG0 : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg)
     t0 AG1 t1 AG2 t2 f g X tX k h.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_M_typed_mor SIG Sd zc TG AG0 t0 AG1 t1 f /\
    is_pushout (AGraphs_ATG SIG Sd zc TG)
      ((AG0,t0),(AG1,t1),(AG2,t2),(X,tX))
      (((AG0,t0),(f,(AG1,t1))), ((AG0,t0),(g,(AG2,t2))))
      (((AG2,t2),(k,(X,tX))), ((AG1,t1),(h,(X,tX)))) ==>
    ?AG3 f' g' m m'.
      apo AG0 AG1 AG2 f g AG3 f' g' /\
      m IN (AGraphs SIG Sd).hom AG3 X /\ m' IN (AGraphs SIG Sd).hom X AG3 /\
      (AGraphs SIG Sd).comp AG3 X AG3 m' m = (AGraphs SIG Sd).id AG3 /\
      (AGraphs SIG Sd).comp X AG3 X m m' = (AGraphs SIG Sd).id X /\
      (AGraphs SIG Sd).comp AG1 AG3 X m g' = h /\
      (AGraphs SIG Sd).comp AG2 AG3 X m f' = k
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 g` by
    (`((AG0,t0),(g,(AG2,t2))) IN (AGraphs_ATG SIG Sd zc TG).hom (AG0,t0) (AG2,t2)` by
       fs[fagt_2_16_def] >>
     pop_assum mp_tac >> simp[fagt_4_11_c8_aux_hom]) >>
  `is_M_attr_mor SIG Sd AG0 AG1 f /\ g IN (AGraphs SIG Sd).hom AG0 AG2 /\
   (TG,final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def, fagt_8_6_def] >>
  qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`f`,`g`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`AG3`,`f'`,`g'`] assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`AG0`,`t0`,`AG1`,`t1`,`AG2`,`t2`,`f`,`g`,`AG3`,`f'`,`g'`]
    mp_tac fagt_8_12_aux_typed >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `?!t3. _`
    (qx_choose_then `t3` strip_assume_tac o CONJUNCT1 o CONV_RULE EXISTS_UNIQUE_CONV) >>
  qpat_x_assum `!t3. _ ==> is_pushout _ _ _ _` (qspec_then `t3` mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by
    (simp[fagt_8_8_def] >> irule fagt_11_3_aux_slice >>
     asm_rewrite_tac[fagt_8_12_aux_cat]) >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AG0,t0)`,`(AG1,t1)`,`(AG2,t2)`,`(AG3,t3)`,`(X,tX)`,
     `((AG0,t0),(f,(AG1,t1)))`,`((AG0,t0),(g,(AG2,t2)))`,
     `((AG2,t2),(f',(AG3,t3)))`,`((AG1,t1),(g',(AG3,t3)))`,
     `((AG2,t2),(k,(X,tX)))`,`((AG1,t1),(h,(X,tX)))`] mp_tac (cj 1 fagt_A_18_c1) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `i` strip_assume_tac o CONJUNCT1 o CONV_RULE EXISTS_UNIQUE_CONV) >>
  qpat_x_assum `iso _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  qpat_x_assum `i IN _` (fn h => qpat_assum `INJ zc _ _` (fn th =>
    strip_assume_tac (REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom th] h))) >>
  qpat_x_assum `j IN _` (fn h => qpat_assum `INJ zc _ _` (fn th =>
    strip_assume_tac (REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom th] h))) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  qexistsl_tac [`AG3`,`f'`,`g'`,`m`,`m'`] >>
  fs[fagt_4_11_c8_aux_comp, fagt_8_7_mor_def] >>
  fs[fagt_8_8_def, fagt_A_5_def]
QED

(* aux for 12.22: membership of items, by kind *)
Theorem fagt_12_22_aux_items:
  (TyV v IN f1215_items G <=> v IN G.VG) /\ (TyE e IN f1215_items G <=> e IN G.EG) /\
  (TyNA n IN f1215_items G <=> n IN G.ENA) /\ (TyEA a IN f1215_items G <=> a IN G.EEA)
Proof
  simp[f1215_items_def]
QED

(* aux for 12.22: the items of a pushout object along M: covered by both legs, one leg injective, overlap only on the interface *)
Theorem fagt_12_22_aux_6:
  !SIG Sd zc TG (AG0 : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg)
     t0 AG1 t1 AG2 t2 f g X tX k h.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_M_typed_mor SIG Sd zc TG AG0 t0 AG1 t1 f /\
    is_pushout (AGraphs_ATG SIG Sd zc TG)
      ((AG0,t0),(AG1,t1),(AG2,t2),(X,tX))
      (((AG0,t0),(f,(AG1,t1))), ((AG0,t0),(g,(AG2,t2))))
      (((AG2,t2),(k,(X,tX))), ((AG1,t1),(h,(X,tX)))) ==>
    (!y. y IN f1215_items (FST X) ==>
         (?b. b IN f1215_items (FST AG1) /\ f1215_img (FST h) b = y) \/
         (?c. c IN f1215_items (FST AG2) /\ f1215_img (FST k) c = y)) /\
    (!c1 c2. c1 IN f1215_items (FST AG2) /\ c2 IN f1215_items (FST AG2) /\
             f1215_img (FST k) c1 = f1215_img (FST k) c2 ==> c1 = c2) /\
    (!b c. b IN f1215_items (FST AG1) /\ c IN f1215_items (FST AG2) /\
           f1215_img (FST h) b = f1215_img (FST k) c ==>
           ?a. a IN f1215_items (FST AG0) /\ f1215_img (FST f) a = b)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_12_22_aux_4 >> strip_tac >>
  `is_M_attr_mor SIG Sd AG0 AG1 f` by fs[fagt_8_10_typed_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_10_def, INJ_DEF]) >>
  `is_egmor (FST X) (FST AG3) (FST m')` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `_.comp AG3 X AG3 m' m = _` (strip_assume_tac o MATCH_MP fagt_12_22_aux_ptid) >>
  qpat_x_assum `_.comp X AG3 X m m' = _` (strip_assume_tac o MATCH_MP fagt_12_22_aux_ptid) >>
  qpat_x_assum `_.comp AG1 AG3 X m g' = _` (strip_assume_tac o MATCH_MP fagt_12_22_aux_pt) >>
  qpat_x_assum `_.comp AG2 AG3 X m f' = _` (strip_assume_tac o MATCH_MP fagt_12_22_aux_pt) >>
  qpat_x_assum `apo _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [apo_def]) >>
  qpat_x_assum `spo (FST AG0).VG _ _ _ _ _ _ _` (fn th =>
    qspecl_then [`(FST X).VG`,`(FST m).fVG`,`(FST m').fVG`,`(FST k).fVG`,`(FST h).fVG`]
      mp_tac (MATCH_MP fagt_12_22_aux_2 th)) >>
  impl_tac >- (rpt conj_tac >> rpt strip_tac >> res_tac >> asm_rewrite_tac[]) >>
  strip_tac >>
  qpat_x_assum `spo (FST AG0).EG _ _ _ _ _ _ _` (fn th =>
    qspecl_then [`(FST X).EG`,`(FST m).fEG`,`(FST m').fEG`,`(FST k).fEG`,`(FST h).fEG`]
      mp_tac (MATCH_MP fagt_12_22_aux_2 th)) >>
  impl_tac >- (rpt conj_tac >> rpt strip_tac >> res_tac >> asm_rewrite_tac[]) >>
  strip_tac >>
  qpat_x_assum `spo (FST AG0).ENA _ _ _ _ _ _ _` (fn th =>
    qspecl_then [`(FST X).ENA`,`(FST m).fENA`,`(FST m').fENA`,`(FST k).fENA`,`(FST h).fENA`]
      mp_tac (MATCH_MP fagt_12_22_aux_2 th)) >>
  impl_tac >- (rpt conj_tac >> rpt strip_tac >> res_tac >> asm_rewrite_tac[]) >>
  strip_tac >>
  qpat_x_assum `spo (FST AG0).EEA _ _ _ _ _ _ _` (fn th =>
    qspecl_then [`(FST X).EEA`,`(FST m).fEEA`,`(FST m').fEEA`,`(FST k).fEEA`,`(FST h).fEEA`]
      mp_tac (MATCH_MP fagt_12_22_aux_2 th)) >>
  impl_tac >- (rpt conj_tac >> rpt strip_tac >> res_tac >> asm_rewrite_tac[]) >>
  strip_tac >>
  rpt (qpat_x_assum `!v. v NOTIN _ ==> _` kall_tac) >>
  rpt conj_tac
  >- (Cases >> rewrite_tac[fagt_12_22_aux_items] >> strip_tac >> res_tac
      >- (disj1_tac >> qexists_tac `TyV b` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
      >- (disj2_tac >> qexists_tac `TyV c` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
      >- (disj1_tac >> qexists_tac `TyE b` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
      >- (disj2_tac >> qexists_tac `TyE c` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
      >- (disj1_tac >> qexists_tac `TyNA b` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
      >- (disj2_tac >> qexists_tac `TyNA c` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
      >- (disj1_tac >> qexists_tac `TyEA b` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
      >> disj2_tac >> qexists_tac `TyEA c` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
  >- (Cases >> Cases >>
      simp_tac (srw_ss()) [fagt_12_22_aux_items, f1215_img_def] >>
      strip_tac >> res_tac)
  >> Cases >> Cases >>
  simp_tac (srw_ss()) [fagt_12_22_aux_items, f1215_img_def] >>
  strip_tac >> res_tac
  >- (qexists_tac `TyV a` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
  >- (qexists_tac `TyE a` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
  >- (qexists_tac `TyNA a` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def])
  >> qexists_tac `TyEA a` >> asm_rewrite_tac[fagt_12_22_aux_items, f1215_img_def]
QED

(* aux for 12.22: two equal compositions agree on the images of items *)
Theorem fagt_12_22_aux_7:
  !SIG Sd P Q Q' R a b a' b' x.
    (AGraphs SIG Sd).comp P Q R a b = (AGraphs SIG Sd).comp P Q' R a' b' /\
    x IN f1215_items (FST P) ==>
    f1215_img (FST a) (f1215_img (FST b) x) = f1215_img (FST a') (f1215_img (FST b') x)
Proof
  rpt strip_tac >>
  qspecl_then [`SIG`,`Sd`,`P`,`Q`,`R`,`a`,`b`,`(AGraphs SIG Sd).comp P Q' R a' b'`,`x`]
    mp_tac fagt_12_22_aux_3 >>
  qspecl_then [`SIG`,`Sd`,`P`,`Q'`,`R`,`a'`,`b'`,`(AGraphs SIG Sd).comp P Q' R a' b'`,`x`]
    mp_tac fagt_12_22_aux_3 >>
  asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 12.22: the items of a direct transformation G => H: those of D embed into G with their types, H has only items of D and items created by the production, and a deleted item of L has a match outside D *)
Theorem fagt_12_22_aux_8:
  !SIG Sd zc TG A0 (GL : ('eea,'eg,'ena,'s,'vg) egraph) tL GK tK GR tR l r G m D kk f H n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    attr_dpo_step (SIG : ('o,'s) alg_sig) Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r G m D kk f H n g ==>
    ?(ItD : ('eea,'eg,'ena,'vg) agtype set) tyD fi gi.
      (!c. c IN ItD ==>
           fi c IN f1215_items (FST (FST G)) /\ f1215_type (SND G) (fi c) = tyD c /\
           gi c IN f1215_items (FST (FST H)) /\ f1215_type (SND H) (gi c) = tyD c) /\
      (!c1 c2. c1 IN ItD /\ c2 IN ItD /\ fi c1 = fi c2 ==> c1 = c2) /\
      (!y. y IN f1215_items (FST (FST H)) ==>
           (?c. c IN ItD /\ gi c = y) \/
           (?b. b IN f1215_items GR /\
                b NOTIN IMAGE (f1215_img (FST r)) (f1215_items GK) /\
                f1215_type tR b = f1215_type (SND H) y)) /\
      (!x. x IN f1215_items GL /\ x NOTIN IMAGE (f1215_img (FST l)) (f1215_items GK) ==>
           ?z. z IN f1215_items (FST (FST G)) /\
               f1215_type (SND G) z = f1215_type tL x /\
               !c. c IN ItD ==> fi c <> z)
Proof
  rpt gen_tac >> strip_tac >>
  `?AG tG AD tD AH tH. G = (AG,tG) /\ D = (AD,tD) /\ H = (AH,tH)` by
    metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  fs[fagt_9_2_def, fagt_9_1_def] >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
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
  `(AGraphs SIG Sd).comp (GK,A0) AD AG f0 k0 =
   (AGraphs SIG Sd).comp (GK,A0) (GL,A0) AG m0 l /\
   (AGraphs SIG Sd).comp (GK,A0) AD AH g0 k0 =
   (AGraphs SIG Sd).comp (GK,A0) (GR,A0) AH n0 r` by
    (rpt (qpat_x_assum `is_pushout _ _ _ _`
            (strip_assume_tac o
             REWRITE_RULE [fagt_2_16_def, fagt_4_11_c8_aux_comp, pairTheory.PAIR_EQ])) >>
     asm_rewrite_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,A0)`,`tK`,`(GL,A0)`,`tL`,`AD`,`tD`,`l`,`k0`,
               `AG`,`tG`,`f0`,`m0`] mp_tac fagt_12_22_aux_6 >>
  impl_tac >- asm_rewrite_tac[] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,A0)`,`tK`,`(GR,A0)`,`tR`,`AD`,`tD`,`r`,`k0`,
               `AH`,`tH`,`g0`,`n0`] mp_tac fagt_12_22_aux_6 >>
  impl_tac >- asm_rewrite_tac[] >>
  rpt (qpat_x_assum `is_pushout _ _ _ _` kall_tac) >>
  rewrite_tac[pairTheory.FST, pairTheory.SND] >> rpt strip_tac >>
  rpt (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def])) >>
  `k0 IN (AGraphs SIG Sd).hom (GK,A0) AD /\ f0 IN (AGraphs SIG Sd).hom AD AG` by
    asm_rewrite_tac[] >>
  qexistsl_tac [`f1215_items (FST AD)`,`f1215_type tD`,`f1215_img (FST f0)`,
                `f1215_img (FST g0)`] >>
  rewrite_tac[f1215_type_def] >> rpt conj_tac
  >- (rpt strip_tac
      >- metis_tac[fagt_12_22_aux_5]
      >- metis_tac[fagt_12_22_aux_3]
      >- metis_tac[fagt_12_22_aux_5]
      >> metis_tac[fagt_12_22_aux_3])
  >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac
      >- (Cases_on `b IN IMAGE (f1215_img (FST r)) (f1215_items GK)`
          >- (disj1_tac >> fs[] >> rename1 `a IN f1215_items GK` >>
              qexists_tac `f1215_img (FST k0) a` >>
              `a IN f1215_items (FST (GK,A0))` by asm_rewrite_tac[pairTheory.FST] >>
              conj_tac >- metis_tac[fagt_12_22_aux_5] >>
              metis_tac[fagt_12_22_aux_7])
          >> disj2_tac >> qexists_tac `b` >>
          `b IN f1215_items (FST (GR,A0))` by fs[] >>
          conj_tac >- fs[] >> conj_tac >- (fs[] >> metis_tac[]) >>
          metis_tac[fagt_12_22_aux_3])
      >> disj1_tac >> metis_tac[])
  >> rpt strip_tac >> qexists_tac `f1215_img (FST m0) x` >>
  `x IN f1215_items (FST (GL,A0))` by asm_rewrite_tac[pairTheory.FST] >>
  conj_tac >- metis_tac[fagt_12_22_aux_5] >>
  conj_tac >- metis_tac[fagt_12_22_aux_3] >>
  rpt strip_tac >>
  `?a. a IN f1215_items (FST (GK,A0)) /\ f1215_img (FST l) a = x` by metis_tac[] >>
  fs[] >> metis_tac[]
QED
