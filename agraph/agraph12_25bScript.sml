Theory agraph12_25b

Ancestors agraph12_25a agraph8_12 agraph12_24 agraph12_14u1 agraph12_5 agraph11_11 agraph11_5 agraph4_11c9 hlr7_8 hlr6_6u1 hlr4_4 agraph8_1 agraph8_4 agraph12_22a agraph12_15 agraph9_2 agraph9_1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph4_11c8 hlr7_18c1 hlr6_5c1 graph2_2 catA_1 pred_set

(* aux for 12.25: a step of a production with l = id: G is isomorphic to D and the tracking morphism g o j commutes with the match *)
Theorem fagt_12_25_aux_6:
  !(C : ('o,'m) cat) Lo Ro D G H rA kk f mA g nA.
    is_category C /\
    is_pushout C (Lo,Lo,D,G) (C.id Lo,kk) (f,mA) /\
    is_pushout C (Lo,Ro,D,H) (rA,kk) (g,nA) ==>
    ?j. iso C G D j /\ j IN C.hom G D /\
        C.comp G D G f j = C.id G /\ C.comp D G D j f = C.id D /\
        C.comp Lo D G f kk = mA /\ C.comp Lo G D j mA = kk /\
        C.comp Lo G H (C.comp G D H g j) mA = C.comp Lo Ro H nA rA
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  `Lo IN C.obj /\ Ro IN C.obj /\ D IN C.obj /\ G IN C.obj /\ H IN C.obj /\
   kk IN C.hom Lo D /\ f IN C.hom D G /\ mA IN C.hom Lo G /\ g IN C.hom D H /\
   C.comp Lo D G f kk = C.comp Lo Lo G mA (C.id Lo) /\
   C.comp Lo D H g kk = C.comp Lo Ro H nA rA` by fs[fagt_2_16_def] >>
  `iso C Lo Lo (C.id Lo)` by (simp[fagt_A_9_def] >> qexists_tac `C.id Lo` >> simp[]) >>
  `iso C D G f` by metis_tac[fagt_7_18_c1_aux_po_iso] >>
  drule_all fagt_6_5_c1_aux_inv >> strip_tac >>
  qexists_tac `j` >>
  `C.comp Lo D G f kk = mA` by metis_tac[] >>
  `C.comp Lo G D j mA = C.comp Lo D D (C.comp D G D j f) kk` by metis_tac[] >>
  `C.comp Lo G D j mA = kk` by metis_tac[] >>
  `C.comp Lo G H (C.comp G D H g j) mA = C.comp Lo D H g (C.comp Lo G D j mA)` by
    metis_tac[] >>
  asm_rewrite_tac[]
QED

(* aux for 12.25: a subobject through which both legs of a pushout factor has a section of its inclusion *)
Theorem fagt_12_25_aux_sec:
  !(C : ('o,'m) cat) A B Cc D f g f' g' Z0 i h k.
    is_category C /\ is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    Z0 IN C.obj /\ i IN C.hom Z0 D /\ h IN C.hom B Z0 /\ k IN C.hom Cc Z0 /\
    C.comp B Z0 D i h = g' /\ C.comp Cc Z0 D i k = f' /\
    C.comp A Cc Z0 k g = C.comp A B Z0 h f ==>
    ?x. x IN C.hom D Z0 /\ C.comp D Z0 D i x = C.id D
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_assum (qspecl_then [`Z0`,`h`,`k`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (strip_assume_tac o CONJUNCT1 o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  qexists_tac `x` >> asm_rewrite_tac[] >>
  first_x_assum (qspecl_then [`D`,`g'`,`f'`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (assume_tac o CONJUNCT2 o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  first_x_assum irule >>
  `C.comp D Z0 D i x IN C.hom D D /\ C.id D IN C.hom D D` by metis_tac[] >>
  `C.comp B D D (C.comp D Z0 D i x) g' = C.comp B Z0 D i (C.comp B D Z0 x g')` by metis_tac[] >>
  `C.comp Cc D D (C.comp D Z0 D i x) f' = C.comp Cc Z0 D i (C.comp Cc D Z0 x f')` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 12.25: the items of the span are the images of the two morphisms *)
Theorem fagt_12_25_aux_spanit:
  !XG h k BG CG y.
    y IN f1215_items (f1225_span XG h k BG CG) ==>
    (?b. b IN f1215_items BG /\ f1215_img h b = y) \/
    (?c. c IN f1215_items CG /\ f1215_img k c = y)
Proof
  rpt gen_tac >> Cases_on `y` >>
  simp[fagt_12_22_aux_items, f1225_span_def] >> strip_tac
  >- (disj1_tac >> qexists_tac `TyV x` >> simp[fagt_12_22_aux_items, f1215_img_def])
  >- (disj2_tac >> qexists_tac `TyV x` >> simp[fagt_12_22_aux_items, f1215_img_def])
  >- (disj1_tac >> qexists_tac `TyE x` >> simp[fagt_12_22_aux_items, f1215_img_def])
  >- (disj2_tac >> qexists_tac `TyE x` >> simp[fagt_12_22_aux_items, f1215_img_def])
  >- (disj1_tac >> qexists_tac `TyNA x` >> simp[fagt_12_22_aux_items, f1215_img_def])
  >- (disj2_tac >> qexists_tac `TyNA x` >> simp[fagt_12_22_aux_items, f1215_img_def])
  >- (disj1_tac >> qexists_tac `TyEA x` >> simp[fagt_12_22_aux_items, f1215_img_def])
  >> disj2_tac >> qexists_tac `TyEA x` >> simp[fagt_12_22_aux_items, f1215_img_def]
QED

(* aux for 12.25: the identity of AGraphs fixes items *)
Theorem fagt_12_25_aux_imgid:
  !SIG Sd P x. x IN f1215_items (FST P) ==>
    f1215_img (FST ((AGraphs SIG Sd).id P)) x = x
Proof
  rpt gen_tac >> Cases_on `x` >>
  simp[fagt_12_22_aux_items, fagt_8_6_def, egmor_id_def, f1215_img_def]
QED

val laws = MATCH_MP fagt_7_18_c1_aux_laws (SPEC_ALL fagt_8_12_aux_cat);

(* aux for 12.25: the two legs of a pushout in AGraphs_ATG are jointly surjective on items *)
Theorem fagt_12_25_aux_js:
  !SIG Sd zc TG (AG0 : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg)
     t0 AG1 t1 AG2 t2 f g X tX k h.
    INJ zc SIG.sorts UNIV /\
    is_pushout (AGraphs_ATG SIG Sd zc TG)
      ((AG0,t0),(AG1,t1),(AG2,t2),(X,tX))
      (((AG0,t0),(f,(AG1,t1))), ((AG0,t0),(g,(AG2,t2))))
      (((AG2,t2),(k,(X,tX))), ((AG1,t1),(h,(X,tX)))) ==>
    !y. y IN f1215_items (FST X) ==>
        (?b. b IN f1215_items (FST AG1) /\ f1215_img (FST h) b = y) \/
        (?c. c IN f1215_items (FST AG2) /\ f1215_img (FST k) c = y)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `Z0 = (f1225_span (FST X) (FST h) (FST k) (FST AG1) (FST AG2), SND X)` >>
  qabbrev_tac `tZ = (AGraphs SIG Sd).comp Z0 X (TG, final_alg_on zc SIG) tX ((AGraphs SIG Sd).id Z0)` >>
  `is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG1 t1 f /\ is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 g /\
   is_typed_attr_gmor SIG Sd zc TG AG2 t2 X tX k /\ is_typed_attr_gmor SIG Sd zc TG AG1 t1 X tX h /\
   (AGraphs SIG Sd).comp AG0 AG2 X k g = (AGraphs SIG Sd).comp AG0 AG1 X h f` by
    (qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
     qpat_x_assum `!X' h' k'. _` kall_tac >>
     qpat_assum `INJ _ _ _` (fn th => fs[MATCH_MP (GEN_ALL fagt_4_11_c8_aux_hom) th, fagt_4_11_c8_aux_comp])) >>
  rpt (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def])) >>
  `is_attr_type_graph SIG Sd zc TG /\ tX IN (AGraphs SIG Sd).hom X (TG, final_alg_on zc SIG) /\
   X IN (AGraphs SIG Sd).obj /\ AG1 IN (AGraphs SIG Sd).obj /\ AG2 IN (AGraphs SIG Sd).obj` by
    fs[fagt_8_7_def] >>
  `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
    (fs[fagt_8_7_atg_def] >> simp[fagt_8_6_def]) >>
  drule fagt_12_24_aux_cat >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`AG1`,`AG2`,`X`,`h`,`k`,`Z0`] mp_tac fagt_12_25_aux_span2 >>
  (impl_tac >- (qunabbrev_tac `Z0` >> asm_rewrite_tac[])) >> strip_tac >>
  `tZ IN (AGraphs SIG Sd).hom Z0 (TG, final_alg_on zc SIG)` by
    (qunabbrev_tac `tZ` >> irule (cj 1 laws) >> asm_rewrite_tac[]) >>
  `is_typed_attr_graph SIG Sd zc TG Z0 tZ` by asm_rewrite_tac[fagt_8_7_def] >>
  `(AGraphs SIG Sd).comp AG1 Z0 (TG, final_alg_on zc SIG) tZ h = t1` by
    (qunabbrev_tac `tZ` >>
     `(AGraphs SIG Sd).comp AG1 Z0 (TG, final_alg_on zc SIG)
        ((AGraphs SIG Sd).comp Z0 X (TG, final_alg_on zc SIG) tX ((AGraphs SIG Sd).id Z0)) h =
      (AGraphs SIG Sd).comp AG1 X (TG, final_alg_on zc SIG) tX
        ((AGraphs SIG Sd).comp AG1 Z0 X ((AGraphs SIG Sd).id Z0) h)` by
       (irule (cj 2 laws) >> asm_rewrite_tac[]) >>
     asm_rewrite_tac[]) >>
  `(AGraphs SIG Sd).comp AG2 Z0 (TG, final_alg_on zc SIG) tZ k = t2` by
    (qunabbrev_tac `tZ` >>
     `(AGraphs SIG Sd).comp AG2 Z0 (TG, final_alg_on zc SIG)
        ((AGraphs SIG Sd).comp Z0 X (TG, final_alg_on zc SIG) tX ((AGraphs SIG Sd).id Z0)) k =
      (AGraphs SIG Sd).comp AG2 X (TG, final_alg_on zc SIG) tX
        ((AGraphs SIG Sd).comp AG2 Z0 X ((AGraphs SIG Sd).id Z0) k)` by
       (irule (cj 2 laws) >> asm_rewrite_tac[]) >>
     asm_rewrite_tac[]) >>
  `(AGraphs SIG Sd).comp AG0 AG2 Z0 k g = (AGraphs SIG Sd).comp AG0 AG1 Z0 h f` by
    (qpat_x_assum `_.comp AG0 AG2 X k g = _` mp_tac >> simp[fagt_8_6_def]) >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AG0,t0)`,`(AG1,t1)`,`(AG2,t2)`,`(X,tX)`,
               `((AG0,t0),(f,(AG1,t1)))`,`((AG0,t0),(g,(AG2,t2)))`,
               `((AG2,t2),(k,(X,tX)))`,`((AG1,t1),(h,(X,tX)))`,
               `(Z0,tZ)`,`((Z0,tZ),((AGraphs SIG Sd).id Z0,(X,tX)))`,
               `((AG1,t1),(h,(Z0,tZ)))`,`((AG2,t2),(k,(Z0,tZ)))`] mp_tac fagt_12_25_aux_sec >>
  impl_tac
  >- (qpat_assum `INJ zc _ _` (fn hz =>
        asm_rewrite_tac[MATCH_MP fagt_4_11_c8_aux_hom hz, fagt_4_11_c8_aux_comp,
                        fagt_8_7_mor_def, pairTheory.PAIR_EQ]) >>
      conj_tac >- (simp[fagt_8_8_def, fagt_A_5_def] >> asm_rewrite_tac[]) >>
      asm_simp_tac bool_ss [] >> qunabbrev_tac `tZ` >> rewrite_tac[]) >>
  qpat_assum `INJ zc _ _` (fn hz => rewrite_tac[MATCH_MP fagt_4_11_c8_aux_hom hz]) >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `(AGraphs SIG Sd).comp X Z0 X ((AGraphs SIG Sd).id Z0) m = (AGraphs SIG Sd).id X` by
    (qpat_x_assum `_.comp (X,tX) (Z0,tZ) (X,tX) _ _ = _` mp_tac >>
     simp[fagt_4_11_c8_aux_comp] >> simp[fagt_8_8_def, fagt_A_5_def]) >>
  `m IN (AGraphs SIG Sd).hom X Z0` by fs[fagt_8_7_mor_def] >>
  rpt strip_tac >>
  qspecl_then [`SIG`,`Sd`,`X`,`Z0`,`m`,`y`] mp_tac fagt_12_22_aux_5 >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`X`,`Z0`,`X`,`(AGraphs SIG Sd).id Z0`,`m`,`(AGraphs SIG Sd).id X`,`y`]
    mp_tac fagt_12_22_aux_3 >>
  (impl_tac >- asm_rewrite_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`X`,`y`] mp_tac fagt_12_25_aux_imgid >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_then SUBST1_TAC >>
  qspecl_then [`SIG`,`Sd`,`Z0`,`f1215_img (FST m) y`] mp_tac fagt_12_25_aux_imgid >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_then SUBST1_TAC >>
  disch_then SUBST_ALL_TAC >>
  qpat_x_assum `y IN f1215_items (FST Z0)` mp_tac >>
  qunabbrev_tac `Z0` >> rewrite_tac[pairTheory.FST] >>
  disch_then (ACCEPT_TAC o MATCH_MP fagt_12_25_aux_spanit)
QED

(* aux for 12.25: an item of H is the image of an item of D or is created by the production *)
Theorem fagt_12_25_aux_7:
  !SIG Sd zc TG A0 (GL : ('eea,'eg,'ena,'s,'vg) egraph) tL GK tK GR tR l r G m AD tD kk f AH tH n g0.
    attr_dpo_step (SIG : ('o,'s) alg_sig) Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r G m (AD,tD) kk f
      (AH,tH) n ((AD,tD),(g0,(AH,tH))) ==>
    !y. y IN f1215_items (FST AH) ==>
        (?c. c IN f1215_items (FST AD) /\ f1215_img (FST g0) c = y) \/
        f1215_creates TG (A0,(GL,tL),(GK,tK),(GR,tR),l,r) (f1215_type tH y)
Proof
  rpt gen_tac >> strip_tac >>
  `?AG tG. G = (AG,tG)` by metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  fs[fagt_9_2_def, fagt_9_1_def] >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `kk IN (AGraphs_ATG SIG Sd zc TG).hom ((GK,A0),tK) (AD,tD) /\
   (((GR,A0),tR),n,AH,tH) IN (AGraphs_ATG SIG Sd zc TG).hom ((GR,A0),tR) (AH,tH)` by
    (rpt (qpat_x_assum `is_pushout _ _ _ _`
            (strip_assume_tac o REWRITE_RULE [fagt_2_16_def])) >>
     asm_rewrite_tac[]) >>
  rpt (qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `_ IN (AGraphs_ATG _ _ _ _).hom _ _`
         (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz, pairTheory.PAIR_EQ]))) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  rename1 `is_typed_attr_gmor _ _ _ _ (GK,A0) tK AD tD k0` >>
  rename1 `is_typed_attr_gmor _ _ _ _ (GR,A0) tR AH tH n0` >>
  `(AGraphs SIG Sd).comp (GK,A0) AD AH g0 k0 =
   (AGraphs SIG Sd).comp (GK,A0) (GR,A0) AH n0 r` by
    (qpat_x_assum `is_pushout _ (_,((GR,A0),tR),_,_) _ _`
            (strip_assume_tac o
             REWRITE_RULE [fagt_2_16_def, fagt_4_11_c8_aux_comp, pairTheory.PAIR_EQ]) >>
     asm_rewrite_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,A0)`,`tK`,`(GR,A0)`,`tR`,`AD`,`tD`,`r`,`k0`,
               `AH`,`tH`,`g0`,`n0`] mp_tac fagt_12_25_aux_js >>
  impl_tac >- asm_rewrite_tac[] >>
  rpt (qpat_x_assum `is_pushout _ _ _ _` kall_tac) >>
  rewrite_tac[pairTheory.FST, pairTheory.SND] >> rpt strip_tac >>
  rpt (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def])) >>
  `tH IN (AGraphs SIG Sd).hom AH (TG,final_alg_on zc SIG)` by fs[fagt_8_7_def] >>
  first_x_assum drule >> strip_tac
  >- (Cases_on `b IN IMAGE (f1215_img (FST r)) (f1215_items GK)`
      >- (disj1_tac >> fs[] >> rename1 `a IN f1215_items GK` >>
          qexists_tac `f1215_img (FST k0) a` >>
          `a IN f1215_items (FST (GK,A0))` by asm_rewrite_tac[pairTheory.FST] >>
          conj_tac >- metis_tac[fagt_12_22_aux_5] >>
          metis_tac[fagt_12_22_aux_7])
      >> disj2_tac >> simp[f1215_creates_def] >> qexists_tac `b` >>
      `b IN f1215_items (FST (GR,A0))` by fs[] >>
      `f1215_img (FST tH) y IN f1215_items (FST (TG,final_alg_on zc SIG))` by
        metis_tac[fagt_12_22_aux_5] >>
      rewrite_tac[f1215_type_def, f1215_TYPE_def] >>
      conj_tac >- fs[] >>
      conj_tac >- metis_tac[fagt_12_22_aux_3] >>
      conj_tac >- fs[] >> fs[] >> metis_tac[])
  >> disj1_tac >> metis_tac[]
QED

(* aux for 12.25: a NAC satisfied after composing with a morphism of M' is satisfied before *)
Theorem fagt_12_25_aux_8:
  !(C : ('o,'m) cat) Mp L N G H d m' n.
    is_category C /\
    (!A B Cc f g. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ f IN Mp /\ g IN Mp ==>
       C.comp A B Cc g f IN Mp) /\
    G IN C.obj /\ d IN C.hom G H /\ d IN Mp /\ m' IN C.hom L G /\
    nac_sat C Mp L H (C.comp L G H d m') N n ==>
    nac_sat C Mp L G m' N n
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  fs[fagt_7_8_nac_def] >> rpt strip_tac >>
  first_x_assum (qspec_then `C.comp N G H d p` mp_tac) >>
  simp[] >> metis_tac[]
QED

(* aux for 12.25: the match n o r violates a NAC that embeds into R *)
Theorem fagt_12_25_aux_9:
  !(C : ('o,'m) cat) Mp L N R H n n' nA.
    is_category C /\
    (!A B Cc f g. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ f IN Mp /\ g IN Mp ==>
       C.comp A B Cc g f IN Mp) /\
    R IN C.obj /\ n' IN C.hom N R /\ n' IN Mp /\
    nA IN C.hom R H /\ nA IN Mp ==>
    ~nac_sat C Mp L H (C.comp L R H nA (C.comp L N R n' n)) N n
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  fs[fagt_7_8_nac_def] >>
  first_x_assum (qspec_then `C.comp N R H nA n'` mp_tac) >>
  simp[] >> metis_tac[]
QED

(* aux for 12.25: a match whose items have creation layer at most k factors through a morphism of M that misses only items of creation layer above k *)
Theorem fagt_12_25_aux_10:
  !SIG Sd zc TG (cl : ('eea,'eg,'ena,'vg) agtype -> num) k Q A0
     (GL : ('eea,'eg,'ena,'s,'vg) egraph) tL AG tG AH tH d0 m1.
    is_M_typed_mor SIG Sd zc TG AG tG AH tH d0 /\
    (!y. y IN f1215_items (FST AH) ==>
         (?x. x IN f1215_items (FST AG) /\ f1215_img (FST d0) x = y) \/
         Q (f1215_type tH y)) /\
    (!t. Q t ==> cl t > k) /\
    (!x. f1215_item_in TG (GL,tL) x ==> cl (f1215_type tL x) <= k) /\
    m1 IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,A0),tL) (AH,tH) ==>
    ?m'. m' IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,A0),tL) (AG,tG) /\
         (AGraphs_ATG SIG Sd zc TG).comp ((GL,A0),tL) (AG,tG) (AH,tH)
           ((AG,tG),(d0,(AH,tH))) m' = m1
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `m1 IN _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz])) >>
  rename1 `is_typed_attr_gmor _ _ _ _ _ _ _ _ mm` >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GL,A0)`,`tL`,`AG`,`tG`,`AH`,`tH`,`d0`,`mm`]
    mp_tac fagt_12_25_aux_5 >>
  impl_tac
  >- (asm_rewrite_tac[pairTheory.FST] >> rpt strip_tac >>
      qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ mm`
        (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def]) >>
      `tL IN (AGraphs SIG Sd).hom (GL,A0) (TG,final_alg_on zc SIG)` by fs[fagt_8_7_def] >>
      `x IN f1215_items (FST (GL,A0))` by asm_rewrite_tac[pairTheory.FST] >>
      `f1215_img (FST mm) x IN f1215_items (FST AH)` by metis_tac[fagt_12_22_aux_5] >>
      `f1215_type tH (f1215_img (FST mm) x) = f1215_type tL x` by
        (rewrite_tac[f1215_type_def] >> metis_tac[fagt_12_22_aux_3]) >>
      `f1215_item_in TG (GL,tL) x` by
        (asm_rewrite_tac[f1215_item_in_def, f1215_TYPE_def, f1215_type_def] >>
         `f1215_img (FST tL) x IN f1215_items (FST (TG,final_alg_on zc SIG))` by
           metis_tac[fagt_12_22_aux_5] >> fs[]) >>
      `cl (f1215_type tL x) <= k` by metis_tac[] >>
      qpat_x_assum `!y. y IN f1215_items (FST AH) ==> _`
        (qspec_then `f1215_img (FST mm) x` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      strip_tac >- metis_tac[] >>
      `cl (f1215_type tL x) > k` by metis_tac[] >>
      `F` suffices_by rewrite_tac[] >>
      rpt (qpat_x_assum `!x. _` kall_tac) >> decide_tac)
  >> strip_tac >>
  qexists_tac `(((GL,A0),tL),(e,(AG,tG)))` >>
  qpat_assum `INJ zc _ _` (fn hz =>
    asm_rewrite_tac[MATCH_MP fagt_4_11_c8_aux_hom hz, fagt_4_11_c8_aux_comp]) >>
  metis_tac[]
QED

(* aux for 12.25: a step of a nondeleting production at a match in M' has a tracking morphism in M that misses only created items, and its comatch is in M' *)
Theorem fagt_12_25_aux_11:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Mp A0 GL tL GR tR r G m D kk f H n g.
    is_attr_type_graph SIG Sd zc TG /\ agraph_nondel_assum SIG Sd zc TG Mp /\
    attr_dpo_step SIG Sd zc TG A0 (GL,tL) (GL,tL) (GR,tR) ((AGraphs SIG Sd).id (GL,A0)) r
      G m D kk f H n g /\
    (((GL,A0),tL),(m,G)) IN Mp ==>
    ?AG tG AH tH d0.
      G = (AG,tG) /\ H = (AH,tH) /\
      (AG,tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\ ((GR,A0),tR) IN (AGraphs_ATG SIG Sd zc TG).obj /\
      is_M_typed_mor SIG Sd zc TG AG tG AH tH d0 /\
      (((GR,A0),tR),(n,(AH,tH))) IN Mp /\
      (((GR,A0),tR),(n,(AH,tH))) IN (AGraphs_ATG SIG Sd zc TG).hom ((GR,A0),tR) (AH,tH) /\
      (AGraphs_ATG SIG Sd zc TG).comp ((GL,A0),tL) (AG,tG) (AH,tH) ((AG,tG),(d0,(AH,tH))) (((GL,A0),tL),(m,(AG,tG))) =
      (AGraphs_ATG SIG Sd zc TG).comp ((GL,A0),tL) ((GR,A0),tR) (AH,tH) (((GR,A0),tR),(n,(AH,tH))) (((GL,A0),tL),(r,((GR,A0),tR))) /\
      !y. y IN f1215_items (FST AH) ==>
          (?x. x IN f1215_items (FST AG) /\ f1215_img (FST d0) x = y) \/
          f1215_creates TG (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs SIG Sd).id (GL,A0),r)
            (f1215_type tH y)
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `?AG tG AD tD AH tH. G = (AG,tG) /\ D = (AD,tD) /\ H = (AH,tH)` by
    metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  drule fagt_12_24_aux_cat >> strip_tac >>
  `(AGraphs_ATG SIG Sd zc TG).id ((GL,A0),tL) = (((GL,A0),tL),((AGraphs SIG Sd).id (GL,A0),((GL,A0),tL)))` by
    simp[fagt_8_8_def, fagt_A_5_def] >>
  qpat_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_9_2_def, fagt_9_1_def]) >>
  qpat_x_assum `_.id _ = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
  qspecl_then [`(AGraphs_ATG SIG Sd zc TG)`,`((GL,A0),tL)`,`((GR,A0),tR)`,`(AD,tD)`,`(AG,tG)`,`(AH,tH)`,`(((GL,A0),tL),(r,((GR,A0),tR)))`,`kk`,`f`,
               `(((GL,A0),tL),(m,(AG,tG)))`,`g`,`(((GR,A0),tR),(n,(AH,tH)))`] mp_tac fagt_12_25_aux_6 >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `((GL,A0),tL) IN (AGraphs_ATG SIG Sd zc TG).obj /\ ((GR,A0),tR) IN (AGraphs_ATG SIG Sd zc TG).obj /\ (AD,tD) IN (AGraphs_ATG SIG Sd zc TG).obj /\ (AG,tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   (AH,tH) IN (AGraphs_ATG SIG Sd zc TG).obj /\ kk IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,A0),tL) (AD,tD) /\
   f IN (AGraphs_ATG SIG Sd zc TG).hom (AD,tD) (AG,tG) /\ g IN (AGraphs_ATG SIG Sd zc TG).hom (AD,tD) (AH,tH) /\
   (((GR,A0),tR),(n,(AH,tH))) IN (AGraphs_ATG SIG Sd zc TG).hom ((GR,A0),tR) (AH,tH)` by
    (rpt (qpat_x_assum `is_pushout _ _ _ _`
            (strip_assume_tac o REWRITE_RULE [fagt_2_16_def])) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `agraph_nondel_assum _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_12_14_u1_def, fagt_4_9_def, fagt_6_6_u1_def]) >>
  `(((GL,A0),tL),(r,((GR,A0),tR))) IN agraphs_atg_M SIG Sd zc TG` by
    (rewrite_tac[fagt_11_11_aux_33, fagt_4_11_c8_aux_memM] >> first_assum ACCEPT_TAC) >>
  `g IN agraphs_atg_M SIG Sd zc TG` by
    (qpat_x_assum `!A B Cc D m f n g. is_pushout _ _ _ _ /\ _ ==> _ /\ _`
       (qspecl_then [`((GL,A0),tL)`,`((GR,A0),tR)`,`(AD,tD)`,`(AH,tH)`,`(((GL,A0),tL),(r,((GR,A0),tR)))`,`kk`,`g`,`(((GR,A0),tR),(n,(AH,tH)))`] mp_tac) >>
     asm_rewrite_tac[] >> strip_tac) >>
  `j IN agraphs_atg_M SIG Sd zc TG` by
    metis_tac[fagt_4_11_c9_aux_isoM, fagt_11_11_aux_33] >>
  `(AGraphs_ATG SIG Sd zc TG).comp (AG,tG) (AD,tD) (AH,tH) g j IN agraphs_atg_M SIG Sd zc TG` by
    (qpat_x_assum `!A B Cc f g. _ ==> _.comp _ _ _ _ _ IN agraphs_atg_M _ _ _ _`
       (qspecl_then [`(AG,tG)`,`(AD,tD)`,`(AH,tH)`,`j`,`g`] mp_tac) >>
     asm_rewrite_tac[]) >>
  `j IN Mp` by (qpat_x_assum `_ SUBSET Mp` mp_tac >> rewrite_tac[SUBSET_DEF] >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  `kk IN Mp` by
    (qpat_x_assum `!A B Cc f g. _ ==> _.comp _ _ _ _ _ IN Mp`
       (qspecl_then [`((GL,A0),tL)`,`(AG,tG)`,`(AD,tD)`,`(((GL,A0),tL),(m,(AG,tG)))`,`j`] mp_tac) >>
     asm_rewrite_tac[]) >>
  `(((GR,A0),tR),(n,(AH,tH))) IN Mp` by
    (qpat_x_assum `!A B Cc D m f n g. is_pushout _ _ _ _ /\ _ ==> g IN Mp`
       (qspecl_then [`((GL,A0),tL)`,`((GR,A0),tR)`,`(AD,tD)`,`(AH,tH)`,`(((GL,A0),tL),(r,((GR,A0),tR)))`,`kk`,`g`,`(((GR,A0),tR),(n,(AH,tH)))`] mp_tac) >>
     asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `!A. _` kall_tac) >>
  rpt (qpat_x_assum `is_pushout _ _ _ _` kall_tac) >>
  qpat_x_assum `iso _ _ _ _` kall_tac >>
  qpat_x_assum `_ = kk` kall_tac >>
  qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `g IN _.hom _ _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz])) >>
  qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `j IN _.hom _ _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz])) >>
  qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `f IN _.hom _ _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz])) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  rename1 `is_typed_attr_gmor _ _ _ _ AD tD AH tH g0` >>
  rename1 `is_typed_attr_gmor _ _ _ _ AG tG AD tD j0` >>
  rename1 `is_typed_attr_gmor _ _ _ _ AD tD AG tG f0` >>
  qexistsl_tac [`AG`,`tG`,`AH`,`tH`,`(AGraphs SIG Sd).comp AG AD AH g0 j0`] >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (qpat_x_assum `_ IN agraphs_atg_M _ _ _ _` mp_tac >>
      rewrite_tac[fagt_11_11_aux_33, fagt_4_11_c8_aux_memM_comp]) >>
  conj_tac
  >- (qpat_x_assum `_.comp ((GL,A0),tL) _ _ _ _ = _.comp ((GL,A0),tL) ((GR,A0),tR) _ _ _` mp_tac >>
      rewrite_tac[fagt_4_11_c8_aux_comp]) >>
  `(AGraphs SIG Sd).comp AD AG AD j0 f0 = (AGraphs SIG Sd).id AD` by
    (qpat_x_assum `_.comp (AD,tD) (AG,tG) (AD,tD) _ _ = _` mp_tac >>
     simp[fagt_4_11_c8_aux_comp] >> simp[fagt_8_8_def, fagt_A_5_def]) >>
  `f0 IN (AGraphs SIG Sd).hom AD AG` by fs[fagt_8_7_mor_def] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`A0`,`GL`,`tL`,`GL`,`tL`,`GR`,`tR`,
               `(AGraphs SIG Sd).id (GL,A0)`,`r`,`(AG,tG)`,`m`,`AD`,`tD`,`kk`,
               `((AD,tD),(f0,(AG,tG)))`,`AH`,`tH`,`n`,`g0`] mp_tac fagt_12_25_aux_7 >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  rpt strip_tac >> first_x_assum drule >> strip_tac
  >- (disj1_tac >> qexists_tac `f1215_img (FST f0) c` >>
      conj_tac >- metis_tac[fagt_12_22_aux_5] >>
      `f1215_img (FST j0) (f1215_img (FST f0) c) = c` by
        metis_tac[fagt_12_22_aux_3, fagt_12_25_aux_imgid] >>
      `f1215_img (FST f0) c IN f1215_items (FST AG)` by metis_tac[fagt_12_22_aux_5] >>
      metis_tac[fagt_12_22_aux_3])
  >> disj2_tac >> first_assum ACCEPT_TAC
QED
