Theory agraph9_3c2

Ancestors agraph9_2 agraph9_1 agraph8_14 agraph8_14Aux agraph8_12 agraph8_11c4 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph4_11c9 agraph4_11c8 hlr7_18c1 hlr6_5c1 hlr4_27 graph2_2b graph2_2 catA_1b catA_1 algB_8 pred_set

(* aux for 9.3-c2: in the 8.12 pushout along an identity data part, the opposite data part is unchanged *)
Theorem fagt_9_3_c2_aux_nd:
  !SIG Sd (AG0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) AG1 AG2 f g AG3 f' g'.
    apo AG0 AG1 AG2 f g AG3 f' g' /\ SND AG0 = SND AG1 /\
    SND f = (\s x. if x IN (SND AG0).carrier s then x else ARB) /\
    g IN (AGraphs SIG Sd).hom AG0 AG2 ==>
    SND g' = SND g
Proof
  rpt strip_tac >>
  `!s x. x IN (SND AG0).carrier s ==> alg_inv (SND AG0) (SND AG1) (SND f) s x = x` by
    (rpt strip_tac >>
     `!s. BIJ (SND f s) ((SND AG0).carrier s) ((SND AG1).carrier s)` by
       (rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> gvs[] >> metis_tac[]) >>
     drule fagt_8_11_c4_aux_inv >> strip_tac >>
     first_x_assum (qspecl_then [`s`, `x`] mp_tac) >> gvs[]) >>
  drule fagt_8_12_aux_homarb >> strip_tac >>
  fs[apo_def] >> simp[FUN_EQ_THM] >> rw[] >> gvs[]
QED

(* aux for 9.3-c2: a match factored through an identity data part has the match's data part *)
Theorem fagt_9_3_c2_aux_md:
  !SIG Sd K0 L D G l m k f.
    k IN (AGraphs SIG Sd).hom K0 D /\ f IN (AGraphs SIG Sd).hom D G /\
    l IN (AGraphs SIG Sd).hom K0 L /\ m IN (AGraphs SIG Sd).hom L G /\
    SND f = (\s x. if x IN (SND D).carrier s then x else ARB) /\
    SND l = (\s x. if x IN (SND K0).carrier s then x else ARB) /\ SND L = SND K0 /\
    (AGraphs SIG Sd).comp K0 D G f k = (AGraphs SIG Sd).comp K0 L G m l ==>
    SND k = SND m
Proof
  rpt strip_tac >>
  qpat_x_assum `_ = _` (strip_assume_tac o MATCH_MP fagt_8_12_aux_commpt) >>
  qpat_assum `k IN _` (strip_assume_tac o MATCH_MP fagt_8_12_aux_homarb) >>
  qpat_assum `m IN _` (strip_assume_tac o MATCH_MP fagt_8_12_aux_homarb) >>
  `!s x. x IN (SND K0).carrier s ==> SND k s x IN (SND D).carrier s` by
    fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_B_8_def] >>
  simp[FUN_EQ_THM] >> qx_genl_tac [`s`, `x`] >>
  Cases_on `x IN (SND K0).carrier s` >> gvs[] >>
  first_x_assum (qspecl_then [`s`, `x`] mp_tac) >> simp[]
QED

(* aux for 9.3-c2: an M-morphism into G factors as an iso followed by one with G's algebra and identity data part *)
Theorem fagt_9_3_c2_aux_dp:
  !SIG Sd zc TG AD tD0 AG tG f0.
    is_M_typed_mor SIG Sd zc TG AD tD0 AG tG f0 ==>
    ?GD tD fD i.
      iso (AGraphs_ATG SIG Sd zc TG) (AD,tD0) ((GD,SND AG),tD) i /\
      (((GD,SND AG),tD),(fD,(AG,tG))) IN
        (AGraphs_ATG SIG Sd zc TG).hom ((GD,SND AG),tD) (AG,tG) /\
      (AGraphs_ATG SIG Sd zc TG).comp (AD,tD0) ((GD,SND AG),tD) (AG,tG)
        (((GD,SND AG),tD),(fD,(AG,tG))) i = ((AD,tD0),(f0,(AG,tG))) /\
      SND fD = (\s x. if x IN (SND AG).carrier s then x else ARB)
Proof
  rpt strip_tac >>
  `is_typed_attr_gmor SIG Sd zc TG AG tG AG tG ((AGraphs SIG Sd).id AG)` by
    (fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
     `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
       fs[fagt_8_6_def, fagt_8_7_atg_def] >>
     metis_tac[REWRITE_RULE [fagt_2_10_def] fagt_8_12_aux_cat]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`AG`,`tG`,`AD`,`tD0`,`AG`,`tG`,`f0`,`(AGraphs SIG Sd).id AG`]
    mp_tac (cj 2 fagt_8_14) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  `SND AG0 = SND AG /\ SND f = (\s x. if x IN (SND AG).carrier s then x else ARB)` by
    fs[apb_def] >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by
    (irule fagt_4_11_c9_aux_cat >> qexists_tac `(AG,tG)` >> fs[fagt_2_22_def]) >>
  `is_pullback (AGraphs_ATG SIG Sd zc TG) ((AD,tD0),(AG,tG),(AD,tD0),(AG,tG))
     (((AD,tD0),f0,AG,tG),((AG,tG),(AGraphs SIG Sd).id AG,AG,tG))
     (((AD,tD0),f0,AG,tG),((AD,tD0),(AGraphs SIG Sd).id AD,AD,tD0))` by
    (qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AD,tD0)`,`(AG,tG)`,`((AD,tD0),f0,AG,tG)`]
       mp_tac fagt_4_27 >>
     impl_tac >- fs[fagt_2_22_def] >>
     simp[fagt_8_8_def, fagt_A_5_def]) >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AG0,t0)`,`(AD,tD0)`] mp_tac (cj 1 fagt_2_27) >>
  disch_then drule_all >> strip_tac >>
  qexistsl_tac [`FST AG0`, `t0`, `f`, `d`] >>
  `(FST AG0, SND AG) = AG0` by metis_tac[pairTheory.PAIR] >>
  rpt (qpat_x_assum `t0 = _` kall_tac) >>
  qpat_x_assum `is_pullback _ ((AG0,t0),_) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  asm_rewrite_tac[]
QED

(* aux for 9.3-c2: precomposing with an iso and then its inverse cancels *)
Theorem fagt_9_3_c2_aux_cancel:
  !(C : ('o,'m) cat) X Y Z h i ii.
    is_category C /\ X IN C.obj /\ Y IN C.obj /\ Z IN C.obj /\
    h IN C.hom Y Z /\ i IN C.hom X Y /\ ii IN C.hom Y X /\
    C.comp Y X Y i ii = C.id Y ==>
    C.comp Y X Z (C.comp X Y Z h i) ii = h
Proof
  rw[fagt_2_10_def] >> metis_tac[]
QED

(* aux for 9.3-c2: a square rebased along an iso and back commutes with the original arrows *)
Theorem fagt_9_3_c2_aux_cancel2:
  !(C : ('o,'m) cat) D D' H H' j g i ii.
    is_category C /\ D IN C.obj /\ D' IN C.obj /\ H IN C.obj /\ H' IN C.obj /\
    j IN C.hom H H' /\ g IN C.hom D H /\ i IN C.hom D D' /\ ii IN C.hom D' D /\
    C.comp D D' D ii i = C.id D ==>
    C.comp D D' H' (C.comp D' H H' j (C.comp D' D H g ii)) i = C.comp D H H' j g
Proof
  rw[fagt_2_10_def] >> metis_tac[]
QED

(* aux for 9.3-c2: composites of morphisms are morphisms *)
Theorem fagt_9_3_c2_aux_ch:
  !(C : ('o,'m) cat) A B Cc f g.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    g IN C.hom B Cc /\ f IN C.hom A B ==>
    C.comp A B Cc g f IN C.hom A Cc
Proof
  rw[fagt_2_10_def] >> metis_tac[]
QED

(* up to iso of the DPO diagram: G, m and the production stay; D and H are replaced *)
(* Claim 9.3-c2 p183 l1 | deps: Def 9.1, Def 9.2, Def 8.10, Fact 8.12, Fact 8.14, Claim 4.11-c9 | proof: own *)
Theorem fagt_9_3_c2:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
    Alg GL tL GK tK GR tR l r GG DG tG m D k f H n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
      ((GG,DG),tG) m D k f H n g ==>
    ?GD tD kD fD GH tH nH gH i j.
      attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
        ((GG,DG),tG) m
        ((GD,DG),tD) (((GK,Alg),tK),(kD,((GD,DG),tD)))
        (((GD,DG),tD),(fD,((GG,DG),tG)))
        ((GH,DG),tH) nH
        (((GD,DG),tD),(gH,((GH,DG),tH))) /\
      iso (AGraphs_ATG SIG Sd zc TG) D ((GD,DG),tD) i /\
      iso (AGraphs_ATG SIG Sd zc TG) H ((GH,DG),tH) j /\
      (AGraphs_ATG SIG Sd zc TG).comp ((GK,Alg),tK) D ((GD,DG),tD) i k =
        (((GK,Alg),tK),(kD,((GD,DG),tD))) /\
      (AGraphs_ATG SIG Sd zc TG).comp D ((GD,DG),tD) ((GG,DG),tG)
        (((GD,DG),tD),(fD,((GG,DG),tG))) i = f /\
      (AGraphs_ATG SIG Sd zc TG).comp D ((GD,DG),tD) ((GH,DG),tH)
        (((GD,DG),tD),(gH,((GH,DG),tH))) i =
      (AGraphs_ATG SIG Sd zc TG).comp D H ((GH,DG),tH) j g /\
      (AGraphs_ATG SIG Sd zc TG).comp ((GR,Alg),tR) H ((GH,DG),tH) j
        (((GR,Alg),tR),(n,H)) = (((GR,Alg),tR),(nH,((GH,DG),tH))) /\
      SND fD = (\s x. if x IN DG.carrier s then x else ARB) /\
      SND gH = (\s x. if x IN DG.carrier s then x else ARB) /\
      SND kD = SND m /\ SND nH = SND m
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_9_2_def]) >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  Cases_on `D` >> rename1 `is_pushout _ (_,_,(AD,tD0),_)` >>
  Cases_on `H` >> rename1 `is_pushout _ (_,_,_,(AH,tH0))` >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by
    (`((GK,Alg'),tK) IN (AGraphs_ATG SIG Sd zc TG).obj` by fs[fagt_2_16_def] >>
     metis_tac[fagt_4_11_c9_aux_cat]) >>
  `f IN atg_M SIG Sd zc TG` by
    (irule fagt_4_11_c9_aux_po_cl >> simp[] >>
     first_assum (irule_at Any) >> fs[fagt_4_11_c8_aux_memM, fagt_9_1_def]) >>
  `f IN (AGraphs_ATG SIG Sd zc TG).hom (AD,tD0) ((GG,DG),tG) /\
   k IN (AGraphs_ATG SIG Sd zc TG).hom ((GK,Alg'),tK) (AD,tD0) /\
   g IN (AGraphs_ATG SIG Sd zc TG).hom (AD,tD0) (AH,tH0) /\
   (((GR,Alg'),tR),(n,(AH,tH0))) IN
     (AGraphs_ATG SIG Sd zc TG).hom ((GR,Alg'),tR) (AH,tH0) /\
   ((GK,Alg'),tK) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   ((GR,Alg'),tR) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   ((GG,DG),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   (AH,tH0) IN (AGraphs_ATG SIG Sd zc TG).obj` by fs[fagt_2_16_def] >>
  `?f0. f = ((AD,tD0),(f0,((GG,DG),tG))) /\
        is_M_typed_mor SIG Sd zc TG AD tD0 (GG,DG) tG f0` by
    metis_tac[fagt_4_11_c8_aux_M] >>
  `?k0. k = (((GK,Alg'),tK),(k0,(AD,tD0))) /\
        is_typed_attr_gmor SIG Sd zc TG (GK,Alg') tK AD tD0 k0` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  `?g0. g = ((AD,tD0),(g0,(AH,tH0))) /\
        is_typed_attr_gmor SIG Sd zc TG AD tD0 AH tH0 g0` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`AD`,`tD0`,`(GG,DG)`,`tG`,`f0`]
    mp_tac fagt_9_3_c2_aux_dp >>
  impl_tac >- simp[] >> rewrite_tac[pairTheory.SND] >>
  disch_then (qx_choosel_then [`GD`,`tD`,`fD`,`i`] strip_assume_tac) >>
  qpat_x_assum `f = _` SUBST_ALL_TAC >>
  qpat_x_assum `k = _` SUBST_ALL_TAC >>
  qpat_x_assum `g = _` SUBST_ALL_TAC >>
  qpat_x_assum `(AGraphs_ATG SIG Sd zc TG).comp (AD,tD0) _ _ _ i = _`
    (SUBST_ALL_TAC o SYM) >>
  `(AD,tD0) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   ((GD,DG),tD) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   i IN (AGraphs_ATG SIG Sd zc TG).hom (AD,tD0) ((GD,DG),tD)` by fs[fagt_A_9_def] >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AD,tD0)`,`((GD,DG),tD)`,`i`]
    mp_tac fagt_6_5_c1_aux_inv >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `ii` strip_assume_tac) >>
  (* k_D: i o k *)
  `(AGraphs_ATG SIG Sd zc TG).comp ((GK,Alg'),tK) (AD,tD0) ((GD,DG),tD) i
     (((GK,Alg'),tK),k0,AD,tD0) IN
   (AGraphs_ATG SIG Sd zc TG).hom ((GK,Alg'),tK) ((GD,DG),tD)` by
    (irule fagt_9_3_c2_aux_ch >> asm_rewrite_tac[]) >>
  qpat_assum `INJ zc _ _` (fn hz => pop_assum (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz])) >>
  rename1 `is_typed_attr_gmor _ _ _ _ (GK,Alg') tK (GD,DG) tD kD0` >>
  `(AGraphs_ATG SIG Sd zc TG).comp ((GD,DG),tD) (AD,tD0) ((GG,DG),tG)
     ((AGraphs_ATG SIG Sd zc TG).comp (AD,tD0) ((GD,DG),tD) ((GG,DG),tG)
        (((GD,DG),tD),fD,(GG,DG),tG) i) ii = (((GD,DG),tD),fD,(GG,DG),tG)` by
    (irule fagt_9_3_c2_aux_cancel >> asm_rewrite_tac[]) >>
  (* (1) rebased onto D' *)
  `is_pushout (AGraphs_ATG SIG Sd zc TG)
     (((GK,Alg'),tK),((GL,Alg'),tL),((GD,DG),tD),(GG,DG),tG)
     ((((GK,Alg'),tK),l,(GL,Alg'),tL),(((GK,Alg'),tK),kD0,(GD,DG),tD))
     ((((GD,DG),tD),fD,(GG,DG),tG),((GL,Alg'),tL),m,(GG,DG),tG)` by
    (qpat_assum `_ = (((GK,Alg'),tK),kD0,(GD,DG),tD)` (SUBST1_TAC o SYM) >>
     qpat_assum `_ = (((GD,DG),tD),fD,(GG,DG),tG)` (SUBST1_TAC o SYM) >>
     irule fagt_7_18_c1_aux_po_cong >> asm_rewrite_tac[]) >>
  (* (2) rebased onto D' *)
  `is_pushout (AGraphs_ATG SIG Sd zc TG)
     (((GK,Alg'),tK),((GR,Alg'),tR),((GD,DG),tD),AH,tH0)
     ((((GK,Alg'),tK),r,(GR,Alg'),tR),(((GK,Alg'),tK),kD0,(GD,DG),tD))
     ((AGraphs_ATG SIG Sd zc TG).comp ((GD,DG),tD) (AD,tD0) (AH,tH0)
        ((AD,tD0),g0,AH,tH0) ii, ((GR,Alg'),tR),n,AH,tH0)` by
    (qpat_assum `_ = (((GK,Alg'),tK),kD0,(GD,DG),tD)` (SUBST1_TAC o SYM) >>
     irule fagt_7_18_c1_aux_po_cong >> asm_rewrite_tac[]) >>
  (* H' by the 8.12 construction *)
  qspecl_then [`SIG`,`Sd`,`(GK,Alg')`,`(GR,Alg')`,`(GD,DG)`,`r`,`kD0`]
    mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def] >>
  disch_then (qx_choosel_then [`AH'`,`gH`,`nH`] assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,Alg')`,`tK`,`(GR,Alg')`,`tR`,`(GD,DG)`,`tD`,
               `r`,`kD0`,`AH'`,`gH`,`nH`] mp_tac fagt_8_12_aux_typed >>
  impl_tac >- fs[fagt_9_1_def] >>
  strip_tac >>
  qpat_x_assum `?!t3. _`
    (qx_choose_then `t3` strip_assume_tac o CONJUNCT1 o CONV_RULE EXISTS_UNIQUE_CONV) >>
  qpat_x_assum `!t3. _ ==> is_pushout _ _ _ _` (qspec_then `t3` mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `SND AH' = DG /\ SND gH = (\s x. if x IN DG.carrier s then x else ARB)` by
    fs[apo_def] >>
  `?GH. AH' = (GH,DG)` by (Cases_on `AH'` >> fs[]) >>
  pop_assum SUBST_ALL_TAC >>
  `SND nH = SND kD0` by
    (qspecl_then [`SIG`,`Sd`,`(GK,Alg')`,`(GR,Alg')`,`(GD,DG)`,`r`,`kD0`,
                  `(GH,DG)`,`gH`,`nH`] mp_tac fagt_9_3_c2_aux_nd >>
     impl_tac >- fs[fagt_9_1_def, fagt_8_7_mor_def] >> simp[]) >>
  (* j : H ~ H' from uniqueness of pushouts *)
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`((GK,Alg'),tK)`,`((GR,Alg'),tR)`,
     `((GD,DG),tD)`,`(AH,tH0)`,`((GH,DG),t3)`,`(((GK,Alg'),tK),r,(GR,Alg'),tR)`,
     `(((GK,Alg'),tK),kD0,(GD,DG),tD)`,
     `(AGraphs_ATG SIG Sd zc TG).comp ((GD,DG),tD) (AD,tD0) (AH,tH0)
        ((AD,tD0),g0,AH,tH0) ii`,
     `(((GR,Alg'),tR),n,AH,tH0)`,`(((GD,DG),tD),gH,(GH,DG),t3)`,
     `(((GR,Alg'),tR),nH,(GH,DG),t3)`] mp_tac (cj 1 fagt_A_18_c1) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `j` strip_assume_tac o CONJUNCT1 o CONV_RULE EXISTS_UNIQUE_CONV) >>
  `((GH,DG),t3) IN (AGraphs_ATG SIG Sd zc TG).obj` by fs[fagt_A_9_def] >>
  `(AGraphs_ATG SIG Sd zc TG).comp (AD,tD0) ((GD,DG),tD) ((GH,DG),t3)
     (((GD,DG),tD),gH,(GH,DG),t3) i =
   (AGraphs_ATG SIG Sd zc TG).comp (AD,tD0) (AH,tH0) ((GH,DG),t3) j ((AD,tD0),g0,AH,tH0)` by
    (qpat_assum `_ = (((GD,DG),tD),gH,(GH,DG),t3)` (SUBST1_TAC o SYM) >>
     irule fagt_9_3_c2_aux_cancel2 >> asm_rewrite_tac[]) >>
  (* m_D = k_D from the data part of (1') *)
  `is_typed_attr_gmor SIG Sd zc TG (GD,DG) tD (GG,DG) tG fD` by
    (qpat_assum `(((GD,DG),tD),fD,(GG,DG),tG) IN _` mp_tac >>
     qpat_assum `INJ zc _ _` (fn hz => rewrite_tac[MATCH_MP fagt_4_11_c8_aux_hom hz, pairTheory.PAIR_EQ]) >>
     strip_tac >> asm_rewrite_tac[]) >>
  `is_typed_attr_gmor SIG Sd zc TG (GL,Alg') tL (GG,DG) tG m` by
    (qpat_assum `(((GL,Alg'),tL),m,(GG,DG),tG) IN _` mp_tac >>
     qpat_assum `INJ zc _ _` (fn hz => rewrite_tac[MATCH_MP fagt_4_11_c8_aux_hom hz, pairTheory.PAIR_EQ]) >>
     strip_tac >> asm_rewrite_tac[]) >>
  `(AGraphs SIG Sd).comp (GK,Alg') (GD,DG) (GG,DG) fD kD0 =
   (AGraphs SIG Sd).comp (GK,Alg') (GL,Alg') (GG,DG) m l` by
    (qpat_assum `is_pushout _ (_,((GL,Alg'),tL),((GD,DG),tD),_) _ _` mp_tac >>
     rewrite_tac[fagt_2_16_def, fagt_4_11_c8_aux_comp, pairTheory.PAIR_EQ] >>
     rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `SND kD0 = SND m` by
    (qspecl_then [`SIG`,`Sd`,`(GK,Alg')`,`(GL,Alg')`,`(GD,DG)`,`(GG,DG)`,
                  `l`,`m`,`kD0`,`fD`] mp_tac fagt_9_3_c2_aux_md >>
     impl_tac >- fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def] >>
     simp[]) >>
  qexistsl_tac [`GD`,`tD`,`kD0`,`fD`,`GH`,`t3`,`nH`,`gH`,`i`,`j`] >>
  asm_rewrite_tac[fagt_9_2_def]
QED
