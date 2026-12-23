Theory agraph12_25b

Ancestors agraph12_25a agraph12_22a agraph12_15 agraph9_2 agraph9_1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph4_11c8 hlr7_18c1 hlr6_5c1 graph2_2 catA_1 pred_set

(* aux for 12.25: a step of a production with l = id: G is isomorphic to D and the tracking morphism g o j commutes with the match *)
Theorem fagt_12_25_aux_6:
  !(C : ('o,'m) cat) Lo Ro D G H rA kk f mA g nA.
    is_category C /\
    is_pushout C (Lo,Lo,D,G) (C.id Lo,kk) (f,mA) /\
    is_pushout C (Lo,Ro,D,H) (rA,kk) (g,nA) ==>
    ?j. iso C G D j /\ j IN C.hom G D /\
        C.comp G D G f j = C.id G /\ C.comp D G D j f = C.id D /\
        C.comp Lo D G f kk = mA /\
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

(* aux for 12.25: an item of H is the image of an item of D or is created by the production *)
Theorem fagt_12_25_aux_7:
  !SIG Sd TG A0 (GL : ('eea,'eg,'ena,'s,'vg) egraph) tL GK tK GR tR l r G m AD tD kk f AH tH n g0.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    attr_dpo_step (SIG : ('o,'s) alg_sig) Sd TG A0 (GL,tL) (GK,tK) (GR,tR) l r G m (AD,tD) kk f
      (AH,tH) n ((AD,tD),(g0,(AH,tH))) ==>
    !y. y IN f1215_items (FST AH) ==>
        (?c. c IN f1215_items (FST AD) /\ f1215_img (FST g0) c = y) \/
        f1215_creates TG (A0,(GL,tL),(GK,tK),(GR,tR),l,r) (f1215_type tH y)
Proof
  rpt gen_tac >> strip_tac >>
  `?AG tG. G = (AG,tG)` by metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  fs[fagt_9_2_def, fagt_9_1_def] >>
  `kk IN (AGraphs_ATG SIG Sd TG).hom ((GK,A0),tK) (AD,tD) /\
   (((GR,A0),tR),n,AH,tH) IN (AGraphs_ATG SIG Sd TG).hom ((GR,A0),tR) (AH,tH)` by
    (rpt (qpat_x_assum `is_pushout _ _ _ _`
            (strip_assume_tac o REWRITE_RULE [fagt_2_16_def])) >>
     asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `_ IN (AGraphs_ATG _ _ _).hom _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_4_11_c8_aux_hom, pairTheory.PAIR_EQ])) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  rename1 `is_typed_attr_gmor _ _ _ (GK,A0) tK AD tD k0` >>
  rename1 `is_typed_attr_gmor _ _ _ (GR,A0) tR AH tH n0` >>
  `(AGraphs SIG Sd).comp (GK,A0) AD AH g0 k0 =
   (AGraphs SIG Sd).comp (GK,A0) (GR,A0) AH n0 r` by
    (qpat_x_assum `is_pushout _ (_,((GR,A0),tR),_,_) _ _`
            (strip_assume_tac o
             REWRITE_RULE [fagt_2_16_def, fagt_4_11_c8_aux_comp, pairTheory.PAIR_EQ]) >>
     asm_rewrite_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`TG`,`(GK,A0)`,`tK`,`(GR,A0)`,`tR`,`AD`,`tD`,`r`,`k0`,
               `AH`,`tH`,`g0`,`n0`] mp_tac fagt_12_22_aux_6 >>
  impl_tac >- asm_rewrite_tac[] >>
  rpt (qpat_x_assum `is_pushout _ _ _ _` kall_tac) >>
  rewrite_tac[pairTheory.FST, pairTheory.SND] >> rpt strip_tac >>
  rpt (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def])) >>
  `tH IN (AGraphs SIG Sd).hom AH (TG,final_alg SIG)` by fs[fagt_8_7_def] >>
  first_x_assum drule >> strip_tac
  >- (Cases_on `b IN IMAGE (f1215_img (FST r)) (f1215_items GK)`
      >- (disj1_tac >> fs[] >> rename1 `a IN f1215_items GK` >>
          qexists_tac `f1215_img (FST k0) a` >>
          `a IN f1215_items (FST (GK,A0))` by asm_rewrite_tac[pairTheory.FST] >>
          conj_tac >- metis_tac[fagt_12_22_aux_5] >>
          metis_tac[fagt_12_22_aux_7])
      >> disj2_tac >> simp[f1215_creates_def] >> qexists_tac `b` >>
      `b IN f1215_items (FST (GR,A0))` by fs[] >>
      `f1215_img (FST tH) y IN f1215_items (FST (TG,final_alg SIG))` by
        metis_tac[fagt_12_22_aux_5] >>
      rewrite_tac[f1215_type_def, f1215_TYPE_def] >>
      conj_tac >- fs[] >>
      conj_tac >- metis_tac[fagt_12_22_aux_3] >>
      conj_tac >- fs[] >> fs[] >> metis_tac[])
  >> disj1_tac >> metis_tac[]
QED
