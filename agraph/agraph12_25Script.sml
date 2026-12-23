Theory agraph12_25

Ancestors agraph12_25b agraph12_25a agraph12_22 agraph12_24 agraph12_21 agraph12_15 agraph12_14u1 agraph12_5 agraph11_11 agraph11_5 agraph9_4 agraph9_2 agraph8_10 agraph8_8 agraph4_11c8 hlr7_8 pred_set

(* aux for 12.25: a nondeletion production has the type conditions on L and R *)
Theorem fagt_12_25_aux_1:
  !DSIG Sd TG Mp pl NACp cl p.
    f1215_nondel_conds DSIG Sd TG Mp pl NACp cl p ==>
    !t. f1215_creates TG p t ==> cl t > pl p
Proof
  simp[pairTheory.FORALL_PROD, f1215_nondel_conds_def]
QED

(* aux for 12.25: in a nondeletion production every typed item of L has cl <= pl p, and K = L with l = id *)
Theorem fagt_12_25_aux_L:
  !DSIG Sd TG Mp pl NACp cl Alg GL tL GK tK GR tR l r.
    f1215_nondel_conds DSIG Sd TG Mp pl NACp cl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) ==>
    (GK,tK) = (GL,tL) /\ l = (AGraphs DSIG Sd).id (GL,Alg) /\
    !x. f1215_item_in TG (GL,tL) x ==>
        cl (f1215_type tL x) <= pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r)
Proof
  simp_tac std_ss [f1215_nondel_conds_def] >> rpt strip_tac >> fs[]
QED

(* aux for 12.25: the matches of p into G that satisfy the NACs of p *)
Definition f1225_msat_def:
  f1225_msat DSIG Sd TG Mp NACp G (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) =
    {m | m IN (AGraphs_ATG DSIG Sd TG).hom ((GL,Alg),tL) G /\
         f1215_nacs_sat DSIG Sd TG Mp ((GL,Alg),tL) G m
           (NACp (Alg,(GL,tL),(GK,tK),(GR,tR),l,r))}
End

(* aux for 12.25: the pairs (p, m) of a production of layer k and a match into G satisfying its NACs *)
Definition f1225_pm_def:
  f1225_pm DSIG Sd TG Mp P pl NACp k G =
    {(p,m) | p IN P /\ pl p = k /\ m IN f1225_msat DSIG Sd TG Mp NACp G p}
End

(* aux for 12.25: a finite family of finite sets has a finite sum *)
Theorem fagt_12_25_aux_12:
  !(P : 'a set) Q (f : 'a -> 'b set).
    FINITE P /\ (!p. p IN P /\ Q p ==> FINITE (f p)) ==>
    FINITE {(p,m) | p IN P /\ Q p /\ m IN f p}
Proof
  rpt strip_tac >>
  `{(p,m) | p IN P /\ Q p /\ m IN f p} =
   BIGUNION (IMAGE (\p. IMAGE (\m. (p,m)) (f p)) {p | p IN P /\ Q p})` by
    (rewrite_tac[EXTENSION] >> Cases >>
     simp[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >>
  `FINITE {p | p IN P /\ Q p}` by
    (irule SUBSET_FINITE >> qexists_tac `P` >> simp[SUBSET_DEF]) >>
  simp[PULL_EXISTS]
QED

(* aux for 12.25: a NAC-satisfying match of a layer-k production into H has an essential match into G that satisfies the NACs and differs from the match just used *)
Theorem fagt_12_25_aux_13:
  !DSIG Sd TG Mp pl NACp (cl : ('eea,'eg,'ena,'vg) agtype -> num) k A0
     (GL : ('eea,'eg,'ena,'s,'vg) egraph) tL GR tR r AG tG AH tH d0 m n
     A' GL' tL' GK' tK' GR' tR' l' r' m1.
    is_attr_type_graph DSIG Sd TG /\ agraph_nondel_assum DSIG Sd TG Mp /\
    f1215_nondel_conds DSIG Sd TG Mp pl NACp cl (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r) /\
    pl (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r) = k /\
    f1215_nondel_conds DSIG Sd TG Mp pl NACp cl (A',(GL',tL'),(GK',tK'),(GR',tR'),l',r') /\
    pl (A',(GL',tL'),(GK',tK'),(GR',tR'),l',r') = k /\
    (AG,tG) IN (AGraphs_ATG DSIG Sd TG).obj /\ ((GR,A0),tR) IN (AGraphs_ATG DSIG Sd TG).obj /\
    is_M_typed_mor DSIG Sd TG AG tG AH tH d0 /\
    (((GR,A0),tR),(n,(AH,tH))) IN Mp /\
    (((GR,A0),tR),(n,(AH,tH))) IN (AGraphs_ATG DSIG Sd TG).hom ((GR,A0),tR) (AH,tH) /\
    (AGraphs_ATG DSIG Sd TG).comp ((GL,A0),tL) (AG,tG) (AH,tH) ((AG,tG),(d0,(AH,tH))) (((GL,A0),tL),(m,(AG,tG))) =
    (AGraphs_ATG DSIG Sd TG).comp ((GL,A0),tL) ((GR,A0),tR) (AH,tH) (((GR,A0),tR),(n,(AH,tH))) (((GL,A0),tL),(r,((GR,A0),tR))) /\
    (!y. y IN f1215_items (FST AH) ==>
         (?x. x IN f1215_items (FST AG) /\ f1215_img (FST d0) x = y) \/
         f1215_creates TG (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r) (f1215_type tH y)) /\
    m1 IN (AGraphs_ATG DSIG Sd TG).hom ((GL',A'),tL') (AH,tH) /\
    f1215_nacs_sat DSIG Sd TG Mp ((GL',A'),tL') (AH,tH) m1 (NACp (A',(GL',tL'),(GK',tK'),(GR',tR'),l',r')) ==>
    ?m'. m' IN (AGraphs_ATG DSIG Sd TG).hom ((GL',A'),tL') (AG,tG) /\
         (AGraphs_ATG DSIG Sd TG).comp ((GL',A'),tL') (AG,tG) (AH,tH) ((AG,tG),(d0,(AH,tH))) m' = m1 /\
         f1215_nacs_sat DSIG Sd TG Mp ((GL',A'),tL') (AG,tG) m' (NACp (A',(GL',tL'),(GK',tK'),(GR',tR'),l',r')) /\
         ((A',(GL',tL'),(GK',tK'),(GR',tR'),l',r') = (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r) ==> m' <> (((GL,A0),tL),(m,(AG,tG))))
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_12_24_aux_cat >> strip_tac >>
  qpat_x_assum `agraph_nondel_assum _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_12_14_u1_def]) >>
  qpat_x_assum `is_adhesive_hlr_category _ _` kall_tac >>
  qpat_x_assum `po_closed_along_M _ _ _` kall_tac >>
  `!x. f1215_item_in TG (GL',tL') x ==> cl (f1215_type tL' x) <= k` by
    metis_tac[fagt_12_25_aux_L] >>
  `!t. f1215_creates TG (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r) t ==> cl t > k` by metis_tac[fagt_12_25_aux_1] >>
  qspecl_then [`DSIG`,`Sd`,`TG`,`cl`,`k`,`f1215_creates TG (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r)`,`A'`,`GL'`,`tL'`,
               `AG`,`tG`,`AH`,`tH`,`d0`,`m1`] mp_tac fagt_12_25_aux_10 >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  `((AG,tG),(d0,(AH,tH))) IN (AGraphs_ATG DSIG Sd TG).hom (AG,tG) (AH,tH) /\ ((AG,tG),(d0,(AH,tH))) IN Mp` by
    (conj_tac
     >- (rewrite_tac[fagt_4_11_c8_aux_hom] >> fs[fagt_8_10_typed_def])
     >> qpat_x_assum `_ SUBSET Mp` mp_tac >> rewrite_tac[SUBSET_DEF] >>
     disch_then irule >>
     asm_rewrite_tac[fagt_11_11_aux_33, fagt_4_11_c8_aux_memM]) >>
  qexists_tac `m'` >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (qpat_x_assum `f1215_nacs_sat _ _ _ _ _ _ _ _` mp_tac >>
      rewrite_tac[f1215_nacs_sat_def, fagt_12_5_def] >> rpt strip_tac >>
      qpat_x_assum `!N n. (N,n) IN _ ==> nac_sat _ _ _ _ _ _ _` drule >> strip_tac >>
      qspecl_then [`(AGraphs_ATG DSIG Sd TG)`,`Mp`,`((GL',A'),tL')`,`N`,`(AG,tG)`,`(AH,tH)`,
                   `((AG,tG),(d0,(AH,tH)))`,`m'`,`n'`] mp_tac fagt_12_25_aux_8 >>
      impl_tac >- (asm_rewrite_tac[] >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC)
  >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  fs[] >> rpt BasicProvers.VAR_EQ_TAC >>
  qpat_x_assum `f1215_nondel_conds _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [f1215_nondel_conds_def]) >>
  qpat_x_assum `f1215_nacs_sat _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [f1215_nacs_sat_def, fagt_12_5_def]) >>
  disch_then drule >> strip_tac >>
  qspecl_then [`(AGraphs_ATG DSIG Sd TG)`,`Mp`,`((GK',A'),tK')`,`N`,`((GR,A'),tR)`,`(AH,tH)`,`n'`,`n''`,`(((GR,A'),tR),(n,(AH,tH)))`]
    mp_tac fagt_12_25_aux_9 >>
  asm_rewrite_tac[] >> metis_tac[]
QED
