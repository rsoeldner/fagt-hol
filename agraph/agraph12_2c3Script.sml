Theory agraph12_2c3

Ancestors agraph4_11c8 algB_11on agraph12_2c2 agraph12_1 hlr7_2 agraph11_3 graph2_3 agraph9_21c3 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 12.2-c3: the class M'_2, injective on graph nodes and on all kinds of edges, arbitrary on data *)
Definition agM2_def:
  agM2 SIG Sd zc TG =
    {M | M IN (AGraphs_ATG SIG Sd zc TG).hom (FST M) (SND (SND M)) /\
         INJ (FST (FST (SND M))).fVG (FST (FST (FST M))).VG (FST (FST (SND (SND M)))).VG /\
         INJ (FST (FST (SND M))).fEG (FST (FST (FST M))).EG (FST (FST (SND (SND M)))).EG /\
         INJ (FST (FST (SND M))).fENA (FST (FST (FST M))).ENA (FST (FST (SND (SND M)))).ENA /\
         INJ (FST (FST (SND M))).fEEA (FST (FST (FST M))).EEA (FST (FST (SND (SND M)))).EEA}
End

(* aux for 12.2-c3: c122_mor is an M'_2 morphism of AGraphs_ATG *)
Theorem fagt_12_2_c3_aux_mk:
  !SIG Sd zc TG P A tP G D tG fV fNA f.
    wf_sig SIG /\
    ((P,A),tP) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    P.EG = {} /\ P.EEA = {} /\
    is_hom SIG A D f /\
    (!x. x IN P.VG ==> fV x IN G.VG /\ (FST tG).fVG (fV x) = (FST tP).fVG x) /\
    (!x. x NOTIN P.VG ==> fV x = ARB) /\ INJ fV P.VG G.VG /\
    (!e. e IN P.ENA ==>
         fNA e IN G.ENA /\ (FST tG).fENA (fNA e) = (FST tP).fENA e /\
         G.sourceNA (fNA e) = fV (P.sourceNA e) /\
         (!s. s IN Sd /\ P.targetNA e IN A.carrier s ==>
              G.targetNA (fNA e) = f s (P.targetNA e))) /\
    (!e. e NOTIN P.ENA ==> fNA e = ARB) /\ INJ fNA P.ENA G.ENA ==>
    (((P,A),tP), ((c122_mor P G Sd A fV fNA f, f), ((G,D),tG))) IN
      (AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG) /\
    (((P,A),tP), ((c122_mor P G Sd A fV fNA f, f), ((G,D),tG))) IN agM2 SIG Sd zc TG
Proof
  rpt gen_tac >> PairCases_on `tP` >> PairCases_on `tG` >> strip_tac >>
  `is_attr_graph SIG Sd P A /\ is_attr_graph SIG Sd G D /\
   is_attr_gmor SIG Sd P A TG (final_alg_on zc SIG) tP0 tP1 /\
   is_attr_gmor SIG Sd G D TG (final_alg_on zc SIG) tG0 tG1` by
    fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >>
  `is_hom SIG A (final_alg_on zc SIG) tP1 /\ is_hom SIG D (final_alg_on zc SIG) tG1 /\
   is_egmor P TG tP0 /\ is_egmor G TG tG0 /\
   (!s x. s IN Sd /\ x IN A.carrier s ==> tP0.fVD x = tP1 s x) /\
   (!s x. s IN Sd /\ x IN D.carrier s ==> tG0.fVD x = tG1 s x) /\
   is_alg SIG A /\ is_alg SIG D /\ wf_egraph P` by
    fs[fagt_8_4_mor_def, fagt_8_4_def] >>
  `tP1 = (\s x. if x IN A.carrier s then zc s else ARB) /\
   tG1 = (\s x. if x IN D.carrier s then zc s else ARB)` by
    metis_tac[final_alg_on_hom_unique] >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
           DISJOINT (A.carrier s1) (A.carrier s2)` by fs[fagt_8_4_def] >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
           DISJOINT (D.carrier s1) (D.carrier s2)` by fs[fagt_8_4_def] >>
  `(!x. x IN P.VD <=> ?s. s IN Sd /\ x IN A.carrier s) /\
   (!x. x IN G.VD <=> ?s. s IN Sd /\ x IN D.carrier s)` by
    (fs[fagt_8_4_def] >> rw[] >> metis_tac[]) >>
  `!s x. s IN Sd /\ x IN A.carrier s ==>
         (c122_mor P G Sd A fV fNA f).fVD x = f s x` by
    metis_tac[fagt_12_2_c2_aux_fvd] >>
  `!x. x NOTIN P.VD ==> (c122_mor P G Sd A fV fNA f).fVD x = ARB` by
    (qpat_x_assum `!x. x IN P.VD <=> _` (assume_tac o GSYM) >>
     simp[c122_mor_def] >> rw[] >> metis_tac[]) >>
  `(c122_mor P G Sd A fV fNA f).fVG = fV /\
   (c122_mor P G Sd A fV fNA f).fENA = fNA /\
   (c122_mor P G Sd A fV fNA f).fEG = (\x. ARB) /\
   (c122_mor P G Sd A fV fNA f).fEEA = (\x. ARB)` by simp[c122_mor_def] >>
  `!s x. x IN A.carrier s ==> f s x IN D.carrier s` by fs[fagt_B_8_def] >>
  `is_egmor P G (c122_mor P G Sd A fV fNA f)` by
    (simp[fagt_8_1_egmor_def] >> rpt conj_tac >> rpt strip_tac
     >- (`?s. s IN Sd /\ v IN A.carrier s` by metis_tac[] >>
         `(c122_mor P G Sd A fV fNA f).fVD v = f s v` by metis_tac[] >>
         `f s v IN D.carrier s` by metis_tac[] >> simp[] >> metis_tac[])
     >> `P.targetNA e IN P.VD` by fs[fagt_8_1_def] >>
        `?s. s IN Sd /\ P.targetNA e IN A.carrier s` by metis_tac[] >>
        `(c122_mor P G Sd A fV fNA f).fVD (P.targetNA e) = f s (P.targetNA e)` by metis_tac[] >>
        metis_tac[]) >>
  `(c122_mor P G Sd A fV fNA f, f) IN (AGraphs SIG Sd).hom (P,A) (G,D)` by
    simp[fagt_8_6_def, fagt_8_4_mor_def] >>
  `(AGraphs SIG Sd).comp (P,A) (G,D) (TG, final_alg_on zc SIG) (tG0,tG1)
     (c122_mor P G Sd A fV fNA f, f) = (tP0,tP1)` by
    (simp[fagt_8_6_def, egmor_comp_def] >>
     simp[egmor_component_equality, FUN_EQ_THM] >> rpt conj_tac >> gen_tac
     >- (rw[] >> fs[fagt_8_1_egmor_def])
     >- (reverse (Cases_on `?s. s IN Sd /\ x IN A.carrier s`)
         >- (`x NOTIN P.VD` by metis_tac[] >> simp[] >>
             qpat_x_assum `is_egmor P TG tP0`
               (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >> simp[])
         >- (simp[] >> fs[] >>
             `f s x IN D.carrier s` by fs[fagt_B_8_def] >>
             `tG0.fVD (f s x) = zc s` by (res_tac >> gvs[]) >>
             `tP0.fVD x = zc s` by (res_tac >> gvs[]) >>
             `(c122_mor P G Sd A fV fNA f).fVD x = f s x` by metis_tac[] >>
             simp[]))
     >- fs[fagt_8_1_egmor_def]
     >- (rw[] >> fs[fagt_8_1_egmor_def])
     >- fs[fagt_8_1_egmor_def]) >>
  qpat_x_assum `tP1 = _` kall_tac >> qpat_x_assum `tG1 = _` kall_tac >>
  conj_asm1_tac
  >- (simp[fagt_12_2_c2_aux_hom] >> fs[fagt_8_8_def, fagt_A_5_def])
  >- (simp[agM2_def] >> rpt conj_tac >> TRY (simp[c122_mor_def] >> gvs[INJ_DEF] >> NO_TAC) >> first_assum ACCEPT_TAC)
QED

(* aux for 12.2-c3: an M'_2 morphism of AGraphs_ATG, unpacked *)
Theorem fagt_12_2_c3_aux_unp:
  !SIG Sd zc TG P A tP G D tG M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG) /\ M IN agM2 SIG Sd zc TG ==>
    ?qG qD.
      is_egmor P G qG /\ is_hom SIG A D qD /\
      (!s x. s IN Sd /\ x IN A.carrier s ==> qG.fVD x = qD s x) /\
      INJ qG.fVG P.VG G.VG /\ INJ qG.fENA P.ENA G.ENA /\
      (!x. x IN P.VG ==> (FST tG).fVG (qG.fVG x) = (FST tP).fVG x) /\
      (!e. e IN P.ENA ==> (FST tG).fENA (qG.fENA e) = (FST tP).fENA e)
Proof
  rpt gen_tac >> PairCases_on `tP` >> PairCases_on `tG` >>
  simp[fagt_12_2_c2_aux_hom] >> strip_tac >>
  PairCases_on `m` >> gvs[agM2_def] >>
  qexistsl_tac [`m0`, `m1`] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  qpat_x_assum `egmor_comp _ _ _ = _` mp_tac >>
  simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 12.2-c3: the empty graph maps into every graph by an M'_2 morphism *)
Theorem fagt_12_2_c3_aux_emb:
  !SIG Sd zc TG T0 i0 tE G D tG.
    wf_sig SIG /\ is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    ((c122_empty Sd T0, T0), tE) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    ?p. p IN (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd T0, T0), tE) ((G,D),tG) /\
        p IN agM2 SIG Sd zc TG
Proof
  rpt strip_tac >>
  `is_attr_graph SIG Sd G D` by fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >>
  `is_alg SIG D` by fs[fagt_8_4_def] >>
  `is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) D (eval_hom SIG D)` by
    (irule fagt_B_16_aux_evh >> fs[]) >>
  drule_all fagt_12_2_c2_aux_inv >> strip_tac >>
  `is_hom SIG T0 D (\s x. if x IN T0.carrier s then eval_hom SIG D s (k s x) else ARB)` by
    (irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  qexists_tac `(((c122_empty Sd T0,T0),tE),
                ((c122_mor (c122_empty Sd T0) G Sd T0 (\x. ARB) (\x. ARB)
                   (\s x. if x IN T0.carrier s then eval_hom SIG D s (k s x) else ARB),
                  (\s x. if x IN T0.carrier s then eval_hom SIG D s (k s x) else ARB)),((G,D),tG)))` >>
  irule fagt_12_2_c3_aux_mk >> simp[c122_empty_def]
QED

(* aux for 12.2-c3: the sort of an attribute edge target is read off its type edge *)
Theorem fagt_12_2_c3_aux_ty:
  !SIG Sd zc TG G D tG n s.
    INJ zc SIG.sorts UNIV /\ wf_sig SIG /\ ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\ n IN G.ENA /\ s IN Sd ==>
    (G.targetNA n IN D.carrier s <=> TG.targetNA ((FST tG).fENA n) = zc s)
Proof
  rpt gen_tac >> PairCases_on `tG` >> strip_tac >>
  `is_attr_graph SIG Sd G D /\ is_attr_gmor SIG Sd G D TG (final_alg_on zc SIG) tG0 tG1` by
    fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >>
  `is_hom SIG D (final_alg_on zc SIG) tG1 /\ is_egmor G TG tG0 /\
   (!s x. s IN Sd /\ x IN D.carrier s ==> tG0.fVD x = tG1 s x) /\ is_alg SIG D /\ wf_egraph G` by
    fs[fagt_8_4_mor_def, fagt_8_4_def] >>
  `tG1 = (\s x. if x IN D.carrier s then zc s else ARB)` by metis_tac[final_alg_on_hom_unique] >>
  `G.targetNA n IN G.VD` by fs[fagt_8_1_def] >>
  `tG0.fVD (G.targetNA n) = TG.targetNA (tG0.fENA n)` by fs[fagt_8_1_egmor_def] >>
  `G.VD = BIGUNION (IMAGE D.carrier Sd)` by fs[fagt_8_4_def] >>
  `?s'. s' IN Sd /\ G.targetNA n IN D.carrier s'` by
    (fs[IN_BIGUNION, IN_IMAGE] >> metis_tac[]) >>
  `tG0.fVD (G.targetNA n) = zc s'` by (first_x_assum (qspecl_then [`s'`,`G.targetNA n`] mp_tac) >> simp[]) >>
  `TG.targetNA (tG0.fENA n) = zc s'` by metis_tac[] >>
  `Sd SUBSET SIG.sorts` by fs[fagt_8_4_def] >>
  `zc s' = zc s ==> s' = s` by
    (fs[INJ_DEF, SUBSET_DEF] >> metis_tac[]) >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D.carrier s1) (D.carrier s2)` by
    fs[fagt_8_4_def] >>
  fs[] >>
  eq_tac >> strip_tac
  >- (CCONTR_TAC >>
      `s' <> s` by (CCONTR_TAC >> fs[]) >>
      `DISJOINT (D.carrier s') (D.carrier s)` by metis_tac[] >>
      fs[DISJOINT_ALT] >> metis_tac[])
  >- (`s' = s` by metis_tac[] >> metis_tac[])
QED

(* aux for 12.2-c3: the free extension of an assignment into D *)
Theorem fagt_12_2_c3_aux_ext:
  !(SIG:('o,'s) alg_sig) (X:'s -> 'x set) (D:('s,'o,'s) alg) (asg:'s -> 'x -> 's).
    wf_sig SIG /\ is_alg SIG D /\ (!s x. x IN X s ==> asg s x IN D.carrier s) ==>
    is_hom SIG (term_alg SIG X) D (b16_bar SIG X D asg) /\
    (!s x. x IN X s ==> b16_bar SIG X D asg s (TVar s x) = asg s x)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_sig SIG` by simp[] >>
  mp_tac (ISPECL [``X:'s -> 'x set``, ``D:('s,'o,'s) alg``, ``asg:'s -> 'x -> 's``]
            (CONJUNCT1 (UNDISCH (ISPEC ``SIG:('o,'s) alg_sig`` fagt_B_16)))) >>
  impl_tac >- simp[] >> simp[]
QED

(* Claim 12.2-c3 p239 l32 | deps: Def 12.1, Ex 9.22, Claim 12.2-c2 | proof: book *)
Theorem fagt_12_2_c3:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Method mname str
   (X : 's -> 'x set) T0 i0 TX iX v e1 e2 m p tE tC a G D tG.
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    str IN Sd /\ m <> p /\ e1 <> e2 /\
    (!s. X s = if s = str then {m;p} else EMPTY) /\
    ((c122_empty Sd T0, T0), tE) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) IN
      (AGraphs_ATG SIG Sd zc TG).obj /\
    (FST tC).fVG v = Method /\ (FST tC).fENA e1 = mname /\ (FST tC).fENA e2 = mname /\
    a IN (AGraphs_ATG SIG Sd zc TG).hom
           ((c122_empty Sd T0, T0), tE)
           ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    (agraph_con_sat SIG Sd zc TG (agM2 SIG Sd zc TG) ((G,D),tG)
       (con_atom ((c122_empty Sd T0, T0), tE)
          ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) a) <=>
     ?w n1 n2.
        w IN G.VG /\ (FST tG).fVG w = Method /\
        n1 IN G.ENA /\ n2 IN G.ENA /\ n1 <> n2 /\
        (FST tG).fENA n1 = mname /\ (FST tG).fENA n2 = mname /\
        G.sourceNA n1 = w /\ G.sourceNA n2 = w)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `hG = (((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj)` >>
  qabbrev_tac `E = ((c122_empty Sd T0 : ('eea,'eg,'ena,'s,'vg) egraph, T0), tE)` >>
  qabbrev_tac `Cg = c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)) :
                    ('eea,'eg,'ena,'s,'vg) egraph` >>
  `is_attr_graph SIG Sd G D /\ is_attr_graph SIG Sd Cg TX /\
   is_attr_type_graph SIG Sd zc TG` by
    (fs[Abbr `hG`, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_7_atg_def]) >>
  `INJ zc SIG.sorts UNIV` by fs[fagt_8_7_atg_def] >>
  `is_alg SIG D /\ Sd SUBSET SIG.sorts` by fs[fagt_8_4_def] >>
  `str IN SIG.sorts` by fs[SUBSET_DEF] >>
  `TVar str m IN (term_alg SIG X).carrier str /\
   TVar str p IN (term_alg SIG X).carrier str` by
    simp[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >>
  rewrite_tac[fagt_12_1_def, fagt_7_2_def] >> eq_tac
  >- (strip_tac >>
      `((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj` by fs[Abbr `hG`] >>
      qspecl_then [`SIG`, `Sd`, `zc`,`TG`, `T0`, `i0`, `tE`, `G`, `D`, `tG`]
        mp_tac fagt_12_2_c3_aux_emb >>
      impl_tac >- (simp[] >> fs[Abbr `E`]) >> strip_tac >>
      `?q. q IN (AGraphs_ATG SIG Sd zc TG).hom ((Cg,TX),tC) ((G,D),tG) /\ q IN agM2 SIG Sd zc TG` by
        (fs[Abbr `E`] >> metis_tac[]) >>
      drule_all fagt_12_2_c3_aux_unp >> strip_tac >>
      qexistsl_tac [`qG.fVG v`, `qG.fENA e1`, `qG.fENA e2`] >>
      `Cg.VG = {v} /\ Cg.ENA = {e1; e2} /\ Cg.sourceNA = (\e. v)` by
        simp[Abbr `Cg`, c122_C_def] >>
      qpat_x_assum `is_egmor Cg G qG`
        (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
      `e1 IN Cg.ENA /\ e2 IN Cg.ENA /\ v IN Cg.VG` by simp[] >>
      `qG.fENA e1 <> qG.fENA e2` by
        (qpat_x_assum `INJ qG.fENA _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >>
         metis_tac[]) >>
      `G.sourceNA (qG.fENA e1) = qG.fVG v /\ G.sourceNA (qG.fENA e2) = qG.fVG v` by
        (`qG.fVG (Cg.sourceNA e1) = G.sourceNA (qG.fENA e1) /\
          qG.fVG (Cg.sourceNA e2) = G.sourceNA (qG.fENA e2)` by metis_tac[] >>
         rev_full_simp_tac bool_ss []) >>
      `qG.fVG v IN G.VG /\ qG.fENA e1 IN G.ENA /\ qG.fENA e2 IN G.ENA` by metis_tac[] >>
      `(FST tG).fVG (qG.fVG v) = Method /\ (FST tG).fENA (qG.fENA e1) = mname /\
       (FST tG).fENA (qG.fENA e2) = mname` by metis_tac[] >>
      asm_rewrite_tac[] >> metis_tac[])
  >- (strip_tac >> simp[] >>
      `is_category (AGraphs_ATG SIG Sd zc TG)` by
        (simp[fagt_8_8_def] >> irule fagt_11_3_aux_slice >>
         fs[fagt_8_12_aux_cat, fagt_8_7_atg_def, fagt_8_6_def]) >>
      `E IN (AGraphs_ATG SIG Sd zc TG).obj` by simp[Abbr `E`] >> simp[] >>
      `((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj` by fs[Abbr `hG`] >>
      `is_attr_graph SIG Sd G D /\ is_alg SIG D` by fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_def] >>
      rpt strip_tac >>
      `Cg.VG = {v} /\ Cg.ENA = {e1; e2} /\ Cg.sourceNA = (\e. v) /\
       Cg.EG = {} /\ Cg.EEA = {} /\
       Cg.targetNA e1 = iX str (TVar str m) /\ Cg.targetNA e2 = iX str (TVar str p)` by
        simp[Abbr `Cg`, c122_C_def] >>
      `iX str (TVar str m) IN TX.carrier str /\ iX str (TVar str p) IN TX.carrier str` by
        fs[fagt_B_8_def] >>
      `TG.targetNA mname = zc str` by
        (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Cg`,`TX`,`tC`,`e1`,`str`] mp_tac fagt_12_2_c3_aux_ty >>
         impl_tac >- simp[] >> rw[] >> gvs[]) >>
      `G.targetNA n1 IN D.carrier str /\ G.targetNA n2 IN D.carrier str` by
        (conj_tac >> qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`G`,`D`,`tG`,`n1`,`str`] mp_tac fagt_12_2_c3_aux_ty >>
         TRY (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd zc TG).obj` kall_tac) >>
         TRY (impl_tac >- simp[] >> rw[] >> gvs[] >> NO_TAC) >>
         qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`G`,`D`,`tG`,`n2`,`str`] mp_tac fagt_12_2_c3_aux_ty >>
         impl_tac >- simp[] >> rw[] >> gvs[]) >>
      qabbrev_tac `asg = (\(s:'s) (x:'x). if x = m then G.targetNA n1 else G.targetNA n2)` >>
      `!s x. x IN X s ==> asg s x IN D.carrier s` by
        (rpt strip_tac >> `s = str /\ (x = m \/ x = p)` by
           (qpat_x_assum `!s. X s = _` (qspec_then `s` assume_tac) >>
            Cases_on `s = str` >> gvs[]) >>
         gvs[Abbr `asg`]) >>
      `is_hom SIG (term_alg SIG X) D (b16_bar SIG X D asg) /\
       (!s x. x IN X s ==> b16_bar SIG X D asg s (TVar s x) = asg s x)` by
        (irule fagt_12_2_c3_aux_ext >> simp[]) >>
      qabbrev_tac `h = b16_bar SIG X D asg` >>
      drule_all fagt_12_2_c2_aux_inv >> strip_tac >>
      `is_hom SIG TX D (\s x. if x IN TX.carrier s then h s (k s x) else ARB)` by
        (irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
      qabbrev_tac `f = (\s x. if x IN TX.carrier s then h s (k s x) else ARB)` >>
      `f str (iX str (TVar str m)) = G.targetNA n1 /\
       f str (iX str (TVar str p)) = G.targetNA n2` by
        (simp[Abbr `f`] >>
         `h str (TVar str m) = asg str m /\ h str (TVar str p) = asg str p` by
           (`m IN X str /\ p IN X str` by
              (qpat_x_assum `!s. X s = _` (qspec_then `str` assume_tac) >> gvs[]) >>
            metis_tac[]) >>
         gvs[Abbr `asg`]) >>
      `!s x. s IN Sd /\ x IN TX.carrier str /\ x IN TX.carrier s ==> s = str` by
        (rpt strip_tac >> CCONTR_TAC >>
         qpat_x_assum `is_attr_graph SIG Sd Cg TX`
           (strip_assume_tac o REWRITE_RULE [fagt_8_4_def]) >>
         `DISJOINT (TX.carrier s) (TX.carrier str)` by metis_tac[] >>
         fs[DISJOINT_ALT] >> metis_tac[]) >>
      qspecl_then [`SIG`, `Sd`, `zc`,`TG`, `Cg`, `TX`, `tC`, `G`, `D`, `tG`,
                   `\x. if x = v then w else ARB`,
                   `\e. if e = e1 then n1 else if e = e2 then n2 else ARB`, `f`]
        mp_tac fagt_12_2_c3_aux_mk >>
      impl_tac
      >- (asm_simp_tac (srw_ss()) [INJ_DEF] >> rpt conj_tac >> rpt gen_tac >>
          TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
          TRY (rw[] >> NO_TAC) >>
          strip_tac >> asm_simp_tac (srw_ss()) [] >> rpt strip_tac >>
          `s = str` by metis_tac[] >> asm_simp_tac (srw_ss()) []) >>
      strip_tac >>
      qmatch_asmsub_abbrev_tac `q IN agM2 SIG Sd zc TG` >>
      qexists_tac `q` >> asm_rewrite_tac[] >>
      `(AGraphs_ATG SIG Sd zc TG).comp E ((Cg,TX),tC) ((G,D),tG) q a IN
       (AGraphs_ATG SIG Sd zc TG).hom E ((G,D),tG)` by
        (qpat_x_assum `is_category _` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
         first_x_assum (qspecl_then [`E`, `((Cg,TX),tC)`, `((G,D),tG)`, `q`, `a`] mp_tac) >>
         asm_rewrite_tac[]) >>
      qspecl_then [`SIG`, `Sd`, `zc`,`TG`, `T0`, `i0`, `tE`, `((G,D),tG)`,
                   `(AGraphs_ATG SIG Sd zc TG).comp E ((Cg,TX),tC) ((G,D),tG) q a`, `p'`]
        mp_tac fagt_12_2_c2_aux_uniqt >>
      impl_tac >- (qunabbrev_tac `E` >> asm_rewrite_tac[] >> fs[]) >>
      disch_then ACCEPT_TAC)
QED
