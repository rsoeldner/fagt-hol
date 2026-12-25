Theory agraph12_6c2

Ancestors agraph12_6c1 algB_11on agraph12_5 hlr7_8 agraph12_3c1 agraph12_2c3 agraph12_2c2 agraph11_5 agraph9_19u1 agraph8_10 agraph4_11c9 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 12.6-c2: L has a Method node a with a noOfPars edge np to nt, and a Class node c *)
Definition c126c_L_def:
  c126c_L (Sd : 's set) (D : ('a,'o,'s) alg) (a : 'vg) (c : 'vg) (np : 'ena) (nt : 'a) =
    <| VG := {a; c}; EG := ({} : 'eg set);
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := {np}; EEA := ({} : 'eea set);
       sourceG := (\x. ARB); targetG := (\x. ARB);
       sourceNA := (\x. a); targetNA := (\x. nt);
       sourceEA := (\x. ARB); targetEA := (\x. ARB) |>
End

(* aux for 12.6-c2: X2 adds a Parameter node v, a param edge pe from a to v and a kind edge ke from v to rt *)
Definition c126c_X2_def:
  c126c_X2 (Sd : 's set) (D : ('a,'o,'s) alg) (a : 'vg) (c : 'vg) (v : 'vg) (pe : 'eg)
           (np : 'ena) (ke : 'ena) (nt : 'a) (rt : 'a) =
    <| VG := {a; c; v}; EG := {pe};
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := {np; ke}; EEA := ({} : 'eea set);
       sourceG := (\x. a); targetG := (\x. v);
       sourceNA := (\x. if x = np then a else v);
       targetNA := (\x. if x = np then nt else rt);
       sourceEA := (\x. ARB); targetEA := (\x. ARB) |>
End

(* aux for 12.6-c2: an E-graph morphism given on graph nodes, graph edges, attribute edges and data *)
Definition c126c_mor_def:
  c126c_mor (P : ('eea1,'eg1,'ena1,'vd1,'vg1) egraph) (G : ('eea2,'eg2,'ena2,'vd2,'vg2) egraph)
            (Sd : 's set) (A : ('vd1,'o,'s) alg)
            (fV : 'vg1 -> 'vg2) (fE : 'eg1 -> 'eg2) (fNA : 'ena1 -> 'ena2) (f : 's -> 'vd1 -> 'vd2) =
    <| fVG := fV; fEG := fE; fENA := fNA;
       fEEA := (\x:'eea1. (ARB:'eea2));
       fVD := (\x. if x IN BIGUNION (IMAGE A.carrier Sd)
                   then f (@s. s IN Sd /\ x IN A.carrier s) x else ARB) |>
End

(* aux for 12.6-c2: the data node part of c126c_mor *)
Theorem fagt_12_6_c2_aux_fvd:
  !P G Sd A fV fE fNA f s x.
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
             DISJOINT (A.carrier s1) (A.carrier s2)) /\
    s IN Sd /\ x IN A.carrier s ==> (c126c_mor P G Sd A fV fE fNA f).fVD x = f s x
Proof
  rpt strip_tac >>
  `(@s'. s' IN Sd /\ x IN A.carrier s') = s` by
    (irule SELECT_UNIQUE >> rw[] >> eq_tac >> rw[] >> CCONTR_TAC >>
     `DISJOINT (A.carrier y) (A.carrier s)` by metis_tac[] >>
     fs[DISJOINT_ALT] >> metis_tac[]) >>
  simp[c126c_mor_def] >> metis_tac[]
QED

(* aux for 12.6-c2: c126c_mor is an M'_2 morphism of AGraphs_ATG *)
Theorem fagt_12_6_c2_aux_mk:
  !SIG Sd zc TG P A tP G D tG fV fE fNA f.
    wf_sig SIG /\
    ((P,A),tP) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    P.EEA = {} /\
    is_hom SIG A D f /\
    (!x. x IN P.VG ==> fV x IN G.VG /\ (FST tG).fVG (fV x) = (FST tP).fVG x) /\
    (!x. x NOTIN P.VG ==> fV x = ARB) /\ INJ fV P.VG G.VG /\
    (!e. e IN P.EG ==>
         fE e IN G.EG /\ (FST tG).fEG (fE e) = (FST tP).fEG e /\
         G.sourceG (fE e) = fV (P.sourceG e) /\ G.targetG (fE e) = fV (P.targetG e)) /\
    (!e. e NOTIN P.EG ==> fE e = ARB) /\ INJ fE P.EG G.EG /\
    (!e. e IN P.ENA ==>
         fNA e IN G.ENA /\ (FST tG).fENA (fNA e) = (FST tP).fENA e /\
         G.sourceNA (fNA e) = fV (P.sourceNA e) /\
         (!s. s IN Sd /\ P.targetNA e IN A.carrier s ==>
              G.targetNA (fNA e) = f s (P.targetNA e))) /\
    (!e. e NOTIN P.ENA ==> fNA e = ARB) /\ INJ fNA P.ENA G.ENA ==>
    (((P,A),tP), ((c126c_mor P G Sd A fV fE fNA f, f), ((G,D),tG))) IN
      (AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG) /\
    (((P,A),tP), ((c126c_mor P G Sd A fV fE fNA f, f), ((G,D),tG))) IN agM2 SIG Sd zc TG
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
         (c126c_mor P G Sd A fV fE fNA f).fVD x = f s x` by
    metis_tac[fagt_12_6_c2_aux_fvd] >>
  `!x. x NOTIN P.VD ==> (c126c_mor P G Sd A fV fE fNA f).fVD x = ARB` by
    (qpat_x_assum `!x. x IN P.VD <=> _` (assume_tac o GSYM) >>
     simp[c126c_mor_def] >> rw[] >> metis_tac[]) >>
  `(c126c_mor P G Sd A fV fE fNA f).fVG = fV /\
   (c126c_mor P G Sd A fV fE fNA f).fENA = fNA /\
   (c126c_mor P G Sd A fV fE fNA f).fEG = fE /\
   (c126c_mor P G Sd A fV fE fNA f).fEEA = (\x. ARB)` by simp[c126c_mor_def] >>
  `!s x. x IN A.carrier s ==> f s x IN D.carrier s` by fs[fagt_B_8_def] >>
  `is_egmor P G (c126c_mor P G Sd A fV fE fNA f)` by
    (simp[fagt_8_1_egmor_def] >> rpt conj_tac >> rpt strip_tac >>
     FIRST [(`P.targetNA e IN P.VD` by fs[fagt_8_1_def] >>
             `?s. s IN Sd /\ P.targetNA e IN A.carrier s` by metis_tac[] >>
             `(c126c_mor P G Sd A fV fE fNA f).fVD (P.targetNA e) = f s (P.targetNA e)` by
               metis_tac[] >>
             metis_tac[]) >> NO_TAC,
            (`?s. s IN Sd /\ v IN A.carrier s` by metis_tac[] >>
             `(c126c_mor P G Sd A fV fE fNA f).fVD v = f s v` by metis_tac[] >>
             `f s v IN D.carrier s` by metis_tac[] >> simp[] >> metis_tac[]) >> NO_TAC,
            (simp[] >> NO_TAC),
            metis_tac[]]) >>
  `(c126c_mor P G Sd A fV fE fNA f, f) IN (AGraphs SIG Sd).hom (P,A) (G,D)` by
    simp[fagt_8_6_def, fagt_8_4_mor_def] >>
  `(AGraphs SIG Sd).comp (P,A) (G,D) (TG, final_alg_on zc SIG) (tG0,tG1)
     (c126c_mor P G Sd A fV fE fNA f, f) = (tP0,tP1)` by
    (simp[fagt_8_6_def, egmor_comp_def] >>
     simp[egmor_component_equality, FUN_EQ_THM] >> rpt conj_tac >> gen_tac >>
     FIRST [(rw[] >> fs[fagt_8_1_egmor_def]) >> NO_TAC,
            (reverse (Cases_on `?s. s IN Sd /\ x IN A.carrier s`)
             >- (`x NOTIN P.VD` by metis_tac[] >> simp[] >>
                 qpat_x_assum `is_egmor P TG tP0`
                   (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >> simp[])
             >- (simp[] >> fs[] >>
                 `f s x IN D.carrier s` by fs[fagt_B_8_def] >>
                 `tG0.fVD (f s x) = zc s` by (res_tac >> gvs[]) >>
                 `tP0.fVD x = zc s` by (res_tac >> gvs[]) >>
                 `(c126c_mor P G Sd A fV fE fNA f).fVD x = f s x` by metis_tac[] >>
                 simp[])) >> NO_TAC]) >>
  qpat_x_assum `tP1 = _` kall_tac >> qpat_x_assum `tG1 = _` kall_tac >>
  conj_asm1_tac
  >- (simp[fagt_12_2_c2_aux_hom] >> fs[fagt_8_8_def, fagt_A_5_def])
  >- (simp[agM2_def] >> rpt conj_tac >>
      TRY (simp[c126c_mor_def] >> gvs[INJ_DEF] >> NO_TAC) >> first_assum ACCEPT_TAC)
QED

(* aux for 12.6-c2: homomorphisms out of an isomorphic copy of T(X) are fixed by the variables *)
Theorem fagt_12_6_c2_aux_hu:
  !(SIG : ('o,'s) alg_sig) (X : 's -> 'x set) TX iX D f g.
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    is_hom SIG TX D f /\ is_hom SIG TX D g /\
    (!s x. x IN X s /\ TVar s x IN (term_alg SIG X).carrier s ==>
           f s (iX s (TVar s x)) = g s (iX s (TVar s x))) ==> f = g
Proof
  rpt strip_tac >>
  `is_hom SIG (term_alg SIG X) D (\s x. if x IN (term_alg SIG X).carrier s then f s (iX s x) else ARB) /\
   is_hom SIG (term_alg SIG X) D (\s x. if x IN (term_alg SIG X).carrier s then g s (iX s x) else ARB)` by
    (conj_tac >> irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  qabbrev_tac `hf = (\s x. if x IN (term_alg SIG X).carrier s then f s (iX s x) else ARB)` >>
  qabbrev_tac `hg = (\s x. if x IN (term_alg SIG X).carrier s then g s (iX s x) else ARB)` >>
  `hf = b16_bar SIG X D (\s x. hf s (TVar s x)) /\
   hg = b16_bar SIG X D (\s x. hf s (TVar s x))` by
    (conj_tac >> irule fagt_B_16_aux_uniq >> simp[] >>
     simp[Abbr `hf`, Abbr `hg`] >> rw[] >> metis_tac[]) >>
  `hf = hg` by metis_tac[] >>
  `!s t. t IN (term_alg SIG X).carrier s ==> f s (iX s t) = g s (iX s t)` by
    (rpt strip_tac >> qpat_x_assum `hf = hg` mp_tac >>
     simp[Abbr `hf`, Abbr `hg`, FUN_EQ_THM] >>
     disch_then (qspecl_then [`s`, `t`] mp_tac) >> simp[]) >>
  simp[FUN_EQ_THM] >> qx_genl_tac [`s`, `y`] >>
  Cases_on `y IN TX.carrier s`
  >- (`?t. t IN (term_alg SIG X).carrier s /\ iX s t = y` by
        (`BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)` by simp[] >>
         fs[BIJ_DEF, SURJ_DEF]) >>
      metis_tac[])
  >- (`f s y = ARB /\ g s y = ARB` suffices_by simp[] >>
      qpat_x_assum `is_hom SIG TX D f` mp_tac >> qpat_x_assum `is_hom SIG TX D g` mp_tac >>
      rewrite_tac[fagt_B_8_def] >> metis_tac[])
QED

(* aux for 12.6-c2: a morphism of AGraphs_ATG, unpacked with its typing on nodes and edges *)
Theorem fagt_12_6_c2_aux_unp:
  !SIG Sd zc TG P A tP G D tG M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG) ==>
    ?qG qD.
      M = (((P,A),tP),((qG,qD),((G,D),tG))) /\
      is_egmor P G qG /\ is_hom SIG A D qD /\
      (!s x. s IN Sd /\ x IN A.carrier s ==> qG.fVD x = qD s x) /\
      (!x. x IN P.VG ==> (FST tG).fVG (qG.fVG x) = (FST tP).fVG x) /\
      (!e. e IN P.EG ==> (FST tG).fEG (qG.fEG e) = (FST tP).fEG e) /\
      (!e. e IN P.ENA ==> (FST tG).fENA (qG.fENA e) = (FST tP).fENA e)
Proof
  rpt gen_tac >> PairCases_on `tP` >> PairCases_on `tG` >>
  simp[fagt_12_2_c2_aux_hom] >> strip_tac >>
  PairCases_on `m` >> gvs[] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  qpat_x_assum `egmor_comp _ _ _ = _` mp_tac >>
  simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 12.6-c2: morphisms of AGraphs out of a graph without graph edges are fixed on nodes, attribute edges and data *)
Theorem fagt_12_6_c2_aux_uq:
  !(SIG : ('o,'s) alg_sig) Sd (P : ('eea,'eg,'ena,'vd,'vg) egraph) (A : ('vd,'o,'s) alg)
   (Q : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) f g.
    P.EG = {} /\ P.EEA = {} /\ P.VD = BIGUNION (IMAGE A.carrier Sd) /\
    f IN (AGraphs SIG Sd).hom (P, A) Q /\ g IN (AGraphs SIG Sd).hom (P, A) Q /\
    (!x. x IN P.VG ==> (FST f).fVG x = (FST g).fVG x) /\
    (!e. e IN P.ENA ==> (FST f).fENA e = (FST g).fENA e) /\
    SND f = SND g ==> f = g
Proof
  rpt gen_tac >> PairCases_on `f` >> PairCases_on `g` >> PairCases_on `Q` >>
  simp[fagt_8_6_def, fagt_8_4_mor_def] >> strip_tac >> gvs[] >>
  fs[fagt_8_1_egmor_def] >>
  simp[egmor_component_equality, FUN_EQ_THM] >> rpt conj_tac >> gen_tac >>
  TRY (simp[] >> NO_TAC)
  >- (Cases_on `x IN P.VG` >> simp[])
  >- (Cases_on `?s. s IN Sd /\ x IN A.carrier s`
      >- (fs[] >> metis_tac[])
      >- (`f0.fVD x = ARB /\ g0.fVD x = ARB` suffices_by simp[] >>
          `x NOTIN P.VD` by (asm_rewrite_tac[] >> simp[IN_BIGUNION, IN_IMAGE] >> metis_tac[]) >>
          metis_tac[]))
  >- (Cases_on `x IN P.ENA` >> simp[])
QED

(* aux for 12.6-c2: x2 is the identity on graph items of L and h on data *)
Definition c126c_x2m_def:
  c126c_x2m L X2 Sd TX (a : 'vg) (c : 'vg) (np : 'ena) h =
    (c126c_mor L X2 Sd TX (\x. if x = a \/ x = c then x else ARB) (\e:'eg. ARB:'eg)
       (\e. if e = np then np else ARB) h, h)
End

(* aux for 12.6-c2: the middle of a composite in AGraphs_ATG *)
Theorem fagt_12_6_c2_aux_comp:
  !SIG Sd zc TG X Y Z g f.
    FST (SND ((AGraphs_ATG SIG Sd zc TG).comp X Y Z g f)) =
    (egmor_comp (FST (FST X)) (FST (FST (SND g))) (FST (FST (SND f))),
     (\s x. if x IN (SND (FST X)).carrier s
            then (SND (FST (SND g))) s ((SND (FST (SND f))) s x) else ARB))
Proof
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def]
QED

(* aux for 12.6-c2: the sort of a data element of an attributed graph's algebra is unique *)
Theorem fagt_12_6_c2_aux_srt:
  !SIG Sd P A s s' x.
    is_attr_graph SIG Sd P A /\ s IN Sd /\ s' IN Sd /\ x IN A.carrier s /\ x IN A.carrier s' ==>
    s' = s
Proof
  rpt strip_tac >> CCONTR_TAC >>
  `DISJOINT (A.carrier s') (A.carrier s)` by fs[fagt_8_4_def] >>
  fs[DISJOINT_ALT] >> metis_tac[]
QED

(* aux for 12.6-c2: a homomorphism preserves a constant *)
Theorem fagt_12_6_c2_aux_const:
  !SIG A B f op s.
    is_hom SIG A B f /\ op IN SIG.ops ([], s) ==>
    A.opfn op [] IN A.carrier s /\ f s (A.opfn op []) = B.opfn op []
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_B_8_def] >> conj_tac
  >- (qpat_x_assum `is_alg SIG A` mp_tac >> rewrite_tac[fagt_B_7_def] >> strip_tac >>
      qpat_x_assum `!w s op args. _ ==> A.opfn op args IN _`
        (qspecl_then [`[]`, `s`, `op`, `[]`] mp_tac) >> simp[])
  >- (qpat_x_assum `!w s op args. _ ==> f s (A.opfn op args) = _`
        (qspecl_then [`[]`, `s`, `op`, `[]`] mp_tac) >> simp[])
QED

(* aux for 12.6-c2: morphisms of AGraphs_ATG with the same middle are equal *)
Theorem fagt_12_6_c2_aux_eqt:
  !SIG Sd zc TG P Q f g.
    f IN (AGraphs_ATG SIG Sd zc TG).hom P Q /\ g IN (AGraphs_ATG SIG Sd zc TG).hom P Q /\
    FST (SND f) = FST (SND g) ==> f = g
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> gvs[]
QED

(* aux for 12.6-c2: p with p o x2 = m gives m(k) = return and the param and kind edges *)
Theorem fagt_12_6_c2_aux_fwd:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'vd,'vg) egraph)
   (X : 's -> 'x set) TX iX h k ret pk a c v pe np ke nt tL tX G D tG m p.
    wf_sig SIG /\ pk IN Sd /\ k IN X pk /\ ret IN SIG.ops ([], pk) /\ np <> ke /\
    is_hom SIG (term_alg SIG X) TX iX /\ is_hom SIG TX TX h /\
    h pk (iX pk (TVar pk k)) = TX.opfn ret [] /\
    ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    p IN (AGraphs_ATG SIG Sd zc TG).hom
           ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX) ((G,D),tG) /\
    (AGraphs_ATG SIG Sd zc TG).comp ((c126c_L Sd TX a c np nt, TX), tL)
       ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX) ((G,D),tG) p
       (((c126c_L Sd TX a c np nt, TX), tL),
        (c126c_x2m (c126c_L Sd TX a c np nt) (c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []))
           Sd TX a c np h,
         ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX))) = m ==>
    SND (FST (SND m)) pk (iX pk (TVar pk k)) = D.opfn ret [] /\
    ?w ep ek. w IN G.VG /\ (FST tG).fVG w = (FST tX).fVG v /\
              ep IN G.EG /\ (FST tG).fEG ep = (FST tX).fEG pe /\
              G.sourceG ep = (FST (FST (SND m))).fVG a /\ G.targetG ep = w /\
              ek IN G.ENA /\ (FST tG).fENA ek = (FST tX).fENA ke /\
              G.sourceNA ek = w /\ G.targetNA ek = D.opfn ret []
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `Lg = c126c_L Sd TX a c np nt : ('eea,'eg,'ena,'vd,'vg) egraph` >>
  qabbrev_tac `Xg = c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []) : ('eea,'eg,'ena,'vd,'vg) egraph` >>
  `Xg.VG = {a; c; v} /\ Xg.EG = {pe} /\ Xg.ENA = {np; ke} /\ Xg.sourceG pe = a /\
   Xg.targetG pe = v /\ Xg.sourceNA ke = v /\ Xg.targetNA ke = TX.opfn ret [] /\
   Lg.VG = {a; c}` by
    (simp[Abbr `Xg`, Abbr `Lg`, c126c_X2_def, c126c_L_def] >> metis_tac[]) >>
  `is_attr_graph SIG Sd Xg TX` by fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >>
  `Sd SUBSET SIG.sorts /\ is_alg SIG TX` by fs[fagt_8_4_def] >>
  `pk IN SIG.sorts` by fs[SUBSET_DEF] >>
  `TVar pk k IN (term_alg SIG X).carrier pk` by
    simp[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >>
  `iX pk (TVar pk k) IN TX.carrier pk` by fs[fagt_B_8_def] >>
  qpat_x_assum `p IN _` (strip_assume_tac o MATCH_MP fagt_12_6_c2_aux_unp) >>
  `TX.opfn ret [] IN TX.carrier pk /\ qD pk (TX.opfn ret []) = D.opfn ret []` by
    metis_tac[fagt_12_6_c2_aux_const] >>
  `FST (SND m) =
     (egmor_comp Lg qG (FST (c126c_x2m Lg Xg Sd TX a c np h)),
      (\s x. if x IN TX.carrier s then qD s (h s x) else ARB))` by
    (qpat_x_assum `_ = m` (SUBST1_TAC o SYM) >>
     simp[fagt_12_6_c2_aux_comp, c126c_x2m_def]) >>
  `SND (FST (SND m)) pk (iX pk (TVar pk k)) = D.opfn ret []` by simp[] >>
  `(FST (FST (SND m))).fVG a = qG.fVG a` by
    simp[egmor_comp_def, c126c_x2m_def, c126c_mor_def] >>
  qpat_x_assum `is_egmor Xg G qG` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `qD pk (TX.opfn ret []) = qG.fVD (TX.opfn ret [])` by
    (`qG.fVD (TX.opfn ret []) = qD pk (TX.opfn ret [])` suffices_by simp[] >>
     first_x_assum irule >> simp[]) >>
  conj_tac >- simp[] >>
  qexistsl_tac [`qG.fVG v`, `qG.fEG pe`, `qG.fENA ke`] >>
  `v IN Xg.VG /\ pe IN Xg.EG /\ ke IN Xg.ENA` by simp[] >>
  metis_tac[]
QED

(* aux for 12.6-c2: m(k) = return with the param and kind edges gives an M'_2 morphism p with p o x2 = m *)
Theorem fagt_12_6_c2_aux_bwd:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'vd,'vg) egraph)
   (X : 's -> 'x set) TX iX h k ret pk a c v pe np ke nt tL tX G D tG m w ep ek.
    wf_sig SIG /\ pk IN Sd /\ k IN X pk /\ ret IN SIG.ops ([], pk) /\ np <> ke /\
    is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    is_hom SIG TX TX h /\ h pk (iX pk (TVar pk k)) = TX.opfn ret [] /\
    (!s x. x IN X s /\ ~(s = pk /\ x = k) ==> h s (iX s (TVar s x)) = iX s (TVar s x)) /\
    (FST tX).fVG a <> (FST tX).fVG c /\ (FST tX).fVG a <> (FST tX).fVG v /\
    (FST tX).fVG c <> (FST tX).fVG v /\ (FST tX).fENA np <> (FST tX).fENA ke /\
    ((c126c_L Sd TX a c np nt, TX), tL) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    (((c126c_L Sd TX a c np nt, TX), tL),
     (c126c_x2m (c126c_L Sd TX a c np nt) (c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []))
        Sd TX a c np h,
      ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX))) IN
      (AGraphs_ATG SIG Sd zc TG).hom ((c126c_L Sd TX a c np nt, TX), tL)
        ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX) /\
    m IN (AGraphs_ATG SIG Sd zc TG).hom ((c126c_L Sd TX a c np nt, TX), tL) ((G,D),tG) /\
    SND (FST (SND m)) pk (iX pk (TVar pk k)) = D.opfn ret [] /\
    w IN G.VG /\ (FST tG).fVG w = (FST tX).fVG v /\
    ep IN G.EG /\ (FST tG).fEG ep = (FST tX).fEG pe /\
    G.sourceG ep = (FST (FST (SND m))).fVG a /\ G.targetG ep = w /\
    ek IN G.ENA /\ (FST tG).fENA ek = (FST tX).fENA ke /\
    G.sourceNA ek = w /\ G.targetNA ek = D.opfn ret [] ==>
    ?p. p IN (AGraphs_ATG SIG Sd zc TG).hom
               ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX) ((G,D),tG) /\
        p IN agM2 SIG Sd zc TG /\
        (AGraphs_ATG SIG Sd zc TG).comp ((c126c_L Sd TX a c np nt, TX), tL)
          ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX) ((G,D),tG) p
          (((c126c_L Sd TX a c np nt, TX), tL),
           (c126c_x2m (c126c_L Sd TX a c np nt) (c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []))
              Sd TX a c np h,
            ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX))) = m
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `Lg = c126c_L Sd TX a c np nt : ('eea,'eg,'ena,'vd,'vg) egraph` >>
  qabbrev_tac `Xg = c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []) : ('eea,'eg,'ena,'vd,'vg) egraph` >>
  `Xg.VG = {a; c; v} /\ Xg.EG = {pe} /\ Xg.ENA = {np; ke} /\ Xg.EEA = {} /\
   Xg.sourceG = (\x. a) /\ Xg.targetG = (\x. v) /\
   Xg.sourceNA = (\x. if x = np then a else v) /\
   Xg.targetNA = (\x. if x = np then nt else TX.opfn ret []) /\
   Lg.VG = {a; c} /\ Lg.ENA = {np} /\ Lg.EG = {} /\ Lg.EEA = {} /\
   Lg.sourceNA = (\x. a) /\ Lg.targetNA = (\x. nt) /\
   Lg.VD = BIGUNION (IMAGE TX.carrier Sd)` by
    simp[Abbr `Xg`, Abbr `Lg`, c126c_X2_def, c126c_L_def] >>
  `is_attr_graph SIG Sd Xg TX /\ is_attr_graph SIG Sd Lg TX /\ is_attr_graph SIG Sd G D` by
    fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >>
  `Sd SUBSET SIG.sorts /\ is_alg SIG TX /\ is_alg SIG D /\ wf_egraph Lg` by fs[fagt_8_4_def] >>
  `TX.opfn ret [] IN TX.carrier pk` by metis_tac[fagt_12_6_c2_aux_const] >>
  `?mG mD. m = (((Lg,TX),tL),((mG,mD),((G,D),tG))) /\ is_egmor Lg G mG /\ is_hom SIG TX D mD /\
           (!s x. s IN Sd /\ x IN TX.carrier s ==> mG.fVD x = mD s x) /\
           (!x. x IN Lg.VG ==> (FST tG).fVG (mG.fVG x) = (FST tL).fVG x) /\
           (!e. e IN Lg.ENA ==> (FST tG).fENA (mG.fENA e) = (FST tL).fENA e)` by
    (qpat_x_assum `m IN _` mp_tac >> disch_then (strip_assume_tac o MATCH_MP fagt_12_6_c2_aux_unp) >>
     qexistsl_tac [`qG`, `qD`] >> asm_rewrite_tac[]) >>
  `(FST tX).fVG a = (FST tL).fVG a /\ (FST tX).fVG c = (FST tL).fVG c /\
   (FST tX).fENA np = (FST tL).fENA np` by
    (qpat_x_assum `(_, (c126c_x2m _ _ _ _ _ _ _ _, _)) IN _`
       (strip_assume_tac o MATCH_MP fagt_12_6_c2_aux_unp) >>
     gvs[c126c_x2m_def] >> fs[c126c_mor_def] >> metis_tac[]) >>
  `a <> c /\ a <> v /\ c <> v` by metis_tac[] >>
  `mG.fVG a IN G.VG /\ mG.fVG c IN G.VG /\ mG.fENA np IN G.ENA /\
   G.sourceNA (mG.fENA np) = mG.fVG a /\ G.targetNA (mG.fENA np) = mG.fVD nt` by
    (qpat_x_assum `is_egmor Lg G mG` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
     `a IN Lg.VG /\ c IN Lg.VG /\ np IN Lg.ENA` by simp[] >> metis_tac[]) >>
  `(FST tG).fVG (mG.fVG a) = (FST tX).fVG a /\ (FST tG).fVG (mG.fVG c) = (FST tX).fVG c /\
   (FST tG).fENA (mG.fENA np) = (FST tX).fENA np` by
    (`a IN Lg.VG /\ c IN Lg.VG /\ np IN Lg.ENA` by simp[] >> metis_tac[]) >>
  `mD pk (TX.opfn ret []) = D.opfn ret []` by metis_tac[fagt_12_6_c2_aux_const] >>
  qspecl_then [`SIG`, `Sd`, `zc`, `TG`, `Xg`, `TX`, `tX`, `G`, `D`, `tG`,
               `\x. if x = a then mG.fVG a else if x = c then mG.fVG c else if x = v then w else ARB`,
               `\e. if e = pe then ep else ARB`,
               `\e. if e = np then mG.fENA np else if e = ke then ek else ARB`, `mD`]
    mp_tac fagt_12_6_c2_aux_mk >>
  impl_tac
  >- (asm_simp_tac (srw_ss()) [INJ_DEF] >> rpt conj_tac >> rpt gen_tac >>
      FIRST [(rw[] >> gvs[] >> NO_TAC),
             (rw[] >> metis_tac[]) >> NO_TAC,
             (rpt strip_tac >> rw[] >> gvs[] >>
              FIRST [metis_tac[] >> NO_TAC,
                     (`s = pk` by metis_tac[fagt_12_6_c2_aux_srt] >> gvs[]) >> NO_TAC,
                     (`mG.fVD nt = mD s nt` by metis_tac[] >> gvs[]) >> NO_TAC])]) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `q IN agM2 SIG Sd zc TG` >>
  qexists_tac `q` >> asm_rewrite_tac[] >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `((Lg,TX),tL) IN (AGraphs_ATG SIG Sd zc TG).obj` by simp[] >>
  qmatch_goalsub_abbrev_tac `(AGraphs_ATG SIG Sd zc TG).comp _ _ _ q x2 = _` >>
  qabbrev_tac `cc = (AGraphs_ATG SIG Sd zc TG).comp ((Lg,TX),tL) ((Xg,TX),tX) ((G,D),tG) q x2` >>
  `cc IN (AGraphs_ATG SIG Sd zc TG).hom ((Lg,TX),tL) ((G,D),tG)` by
    (qpat_x_assum `is_category _` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
     qunabbrev_tac `cc` >> first_x_assum irule >> simp[] >> metis_tac[]) >>
  `is_hom SIG TX D (\s x. if x IN TX.carrier s then mD s (h s x) else ARB)` by
    (irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  `(\s x. if x IN TX.carrier s then mD s (h s x) else ARB) = mD` by
    (irule fagt_12_6_c2_aux_hu >> simp[] >>
     qexistsl_tac [`D`, `SIG`, `TX`, `X`, `iX`] >> simp[] >> rpt strip_tac >>
     `iX s (TVar s x) IN TX.carrier s` by fs[fagt_B_8_def] >> simp[] >>
     Cases_on `s = pk /\ x = k` >> gvs[]) >>
  `FST (SND cc) = (egmor_comp Lg (c126c_mor Xg G Sd TX
       (\x. if x = a then mG.fVG a else if x = c then mG.fVG c else if x = v then w else ARB)
       (\e. if e = pe then ep else ARB)
       (\e. if e = np then mG.fENA np else if e = ke then ek else ARB) mD)
       (FST (c126c_x2m Lg Xg Sd TX a c np h)), mD)` by
    (simp[Abbr `cc`, Abbr `q`, Abbr `x2`, fagt_12_6_c2_aux_comp] >>
     simp[c126c_x2m_def, FUN_EQ_THM] >>
     qpat_x_assum `_ = mD` (fn th => assume_tac (SIMP_RULE std_ss [FUN_EQ_THM] th)) >>
     simp[]) >>
  `cc = m` suffices_by simp[Abbr `cc`] >>
  irule fagt_12_6_c2_aux_eqt >>
  reverse conj_tac
  >- (qexistsl_tac [`((Lg,TX),tL)`, `((G,D),tG)`, `SIG`, `Sd`, `TG`, `zc`] >> simp[]) >>
  asm_rewrite_tac[] >>
  PairCases_on `tL` >> PairCases_on `tG` >>
  `(egmor_comp Lg (c126c_mor Xg G Sd TX
       (\x. if x = a then mG.fVG a else if x = c then mG.fVG c else if x = v then w else ARB)
       (\e. if e = pe then ep else ARB)
       (\e. if e = np then mG.fENA np else if e = ke then ek else ARB) mD)
       (FST (c126c_x2m Lg Xg Sd TX a c np h)), mD) = (mG, mD)` suffices_by simp[] >>
  irule fagt_12_6_c2_aux_uq >>
  conj_tac >- simp[] >>
  qexistsl_tac [`TX`, `Lg`, `(G,D)`, `SIG`, `Sd`] >> simp[] >> rpt conj_tac >>
  FIRST [(qpat_x_assum `cc IN _` mp_tac >> qpat_x_assum `FST (SND cc) = _` mp_tac >>
          simp[fagt_12_2_c2_aux_hom] >> rpt strip_tac >> gvs[]) >> NO_TAC,
         (qpat_x_assum `m IN _` mp_tac >> simp[fagt_12_2_c2_aux_hom] >> rpt strip_tac >> gvs[]) >> NO_TAC,
         (rpt strip_tac >> gvs[egmor_comp_def, c126c_x2m_def, c126c_mor_def]) >> NO_TAC]
QED

(* Claim 12.6-c2 p241 l34 | deps: Def 12.5, Ex 9.6, Ex 9.22 | proof: own *)
Theorem fagt_12_6_c2:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'vd,'vg) egraph)
   Method Class Parameter noOfPars param kind
   (X : 's -> 'x set) TX iX h k ret pk a c v pe np ke nt tL tX Mp G D tG m.
    wf_sig SIG /\ pk IN Sd /\ k IN X pk /\ ret IN SIG.ops ([], pk) /\ np <> ke /\
    is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    is_hom SIG TX TX h /\ h pk (iX pk (TVar pk k)) = TX.opfn ret [] /\
    (!s x. x IN X s /\ ~(s = pk /\ x = k) ==> h s (iX s (TVar s x)) = iX s (TVar s x)) /\
    Method <> Class /\ Method <> Parameter /\ Class <> Parameter /\ noOfPars <> kind /\
    (FST tX).fVG a = Method /\ (FST tX).fVG c = Class /\ (FST tX).fVG v = Parameter /\
    (FST tX).fEG pe = param /\ (FST tX).fENA np = noOfPars /\ (FST tX).fENA ke = kind /\
    ((c126c_L Sd TX a c np nt, TX), tL) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    (((c126c_L Sd TX a c np nt, TX), tL),
     (c126c_x2m (c126c_L Sd TX a c np nt) (c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []))
        Sd TX a c np h,
      ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX))) IN
      (AGraphs_ATG SIG Sd zc TG).hom ((c126c_L Sd TX a c np nt, TX), tL)
        ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX) /\
    (Mp = agM2 SIG Sd zc TG \/ Mp = c123_all SIG Sd zc TG) /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    m IN (AGraphs_ATG SIG Sd zc TG).hom ((c126c_L Sd TX a c np nt, TX), tL) ((G,D),tG) ==>
    (~agraph_nac_sat SIG Sd zc TG Mp ((c126c_L Sd TX a c np nt, TX), tL) ((G,D),tG) m
        ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX)
        (((c126c_L Sd TX a c np nt, TX), tL),
         (c126c_x2m (c126c_L Sd TX a c np nt) (c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []))
            Sd TX a c np h,
          ((c126c_X2 Sd TX a c v pe np ke nt (TX.opfn ret []), TX), tX))) <=>
     SND (FST (SND m)) pk (iX pk (TVar pk k)) = D.opfn ret [] /\
     ?w ep ek. w IN G.VG /\ (FST tG).fVG w = Parameter /\
               ep IN G.EG /\ (FST tG).fEG ep = param /\
               G.sourceG ep = (FST (FST (SND m))).fVG a /\ G.targetG ep = w /\
               ek IN G.ENA /\ (FST tG).fENA ek = kind /\
               G.sourceNA ek = w /\ G.targetNA ek = D.opfn ret [])
Proof
  rpt gen_tac >> strip_tac >> (
  asm_rewrite_tac[fagt_12_5_def, fagt_7_8_nac_def] >>
  `((c126c_L Sd TX a c np nt, TX), tL) IN (AGraphs_ATG SIG Sd zc TG).obj` by simp[] >>
  asm_rewrite_tac[] >> eq_tac
  >- (strip_tac >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`X`,`TX`,`iX`,`h`,`k`,`ret`,`pk`,`a`,`c`,`v`,`pe`,`np`,
                   `ke`,`nt`,`tL`,`tX`,`G`,`D`,`tG`,`m`,`p`] mp_tac fagt_12_6_c2_aux_fwd >>
      impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
      strip_tac >> asm_rewrite_tac[] >> metis_tac[])
  >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`X`,`TX`,`iX`,`h`,`k`,`ret`,`pk`,`a`,`c`,`v`,`pe`,`np`,
               `ke`,`nt`,`tL`,`tX`,`G`,`D`,`tG`,`m`,`w`,`ep`,`ek`] mp_tac fagt_12_6_c2_aux_bwd >>
  impl_tac >- (asm_rewrite_tac[] >> gvs[]) >>
  strip_tac >> qexists_tac `p` >> asm_rewrite_tac[] >>
  gvs[c123_all_def] >> metis_tac[])
QED
