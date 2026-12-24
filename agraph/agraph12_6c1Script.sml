Theory agraph12_6c1

Ancestors algB_11on agraph12_5 hlr7_8 agraph12_3c1 agraph12_2c3 agraph12_2c2 agraph11_5 agraph9_19u1 agraph8_10 agraph4_11c9 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 12.6-c1: X1 has one Class node v with a cname edge e to the data node ptype *)
Definition c126_X1_def:
  c126_X1 (Sd : 's set) (D : ('a,'o,'s) alg) (v : 'vg) (e : 'ena) ptype =
    <| VG := {v}; EG := ({} : 'eg set);
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := {e}; EEA := ({} : 'eea set);
       sourceG := (\x. ARB); targetG := (\x. ARB);
       sourceNA := (\x. v); targetNA := (\x. ptype);
       sourceEA := (\x. ARB); targetEA := (\x. ARB) |>
End

(* aux for 12.6-c1: the inclusion of the graph without items over A, identity on the data *)
Definition c126_incl_def:
  c126_incl (Sd : 's set) (A : ('vd,'o,'s) alg) =
    (egmor_id (c122_empty Sd A : ('eea,'eg,'ena,'vd,'vg) egraph),
     (\(s:'s) (x:'vd). if x IN A.carrier s then x else ARB))
End

(* aux for 12.6-c1: morphisms of AGraphs out of a graph without items are fixed by their data part *)
Theorem fagt_12_6_c1_aux_uq:
  !SIG Sd A Q f g.
    f IN (AGraphs SIG Sd).hom (c122_empty Sd A, A) Q /\
    g IN (AGraphs SIG Sd).hom (c122_empty Sd A, A) Q /\ SND f = SND g ==> f = g
Proof
  rpt gen_tac >> PairCases_on `f` >> PairCases_on `g` >> PairCases_on `Q` >>
  simp[fagt_8_6_def, fagt_8_4_mor_def] >> strip_tac >> gvs[] >>
  fs[fagt_8_1_egmor_def, c122_empty_def] >>
  simp[egmor_component_equality, FUN_EQ_THM] >> rpt conj_tac >> gen_tac >>
  TRY (simp[] >> NO_TAC) >>
  Cases_on `?s. s IN Sd /\ x IN A.carrier s`
  >- (fs[] >> metis_tac[])
  >- (`f0.fVD x = ARB /\ g0.fVD x = ARB` suffices_by simp[] >>
      conj_tac >> first_x_assum irule >> metis_tac[])
QED

(* aux for 12.6-c1: the same in AGraphs_ATG *)
Theorem fagt_12_6_c1_aux_uqt:
  !SIG Sd zc TG A tE Q f g.
    f IN (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd A, A), tE) Q /\
    g IN (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd A, A), tE) Q /\
    SND (FST (SND f)) = SND (FST (SND g)) ==> f = g
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> fs[] >> metis_tac[fagt_12_6_c1_aux_uq]
QED

(* aux for 12.6-c1: a morphism of AGraphs_ATG, unpacked *)
Theorem fagt_12_6_c1_aux_unp:
  !SIG Sd zc TG P A tP G D tG M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG) ==>
    ?qG qD.
      M = (((P,A),tP),((qG,qD),((G,D),tG))) /\
      is_egmor P G qG /\ is_hom SIG A D qD /\
      (!s x. s IN Sd /\ x IN A.carrier s ==> qG.fVD x = qD s x) /\
      (!x. x IN P.VG ==> (FST tG).fVG (qG.fVG x) = (FST tP).fVG x) /\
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

(* aux for 12.6-c1: the inclusion is a morphism of AGraphs_ATG and lies in M *)
Theorem fagt_12_6_c1_aux_x1:
  !SIG Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) A tE X tX.
    wf_sig SIG /\ INJ zc SIG.sorts UNIV /\
    ((c122_empty Sd A, A), tE) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((X,A),tX) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    (((c122_empty Sd A, A), tE), (c126_incl Sd A, ((X,A),tX))) IN
      (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd A, A), tE) ((X,A),tX) /\
    (((c122_empty Sd A, A), tE), (c126_incl Sd A, ((X,A),tX))) IN agraphs_atg_M SIG Sd zc TG
Proof
  rpt gen_tac >> strip_tac >>
  `is_attr_graph SIG Sd (c122_empty Sd A : ('eea,'eg,'ena,'s,'vg) egraph) A /\ is_attr_graph SIG Sd X A /\
   tE IN (AGraphs SIG Sd).hom (c122_empty Sd A, A) (TG, final_alg_on zc SIG) /\
   tX IN (AGraphs SIG Sd).hom (X,A) (TG, final_alg_on zc SIG)` by
    (fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >> fs[fagt_8_4_mor_def]) >>
  `is_alg SIG A /\ X.VD = BIGUNION (IMAGE A.carrier Sd)` by fs[fagt_8_4_def] >>
  `is_hom SIG A A (\s x. if x IN A.carrier s then x else ARB)` by
    simp[fagt_B_11_c1_aux_7] >>
  `c126_incl Sd A IN (AGraphs SIG Sd).hom (c122_empty Sd A, A) (X,A)` by
    (simp[fagt_8_6_def, fagt_8_4_mor_def, c126_incl_def] >>
     simp[fagt_8_1_egmor_def, egmor_id_def, c122_empty_def] >> rw[] >> metis_tac[]) >>
  `?Cg. Cg = AGraphs SIG Sd /\ is_category Cg /\ tX IN Cg.hom (X,A) (TG, final_alg_on zc SIG)` by
    simp[fagt_8_12_aux_cat] >>
  pop_assum kall_tac >> gvs[] >>
  `(AGraphs SIG Sd).comp (c122_empty Sd A, A) (X,A) (TG, final_alg_on zc SIG) tX (c126_incl Sd A) IN
     (AGraphs SIG Sd).hom (c122_empty Sd A, A) (TG, final_alg_on zc SIG)` by
    (`(c122_empty Sd A : ('eea,'eg,'ena,'s,'vg) egraph, A) IN (AGraphs SIG Sd).obj /\ (X,A) IN (AGraphs SIG Sd).obj /\
      (TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
       (qpat_x_assum `tE IN _` mp_tac >> simp[fagt_8_6_def, fagt_8_4_mor_def] >> metis_tac[]) >>
     qpat_x_assum `is_category _` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
     qpat_x_assum `!A B Cc g f. _ ==> _ IN _` (qspecl_then [`(c122_empty Sd A, A)`, `(X,A)`, `(TG, final_alg_on zc SIG)`,
                                 `tX`, `c126_incl Sd A`] mp_tac) >>
     asm_rewrite_tac[]) >>
  `(AGraphs SIG Sd).comp (c122_empty Sd A, A) (X,A) (TG, final_alg_on zc SIG) tX (c126_incl Sd A) = tE` by
    (qabbrev_tac `cc = (AGraphs SIG Sd).comp (c122_empty Sd A, A) (X,A) (TG, final_alg_on zc SIG) tX
                         (c126_incl Sd A)` >>
     irule fagt_12_6_c1_aux_uq >> reverse conj_tac >- metis_tac[] >>
     `is_hom SIG A (final_alg_on zc SIG) (SND tE) /\ is_hom SIG A (final_alg_on zc SIG) (SND cc)` by
       (qpat_x_assum `tE IN _` mp_tac >> qpat_x_assum `cc IN _` mp_tac >>
        simp[fagt_8_6_def, fagt_8_4_mor_def]) >>
     metis_tac[final_alg_on_hom_unique]) >>
  conj_asm1_tac
  >- (simp[fagt_12_2_c2_aux_hom] >> fs[fagt_8_6_def])
  >> `is_attr_graph SIG Sd TG (final_alg_on zc SIG)` by
    (qpat_x_assum `tE IN _` mp_tac >> simp[fagt_8_6_def, fagt_8_4_mor_def]) >>
  simp[fagt_11_5_ag_def, ag919_M_def, fagt_8_10_typed_def, fagt_8_10_def,
       fagt_8_7_def, fagt_8_7_mor_def, fagt_8_7_atg_def] >>
  simp[fagt_8_6_def] >>
  simp[c126_incl_def, c122_empty_def, BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 12.6-c1: a morphism p : X1 -> G with p o x1 = m gives the Class node and its cname edge *)
Theorem fagt_12_6_c1_aux_fwd:
  !SIG Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) A v e pt tL tX G D tG m p.
    ((c126_X1 Sd A v e pt, A), tX) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    m IN (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd A, A), tL) ((G,D),tG) /\
    (((c122_empty Sd A, A), tL), (c126_incl Sd A, ((c126_X1 Sd A v e pt, A), tX))) IN
      (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd A, A), tL) ((c126_X1 Sd A v e pt, A), tX) /\
    p IN (AGraphs_ATG SIG Sd zc TG).hom ((c126_X1 Sd A v e pt, A), tX) ((G,D),tG) /\
    (AGraphs_ATG SIG Sd zc TG).comp ((c122_empty Sd A, A), tL) ((c126_X1 Sd A v e pt, A), tX)
       ((G,D),tG) p
       (((c122_empty Sd A, A), tL), (c126_incl Sd A, ((c126_X1 Sd A v e pt, A), tX))) = m ==>
    ?w n. w IN G.VG /\ (FST tG).fVG w = (FST tX).fVG v /\
          n IN G.ENA /\ (FST tG).fENA n = (FST tX).fENA e /\
          G.sourceNA n = w /\ G.targetNA n = (FST (FST (SND m))).fVD pt
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `X1g = (c126_X1 Sd A v e pt : ('eea,'eg,'ena,'s,'vg) egraph)` >>
  `X1g.VG = {v} /\ X1g.ENA = {e} /\ X1g.sourceNA e = v /\ X1g.targetNA e = pt /\
   X1g.VD = BIGUNION (IMAGE A.carrier Sd)` by simp[Abbr `X1g`, c126_X1_def] >>
  `wf_egraph X1g` by
    (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd zc TG).obj` mp_tac >>
     simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_def]) >>
  `pt IN X1g.VD` by
    (qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
     `e IN X1g.ENA` by simp[] >> metis_tac[]) >>
  qpat_x_assum `p IN _` (strip_assume_tac o MATCH_MP fagt_12_6_c1_aux_unp) >>
  qexistsl_tac [`qG.fVG v`, `qG.fENA e`] >>
  qpat_x_assum `is_egmor X1g G qG` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `v IN X1g.VG /\ e IN X1g.ENA` by simp[] >>
  `(FST (FST (SND m))).fVD pt = qG.fVD pt` by
    (qpat_x_assum `_ = m` (SUBST1_TAC o SYM) >>
     simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, egmor_comp_def, c126_incl_def,
          egmor_id_def, c122_empty_def] >>
     `pt IN BIGUNION (IMAGE A.carrier Sd)` by metis_tac[] >>
     pop_assum mp_tac >> simp[]) >>
  metis_tac[]
QED

(* aux for 12.6-c1: a Class node with a cname edge to m(pt) gives an M'_2 morphism p with p o x1 = m *)
Theorem fagt_12_6_c1_aux_bwd:
  !SIG Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) A v e pt tL tX G D tG m w n.
    wf_sig SIG /\ INJ zc SIG.sorts UNIV /\
    ((c126_X1 Sd A v e pt, A), tX) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    m IN (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd A, A), tL) ((G,D),tG) /\
    (((c122_empty Sd A, A), tL), (c126_incl Sd A, ((c126_X1 Sd A v e pt, A), tX))) IN
      (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd A, A), tL) ((c126_X1 Sd A v e pt, A), tX) /\
    w IN G.VG /\ (FST tG).fVG w = (FST tX).fVG v /\
    n IN G.ENA /\ (FST tG).fENA n = (FST tX).fENA e /\
    G.sourceNA n = w /\ G.targetNA n = (FST (FST (SND m))).fVD pt ==>
    ?p. p IN (AGraphs_ATG SIG Sd zc TG).hom ((c126_X1 Sd A v e pt, A), tX) ((G,D),tG) /\
        p IN agM2 SIG Sd zc TG /\
        (AGraphs_ATG SIG Sd zc TG).comp ((c122_empty Sd A, A), tL) ((c126_X1 Sd A v e pt, A), tX)
           ((G,D),tG) p
           (((c122_empty Sd A, A), tL), (c126_incl Sd A, ((c126_X1 Sd A v e pt, A), tX))) = m
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `X1g = (c126_X1 Sd A v e pt : ('eea,'eg,'ena,'s,'vg) egraph)` >>
  qabbrev_tac `Lo = ((c122_empty Sd A : ('eea,'eg,'ena,'s,'vg) egraph, A), tL)` >>
  `X1g.VG = {v} /\ X1g.ENA = {e} /\ X1g.sourceNA = (\x. v) /\ X1g.targetNA = (\x. pt) /\
   X1g.EG = {} /\ X1g.EEA = {}` by simp[Abbr `X1g`, c126_X1_def] >>
  `?mG mD. m = (Lo,((mG,mD),((G,D),tG))) /\ is_hom SIG A D mD /\
           (!s x. s IN Sd /\ x IN A.carrier s ==> mG.fVD x = mD s x)` by
    (qpat_x_assum `m IN _` mp_tac >> simp[Abbr `Lo`] >> strip_tac >>
     drule fagt_12_6_c1_aux_unp >> strip_tac >> metis_tac[]) >>
  qspecl_then [`SIG`, `Sd`, `zc`,`TG`, `X1g`, `A`, `tX`, `G`, `D`, `tG`,
               `\x. if x = v then w else ARB`, `\x. if x = e then n else ARB`, `mD`]
    mp_tac fagt_12_2_c3_aux_mk >>
  impl_tac
  >- (asm_simp_tac (srw_ss()) [INJ_DEF] >> gvs[]) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `q IN agM2 SIG Sd zc TG` >>
  qexists_tac `q` >> asm_rewrite_tac[] >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `(Lo,c126_incl Sd A,(X1g,A),tX) IN (AGraphs_ATG SIG Sd zc TG).hom Lo ((X1g,A),tX)` by
    fs[Abbr `Lo`] >>
  `Lo IN (AGraphs_ATG SIG Sd zc TG).obj` by
    (qpat_x_assum `m IN _` mp_tac >> simp[Abbr `Lo`, fagt_8_8_def, fagt_A_5_def]) >>
  qabbrev_tac `cc = (AGraphs_ATG SIG Sd zc TG).comp Lo ((X1g,A),tX) ((G,D),tG) q
                      (Lo,c126_incl Sd A,(X1g,A),tX)` >>
  `cc IN (AGraphs_ATG SIG Sd zc TG).hom Lo ((G,D),tG)` by
    (qpat_x_assum `is_category _` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
     qunabbrev_tac `cc` >>
     qpat_x_assum `!A B Cc g f. _ ==> _ IN _`
       (qspecl_then [`Lo`, `((X1g,A),tX)`, `((G,D),tG)`, `q`,
                     `(Lo,c126_incl Sd A,(X1g,A),tX)`] mp_tac) >>
     asm_rewrite_tac[]) >>
  `SND (FST (SND cc)) = mD` by
    (simp[Abbr `cc`, Abbr `q`, Abbr `Lo`, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, c126_incl_def] >>
     simp[FUN_EQ_THM] >> rpt gen_tac >> rw[] >> fs[fagt_B_8_def]) >>
  irule fagt_12_6_c1_aux_uqt >>
  conj_tac >- asm_rewrite_tac[] >>
  qexistsl_tac [`A`, `((G,D),tG)`, `SIG`, `Sd`, `TG`, `tL`, `zc`] >>
  qunabbrev_tac `Lo` >> gvs[]
QED

(* Claim 12.6-c1 p241 l23 | deps: Def 12.5, Ex 9.6, Ex 9.22 | proof: own *)
Theorem fagt_12_6_c1:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Class cname str
   (X : 's -> 'x set) TX iX v e ptype tL tX Mp G D tG m.
    wf_sig SIG /\ INJ zc SIG.sorts UNIV /\
    is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    str IN Sd /\ ptype IN X str /\
    ((c122_empty Sd TX, TX), tL) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c126_X1 Sd TX v e (iX str (TVar str ptype)), TX), tX) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    (FST tX).fVG v = Class /\ (FST tX).fENA e = cname /\
    (Mp = agM2 SIG Sd zc TG \/ Mp = c123_all SIG Sd zc TG) /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    m IN (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd TX, TX), tL) ((G,D),tG) ==>
    (((c122_empty Sd TX, TX), tL),
     (c126_incl Sd TX, ((c126_X1 Sd TX v e (iX str (TVar str ptype)), TX), tX))) IN
      (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd TX, TX), tL)
        ((c126_X1 Sd TX v e (iX str (TVar str ptype)), TX), tX) /\
    (((c122_empty Sd TX, TX), tL),
     (c126_incl Sd TX, ((c126_X1 Sd TX v e (iX str (TVar str ptype)), TX), tX))) IN
      agraphs_atg_M SIG Sd zc TG /\
    (agraph_nac_sat SIG Sd zc TG Mp ((c122_empty Sd TX, TX), tL) ((G,D),tG) m
       ((c126_X1 Sd TX v e (iX str (TVar str ptype)), TX), tX)
       (((c122_empty Sd TX, TX), tL),
        (c126_incl Sd TX, ((c126_X1 Sd TX v e (iX str (TVar str ptype)), TX), tX))) <=>
     ~(?w n. w IN G.VG /\ (FST tG).fVG w = Class /\
             n IN G.ENA /\ (FST tG).fENA n = cname /\
             G.sourceNA n = w /\
             G.targetNA n = (FST (FST (SND m))).fVD (iX str (TVar str ptype))))
Proof
  rpt gen_tac >> strip_tac >> (
  qabbrev_tac `pt = iX str (TVar str ptype)` >>
  qabbrev_tac `Lo = ((c122_empty Sd TX : ('eea,'eg,'ena,'s,'vg) egraph, TX), tL)` >>
  qabbrev_tac `Xo = ((c126_X1 Sd TX v e pt : ('eea,'eg,'ena,'s,'vg) egraph, TX), tX)` >>
  qabbrev_tac `Go = ((G,D),tG)` >>
  `(Lo,(c126_incl Sd TX,Xo)) IN (AGraphs_ATG SIG Sd zc TG).hom Lo Xo /\
   (Lo,(c126_incl Sd TX,Xo)) IN agraphs_atg_M SIG Sd zc TG` by
    (qunabbrev_tac `Lo` >> qunabbrev_tac `Xo` >> irule fagt_12_6_c1_aux_x1 >>
     asm_rewrite_tac[]) >>
  asm_rewrite_tac[fagt_12_5_def, fagt_7_8_nac_def] >>
  `Lo IN (AGraphs_ATG SIG Sd zc TG).obj /\ Xo IN (AGraphs_ATG SIG Sd zc TG).obj /\
   Go IN (AGraphs_ATG SIG Sd zc TG).obj` by simp[Abbr `Lo`, Abbr `Xo`, Abbr `Go`] >>
  asm_rewrite_tac[] >>
  `(?p. p IN (AGraphs_ATG SIG Sd zc TG).hom Xo Go /\ p IN Mp /\
        (AGraphs_ATG SIG Sd zc TG).comp Lo Xo Go p (Lo,c126_incl Sd TX,Xo) = m) <=>
   (?w n. w IN G.VG /\ (FST tG).fVG w = Class /\ n IN G.ENA /\ (FST tG).fENA n = cname /\
          G.sourceNA n = w /\ G.targetNA n = (FST (FST (SND m))).fVD pt)` suffices_by simp[] >>
  eq_tac
  >- (strip_tac >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`TX`,`v`,`e`,`pt`,`tL`,`tX`,`G`,`D`,`tG`,`m`,`p`]
        mp_tac fagt_12_6_c1_aux_fwd >>
      impl_tac >- (fs[Abbr `Lo`, Abbr `Xo`, Abbr `Go`]) >>
      asm_rewrite_tac[])
  >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`TX`,`v`,`e`,`pt`,`tL`,`tX`,`G`,`D`,`tG`,`m`,`w`,`n`]
    mp_tac fagt_12_6_c1_aux_bwd >>
  impl_tac >- (fs[Abbr `Lo`, Abbr `Xo`, Abbr `Go`]) >>
  strip_tac >> qexists_tac `p` >>
  reverse (rpt conj_tac)
  >- fs[Abbr `Lo`, Abbr `Xo`, Abbr `Go`]
  >- (gvs[c123_all_def] >> metis_tac[])
  >> fs[Abbr `Lo`, Abbr `Xo`, Abbr `Go`])
QED
