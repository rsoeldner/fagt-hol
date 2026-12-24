Theory agraph12_2c2

Ancestors algB_11on agraph12_1 hlr7_2 agraph11_3 graph2_3 agraph9_21c3 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 12.2-c2: the graph with no graph items and data nodes the carriers of an algebra *)
Definition c122_empty_def:
  c122_empty (Sd : 's set) (D : ('a,'o,'s) alg) =
    <| VG := ({} : 'vg set); EG := ({} : 'eg set);
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := ({} : 'ena set); EEA := ({} : 'eea set);
       sourceG := (\e. ARB); targetG := (\e. ARB);
       sourceNA := (\e. ARB); targetNA := (\e. ARB);
       sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
End

(* aux for 12.2-c2: one node v with two attribute edges v -> m and v -> p *)
Definition c122_C_def:
  c122_C (Sd : 's set) (D : ('a,'o,'s) alg) (v : 'vg) (e1 : 'ena) (e2 : 'ena) m p =
    <| VG := {v}; EG := ({} : 'eg set);
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := {e1; e2}; EEA := ({} : 'eea set);
       sourceG := (\e. ARB); targetG := (\e. ARB);
       sourceNA := (\e. v); targetNA := (\e. if e = e1 then m else p);
       sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
End

(* aux for 12.2-c2: PC(a) holds vacuously when no M' morphism P -> G exists (part (i)) *)
Theorem fagt_12_2_c2_aux_vac:
  !C Mp G P Cc a.
    G IN C.obj /\ P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\
    (!p. p IN C.hom P G ==> p NOTIN Mp) ==>
    con_sat C Mp G (con_atom P Cc a)
Proof
  rw[fagt_7_2_def] >> metis_tac[]
QED

(* aux for 12.2-c2: a sortwise bijective homomorphism has an inverse homomorphism *)
Theorem fagt_12_2_c2_aux_inv:
  !SIG A B i.
    is_hom SIG A B i /\ (!s. BIJ (i s) (A.carrier s) (B.carrier s)) ==>
    ?k. is_hom SIG B A k /\
        (!s x. x IN A.carrier s ==> k s (i s x) = x) /\
        (!s y. y IN B.carrier s ==> i s (k s y) = y)
Proof
  rpt strip_tac >>
  qexists_tac `\s y. if y IN B.carrier s then LINV (i s) (A.carrier s) y else ARB` >>
  `!s x. x IN A.carrier s ==> i s x IN B.carrier s` by fs[fagt_B_8_def] >>
  `!s x. x IN A.carrier s ==> LINV (i s) (A.carrier s) (i s x) = x` by
    (rpt strip_tac >> irule LINV_DEF >> metis_tac[BIJ_DEF]) >>
  `!s y. y IN B.carrier s ==> i s (LINV (i s) (A.carrier s) y) = y` by
    metis_tac[BIJ_LINV_INV] >>
  `!s y. y IN B.carrier s ==> LINV (i s) (A.carrier s) y IN A.carrier s` by
    (rpt strip_tac >> `BIJ (LINV (i s) (A.carrier s)) (B.carrier s) (A.carrier s)`
       by metis_tac[BIJ_LINV_BIJ] >> fs[BIJ_DEF, INJ_DEF]) >>
  reverse conj_tac >- simp[] >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  simp[fagt_B_8_def] >> rpt strip_tac >>
  qabbrev_tac `args' = GENLIST (\j. LINV (i (EL j w)) (A.carrier (EL j w)) (EL j args)) (LENGTH w)` >>
  `B.opfn op args IN B.carrier s` by
    (qpat_x_assum `is_alg SIG B` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
     first_x_assum irule >> metis_tac[]) >>
  `GENLIST (\i'. if EL i' args IN B.carrier (EL i' w)
                 then LINV (i (EL i' w)) (A.carrier (EL i' w)) (EL i' args) else ARB)
           (LENGTH w) = args'` by
    (simp[Abbr `args'`, listTheory.GENLIST_FUN_EQ]) >>
  simp[] >>
  `LENGTH args' = LENGTH w /\
   (!j. j < LENGTH w ==> EL j args' IN A.carrier (EL j w))` by simp[Abbr `args'`] >>
  `i s (A.opfn op args') =
   B.opfn op (GENLIST (\j. i (EL j w) (EL j args')) (LENGTH w))` by
    (first_x_assum irule >> simp[]) >>
  `GENLIST (\j. i (EL j w) (EL j args')) (LENGTH w) = args` by
    (irule listTheory.LIST_EQ >> simp[Abbr `args'`]) >>
  `A.opfn op args' IN A.carrier s` by
    (qpat_x_assum `is_alg SIG A` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
     first_x_assum irule >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 12.2-c2: an injective homomorphism precomposed with an isomorphism *)
Theorem fagt_12_2_c2_aux_pre:
  !SIG A B D i f.
    is_hom SIG A B i /\ (!s. BIJ (i s) (A.carrier s) (B.carrier s)) /\
    is_hom SIG B D f /\ (!s. INJ (f s) (B.carrier s) (D.carrier s)) ==>
    ?h. is_hom SIG A D h /\ (!s. INJ (h s) (A.carrier s) (D.carrier s)) /\
        (!s x. x IN A.carrier s ==> h s x = f s (i s x))
Proof
  rpt strip_tac >>
  qexists_tac `\s x. if x IN A.carrier s then f s (i s x) else ARB` >>
  conj_tac >- (irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  simp[] >> gen_tac >>
  `BIJ (i s) (A.carrier s) (B.carrier s) /\ INJ (f s) (B.carrier s) (D.carrier s)` by simp[] >>
  fs[BIJ_DEF, INJ_DEF]
QED

(* aux for 12.2-c2: an injective homomorphism transported along an isomorphism *)
Theorem fagt_12_2_c2_aux_post:
  !SIG A B D i h.
    is_hom SIG A B i /\ (!s. BIJ (i s) (A.carrier s) (B.carrier s)) /\
    is_hom SIG A D h /\ (!s. INJ (h s) (A.carrier s) (D.carrier s)) ==>
    ?f. is_hom SIG B D f /\ (!s. INJ (f s) (B.carrier s) (D.carrier s)) /\
        (!s x. x IN A.carrier s ==> f s (i s x) = h s x)
Proof
  rpt strip_tac >>
  drule_all fagt_12_2_c2_aux_inv >> strip_tac >>
  `!s y. y IN B.carrier s ==> k s y IN A.carrier s` by fs[fagt_B_8_def] >>
  `!s x. x IN A.carrier s ==> i s x IN B.carrier s` by fs[fagt_B_8_def] >>
  qexists_tac `\s y. if y IN B.carrier s then h s (k s y) else ARB` >>
  conj_tac >- (irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  simp[] >> gen_tac >>
  `INJ (h s) (A.carrier s) (D.carrier s)` by simp[] >>
  fs[INJ_DEF] >> metis_tac[]
QED

(* aux for 12.2-c2: a copy of the ground term algebra is initial *)
Theorem fagt_12_2_c2_aux_init:
  !SIG T0 i0 D f g.
    wf_sig SIG /\ is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    is_hom SIG T0 D f /\ is_hom SIG T0 D g ==> f = g
Proof
  rpt strip_tac >>
  `is_alg SIG D` by fs[fagt_B_8_def] >>
  `(\s x. if x IN (term_alg SIG (\s. (EMPTY:'x set))).carrier s then f s (i0 s x) else ARB) =
   eval_hom SIG D /\
   (\s x. if x IN (term_alg SIG (\s. (EMPTY:'x set))).carrier s then g s (i0 s x) else ARB) =
   eval_hom SIG D` by
    (conj_tac >> irule fagt_B_16_aux_evu >> simp[] >>
     irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  simp[FUN_EQ_THM] >> qx_genl_tac [`s`, `y`] >>
  Cases_on `y IN T0.carrier s`
  >- (`?t. t IN (term_alg SIG (\s. (EMPTY:'x set))).carrier s /\ i0 s t = y` by
        (`BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)` by simp[] >>
         fs[BIJ_DEF, SURJ_DEF]) >>
      fs[FUN_EQ_THM] >> metis_tac[])
  >- fs[fagt_B_8_def]
QED

(* aux for 12.2-c2: morphisms of AGraphs out of the empty graph over T_DSIG are unique *)
Theorem fagt_12_2_c2_aux_uniq:
  !SIG Sd T0 i0 Q f g.
    wf_sig SIG /\ is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    f IN (AGraphs SIG Sd).hom (c122_empty Sd T0, T0) Q /\
    g IN (AGraphs SIG Sd).hom (c122_empty Sd T0, T0) Q ==> f = g
Proof
  rpt gen_tac >> PairCases_on `f` >> PairCases_on `g` >> PairCases_on `Q` >>
  simp[fagt_8_6_def, fagt_8_4_mor_def] >> strip_tac >>
  `f1 = g1` by metis_tac[fagt_12_2_c2_aux_init] >>
  fs[fagt_8_1_egmor_def, c122_empty_def] >>
  simp[egmor_component_equality, FUN_EQ_THM] >> rpt conj_tac >> gen_tac >>
  TRY (simp[] >> NO_TAC) >>
  Cases_on `?s. s IN Sd /\ x IN T0.carrier s`
  >- (fs[] >> metis_tac[])
  >- (`f0.fVD x = ARB /\ g0.fVD x = ARB` suffices_by simp[] >>
      conj_tac >> first_x_assum irule >> metis_tac[])
QED

(* aux for 12.2-c2: the same in AGraphs_ATG *)
Theorem fagt_12_2_c2_aux_uniqt:
  !SIG Sd zc TG T0 i0 tE Q f g.
    wf_sig SIG /\ is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    f IN (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd T0, T0), tE) Q /\
    g IN (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd T0, T0), tE) Q ==> f = g
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> fs[] >> metis_tac[fagt_12_2_c2_aux_uniq]
QED

(* aux for 12.2-c2: a morphism of AGraphs_ATG, unpacked *)
Theorem fagt_12_2_c2_aux_hom:
  !SIG Sd zc TG P tP Q tQ M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom (P,tP) (Q,tQ) <=>
    ?m. M = ((P,tP),(m,(Q,tQ))) /\
        P IN (AGraphs SIG Sd).obj /\ Q IN (AGraphs SIG Sd).obj /\
        tP IN (AGraphs SIG Sd).hom P (TG, final_alg_on zc SIG) /\
        tQ IN (AGraphs SIG Sd).hom Q (TG, final_alg_on zc SIG) /\
        m IN (AGraphs SIG Sd).hom P Q /\
        (AGraphs SIG Sd).comp P Q (TG, final_alg_on zc SIG) tQ m = tP
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> metis_tac[]
QED

(* aux for 12.2-c2: a morphism given on nodes, attribute edges and data, for graphs without edges *)
Definition c122_mor_def:
  c122_mor (P : ('eea1,'eg1,'ena1,'vd1,'vg1) egraph) (G : ('eea2,'eg2,'ena2,'vd2,'vg2) egraph)
           (Sd : 's set) (A : ('vd1,'o,'s) alg)
           (fV : 'vg1 -> 'vg2) (fNA : 'ena1 -> 'ena2) (f : 's -> 'vd1 -> 'vd2) =
    <| fVG := fV; fEG := (\x:'eg1. (ARB:'eg2)); fENA := fNA;
       fEEA := (\x:'eea1. (ARB:'eea2));
       fVD := (\x. if x IN BIGUNION (IMAGE A.carrier Sd)
                   then f (@s. s IN Sd /\ x IN A.carrier s) x else ARB) |>
End

(* aux for 12.2-c2: the data node part of c122_mor *)
Theorem fagt_12_2_c2_aux_fvd:
  !P G Sd A fV fNA f s x.
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
             DISJOINT (A.carrier s1) (A.carrier s2)) /\
    s IN Sd /\ x IN A.carrier s ==> (c122_mor P G Sd A fV fNA f).fVD x = f s x
Proof
  rpt strip_tac >>
  `(@s'. s' IN Sd /\ x IN A.carrier s') = s` by
    (irule SELECT_UNIQUE >> rw[] >> eq_tac >> rw[] >> CCONTR_TAC >>
     `DISJOINT (A.carrier y) (A.carrier s)` by metis_tac[] >>
     fs[DISJOINT_ALT] >> metis_tac[]) >>
  simp[c122_mor_def] >> metis_tac[]
QED

(* aux for 12.2-c2: c122_mor is an injective morphism of AGraphs_ATG *)
Theorem fagt_12_2_c2_aux_mk:
  !SIG Sd zc TG P A tP G D tG fV fNA f.
    wf_sig SIG /\
    ((P,A),tP) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    P.EG = {} /\ P.EEA = {} /\
    is_hom SIG A D f /\ (!s. INJ (f s) (A.carrier s) (D.carrier s)) /\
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
    (((P,A),tP), ((c122_mor P G Sd A fV fNA f, f), ((G,D),tG))) IN agM0 SIG Sd zc TG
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
             `f s x IN D.carrier s` by simp[] >>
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
  >- (simp[agM0_def, inj_amor_def] >> simp[INJ_DEF] >> rpt strip_tac
      >- metis_tac[]
      >- (rename1 `x IN A.carrier s1` >> rename1 `y IN A.carrier s2` >>
          `f s1 x = f s2 y` by metis_tac[] >>
          `s1 = s2` by
            (CCONTR_TAC >>
             `DISJOINT (D.carrier s1) (D.carrier s2)` by metis_tac[] >>
             fs[DISJOINT_ALT] >> metis_tac[]) >>
          `INJ (f s1) (A.carrier s1) (D.carrier s1)` by simp[] >>
          pop_assum (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >> metis_tac[]))
QED

(* aux for 12.2-c2: with injective evaluation the empty graph embeds into G *)
Theorem fagt_12_2_c2_aux_emb:
  !SIG Sd zc TG T0 i0 tE G D tG.
    wf_sig SIG /\ is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    ((c122_empty Sd T0, T0), tE) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    (!s. INJ (eval_hom SIG D s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (D.carrier s)) ==>
    ?p. p IN (AGraphs_ATG SIG Sd zc TG).hom ((c122_empty Sd T0, T0), tE) ((G,D),tG) /\
        p IN agM0 SIG Sd zc TG
Proof
  rpt strip_tac >>
  `is_attr_graph SIG Sd G D` by fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >>
  `is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) D (eval_hom SIG D)` by
    (irule fagt_B_16_aux_evh >> fs[fagt_8_4_def]) >>
  `?f. is_hom SIG T0 D f /\ (!s. INJ (f s) (T0.carrier s) (D.carrier s))` by
    (drule_all fagt_12_2_c2_aux_post >> metis_tac[]) >>
  qexists_tac `(((c122_empty Sd T0,T0),tE),
                ((c122_mor (c122_empty Sd T0) G Sd T0 (\x. ARB) (\x. ARB) f, f),((G,D),tG)))` >>
  irule fagt_12_2_c2_aux_mk >> simp[] >> simp[c122_empty_def]
QED

(* aux for 12.2-c2: an injective morphism of AGraphs_ATG, unpacked *)
Theorem fagt_12_2_c2_aux_unp:
  !SIG Sd zc TG P A tP G D tG M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG) /\ M IN agM0 SIG Sd zc TG ==>
    ?qG qD.
      is_egmor P G qG /\ is_hom SIG A D qD /\
      (!s x. s IN Sd /\ x IN A.carrier s ==> qG.fVD x = qD s x) /\
      INJ qG.fVG P.VG G.VG /\ INJ qG.fENA P.ENA G.ENA /\
      (!s. INJ (qD s) (A.carrier s) (D.carrier s)) /\
      (!x. x IN P.VG ==> (FST tG).fVG (qG.fVG x) = (FST tP).fVG x) /\
      (!e. e IN P.ENA ==> (FST tG).fENA (qG.fENA e) = (FST tP).fENA e)
Proof
  rpt gen_tac >> PairCases_on `tP` >> PairCases_on `tG` >>
  simp[fagt_12_2_c2_aux_hom] >> strip_tac >>
  PairCases_on `m` >> gvs[agM0_def] >>
  qexistsl_tac [`m0`, `m1`] >>
  fs[inj_amor_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  qpat_x_assum `egmor_comp _ _ _ = _` mp_tac >>
  simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  metis_tac[]
QED

(* Claim 12.2-c2 p239 l24 | deps: Def 12.1, Ex 9.22 | proof: book *)
Theorem fagt_12_2_c2:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Method mname str
   (X : 's -> 'x set) T0 i0 TX iX v e1 e2 m p tE tC a G D tG.
    INJ zc SIG.sorts UNIV /\ wf_sig SIG /\
    is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    str IN Sd /\ m IN X str /\ p IN X str /\ m <> p /\ e1 <> e2 /\
    ((c122_empty Sd T0, T0), tE) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) IN
      (AGraphs_ATG SIG Sd zc TG).obj /\
    (FST tC).fVG v = Method /\ (FST tC).fENA e1 = mname /\ (FST tC).fENA e2 = mname /\
    a IN (AGraphs_ATG SIG Sd zc TG).hom
           ((c122_empty Sd T0, T0), tE)
           ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    (~(!s. INJ (eval_hom SIG D s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (D.carrier s)) ==>
     agraph_con_sat SIG Sd zc TG (agM0 SIG Sd zc TG) ((G,D),tG)
       (con_atom ((c122_empty Sd T0, T0), tE)
          ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) a)) /\
    ((!s. INJ (eval_hom SIG D s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (D.carrier s)) ==>
     (agraph_con_sat SIG Sd zc TG (agM0 SIG Sd zc TG) ((G,D),tG)
        (con_atom ((c122_empty Sd T0, T0), tE)
           ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) a) <=>
      ?h w n1 n2.
        is_hom SIG (term_alg SIG X) D h /\
        (!s. INJ (h s) ((term_alg SIG X).carrier s) (D.carrier s)) /\
        w IN G.VG /\ (FST tG).fVG w = Method /\
        n1 IN G.ENA /\ n2 IN G.ENA /\ n1 <> n2 /\
        (FST tG).fENA n1 = mname /\ (FST tG).fENA n2 = mname /\
        G.sourceNA n1 = w /\ G.sourceNA n2 = w /\
        G.targetNA n1 = h str (TVar str m) /\ G.targetNA n2 = h str (TVar str p) /\
        h str (TVar str m) <> h str (TVar str p)))
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `E = ((c122_empty Sd T0 : ('eea,'eg,'ena,'s,'vg) egraph, T0), tE)` >>
  qabbrev_tac `Cg = c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)) :
                    ('eea,'eg,'ena,'s,'vg) egraph` >>
  `is_attr_graph SIG Sd G D /\ is_attr_graph SIG Sd Cg TX /\
   is_attr_type_graph SIG Sd zc TG` by
    (fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_7_atg_def]) >>
  `is_alg SIG D /\ Sd SUBSET SIG.sorts` by fs[fagt_8_4_def] >>
  `str IN SIG.sorts` by fs[SUBSET_DEF] >>
  `TVar str m IN (term_alg SIG X).carrier str /\
   TVar str p IN (term_alg SIG X).carrier str` by
    simp[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >>
  conj_tac
  (* i *)
  >- (strip_tac >> simp[fagt_12_1_def] >> irule fagt_12_2_c2_aux_vac >> simp[] >>
      rpt strip_tac >> CCONTR_TAC >> fs[] >>
      qunabbrev_tac `E` >>
      drule_all fagt_12_2_c2_aux_unp >> strip_tac >>
      `?h. is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) D h /\
           (!s. INJ (h s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (D.carrier s)) /\
           (!s x. x IN (term_alg SIG (\s. (EMPTY:'x set))).carrier s ==> h s x = qD s (i0 s x))` by
        (irule fagt_12_2_c2_aux_pre >> metis_tac[]) >>
      `h = eval_hom SIG D` by (irule fagt_B_16_aux_evu >> simp[]) >>
      metis_tac[]) >>
  (* ii *)
  strip_tac >> rewrite_tac[fagt_12_1_def, fagt_7_2_def] >> eq_tac
  >- (strip_tac >>
      qspecl_then [`SIG`, `Sd`, `zc`,`TG`, `T0`, `i0`, `tE`, `G`, `D`, `tG`]
        mp_tac fagt_12_2_c2_aux_emb >>
      impl_tac >- (simp[] >> fs[Abbr `E`]) >> strip_tac >>
      `?q. q IN (AGraphs_ATG SIG Sd zc TG).hom ((Cg,TX),tC) ((G,D),tG) /\ q IN agM0 SIG Sd zc TG` by
        (fs[Abbr `E`] >> metis_tac[]) >>
      drule_all fagt_12_2_c2_aux_unp >> strip_tac >>
      qspecl_then [`SIG`, `term_alg SIG X`, `TX`, `D`, `iX`, `qD`]
        mp_tac fagt_12_2_c2_aux_pre >>
      impl_tac >- simp[] >> strip_tac >>
      qexistsl_tac [`h`, `qG.fVG v`, `qG.fENA e1`, `qG.fENA e2`] >>
      `Cg.VG = {v} /\ Cg.ENA = {e1; e2} /\ Cg.sourceNA = (\e. v) /\
       Cg.targetNA e1 = iX str (TVar str m) /\ Cg.targetNA e2 = iX str (TVar str p)` by
        simp[Abbr `Cg`, c122_C_def] >>
      `iX str (TVar str m) IN TX.carrier str /\ iX str (TVar str p) IN TX.carrier str` by
        fs[fagt_B_8_def] >>
      qpat_x_assum `is_egmor Cg G qG`
        (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
      `e1 IN Cg.ENA /\ e2 IN Cg.ENA /\ v IN Cg.VG` by simp[] >>
      `qG.fENA e1 <> qG.fENA e2` by
        (qpat_x_assum `INJ qG.fENA _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >>
         metis_tac[]) >>
      `qG.fVD (iX str (TVar str m)) = G.targetNA (qG.fENA e1) /\
       qG.fVD (iX str (TVar str p)) = G.targetNA (qG.fENA e2)` by metis_tac[] >>
      `qG.fVD (iX str (TVar str m)) = qD str (iX str (TVar str m)) /\
       qG.fVD (iX str (TVar str p)) = qD str (iX str (TVar str p))` by metis_tac[] >>
      `h str (TVar str m) = qD str (iX str (TVar str m)) /\
       h str (TVar str p) = qD str (iX str (TVar str p))` by metis_tac[] >>
      `G.sourceNA (qG.fENA e1) = qG.fVG v /\ G.sourceNA (qG.fENA e2) = qG.fVG v` by
        (`qG.fVG (Cg.sourceNA e1) = G.sourceNA (qG.fENA e1) /\
          qG.fVG (Cg.sourceNA e2) = G.sourceNA (qG.fENA e2)` by metis_tac[] >>
         rev_full_simp_tac bool_ss []) >>
      `h str (TVar str m) <> h str (TVar str p)` by
        (`INJ (h str) ((term_alg SIG X).carrier str) (D.carrier str)` by simp[] >>
         pop_assum (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >>
         CCONTR_TAC >>
         first_x_assum (qspecl_then [`TVar str m`, `TVar str p`] mp_tac) >>
         asm_rewrite_tac[] >> fs[]) >>
      `qG.fVG v IN G.VG /\ qG.fENA e1 IN G.ENA /\ qG.fENA e2 IN G.ENA` by metis_tac[] >>
      `(FST tG).fVG (qG.fVG v) = Method /\ (FST tG).fENA (qG.fENA e1) = mname /\
       (FST tG).fENA (qG.fENA e2) = mname` by metis_tac[] >>
      asm_rewrite_tac[] >> metis_tac[])
  >- (strip_tac >> simp[] >>
      `is_category (AGraphs_ATG SIG Sd zc TG)` by
        (simp[fagt_8_8_def] >> irule fagt_11_3_aux_slice >>
         fs[fagt_8_12_aux_cat, fagt_8_7_atg_def, fagt_8_6_def]) >>
      `E IN (AGraphs_ATG SIG Sd zc TG).obj` by simp[Abbr `E`] >> simp[] >>
      rpt strip_tac >>
      qspecl_then [`SIG`, `term_alg SIG X`, `TX`, `D`, `iX`, `h`]
        mp_tac fagt_12_2_c2_aux_post >>
      impl_tac >- simp[] >> strip_tac >>
      qspecl_then [`SIG`, `Sd`, `zc`,`TG`, `Cg`, `TX`, `tC`, `G`, `D`, `tG`,
                   `\x. if x = v then w else ARB`,
                   `\e. if e = e1 then n1 else if e = e2 then n2 else ARB`, `f`]
        mp_tac fagt_12_2_c2_aux_mk >>
      `Cg.VG = {v} /\ Cg.ENA = {e1; e2} /\ Cg.sourceNA = (\e. v) /\
       Cg.EG = {} /\ Cg.EEA = {} /\
       Cg.targetNA e1 = iX str (TVar str m) /\ Cg.targetNA e2 = iX str (TVar str p)` by
        simp[Abbr `Cg`, c122_C_def] >>
      `iX str (TVar str m) IN TX.carrier str /\ iX str (TVar str p) IN TX.carrier str` by
        fs[fagt_B_8_def] >>
      `!s x. s IN Sd /\ x IN TX.carrier str /\ x IN TX.carrier s ==> s = str` by
        (rpt strip_tac >> CCONTR_TAC >>
         qpat_x_assum `is_attr_graph SIG Sd Cg TX`
           (strip_assume_tac o REWRITE_RULE [fagt_8_4_def]) >>
         `DISJOINT (TX.carrier s) (TX.carrier str)` by metis_tac[] >>
         fs[DISJOINT_ALT] >> metis_tac[]) >>
      impl_tac
      >- (`f str (iX str (TVar str m)) = h str (TVar str m) /\
           f str (iX str (TVar str p)) = h str (TVar str p)` by metis_tac[] >>
          asm_simp_tac (srw_ss()) [INJ_DEF] >> rpt conj_tac >> rpt gen_tac >>
          TRY (rw[] >> NO_TAC) >>
          strip_tac >> asm_simp_tac (srw_ss()) [] >> rpt strip_tac >>
          `s = str` by metis_tac[] >> asm_simp_tac (srw_ss()) []) >>
      strip_tac >>
      qmatch_asmsub_abbrev_tac `q IN agM0 SIG Sd zc TG` >>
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
