Theory agraph9_13c2

Ancestors agraph9_12 agraph9_2 agraph9_1 agraph10_7 case13_13 agraph4_11c10b agraph4_11c8 agraph8_12 agraph8_11c4 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_3 graph2_2 catA_1b catA_1 algB_8 algB_7 pred_set

(* aux for 9.13-c2: in a pushout of sets along an injection, the image of the opposite map *)
Theorem fagt_9_13_c2_aux_1:
  !A B C (f : 'a -> 'a) g D f' g'.
    spo A B C f g D f' g' /\ f IN Sets.hom A B /\ g IN Sets.hom A C /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f a1 = f a2 ==> a1 = a2) ==>
    IMAGE f' C = {z | z IN D /\ (z NOTIN IMAGE g' B \/ z IN IMAGE g' (IMAGE f A))}
Proof
  rpt gen_tac >> strip_tac >>
  `!b c. b IN B /\ c IN C /\ g' b = f' c ==> ?a. a IN A /\ f a = b /\ g a = c` by
    (rpt strip_tac >>
     drule_all spo_props_3 >> simp[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `!a. a IN A ==> f a IN B /\ g a IN C` by fs[Sets_def] >>
  `!a. a IN A ==> f' (g a) = g' (f a)` by
    (rpt strip_tac >> irule spo_comm >> metis_tac[]) >>
  qpat_x_assum `spo _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [spo_def]) >>
  qpat_x_assum `!u v. _` kall_tac >>
  simp[EXTENSION] >> gen_tac >> eq_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 9.13-c2: containment in such an image, as a condition on the overlap *)
Theorem fagt_9_13_c2_aux_2:
  !(X : 'a set) G F0 M N.
    X SUBSET G /\ F0 = {z | z IN G /\ (z NOTIN M \/ z IN N)} ==>
    (X SUBSET F0 <=> X INTER M SUBSET N)
Proof
  rw[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 9.13-c2: a preimage of m x under f, on L *)
Definition fac_fn_def:
  fac_fn (L : 'a set) (D : 'b set) (f : 'b -> 'c) (m : 'a -> 'c) =
    (\x. if x IN L then (@d. d IN D /\ f d = m x) else ARB)
End

(* aux for 9.13-c2 *)
Theorem fagt_9_13_c2_aux_3:
  !(L : 'a set) (D : 'b set) (f : 'b -> 'c) m.
    IMAGE m L SUBSET IMAGE f D ==>
    !x. x IN L ==> fac_fn L D f m x IN D /\ f (fac_fn L D f m x) = m x
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  simp[fac_fn_def] >> SELECT_ELIM_TAC >> fs[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 9.13-c2 *)
Theorem fagt_9_13_c2_aux_4:
  !(L : 'a set) (D : 'b set) (f : 'b -> 'c) m x. x NOTIN L ==> fac_fn L D f m x = ARB
Proof
  simp[fac_fn_def]
QED

(* aux for 9.13-c2: the E-graph part of the factorisation of m through f *)
Definition fac_eg_def:
  fac_eg L D f m =
    <| fVG := fac_fn L.VG D.VG f.fVG m.fVG;
       fVD := fac_fn L.VD D.VD f.fVD m.fVD;
       fEG := fac_fn L.EG D.EG f.fEG m.fEG;
       fENA := fac_fn L.ENA D.ENA f.fENA m.fENA;
       fEEA := fac_fn L.EEA D.EEA f.fEEA m.fEEA |>
End

(* aux for 9.13-c2: m factors through an injective f when its images lie in those of f *)
Theorem fagt_9_13_c2_aux_5:
  !L D G f m.
    wf_egraph L /\ wf_egraph D /\ is_egmor D G f /\ is_egmor L G m /\
    INJ f.fVG D.VG G.VG /\ INJ f.fVD D.VD G.VD /\ INJ f.fEG D.EG G.EG /\
    INJ f.fENA D.ENA G.ENA /\ INJ f.fEEA D.EEA G.EEA /\
    IMAGE m.fVG L.VG SUBSET IMAGE f.fVG D.VG /\
    IMAGE m.fVD L.VD SUBSET IMAGE f.fVD D.VD /\
    IMAGE m.fEG L.EG SUBSET IMAGE f.fEG D.EG /\
    IMAGE m.fENA L.ENA SUBSET IMAGE f.fENA D.ENA /\
    IMAGE m.fEEA L.EEA SUBSET IMAGE f.fEEA D.EEA ==>
    is_egmor L D (fac_eg L D f m) /\
    (!x. x IN L.VG ==> f.fVG ((fac_eg L D f m).fVG x) = m.fVG x) /\
    (!x. x IN L.VD ==> (fac_eg L D f m).fVD x IN D.VD /\
                       f.fVD ((fac_eg L D f m).fVD x) = m.fVD x) /\
    (!x. x IN L.EG ==> f.fEG ((fac_eg L D f m).fEG x) = m.fEG x) /\
    (!x. x IN L.ENA ==> f.fENA ((fac_eg L D f m).fENA x) = m.fENA x) /\
    (!x. x IN L.EEA ==> f.fEEA ((fac_eg L D f m).fEEA x) = m.fEEA x)
Proof
  rpt gen_tac >> strip_tac >>
  rpt (qpat_x_assum `IMAGE _ _ SUBSET _`
         (assume_tac o MATCH_MP fagt_9_13_c2_aux_3)) >>
  rpt (qpat_x_assum `INJ _ _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF])) >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
  rpt (qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def])) >>
  simp[fagt_8_1_egmor_def, fac_eg_def, fagt_9_13_c2_aux_4] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 9.13-c2: in a pushout of AGraphs along l in M, f is in M with the context image *)
Theorem fagt_9_13_c2_aux_6:
  !(SIG : ('o,'s) alg_sig) Sd (Kc : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     L D G l k f m.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (Kc,L,D,G) (l,k) (f,m) /\
    is_M_attr_mor SIG Sd Kc L l ==>
    is_M_attr_mor SIG Sd D G f /\
    IMAGE (FST f).fVG (FST D).VG =
      {z | z IN (FST G).VG /\ (z NOTIN IMAGE (FST m).fVG (FST L).VG \/
           z IN IMAGE (FST m).fVG (IMAGE (FST l).fVG (FST Kc).VG))} /\
    IMAGE (FST f).fEG (FST D).EG =
      {z | z IN (FST G).EG /\ (z NOTIN IMAGE (FST m).fEG (FST L).EG \/
           z IN IMAGE (FST m).fEG (IMAGE (FST l).fEG (FST Kc).EG))} /\
    IMAGE (FST f).fENA (FST D).ENA =
      {z | z IN (FST G).ENA /\ (z NOTIN IMAGE (FST m).fENA (FST L).ENA \/
           z IN IMAGE (FST m).fENA (IMAGE (FST l).fENA (FST Kc).ENA))} /\
    IMAGE (FST f).fEEA (FST D).EEA =
      {z | z IN (FST G).EEA /\ (z NOTIN IMAGE (FST m).fEEA (FST L).EEA \/
           z IN IMAGE (FST m).fEEA (IMAGE (FST l).fEEA (FST Kc).EEA))}
Proof
  rpt gen_tac >> strip_tac >>
  conj_tac >- (irule fagt_4_11_c10_aux_41 >> asm_rewrite_tac[] >> metis_tac[]) >>
  drule_all fagt_13_13_aux_spo >> strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `!X h k. _` kall_tac >>
  qpat_x_assum `is_M_attr_mor _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  `is_egmor (FST Kc) (FST L) (FST l) /\ is_egmor (FST Kc) (FST D) (FST k)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
  rpt (qpat_x_assum `INJ _ _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF])) >>
  rpt conj_tac >> irule fagt_9_13_c2_aux_1 >>
  asm_simp_tac (srw_ss()) [Sets_def] >> metis_tac[]
QED

(* aux for 9.13-c2: a morphism into G whose images lie in those of f in M factors through f *)
Theorem fagt_9_13_c2_aux_7:
  !(SIG : ('o,'s) alg_sig) Sd (L : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) D G f m.
    is_M_attr_mor SIG Sd D G f /\ m IN (AGraphs SIG Sd).hom L G /\
    IMAGE (FST m).fVG (FST L).VG SUBSET IMAGE (FST f).fVG (FST D).VG /\
    IMAGE (FST m).fEG (FST L).EG SUBSET IMAGE (FST f).fEG (FST D).EG /\
    IMAGE (FST m).fENA (FST L).ENA SUBSET IMAGE (FST f).fENA (FST D).ENA /\
    IMAGE (FST m).fEEA (FST L).EEA SUBSET IMAGE (FST f).fEEA (FST D).EEA ==>
    ?i. i IN (AGraphs SIG Sd).hom L D /\ (AGraphs SIG Sd).comp L D G f i = m
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fagt_8_12_aux_vd >>
  drule_then strip_assume_tac fagt_8_12_aux_homarb >>
  qpat_x_assum `is_M_attr_mor _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  `is_attr_gmor SIG Sd (FST D) (SND D) (FST G) (SND G) (FST f) (SND f) /\
   is_attr_gmor SIG Sd (FST L) (SND L) (FST G) (SND G) (FST m) (SND m)` by fs[fagt_8_6_def] >>
  rpt (qpat_x_assum `is_attr_gmor _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def])) >>
  qspecl_then [`SIG`,`SND D`,`SND G`,`SND f`] mp_tac fagt_8_11_c4 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `fi = alg_inv (SND D) (SND G) (SND f)` >>
  qabbrev_tac `iD = (\s x. if x IN (SND L).carrier s then fi s (SND m s x) else ARB)` >>
  `is_hom SIG (SND L) (SND D) iD` by
    (simp[Abbr `iD`] >> irule fagt_8_11_c1_aux_hom >> metis_tac[]) >>
  `INJ (FST f).fVD (FST D).VD (FST G).VD` by fs[BIJ_DEF] >>
  `IMAGE (FST m).fVD (FST L).VD SUBSET IMAGE (FST f).fVD (FST D).VD` by
    (`!v. v IN (FST L).VD ==> (FST m).fVD v IN (FST G).VD` by
       (qpat_assum `is_egmor (FST L) _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
        first_assum ACCEPT_TAC) >>
     `!y. y IN (FST G).VD ==> ?d. d IN (FST D).VD /\ (FST f).fVD d = y` by
       (qpat_x_assum `BIJ (FST f).fVD _ _` mp_tac >>
        REWRITE_TAC [BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
     REWRITE_TAC [SUBSET_DEF, IN_IMAGE] >> metis_tac[]) >>
  `wf_egraph (FST L) /\ wf_egraph (FST D) /\
   (FST L).VD = BIGUNION (IMAGE (SND L).carrier Sd) /\
   (FST D).VD = BIGUNION (IMAGE (SND D).carrier Sd)` by fs[fagt_8_4_def] >>
  qabbrev_tac `ie = fac_eg (FST L) (FST D) (FST f) (FST m)` >>
  `is_egmor (FST L) (FST D) ie /\
   (!x. x IN (FST L).VG ==> (FST f).fVG (ie.fVG x) = (FST m).fVG x) /\
   (!x. x IN (FST L).VD ==> ie.fVD x IN (FST D).VD /\
                       (FST f).fVD (ie.fVD x) = (FST m).fVD x) /\
   (!x. x IN (FST L).EG ==> (FST f).fEG (ie.fEG x) = (FST m).fEG x) /\
   (!x. x IN (FST L).ENA ==> (FST f).fENA (ie.fENA x) = (FST m).fENA x) /\
   (!x. x IN (FST L).EEA ==> (FST f).fEEA (ie.fEEA x) = (FST m).fEEA x)` by
    (qunabbrev_tac `ie` >> match_mp_tac fagt_9_13_c2_aux_5 >>
     qexists_tac `FST G` >> asm_rewrite_tac[]) >>
  `!s x. x IN (SND L).carrier s ==>
         iD s x IN (SND D).carrier s /\ SND f s (iD s x) = SND m s x` by
    (rpt gen_tac >> strip_tac >>
     `SND m s x IN (SND G).carrier s` by
       (qpat_x_assum `is_hom SIG (SND L) (SND G) _`
          (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >> metis_tac[]) >>
     `iD s x = fi s (SND m s x)` by simp[Abbr `iD`] >>
     qpat_x_assum `is_hom SIG (SND G) (SND D) fi`
       (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >> metis_tac[]) >>
  qexists_tac `(ie, iD)` >> conj_tac
  >- (irule fagt_8_12_aux_homI >> asm_simp_tac (srw_ss()) [] >>
      rpt strip_tac >>
      `x IN (FST L).VD /\ iD s x IN (FST D).VD` by
        (asm_rewrite_tac[] >> simp[IN_BIGUNION_IMAGE] >> metis_tac[]) >>
      `(FST f).fVD (iD s x) = (FST m).fVD x` by metis_tac[] >>
      qpat_x_assum `INJ (FST f).fVD _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >>
      metis_tac[])
  >> qspecl_then [`SIG`,`Sd`,`L`,`D`,`G`,`f`,`(ie,iD)`,`m`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >> asm_simp_tac (srw_ss()) []
QED

(* aux for 9.13-c2: m factors through f in M iff its graph images lie in those of f *)
Theorem fagt_9_13_c2_aux_8:
  !(SIG : ('o,'s) alg_sig) Sd (L : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) D G f m.
    is_M_attr_mor SIG Sd D G f /\ m IN (AGraphs SIG Sd).hom L G ==>
    ((?i. i IN (AGraphs SIG Sd).hom L D /\ (AGraphs SIG Sd).comp L D G f i = m) <=>
     IMAGE (FST m).fVG (FST L).VG SUBSET IMAGE (FST f).fVG (FST D).VG /\
     IMAGE (FST m).fEG (FST L).EG SUBSET IMAGE (FST f).fEG (FST D).EG /\
     IMAGE (FST m).fENA (FST L).ENA SUBSET IMAGE (FST f).fENA (FST D).ENA /\
     IMAGE (FST m).fEEA (FST L).EEA SUBSET IMAGE (FST f).fEEA (FST D).EEA)
Proof
  rpt gen_tac >> strip_tac >> reverse eq_tac
  >- (strip_tac >> irule fagt_9_13_c2_aux_7 >> asm_rewrite_tac[] >> metis_tac[])
  >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`L`,`G`,`m`] mp_tac fagt_8_12_aux_homarb >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`L`,`D`,`G`,`f`,`i`,`m`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (fn th => qpat_x_assum `_ = m` (strip_assume_tac o REWRITE_RULE [th])) >>
  `is_egmor (FST L) (FST D) (FST i)` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  REWRITE_TAC [SUBSET_DEF, IN_IMAGE] >> metis_tac[]
QED

(* aux for 9.13-c2: a factorisation in AGraphs through a typed f is one in AGraphs_ATG *)
Theorem fagt_9_13_c2_aux_9:
  !(SIG : ('o,'s) alg_sig) Sd (zc : 's -> 's) (TG : ('eea,'eg,'ena,'s,'vg) egraph) L tL D tD G tG f m.
    is_typed_attr_gmor SIG Sd zc TG D tD G tG f /\
    is_typed_attr_gmor SIG Sd zc TG L tL G tG m ==>
    ((?i. i IN (AGraphs_ATG SIG Sd zc TG).hom (L,tL) (D,tD) /\
          (AGraphs_ATG SIG Sd zc TG).comp (L,tL) (D,tD) (G,tG) ((D,tD),(f,(G,tG))) i =
            ((L,tL),(m,(G,tG)))) <=>
     (?i. i IN (AGraphs SIG Sd).hom L D /\ (AGraphs SIG Sd).comp L D G f i = m))
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def, fagt_8_10_typed_def] >> eq_tac >> strip_tac
  >- (qpat_x_assum `i IN _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom (ASSUME ``INJ (zc:'s->'s) (SIG:('o,'s) alg_sig).sorts UNIV``)]) >>
      BasicProvers.VAR_EQ_TAC >>
      qpat_x_assum `_ = ((L,tL),(m,(G,tG)))` mp_tac >>
      REWRITE_TAC [fagt_4_11_c8_aux_comp] >> simp[] >> strip_tac >>
      qexists_tac `m'` >> fs[fagt_8_7_mor_def])
  >> qexists_tac `((L,tL),(i,(D,tD)))` >>
  REWRITE_TAC [fagt_4_11_c8_aux_comp, MATCH_MP fagt_4_11_c8_aux_hom (ASSUME ``INJ (zc:'s->'s) (SIG:('o,'s) alg_sig).sorts UNIV``)] >> simp[] >>
  rpt (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def])) >>
  asm_rewrite_tac[fagt_8_7_mor_def] >>
  `tG IN (AGraphs SIG Sd).hom G (TG, final_alg_on zc SIG)` by fs[fagt_8_7_def] >>
  qpat_x_assum `_ = tL` (SUBST1_TAC o SYM) >>
  qpat_x_assum `_ = tD` (SUBST1_TAC o SYM) >>
  qpat_x_assum `_ = m` (SUBST1_TAC o SYM) >>
  irule fagt_8_11_c1_aux_comp_assoc >> asm_rewrite_tac[]
QED

(* aux for 9.13-c2: m1 factors through the context of a pushout along l in M iff
   it meets m(L) only inside m(l(K)) *)
Theorem fagt_9_13_c2_aux_10:
  !(SIG : ('o,'s) alg_sig) Sd (zc : 's -> 's) (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     Kc tK L tL D tD G tG l k f m A tA m1.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_M_typed_mor SIG Sd zc TG Kc tK L tL l /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) ((Kc,tK),(L,tL),(D,tD),(G,tG))
      (((Kc,tK),(l,(L,tL))), ((Kc,tK),(k,(D,tD))))
      (((D,tD),(f,(G,tG))), ((L,tL),(m,(G,tG)))) /\
    is_typed_attr_gmor SIG Sd zc TG A tA G tG m1 ==>
    ((?i. i IN (AGraphs_ATG SIG Sd zc TG).hom (A,tA) (D,tD) /\
          (AGraphs_ATG SIG Sd zc TG).comp (A,tA) (D,tD) (G,tG) ((D,tD),(f,(G,tG))) i =
            ((A,tA),(m1,(G,tG)))) <=>
     IMAGE (FST m1).fVG (FST A).VG INTER IMAGE (FST m).fVG (FST L).VG SUBSET
       IMAGE (FST m).fVG (IMAGE (FST l).fVG (FST Kc).VG) /\
     IMAGE (FST m1).fEG (FST A).EG INTER IMAGE (FST m).fEG (FST L).EG SUBSET
       IMAGE (FST m).fEG (IMAGE (FST l).fEG (FST Kc).EG) /\
     IMAGE (FST m1).fENA (FST A).ENA INTER IMAGE (FST m).fENA (FST L).ENA SUBSET
       IMAGE (FST m).fENA (IMAGE (FST l).fENA (FST Kc).ENA) /\
     IMAGE (FST m1).fEEA (FST A).EEA INTER IMAGE (FST m).fEEA (FST L).EEA SUBSET
       IMAGE (FST m).fEEA (IMAGE (FST l).fEEA (FST Kc).EEA))
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def, fagt_8_10_typed_def] >>
  `is_pushout (AGraphs SIG Sd) (Kc,L,D,G) (l,k) (f,m)` by
    (irule fagt_4_11_c10_aux_28 >> asm_rewrite_tac[] >> metis_tac[]) >>
  `is_M_attr_mor SIG Sd Kc L l` by fs[fagt_8_10_typed_def] >>
  `((D,tD),(f,(G,tG))) IN (AGraphs_ATG SIG Sd zc TG).hom (D,tD) (G,tG)` by
    (qpat_x_assum `is_pushout (AGraphs_ATG _ _ _ _) _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> first_assum ACCEPT_TAC) >>
  `is_typed_attr_gmor SIG Sd zc TG D tD G tG f` by
    (pop_assum mp_tac >> simp[MATCH_MP fagt_4_11_c8_aux_hom (ASSUME ``INJ (zc:'s->'s) (SIG:('o,'s) alg_sig).sorts UNIV``)]) >>
  qspecl_then [`SIG`,`Sd`,`Kc`,`L`,`D`,`G`,`l`,`k`,`f`,`m`] mp_tac fagt_9_13_c2_aux_6 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `m1 IN (AGraphs SIG Sd).hom A G` by fs[fagt_8_7_mor_def] >>
  `is_egmor (FST A) (FST G) (FST m1)` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `IMAGE (FST m1).fVG (FST A).VG SUBSET (FST G).VG /\
   IMAGE (FST m1).fEG (FST A).EG SUBSET (FST G).EG /\
   IMAGE (FST m1).fENA (FST A).ENA SUBSET (FST G).ENA /\
   IMAGE (FST m1).fEEA (FST A).EEA SUBSET (FST G).EEA` by
    (REWRITE_TAC [SUBSET_DEF, IN_IMAGE] >> metis_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`A`,`tA`,`D`,`tD`,`G`,`tG`,`f`,`m1`] mp_tac fagt_9_13_c2_aux_9 >>
  impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >>
  qspecl_then [`SIG`,`Sd`,`A`,`D`,`G`,`f`,`m1`] mp_tac fagt_9_13_c2_aux_8 >>
  impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >>
  metis_tac[fagt_9_13_c2_aux_2]
QED

(* aux for 9.13-c2: aux_10 for a pushout with arbitrary context object and target *)
Theorem fagt_9_13_c2_aux_11:
  !(SIG : ('o,'s) alg_sig) Sd (zc : 's -> 's) (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     Ad GK tK GL tL l G m D k f A tA m1.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GL,Ad) tL l /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GL,Ad),tL),D,G)
      ((((GK,Ad),tK),(l,((GL,Ad),tL))), k) (f, (((GL,Ad),tL),(m,G))) /\
    ((A,tA),(m1,G)) IN (AGraphs_ATG SIG Sd zc TG).hom (A,tA) G ==>
    ((?i. i IN (AGraphs_ATG SIG Sd zc TG).hom (A,tA) D /\
          (AGraphs_ATG SIG Sd zc TG).comp (A,tA) D G f i = ((A,tA),(m1,G))) <=>
     IMAGE (FST m1).fVG (FST A).VG INTER IMAGE (FST m).fVG GL.VG SUBSET
       IMAGE (FST m).fVG (IMAGE (FST l).fVG GK.VG) /\
     IMAGE (FST m1).fEG (FST A).EG INTER IMAGE (FST m).fEG GL.EG SUBSET
       IMAGE (FST m).fEG (IMAGE (FST l).fEG GK.EG) /\
     IMAGE (FST m1).fENA (FST A).ENA INTER IMAGE (FST m).fENA GL.ENA SUBSET
       IMAGE (FST m).fENA (IMAGE (FST l).fENA GK.ENA) /\
     IMAGE (FST m1).fEEA (FST A).EEA INTER IMAGE (FST m).fEEA GL.EEA SUBSET
       IMAGE (FST m).fEEA (IMAGE (FST l).fEEA GK.EEA))
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def, fagt_8_10_typed_def] >>
  `?G0 tG. G = (G0,tG)` by metis_tac[pairTheory.pair_CASES] >>
  `?D0 tD. D = (D0,tD)` by metis_tac[pairTheory.pair_CASES] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `k IN (AGraphs_ATG SIG Sd zc TG).hom ((GK,Ad),tK) (D0,tD) /\
   f IN (AGraphs_ATG SIG Sd zc TG).hom (D0,tD) (G0,tG)` by
    (qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> asm_rewrite_tac[]) >>
  qpat_x_assum `k IN _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom (ASSUME ``INJ (zc:'s->'s) (SIG:('o,'s) alg_sig).sorts UNIV``)]) >>
  qpat_x_assum `f IN _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom (ASSUME ``INJ (zc:'s->'s) (SIG:('o,'s) alg_sig).sorts UNIV``)]) >>
  qpat_x_assum `_ IN (AGraphs_ATG SIG Sd zc TG).hom (A,tA) _`
    (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom (ASSUME ``INJ (zc:'s->'s) (SIG:('o,'s) alg_sig).sorts UNIV``)]) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,Ad)`,`tK`,`(GL,Ad)`,`tL`,`D0`,`tD`,`G0`,`tG`,
               `l`,`m'`,`m''`,`m`,`A`,`tA`,`m1`] mp_tac fagt_9_13_c2_aux_10 >>
  impl_tac >- (asm_rewrite_tac[] >> fs[]) >>
  simp[]
QED

(* aux for 9.13-c2 *)
Theorem fagt_9_13_c2_aux_12:
  !(P1 : 'a -> bool) (P2 : 'b -> bool) Q1 Q2.
    (?i j. P1 i /\ P2 j /\ Q1 i /\ Q2 j) <=> (?i. P1 i /\ Q1 i) /\ (?j. P2 j /\ Q2 j)
Proof
  metis_tac[]
QED

(* Claim 9.13-c2 p191 l45 | deps: Def 9.12, Def 9.2, Def 8.10, Fact 9.9 | proof: own *)
Theorem fagt_9_13_c2:
  (!(SIG : ('o,'s) alg_sig) Sd (zc : 's -> 's) (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
     G m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 H2 n2 g2.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
       G m1 D1 k1 f1 H1 n1 g1 /\
     attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
       G m2 D2 k2 f2 H2 n2 g2 ==>
     (attr_par_indep SIG Sd zc TG
        (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
        (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
        G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,H2,n2,g2) <=>
      IMAGE (FST m1).fVG GL1.VG INTER IMAGE (FST m2).fVG GL2.VG SUBSET
        IMAGE (FST m1).fVG (IMAGE (FST l1).fVG GK1.VG) INTER
        IMAGE (FST m2).fVG (IMAGE (FST l2).fVG GK2.VG) /\
      IMAGE (FST m1).fEG GL1.EG INTER IMAGE (FST m2).fEG GL2.EG SUBSET
        IMAGE (FST m1).fEG (IMAGE (FST l1).fEG GK1.EG) INTER
        IMAGE (FST m2).fEG (IMAGE (FST l2).fEG GK2.EG) /\
      IMAGE (FST m1).fENA GL1.ENA INTER IMAGE (FST m2).fENA GL2.ENA SUBSET
        IMAGE (FST m1).fENA (IMAGE (FST l1).fENA GK1.ENA) INTER
        IMAGE (FST m2).fENA (IMAGE (FST l2).fENA GK2.ENA) /\
      IMAGE (FST m1).fEEA GL1.EEA INTER IMAGE (FST m2).fEEA GL2.EEA SUBSET
        IMAGE (FST m1).fEEA (IMAGE (FST l1).fEEA GK1.EEA) INTER
        IMAGE (FST m2).fEEA (IMAGE (FST l2).fEEA GK2.EEA))) /\
  (!(SIG : ('o,'s) alg_sig) Sd (zc : 's -> 's) (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
     G m1 D1 k1 f1 H n1 g1 m2 D2 k2 f2 G2 n2 g2.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
       G m1 D1 k1 f1 H n1 g1 /\
     attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
       H m2 D2 k2 f2 G2 n2 g2 ==>
     (attr_seq_indep SIG Sd zc TG
        (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
        (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
        G (m1,D1,k1,f1,H,n1,g1) (m2,D2,k2,f2,G2,n2,g2) <=>
      IMAGE (FST n1).fVG GR1.VG INTER IMAGE (FST m2).fVG GL2.VG SUBSET
        IMAGE (FST n1).fVG (IMAGE (FST r1).fVG GK1.VG) INTER
        IMAGE (FST m2).fVG (IMAGE (FST l2).fVG GK2.VG) /\
      IMAGE (FST n1).fEG GR1.EG INTER IMAGE (FST m2).fEG GL2.EG SUBSET
        IMAGE (FST n1).fEG (IMAGE (FST r1).fEG GK1.EG) INTER
        IMAGE (FST m2).fEG (IMAGE (FST l2).fEG GK2.EG) /\
      IMAGE (FST n1).fENA GR1.ENA INTER IMAGE (FST m2).fENA GL2.ENA SUBSET
        IMAGE (FST n1).fENA (IMAGE (FST r1).fENA GK1.ENA) INTER
        IMAGE (FST m2).fENA (IMAGE (FST l2).fENA GK2.ENA) /\
      IMAGE (FST n1).fEEA GR1.EEA INTER IMAGE (FST m2).fEEA GL2.EEA SUBSET
        IMAGE (FST n1).fEEA (IMAGE (FST r1).fEEA GK1.EEA) INTER
        IMAGE (FST m2).fEEA (IMAGE (FST l2).fEEA GK2.EEA)))
Proof
  conj_tac >> rpt gen_tac >> strip_tac
  >- (ASM_REWRITE_TAC [fagt_9_12_def] >>
      rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
             (strip_assume_tac o REWRITE_RULE [fagt_9_2_def, fagt_9_1_def])) >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Alg2`,`GK2`,`tK2`,`GL2`,`tL2`,`l2`,`G`,`m2`,`D2`,`k2`,`f2`,
                   `(GL1,Alg1)`,`tL1`,`m1`] mp_tac fagt_9_13_c2_aux_11 >>
      impl_tac >- asm_rewrite_tac[] >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Alg1`,`GK1`,`tK1`,`GL1`,`tL1`,`l1`,`G`,`m1`,`D1`,`k1`,`f1`,
                   `(GL2,Alg2)`,`tL2`,`m2`] mp_tac fagt_9_13_c2_aux_11 >>
      impl_tac >- asm_rewrite_tac[] >>
      REWRITE_TAC [pairTheory.FST, SUBSET_INTER] >>
      disch_then (assume_tac o CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV (REWR_CONV INTER_COMM)))) >>
      disch_then assume_tac >>
      CONV_TAC (LAND_CONV (HO_REWR_CONV fagt_9_13_c2_aux_12)) >>
      asm_rewrite_tac[] >> eq_tac >> strip_tac >> asm_rewrite_tac[])
  >> ASM_REWRITE_TAC [fagt_9_12_seq_def] >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_9_2_def, fagt_9_1_def])) >>
  `(((GR1,Alg1),tR1),(n1,H)) IN (AGraphs_ATG SIG Sd zc TG).hom ((GR1,Alg1),tR1) H` by
    (qpat_assum `is_pushout _ (_,((GR1,Alg1),tR1),_,_) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> asm_rewrite_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Alg2`,`GK2`,`tK2`,`GL2`,`tL2`,`l2`,`H`,`m2`,`D2`,`k2`,`f2`,
               `(GR1,Alg1)`,`tR1`,`n1`] mp_tac fagt_9_13_c2_aux_11 >>
  impl_tac >- asm_rewrite_tac[] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Alg1`,`GK1`,`tK1`,`GR1`,`tR1`,`r1`,`H`,`n1`,`D1`,`k1`,`g1`,
               `(GL2,Alg2)`,`tL2`,`m2`] mp_tac fagt_9_13_c2_aux_11 >>
  impl_tac >- asm_rewrite_tac[] >>
  REWRITE_TAC [pairTheory.FST, SUBSET_INTER] >>
  disch_then (assume_tac o CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV (REWR_CONV INTER_COMM)))) >>
  disch_then assume_tac >>
  CONV_TAC (LAND_CONV (HO_REWR_CONV fagt_9_13_c2_aux_12)) >>
  asm_rewrite_tac[] >> eq_tac >> strip_tac >> asm_rewrite_tac[]
QED
