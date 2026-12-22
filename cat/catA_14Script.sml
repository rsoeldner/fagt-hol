Theory catA_14

Ancestors catA_1 graph2_2 graph2_1 pred_set

(* aux for A.14 *)
Definition a14_cex_def:
  a14_cex =
    <| obj := {0; 1} ;
       hom := \a b. if a = 0 /\ b = 0 then {0}
                    else if a = 0 /\ b = 1 then {2}
                    else if a = 1 /\ b = 1 then {1; 3}
                    else {} ;
       id := \a. a ;
       comp := \a b c g f. if f = 0 \/ f = 1 then g
                           else if g = 0 \/ g = 1 then f
                           else if f = 2 then 2 else 3 |> : (num, num) cat
End

(* aux for A.14 *)
Theorem fagt_A_14_aux_1:
  is_category a14_cex
Proof
  simp_tac (srw_ss()) [fagt_2_10_def, a14_cex_def] >> rpt strip_tac >>
  gvs[] >> rpt (pop_assum mp_tac) >> rw[] >> gvs[]
QED

(* aux for A.14 *)
Theorem fagt_A_14_aux_2:
  ~epi a14_cex 0 1 2 /\
  epi (slice_cat a14_cex 1) (0,2) (1,1) ((0,2),(2,(1,1)))
Proof
  simp_tac (srw_ss()) [fagt_A_12_epi_def, fagt_A_5_def, a14_cex_def] >>
  conj_tac
  >- (qexists_tac `1` >> qexists_tac `1` >> qexists_tac `3` >> simp[]) >>
  rpt strip_tac >> gvs[] >> rpt (pop_assum mp_tac) >> rw[] >> gvs[]
QED

(* aux for A.14 *)
Theorem fagt_A_14_aux_3:
  ~mono (dual_cat a14_cex) 1 0 2 /\
  mono (coslice_cat (dual_cat a14_cex) 1) (1,1) (0,2) ((1,1),(2,(0,2)))
Proof
  simp_tac (srw_ss())
    [fagt_A_12_def, fagt_A_7_def, fagt_A_8_def, a14_cex_def] >>
  conj_tac
  >- (qexists_tac `1` >> qexists_tac `1` >> qexists_tac `3` >> simp[]) >>
  rpt strip_tac >> gvs[] >> rpt (pop_assum mp_tac) >> rw[] >> gvs[]
QED

(* aux for A.14 *)
Theorem fagt_A_14_aux_4:
  !(C : ('o1, 'm1) cat) (D : ('o2, 'm2) cat) A1 A2 B1 B2 f1 f2.
    is_category C /\ is_category D ==>
    (mono (prod_cat C D) (A1, A2) (B1, B2) (f1, f2) <=>
       mono C A1 B1 f1 /\ mono D A2 B2 f2)
Proof
  rpt gen_tac >> strip_tac >>
  simp[fagt_A_12_def, fagt_A_4_def, pairTheory.FORALL_PROD] >>
  eq_tac >> rpt strip_tac >> gvs[]
  >- (first_x_assum (qspecl_then
        [`A`, `A2`, `f`, `D.id A2`, `g`, `D.id A2`] mp_tac) >>
      gvs[fagt_2_10_def])
  >- (first_x_assum (qspecl_then
        [`A1`, `A`, `C.id A1`, `f`, `C.id A1`, `g`] mp_tac) >>
      gvs[fagt_2_10_def])
  >- metis_tac[]
  >- metis_tac[]
QED

(* aux for A.14 *)
Theorem fagt_A_14_aux_5:
  !(C : ('o1, 'm1) cat) (D : ('o2, 'm2) cat) A1 A2 B1 B2 f1 f2.
    is_category C /\ is_category D ==>
    (epi (prod_cat C D) (A1, A2) (B1, B2) (f1, f2) <=>
       epi C A1 B1 f1 /\ epi D A2 B2 f2)
Proof
  rpt gen_tac >> strip_tac >>
  simp[fagt_A_12_epi_def, fagt_A_4_def, pairTheory.FORALL_PROD] >>
  eq_tac >> rpt strip_tac >> gvs[]
  >- (first_x_assum (qspecl_then
        [`Cc`, `B2`, `f`, `D.id B2`, `g`, `D.id B2`] mp_tac) >>
      gvs[fagt_2_10_def])
  >- (first_x_assum (qspecl_then
        [`B1`, `Cc`, `C.id B1`, `f`, `C.id B1`, `g`] mp_tac) >>
      gvs[fagt_2_10_def])
  >- metis_tac[]
  >- metis_tac[]
QED

(* aux for A.14 *)
Theorem fagt_A_14_aux_6:
  !(C : ('o, 'm) cat) X P Q M.
    is_category C /\ X IN C.obj /\ M IN (slice_cat C X).hom P Q ==>
    (mono (slice_cat C X) P Q M <=> mono C (FST P) (FST Q) (FST (SND M))) /\
    (epi C (FST P) (FST Q) (FST (SND M)) ==> epi (slice_cat C X) P Q M)
Proof
  rpt gen_tac >> PairCases_on `P` >> PairCases_on `Q` >>
  simp[fagt_A_5_def] >> strip_tac >> gvs[] >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  conj_tac
  >- (simp[fagt_A_12_def, pairTheory.FORALL_PROD] >> eq_tac >>
      rpt strip_tac
      >- (first_x_assum irule >> simp[] >>
          `C.comp A P0 X (C.comp P0 Q0 X Q1 m) f =
             C.comp A Q0 X Q1 (C.comp A P0 Q0 m f) /\
           C.comp A P0 X (C.comp P0 Q0 X Q1 m) g =
             C.comp A Q0 X Q1 (C.comp A P0 Q0 m g)` by metis_tac[] >>
          simp[] >> metis_tac[]) >>
      metis_tac[]) >>
  strip_tac >> qpat_x_assum `epi C _ _ _` mp_tac >>
  rewrite_tac[fagt_A_12_epi_def] >> strip_tac >>
  rewrite_tac[fagt_A_12_epi_def, fagt_A_5_def] >>
  simp_tac (srw_ss()) [pairTheory.FORALL_PROD] >> rpt strip_tac >>
  gvs[] >> metis_tac[]
QED

(* aux for A.14 *)
Theorem fagt_A_14_aux_8:
  !(C : ('o, 'm) cat) X.
    (!P. P IN (coslice_cat C X).obj <=>
         FST P IN C.obj /\ SND P IN C.hom X (FST P)) /\
    (!P Q M. M IN (coslice_cat C X).hom P Q <=>
       ?m. M = (P, (m, Q)) /\
           FST P IN C.obj /\ SND P IN C.hom X (FST P) /\
           FST Q IN C.obj /\ SND Q IN C.hom X (FST Q) /\
           m IN C.hom (FST P) (FST Q) /\
           C.comp X (FST P) (FST Q) m (SND P) = SND Q) /\
    (!P Q R N M. (coslice_cat C X).comp P Q R N M =
       (P, (C.comp (FST P) (FST Q) (FST R) (FST (SND N)) (FST (SND M)), R)))
Proof
  rw[fagt_A_7_def]
QED

(* aux for A.14 *)
Theorem fagt_A_14_aux_7:
  !(C : ('o, 'm) cat) X P Q M.
    is_category C /\ X IN C.obj /\ M IN (coslice_cat C X).hom P Q ==>
    (epi (coslice_cat C X) P Q M <=> epi C (FST P) (FST Q) (FST (SND M))) /\
    (mono C (FST P) (FST Q) (FST (SND M)) ==> mono (coslice_cat C X) P Q M)
Proof
  rpt gen_tac >> PairCases_on `P` >> PairCases_on `Q` >>
  PURE_REWRITE_TAC[fagt_A_14_aux_8, pairTheory.FST, pairTheory.SND] >>
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  PURE_REWRITE_TAC[pairTheory.FST, pairTheory.SND] >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  PURE_REWRITE_TAC[fagt_A_12_epi_def, fagt_A_12_def, fagt_A_14_aux_8,
    pairTheory.FORALL_PROD, pairTheory.FST, pairTheory.SND,
    pairTheory.PAIR_EQ] >>
  asm_rewrite_tac[] >>
  conj_tac >| [eq_tac, all_tac] >> rpt strip_tac >>
  TRY (qexists_tac `m` >> asm_rewrite_tac[] >> NO_TAC) >>
  TRY (qpat_x_assum `f = _` SUBST_ALL_TAC >>
       qpat_x_assum `g = _` SUBST_ALL_TAC >>
       PURE_REWRITE_TAC[pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ] >>
       FULL_SIMP_TAC bool_ss [pairTheory.FST, pairTheory.SND] >> NO_TAC) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  FIRST [
    (PURE_REWRITE_TAC[pairTheory.PAIR_EQ] >>
     FULL_SIMP_TAC bool_ss [pairTheory.FST, pairTheory.SND] >>
     first_x_assum irule >> qexists_tac `FST Cc` >> asm_rewrite_tac[] >>
     NO_TAC),
    (PURE_REWRITE_TAC[pairTheory.PAIR_EQ] >>
     FULL_SIMP_TAC bool_ss [pairTheory.FST, pairTheory.SND] >>
     first_x_assum irule >> qexists_tac `FST A` >> asm_rewrite_tac[] >>
     NO_TAC),
    (`C.comp X Q0 Cc f (C.comp X P0 Q0 m P1) =
        C.comp X P0 Cc (C.comp P0 Q0 Cc f m) P1 /\
      C.comp X Q0 Cc g (C.comp X P0 Q0 m P1) =
        C.comp X P0 Cc (C.comp P0 Q0 Cc g m) P1` by metis_tac[] >>
     first_x_assum (qspecl_then
       [`(Cc, C.comp X Q0 Cc f (C.comp X P0 Q0 m P1))`,
        `((Q0,C.comp X P0 Q0 m P1),f,
          (Cc, C.comp X Q0 Cc f (C.comp X P0 Q0 m P1)))`,
        `((Q0,C.comp X P0 Q0 m P1),g,
          (Cc, C.comp X Q0 Cc f (C.comp X P0 Q0 m P1)))`] mp_tac) >>
     PURE_REWRITE_TAC[pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ] >>
     impl_tac
     >- (rpt conj_tac >>
         TRY (qexists_tac `f` >> asm_rewrite_tac[] >> NO_TAC) >>
         TRY (qexists_tac `g` >> asm_rewrite_tac[] >> NO_TAC) >>
         metis_tac[]) >>
     simp_tac bool_ss [])]
QED

(* Fact A.14 p333 l12 | deps: Def A.12, Fact 2.15, Def 2.13, Ex A.3, Def A.4, Def A.5, Ex A.6, Def A.7 | proof: book *)
Theorem fagt_A_14:
  (* Sets *)
  (!(A : 'a set) (B : 'a set) (f : 'a -> 'a).
     mono Sets A B f <=> f IN Sets.hom A B /\ INJ f A B) /\
  ((?x y : 'a. x <> y) ==>
   !(A : 'a set) (B : 'a set) (f : 'a -> 'a).
     epi Sets A B f <=> f IN Sets.hom A B /\ SURJ f A B) /\
  (* Graphs and GraphsTG *)
  (!(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ wf_graph G2 ==>
     (mono Graphs G1 G2 f <=> gmor_inj G1 G2 f)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ wf_graph G2 ==>
     (epi Graphs G1 G2 f <=> gmor_surj G1 G2 f)) /\
  (!TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\
     wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
     (mono (GraphsTG TG) (G1, type1) (G2, type2) f <=>
        is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_inj G1 G2 f)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\
     wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
     (epi (GraphsTG TG) (G1, type1) (G2, type2) f <=>
        is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_surj G1 G2 f)) /\
  (* product categories *)
  (!(C : ('o1, 'm1) cat) (D : ('o2, 'm2) cat) A1 A2 B1 B2 f1 f2.
     is_category C /\ is_category D ==>
     (mono (prod_cat C D) (A1, A2) (B1, B2) (f1, f2) <=>
        mono C A1 B1 f1 /\ mono D A2 B2 f2) /\
     (epi (prod_cat C D) (A1, A2) (B1, B2) (f1, f2) <=>
        epi C A1 B1 f1 /\ epi D A2 B2 f2)) /\
  (* slice categories *)
  (!(C : ('o, 'm) cat) X P Q M.
     is_category C /\ X IN C.obj /\ M IN (slice_cat C X).hom P Q ==>
     (mono (slice_cat C X) P Q M <=> mono C (FST P) (FST Q) (FST (SND M))) /\
     (epi C (FST P) (FST Q) (FST (SND M)) ==> epi (slice_cat C X) P Q M)) /\
  (?(C : (num, num) cat) X P Q M.
     is_category C /\ X IN C.obj /\ M IN (slice_cat C X).hom P Q /\
     epi (slice_cat C X) P Q M /\ ~epi C (FST P) (FST Q) (FST (SND M))) /\
  (* coslice categories *)
  (!(C : ('o, 'm) cat) X P Q M.
     is_category C /\ X IN C.obj /\ M IN (coslice_cat C X).hom P Q ==>
     (epi (coslice_cat C X) P Q M <=> epi C (FST P) (FST Q) (FST (SND M))) /\
     (mono C (FST P) (FST Q) (FST (SND M)) ==> mono (coslice_cat C X) P Q M)) /\
  (?(C : (num, num) cat) X P Q M.
     is_category C /\ X IN C.obj /\ M IN (coslice_cat C X).hom P Q /\
     mono (coslice_cat C X) P Q M /\ ~mono C (FST P) (FST Q) (FST (SND M)))
Proof
  (* 1 *)
  rpt conj_tac
  >- metis_tac[fagt_2_15]
  >- metis_tac[fagt_2_15]
  >- metis_tac[fagt_2_15]
  >- metis_tac[fagt_2_15]
  >- metis_tac[fagt_2_15]
  >- metis_tac[fagt_2_15]
  (* 3 *)
  >- metis_tac[fagt_A_14_aux_4, fagt_A_14_aux_5]
  (* 4 *)
  >- metis_tac[fagt_A_14_aux_6]
  >- (qexistsl_tac [`a14_cex`, `1`, `(0,2)`, `(1,1)`,
                    `((0,2),(2,(1,1)))`] >>
      simp[fagt_A_14_aux_1, fagt_A_14_aux_2] >>
      simp[fagt_A_5_def, a14_cex_def])
  (* 5 *)
  >- metis_tac[fagt_A_14_aux_7]
  >- (qexistsl_tac [`dual_cat a14_cex`, `1`, `(1,1)`, `(0,2)`,
                    `((1,1),(2,(0,2)))`] >>
      simp[fagt_A_14_aux_1, fagt_A_14_aux_3, fagt_A_8_u1_aux_2] >>
      simp[fagt_A_7_def, fagt_A_8_def, a14_cex_def])
QED
