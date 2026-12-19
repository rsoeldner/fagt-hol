Theory catA_1b

Ancestors graph2_2 graph2_2b catA_1 graph2_1 algB_1 list

(* Def A.22 p336 l40 | deps: Def A.1 | proof: book *)
Theorem fagt_A_22_def:
  is_pullback C (A, B, Cc, D) (f, g) (f', g') <=>
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom Cc D /\ g IN C.hom B D /\
    f' IN C.hom A B /\ g' IN C.hom A Cc /\
    C.comp A B D g f' = C.comp A Cc D f g' /\
    (!X h k.
       X IN C.obj /\
       h IN C.hom X B /\ k IN C.hom X Cc /\
       C.comp X Cc D f k = C.comp X B D g h ==>
       ?!x. x IN C.hom X A /\
            C.comp X A B f' x = h /\
            C.comp X A Cc g' x = k)
Proof
  rw[fagt_2_22_def]
QED

(* Claim A.3-c1 p330 l4 | deps: Def A.1 | proof: book *)
Theorem fagt_A_3_c1:
  is_category Sets
Proof
rw[fagt_A_1_def, Sets_def] >> rw[FUN_EQ_THM] >> rw[]
QED

(* Def A.17 p334 l30 | deps: Def A.1 | proof: book *)
Theorem fagt_A_17_def:
  is_pushout C (A, B, Cc, D) (f, g) (f', g') <=>
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom A Cc /\
    f' IN C.hom Cc D /\ g' IN C.hom B D /\
    C.comp A Cc D f' g = C.comp A B D g' f /\
    (!X h k.
       X IN C.obj /\
       h IN C.hom B X /\ k IN C.hom Cc X /\
       C.comp A Cc X k g = C.comp A B X h f ==>
       ?!x. x IN C.hom D X /\
            C.comp B D X x g' = h /\
            C.comp Cc D X x f' = k)
Proof
  rw[fagt_2_16_def]
QED

(* Claim A.3-c4 p330 l18 | deps: Def 2.1, Def 2.4, Fact 2.5, Def A.1 | proof: own *)
Theorem fagt_A_3_c4:
  is_category Graphs /\
  (!G. G IN Graphs.obj <=> wf_graph G) /\
  (!G H f. f IN Graphs.hom G H <=> is_gmor G H f) /\
  (!G H K g f. Graphs.comp G H K g f = gmor_comp G g f) /\
  (!G. Graphs.id G = gmor_id G)
Proof
  rw[fagt_2_12_c2, Graphs_def]
QED

(* Claim A.3-c5 p330 l21 | deps: Def 2.6, Def A.1, Ex A.3, Ex A.6 | proof: own *)
Theorem fagt_A_3_c5:
  !TG. is_category (GraphsTG TG)
Proof
  ACCEPT_TAC fagt_2_12_c3
QED

(* aux for A.11-c1 *)
Theorem fagt_A_11_c1_aux_1:
  !(G1 : ('v,'e) graph) (G2 : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor).
    gmor_iso G1 G2 f <=>
    is_gmor G1 G2 f /\
    BIJ f.fV G1.V G2.V /\
    BIJ f.fE G1.E G2.E
Proof
  rw[fagt_2_4_iso_def, fagt_2_4_inj_def, fagt_2_4_surj_def,
     pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF, pred_setTheory.SURJ_DEF,
     fagt_2_4_def] >> metis_tac[]
QED

(* aux for A.11-c1 *)
Theorem fagt_A_11_c1_aux_2:
  !SIG A B H.
    wf_sig SIG /\
    iso (fagt_2_12_c4_Alg SIG) A B H ==>
    !s. s IN SIG.sorts ==>
      BIJ (H.hfun s) (A.carrier s) (B.carrier s)
Proof
  rpt strip_tac >>
  qpat_x_assum `iso (fagt_2_12_c4_Alg SIG) A B H`
    (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  `is_hom_2 SIG A B H` by fs[fagt_2_12_c4_Alg_def] >>
  `is_hom_2 SIG B A j` by fs[fagt_2_12_c4_Alg_def] >>
  `!s0 x. s0 IN SIG.sorts /\ x IN B.carrier s0 ==>
       H.hfun s0 (j.hfun s0 x) = x` by
    (rpt strip_tac >>
     qpat_x_assum `(fagt_2_12_c4_Alg SIG).comp B A B H j = _`
       (fn th => assume_tac (REWRITE_RULE [fagt_2_12_c4_Alg_def,
          fagt_2_12_c4_aux_5, FUN_EQ_THM] th)) >>
     qpat_x_assum `∀x x'. _` (qspecl_then [`s0`,`x`] mp_tac) >>
     asm_simp_tac (srw_ss()) []) >>
  `!s0 y. s0 IN SIG.sorts /\ y IN A.carrier s0 ==>
       j.hfun s0 (H.hfun s0 y) = y` by
    (rpt strip_tac >>
     qpat_x_assum `(fagt_2_12_c4_Alg SIG).comp A B A j H = _`
       (fn th => assume_tac (REWRITE_RULE [fagt_2_12_c4_Alg_def,
          fagt_2_12_c4_aux_5, FUN_EQ_THM] th)) >>
     qpat_x_assum `∀x x'. _` (qspecl_then [`s0`,`y`] mp_tac) >>
     asm_simp_tac (srw_ss()) []) >>
  qpat_x_assum `is_hom_2 SIG A B H`
    (strip_assume_tac o REWRITE_RULE [fagt_2_12_c4_is_hom_def]) >>
  qpat_x_assum `is_hom_2 SIG B A j`
    (strip_assume_tac o REWRITE_RULE [fagt_2_12_c4_is_hom_def]) >>
  rpt strip_tac >>
  rw[pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF,
     pred_setTheory.SURJ_DEF] >> metis_tac[]
QED

(* aux for A.11-c1 *)
Theorem fagt_A_11_c1_aux_3:
  !SIG A B H J w s op args.
    wf_sig SIG /\ wf_alg_2 SIG A /\ wf_alg_2 SIG B /\
    is_hom_2 SIG A B H /\
    (!s x. s IN SIG.sorts /\ x IN B.carrier s ==>
           J.hfun s x IN A.carrier s /\ H.hfun s (J.hfun s x) = x) /\
    (!s y. s IN SIG.sorts /\ y IN A.carrier s ==>
           J.hfun s (H.hfun s y) = y) /\
    op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN B.carrier (EL i w)) ==>
    J.hfun s (B.opfun op args) = A.opfun op (fagt_2_12_c4_map J w args)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_hom_2 SIG A B H`
    (strip_assume_tac o REWRITE_RULE [fagt_2_12_c4_is_hom_def]) >>
  `!i. i < LENGTH w ==> EL i w IN SIG.sorts` by
    (rpt strip_tac >> metis_tac[fagt_2_12_c4_aux_6]) >>
  `LENGTH (fagt_2_12_c4_map J w args) = LENGTH w` by
    metis_tac[fagt_2_12_c4_aux_3] >>
  `!i. i < LENGTH w ==>
      EL i (fagt_2_12_c4_map J w args) = J.hfun (EL i w) (EL i args)` by
    (rpt strip_tac >> metis_tac[fagt_2_12_c4_aux_3]) >>
  `!i. i < LENGTH w ==>
      EL i (fagt_2_12_c4_map J w args) IN A.carrier (EL i w)` by
    (rpt strip_tac >>
     `EL i w IN SIG.sorts` by metis_tac[fagt_2_12_c4_aux_6] >>
     `EL i args IN B.carrier (EL i w)` by metis_tac[] >>
     `EL i (fagt_2_12_c4_map J w args) = J.hfun (EL i w) (EL i args)`
       by metis_tac[] >>
     metis_tac[]) >>
  `A.opfun op (fagt_2_12_c4_map J w args) IN A.carrier s` by
    metis_tac[fagt_2_12_c4_aux_7] >>
  `fagt_2_12_c4_map H w (fagt_2_12_c4_map J w args) = args` by
    (asm_simp_tac (srw_ss()) [listTheory.LIST_EQ_REWRITE,
        fagt_2_12_c4_map_def, listTheory.LENGTH_MAP2,
        listTheory.EL_MAP2] >>
     rpt strip_tac >> metis_tac[]) >>
  `s IN SIG.sorts` by metis_tac[fagt_2_12_c4_aux_1] >>
  `H.hfun s (A.opfun op (fagt_2_12_c4_map J w args)) = B.opfun op args` by
    (qpat_x_assum `∀w s op args. _ ==> H.hfun s (A.opfun op args) = _`
       (qspecl_then [`w`,`s`,`op`,`fagt_2_12_c4_map J w args`] mp_tac) >>
     impl_tac >- fs[] >>
     strip_tac >> fs[]) >>
  `J.hfun s (H.hfun s (A.opfun op (fagt_2_12_c4_map J w args))) =
   A.opfun op (fagt_2_12_c4_map J w args)` by
    (qpat_x_assum `∀s y. s IN SIG.sorts /\ y IN A.carrier s ==> J.hfun s (H.hfun s y) = y`
       (qspecl_then [`s`,`A.opfun op (fagt_2_12_c4_map J w args)`] mp_tac) >>
     impl_tac >- fs[] >>
     strip_tac >> fs[]) >>
  qpat_x_assum `H.hfun s (A.opfun op (fagt_2_12_c4_map J w args)) = B.opfun op args`
    (fn h2 =>
  qpat_x_assum `J.hfun s (H.hfun s (A.opfun op (fagt_2_12_c4_map J w args))) = _`
    (fn h1 => ACCEPT_TAC (REWRITE_RULE [h2] h1)))
QED

(* aux for A.11-c1 *)
Theorem fagt_A_11_c1_aux_4:
  !SIG A B H.
    wf_sig SIG /\ wf_alg_2 SIG A /\ wf_alg_2 SIG B /\
    is_hom_2 SIG A B H /\
    (!s. s IN SIG.sorts ==>
      BIJ (H.hfun s) (A.carrier s) (B.carrier s)) ==>
    ?J. is_hom_2 SIG B A J /\
        (fagt_2_12_c4_Alg SIG).comp B A B H J = (fagt_2_12_c4_Alg SIG).id B /\
        (fagt_2_12_c4_Alg SIG).comp A B A J H = (fagt_2_12_c4_Alg SIG).id A
Proof
  rpt strip_tac >>
  qabbrev_tac `J = <| hfun := \s x.
      if s IN SIG.sorts /\ x IN B.carrier s
      then @y. y IN A.carrier s /\ H.hfun s y = x else ARB |> ` >>
  qexists_tac `J` >>
  `!s0 x. s0 IN SIG.sorts /\ x IN B.carrier s0 ==>
      J.hfun s0 x IN A.carrier s0` by
    (rpt strip_tac >>
     `BIJ (H.hfun s0) (A.carrier s0) (B.carrier s0)` by metis_tac[] >>
     `?y. y IN A.carrier s0 /\ H.hfun s0 y = x` by
       (fs[pred_setTheory.BIJ_DEF, pred_setTheory.SURJ_DEF] >> metis_tac[]) >>
     rw[Abbr `J`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  `!s0 x. s0 IN SIG.sorts /\ x IN B.carrier s0 ==>
      H.hfun s0 (J.hfun s0 x) = x` by
    (rpt strip_tac >>
     `BIJ (H.hfun s0) (A.carrier s0) (B.carrier s0)` by metis_tac[] >>
     `?y. y IN A.carrier s0 /\ H.hfun s0 y = x` by
       (fs[pred_setTheory.BIJ_DEF, pred_setTheory.SURJ_DEF] >> metis_tac[]) >>
     rw[Abbr `J`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  `!s0 y. s0 IN SIG.sorts /\ y IN A.carrier s0 ==>
      J.hfun s0 (H.hfun s0 y) = y` by
    (rpt strip_tac >>
     `BIJ (H.hfun s0) (A.carrier s0) (B.carrier s0)` by metis_tac[] >>
     `H.hfun s0 y IN B.carrier s0` by
       (fs[pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF] >> metis_tac[]) >>
     rw[Abbr `J`] >> SELECT_ELIM_TAC >>
     fs[pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF] >> metis_tac[]) >>
  conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_12_c4_is_hom_def] >> rpt conj_tac
      >- metis_tac[]
      >- metis_tac[]
      >- (rpt strip_tac >> metis_tac[])
      >- (rpt strip_tac >> Cases_on `s IN SIG.sorts` >>
          Cases_on `x IN B.carrier s` >> simp[Abbr `J`] >> metis_tac[])
      >- (rpt strip_tac >>
          qspecl_then [`SIG`,`A`,`B`,`H`,`J`,`w`,`s`,`op`,`args`]
            mp_tac fagt_A_11_c1_aux_3 >>
          impl_tac >- metis_tac[] >> metis_tac[]))
  >- (conj_tac
      >- (simp[fagt_2_12_c4_Alg_def, fagt_2_12_c4_aux_5, FUN_EQ_THM] >>
          rpt strip_tac >>
          Cases_on `s IN SIG.sorts /\ x IN B.carrier s` >>
          simp[] >> metis_tac[])
      >- (simp[fagt_2_12_c4_Alg_def, fagt_2_12_c4_aux_5, FUN_EQ_THM] >>
          rpt strip_tac >>
          Cases_on `s IN SIG.sorts /\ x IN A.carrier s` >>
          simp[] >> metis_tac[]))
QED

(* Claim A.11-c1 p332 l38 | deps: Def A.9, Ex A.3, Fact 2.15 | proof: book *)
Theorem fagt_A_11_c1:
  (!(A : 'a set) (B : 'a set) (f : 'a -> 'a).
     iso Sets A B f <=> f IN Sets.hom A B /\ BIJ f A B) /\
  (!(G1 : ('v,'e) graph) (G2 : ('v,'e) graph) (f : ('v,'v,'e,'e) gmor).
     wf_graph G1 /\ wf_graph G2 /\ is_gmor G1 G2 f ==>
     (iso Graphs G1 G2 f <=>
      BIJ f.fV G1.V G2.V /\
      BIJ f.fE G1.E G2.E)) /\
  (!(TG : ('v,'e) graph) (G1 : ('v,'e) graph) (G2 : ('v,'e) graph)
    (type1 : ('v,'v,'e,'e) gmor) (type2 : ('v,'v,'e,'e) gmor)
    (f : ('v,'v,'e,'e) gmor).
     wf_graph G1 /\ wf_graph G2 /\
     is_typed_graph TG G1 type1 /\ is_typed_graph TG G2 type2 /\
     is_typed_gmor TG G1 type1 G2 type2 f ==>
     (iso (GraphsTG TG) (G1,type1) (G2,type2) f <=>
      BIJ f.fV G1.V G2.V /\
      BIJ f.fE G1.E G2.E)) /\
  (!SIG A B H.
     wf_sig SIG /\ wf_alg_2 SIG A /\ wf_alg_2 SIG B /\
     is_hom_2 SIG A B H ==>
     (iso (fagt_2_12_c4_Alg SIG) A B H <=>
      !s. s IN SIG.sorts ==>
        BIJ (H.hfun s) (A.carrier s) (B.carrier s)))
Proof
  rpt conj_tac
  >- ACCEPT_TAC fagt_2_15_aux_3
  >- (rpt strip_tac >> metis_tac[fagt_2_15_aux_18, fagt_A_11_c1_aux_1])
  >- (rpt strip_tac >>
      `is_gmor G1 G2 f` by fs[fagt_2_6_mor_def] >>
      metis_tac[fagt_2_15_aux_21, fagt_A_11_c1_aux_1])
  >- (rpt strip_tac >> eq_tac
      >- (strip_tac >> metis_tac[fagt_A_11_c1_aux_2])
      >- (strip_tac >>
          `?J. is_hom_2 SIG B A J /\
               (fagt_2_12_c4_Alg SIG).comp B A B H J = (fagt_2_12_c4_Alg SIG).id B /\
               (fagt_2_12_c4_Alg SIG).comp A B A J H = (fagt_2_12_c4_Alg SIG).id A` by
            metis_tac[fagt_A_11_c1_aux_4] >>
          pop_assum strip_assume_tac >>
          `A IN (fagt_2_12_c4_Alg SIG).obj` by fs[fagt_2_12_c4_Alg_def] >>
          `B IN (fagt_2_12_c4_Alg SIG).obj` by fs[fagt_2_12_c4_Alg_def] >>
          `H IN (fagt_2_12_c4_Alg SIG).hom A B` by fs[fagt_2_12_c4_Alg_def] >>
          `J IN (fagt_2_12_c4_Alg SIG).hom B A` by fs[fagt_2_12_c4_Alg_def] >>
          `?j. j IN (fagt_2_12_c4_Alg SIG).hom B A /\
               (fagt_2_12_c4_Alg SIG).comp B A B H j = (fagt_2_12_c4_Alg SIG).id B /\
               (fagt_2_12_c4_Alg SIG).comp A B A j H = (fagt_2_12_c4_Alg SIG).id A`
            by (qexists_tac `J` >> fs[]) >>
          fs[fagt_A_9_def] >> metis_tac[]))
QED

(* Claim A.18-c1 p334 l46 | deps: Def A.17, Def A.9, Fact 2.20 | proof: book *)
Theorem fagt_A_18_c1:
  (!C A B Cc D X f g f' g' k h.
     is_category C /\
     is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
     is_pushout C (A,B,Cc,X) (f,g) (k,h) ==>
     ?!x. x IN C.hom D X /\
          C.comp B D X x g' = h /\
          C.comp Cc D X x f' = k /\
          iso C D X x) /\
  (!C A B Cc D X f g f' g' x.
     is_category C /\
     is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
     iso C D X x ==>
     is_pushout C (A,B,Cc,X) (f,g)
       (C.comp Cc D X x f', C.comp B D X x g'))
Proof
  rpt conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`C`,`A`,`B`,`Cc`,`D`,`X`,`f`,`g`,`f'`,`g'`,`k`,`h`]
        mp_tac fagt_2_20_aux_3 >>
      impl_tac >- fs[] >>
      strip_tac >>
      pop_assum strip_assume_tac >>
      qpat_assum `iso C D X d`
        (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
      simp_tac bool_ss [EXISTS_UNIQUE_THM] >>
      conj_tac
      >- (qexists_tac `d` >> metis_tac[])
      >- (rpt strip_tac >> metis_tac[fagt_2_20_aux_1]))
  >- (rpt strip_tac >>
      qpat_assum `is_category C`
        (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
      qpat_assum `iso C D X x`
        (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
      qpat_assum `is_pushout C (A,B,Cc,D) (f,g) (f',g')`
        (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
      rewrite_tac[fagt_2_16_def] >>
      rpt conj_tac
      >- fs[]
      >- fs[]
      >- fs[]
      >- fs[]
      >- fs[]
      >- fs[]
      >- metis_tac[]
      >- metis_tac[]
      >- metis_tac[]
      >- (rpt strip_tac >>
          `?z0. z0 IN C.hom D X' /\ C.comp B D X' z0 g' = h /\
                 C.comp Cc D X' z0 f' = k` by
            (qspecl_then [`C`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`,`X'`,`h`,`k`]
               mp_tac fagt_2_20_aux_2 >>
             impl_tac >- fs[] >>
             strip_tac >> qexists_tac `x'` >> metis_tac[]) >>
          pop_assum strip_assume_tac >>
          simp_tac bool_ss [EXISTS_UNIQUE_THM] >>
          conj_tac
          >- (qexists_tac `C.comp X D X' z0 j` >>
              `C.comp X D X' z0 j IN C.hom X X'` by metis_tac[] >>
              `C.comp B X X' (C.comp X D X' z0 j) (C.comp B D X x g') = h` by metis_tac[] >>
              `C.comp Cc X X' (C.comp X D X' z0 j) (C.comp Cc D X x f') = k` by metis_tac[] >>
              fs[])
          >- (rpt strip_tac >>
              `C.comp D X X' x' x IN C.hom D X' /\
               C.comp Cc D X' (C.comp D X X' x' x) f' = k /\
               C.comp B D X' (C.comp D X X' x' x) g' = h` by metis_tac[] >>
              `C.comp D X X' x'' x IN C.hom D X' /\
               C.comp Cc D X' (C.comp D X X' x'' x) f' = k /\
               C.comp B D X' (C.comp D X X' x'' x) g' = h` by metis_tac[] >>
              `C.comp D X X' x' x = z0` by metis_tac[fagt_2_20_aux_1] >>
              `C.comp D X X' x'' x = z0` by metis_tac[fagt_2_20_aux_1] >>
              metis_tac[])))
QED

(* Def A.20 p336 l10 | deps: Def A.17 | proof: book *)
Definition fagt_A_20_def:
  is_pushout_complement C A B Cc D f n m g <=>
    is_pushout C (A,B,Cc,D) (f,m) (g,n)
End

(* Lem A.21 p336 l23 | deps: Def A.17, Fact 2.20, Def 2.16 | proof: elsewhere *)
Theorem fagt_A_21:
  (!C A B Cc D E F f g f' g' e e' e''.
     is_category C /\
     is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
     is_pushout C (B,E,D,F) (e,g') (e',e'') ==>
     is_pushout C (A,E,Cc,F)
       (C.comp A B E e f, g)
       (C.comp Cc D F e' f', e'')) /\
  (!C A B Cc D E F f g f' g' e e' e''.
     is_category C /\
     e IN C.hom B E /\ e' IN C.hom D F /\ e'' IN C.hom E F /\
     C.comp B E F e'' e = C.comp B D F e' g' /\
     is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
     is_pushout C (A,E,Cc,F)
       (C.comp A B E e f, g)
       (C.comp Cc D F e' f', e'') ==>
     is_pushout C (B,E,D,F) (e,g') (e',e''))
Proof
  conj_tac
  >- (rpt strip_tac >> metis_tac[fagt_2_20_aux_4])
  >- (rpt strip_tac >> metis_tac[fagt_2_20_aux_5])
QED

(* aux for A.6-c1 *)
Theorem fagt_A_6_c1_aux_1:
  !(TG : ('v,'e) graph) (G1 : ('v,'e) graph) (G2 : ('v,'e) graph)
   (t1 t2 m : ('v,'v,'e,'e) gmor).
    wf_graph G1 /\ is_gmor G1 TG t1 /\ wf_graph G2 /\ is_gmor G2 TG t2 ==>
    (is_typed_gmor TG G1 t1 G2 t2 m <=>
     is_gmor G1 G2 m /\ gmor_comp G1 t2 m = t1)
Proof
  rpt strip_tac >> eq_tac
  >- (strip_tac >>
      `is_gmor G1 G2 m /\ is_typed_graph TG G1 t1 /\ is_typed_graph TG G2 t2 /\
       (!v. v IN G1.V ==> t2.fV (m.fV v) = t1.fV v) /\
       (!e. e IN G1.E ==> t2.fE (m.fE e) = t1.fE e)` by
        fs[fagt_2_6_mor_def] >>
      conj_tac >- metis_tac[] >>
      `!v. v NOTIN G1.V ==> t1.fV v = ARB` by
        (fs[fagt_2_4_def] >> metis_tac[]) >>
      `!e. e NOTIN G1.E ==> t1.fE e = ARB` by
        (fs[fagt_2_4_def] >> metis_tac[]) >>
      rw[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM]
      >- (rpt strip_tac >> Cases_on `x IN G1.V` >> simp[] >> metis_tac[])
      >- (rpt strip_tac >> Cases_on `x IN G1.E` >> simp[] >> metis_tac[]))
  >- (strip_tac >>
      `is_gmor G1 G2 m` by metis_tac[] >>
      `!v. v IN G1.V ==> t2.fV (m.fV v) = t1.fV v` by
        (qpat_x_assum `gmor_comp G1 t2 m = t1` mp_tac >>
         simp[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
         metis_tac[]) >>
      `!e. e IN G1.E ==> t2.fE (m.fE e) = t1.fE e` by
        (qpat_x_assum `gmor_comp G1 t2 m = t1` mp_tac >>
         simp[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
         metis_tac[]) >>
      rw[fagt_2_6_mor_def, fagt_2_6_def])
QED
(* Claim A.6-c1 p331 l24 | deps: Def A.5, Def 2.6, Ex A.3 | proof: book *)
Theorem fagt_A_6_c1:
  !(TG : ('v,'e) graph).
    (slice_cat Graphs TG).obj = (GraphsTG TG).obj /\
    (!P Q m.
       P IN (GraphsTG TG).obj /\ Q IN (GraphsTG TG).obj ==>
       (m IN (GraphsTG TG).hom P Q <=>
        (P, (m, Q)) IN (slice_cat Graphs TG).hom P Q))
Proof
  rpt strip_tac
  >- (rw[pred_setTheory.EXTENSION, fagt_A_5_def, GraphsTG_def, Graphs_def,
          fagt_2_6_def])
  >- (rpt strip_tac >>
      `wf_graph (FST P) /\ is_gmor (FST P) TG (SND P) /\
       wf_graph (FST Q) /\ is_gmor (FST Q) TG (SND Q)` by
        fs[GraphsTG_def, fagt_2_6_def] >>
      `is_typed_gmor TG (FST P) (SND P) (FST Q) (SND Q) m <=>
       is_gmor (FST P) (FST Q) m /\
       gmor_comp (FST P) (SND Q) m = SND P` by
        metis_tac[fagt_A_6_c1_aux_1] >>
      rw[fagt_A_5_def, GraphsTG_def, Graphs_def])
QED

(* Claim A.11-c2 p332 l40 | deps: Def A.9, Def A.4, Def A.5, Def A.7 | proof: book *)
Theorem fagt_A_11_c2:
  (!(C : ('o1,'m1) cat) (D : ('o2,'m2) cat)
    A1 A2 B1 B2 f1 f2.
      is_category C /\ is_category D /\
      A1 IN C.obj /\ A2 IN D.obj /\ B1 IN C.obj /\ B2 IN D.obj /\
      f1 IN C.hom A1 B1 /\ f2 IN D.hom A2 B2 ==>
      (iso (prod_cat C D) (A1,A2) (B1,B2) (f1,f2) <=>
       iso C A1 B1 f1 /\ iso D A2 B2 f2)) /\
  (!(C : ('o,'m) cat) X P Q m.
      is_category C /\ X IN C.obj /\
      P IN (slice_cat C X).obj /\ Q IN (slice_cat C X).obj /\
      (P,(m,Q)) IN (slice_cat C X).hom P Q ==>
      (iso (slice_cat C X) P Q (P,(m,Q)) <=>
       iso C (FST P) (FST Q) m)) /\
  (!(C : ('o,'m) cat) X P Q m.
      is_category C /\ X IN C.obj /\
      P IN (coslice_cat C X).obj /\ Q IN (coslice_cat C X).obj /\
      (P,(m,Q)) IN (coslice_cat C X).hom P Q ==>
      (iso (coslice_cat C X) P Q (P,(m,Q)) <=>
       iso C (FST P) (FST Q) m))
Proof
  rpt conj_tac
  >- (rpt strip_tac >>
      rw[fagt_A_9_def, fagt_A_4_def] >>
      eq_tac >> metis_tac[pairTheory.FST, pairTheory.SND])
  >- (rpt strip_tac >>
      qpat_x_assum `is_category C`
        (strip_assume_tac o REWRITE_RULE[fagt_2_10_def]) >>
      rw[fagt_A_9_def, fagt_A_5_def] >>
      eq_tac >> fs[fagt_A_5_def] >>
      metis_tac[pairTheory.FST, pairTheory.SND])
  >- (rpt strip_tac >>
      qpat_x_assum `is_category C`
        (strip_assume_tac o REWRITE_RULE[fagt_2_10_def]) >>
      rw[fagt_A_9_def, fagt_A_7_def] >>
      eq_tac >> fs[fagt_A_7_def] >>
      metis_tac[pairTheory.FST, pairTheory.SND])
QED

(* Lem A.25 p340 l32 | deps: Def A.22, Fact 2.27, Fact 2.20, Lem A.21, Def A.8, A.8-u1 | proof: elsewhere *)
Theorem fagt_A_25:
  (!(C : ('o,'m) cat) A B Cc D E F f g f' g' h k e.
      is_category C /\
      is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
      is_pullback C (B,E,D,F) (h,k) (e,g) ==>
      is_pullback C (A,E,Cc,F)
        (C.comp Cc D F h f, k) (C.comp A B E e f', g')) /\
  (!(C : ('o,'m) cat) A B Cc D E F f g f' g' h k e.
      is_category C /\
      f IN C.hom Cc D /\ f' IN C.hom A B /\ g' IN C.hom A Cc /\
      C.comp A B D g f' = C.comp A Cc D f g' /\
      is_pullback C (B,E,D,F) (h,k) (e,g) /\
      is_pullback C (A,E,Cc,F)
        (C.comp Cc D F h f, k) (C.comp A B E e f', g') ==>
      is_pullback C (A,B,Cc,D) (f,g) (f',g'))
Proof
  conj_tac
  >- (rpt strip_tac >> metis_tac[fagt_2_27])
  >- (rpt strip_tac >> metis_tac[fagt_2_27])
QED

(* Claim A.28-c1 p341 l28 | deps: Def A.26, Ex A.3 | proof: book *)
Theorem fagt_A_28_c1:
  !(A : 'a set) B.
    is_coproduct Sets
      (IMAGE INL A, IMAGE INR B, IMAGE INL A UNION IMAGE INR B)
      ((\x. if x IN IMAGE INL A then x else ARB),
       (\x. if x IN IMAGE INR B then x else ARB))
Proof
  rpt gen_tac >> rw[fagt_A_26_def, Sets_def] >>
  rw[] >>
  SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >>
  conj_tac >>
  ((qexists_tac `\x. if (?a. x = INL a /\ a IN A) then f x
                     else if (?b. x = INR b /\ b IN B) then g x else ARB`) ORELSE ALL_TAC) >>
  ((rpt conj_tac) ORELSE ALL_TAC) >>
  ((rpt strip_tac >> Cases_on `?a. x = INL a /\ a IN A`
     >- (Cases_on `?b. x = INR b /\ b IN B`
         >- (fs[] >> metis_tac[])
         >- (fs[] >> metis_tac[]))
     >- (Cases_on `?b. x = INR b /\ b IN B`
         >- (fs[] >> metis_tac[])
         >- (fs[] >> metis_tac[]))) ORELSE ALL_TAC) >>
  BETA_TAC >>
  fs[] >>
  rw[FUN_EQ_THM] >>
  (Cases_on `?x'. x = INR x' /\ x' IN B`
   >- (Cases_on `?a. x = INL a /\ a IN A`
       >- (fs[] >> metis_tac[sumTheory.INR_neq_INL])
       >- (fs[]))
   >- (fs[] >> metis_tac[]))
QED

(* Claim A.28-c4 p341 l35 | deps: Def A.26, Def A.7, Def A.17 | proof: book *)
Theorem fagt_A_28_c4:
  !(C : ('o,'m) cat) X A B D f g f' g'.
    is_category C /\
    is_pushout C (X,A,B,D) (f,g) (f',g') ==>
    is_coproduct (coslice_cat C X)
      ((A,f), (B,g), (D, C.comp X A D g' f))
      (((A,f),(g',(D, C.comp X A D g' f))),
       ((B,g),(f',(D, C.comp X A D g' f))))
Proof
  rpt strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  `!Y y. Y IN C.obj /\ y IN C.hom D Y ==>
         C.comp X D Y y (C.comp X A D g' f) =
         C.comp X A Y (C.comp A D Y y g') f` by
    (rpt strip_tac >>
     first_assum (qspecl_then [`X`,`A`,`D`,`Y`,`f`,`g'`,`y`] mp_tac) >>
     simp[]) >>
  `C.comp X A D g' f IN C.hom X D` by metis_tac[] >>
  rw[fagt_A_26_def, fagt_A_7_def] >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (simp[] >> NO_TAC) >>
  first_assum (qspecl_then [`FST X'`, `m`, `m'`] mp_tac) >>
  impl_tac >- (rw[] >> metis_tac[]) >>
  strip_tac >>
  `?x. x IN C.hom D (FST X') /\ C.comp A D (FST X') x g' = m /\ C.comp B D (FST X') x f' = m'` by
    (pop_assum (strip_assume_tac o REWRITE_RULE [EXISTS_UNIQUE_THM]) >> metis_tac[]) >>
  `!y y'. (y IN C.hom D (FST X') /\ C.comp A D (FST X') y g' = m /\ C.comp B D (FST X') y f' = m') /\
          (y' IN C.hom D (FST X') /\ C.comp A D (FST X') y' g' = m /\ C.comp B D (FST X') y' f' = m') ==> y = y'` by
    (qpat_x_assum `$?! _` (strip_assume_tac o REWRITE_RULE [EXISTS_UNIQUE_THM]) >> metis_tac[]) >>
  `C.comp X D (FST X') x (C.comp X A D g' f) = SND X'` by
    (`C.comp X A (FST X') (C.comp A D (FST X') x g') f =
      C.comp X D (FST X') x (C.comp X A D g' f)` by
       (first_assum (qspecl_then [`X`,`A`,`D`,`FST X'`,`f`,`g'`,`x`] mp_tac) >>
        impl_tac >- simp[] >> simp[]) >>
     metis_tac[]) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> BETA_TAC >> conj_tac
  >- (qexists_tac `((D,C.comp X A D g' f),(x,X'))` >>
      REWRITE_TAC [pairTheory.FST, pairTheory.SND] >> conj_tac
      >- (qexists_tac `x` >> ASM_REWRITE_TAC [])
      >- ASM_REWRITE_TAC [])
  >- (rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
      RULE_ASSUM_TAC (PURE_REWRITE_RULE [pairTheory.FST, pairTheory.SND]) >>
      `m'' = x` by (first_x_assum irule >> metis_tac[]) >>
      `m''' = x` by (first_x_assum irule >> metis_tac[]) >>
      ASM_REWRITE_TAC [])
QED
