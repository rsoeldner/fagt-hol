Theory agraph9_17c1

Ancestors agraph8_7 agraph9_17u1 agraph11_15 agraph11_11 agraph11_5 agraph10_7 agraph9_16 agraph8_14 agraph8_12 agraph8_11c1 agraph4_11c9 agraph4_11c8 agraph8_10 agraph8_8 agraph8_6 algB_16 algB_15 algB_8 catA_29 catA_1 graph2_2 pred_set

(* aux for 9.17-c1: the pushout of f along a coproduct injection is the coproduct A' + B *)
Theorem fagt_9_17_c1_aux_pocp:
  !(C : ('o,'m) cat) A B D iA iB A' E f h1 jA.
    is_category C /\ is_coproduct C (A,B,D) (iA,iB) /\
    is_pushout C (A,A',D,E) (f,iA) (h1,jA) ==>
    is_coproduct C (A',B,E) (jA, C.comp B D E h1 iB)
Proof
  rpt strip_tac >>
  `A IN C.obj /\ B IN C.obj /\ D IN C.obj /\ iA IN C.hom A D /\
   iB IN C.hom B D` by metis_tac[fagt_A_29_aux_7] >>
  qpat_x_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  `C.comp B D E h1 iB IN C.hom B E` by
    (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[fagt_A_26_def] >> qx_genl_tac [`X`,`p`,`q`] >> strip_tac >>
  `C.comp A A' X p f IN C.hom A X` by
    (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  `!x. x IN C.hom E X ==>
       C.comp D E X x h1 IN C.hom D X /\
       C.comp B E X x (C.comp B D E h1 iB) = C.comp B D X (C.comp D E X x h1) iB /\
       C.comp A D X (C.comp D E X x h1) iA =
         C.comp A A' X (C.comp A' E X x jA) f` by
    (gen_tac >> strip_tac >>
     `C.comp D E X x h1 IN C.hom D X` by
       (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
     `C.comp B D X (C.comp D E X x h1) iB =
      C.comp B E X x (C.comp B D E h1 iB)` by
       (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     `C.comp A D X (C.comp D E X x h1) iA =
      C.comp A E X x (C.comp A D E h1 iA)` by
       (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     `C.comp A A' X (C.comp A' E X x jA) f =
      C.comp A E X x (C.comp A A' E jA f)` by
       (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     metis_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qspecl_then [`C`,`A`,`B`,`D`,`iA`,`iB`,`X`,`C.comp A A' X p f`,`q`]
        mp_tac fagt_A_29_aux_8 >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qx_choose_then `u` strip_assume_tac) >>
      first_x_assum (qspecl_then [`X`,`p`,`u`] mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qx_choose_then `x` strip_assume_tac o CONJUNCT1 o
                  SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
      qexists_tac `x` >> metis_tac[]) >>
  qx_genl_tac [`x`,`y`] >> strip_tac >>
  `C.comp D E X x h1 = C.comp D E X y h1` by
    (qspecl_then [`C`,`A`,`B`,`D`,`iA`,`iB`,`X`,`C.comp D E X x h1`,
                  `C.comp D E X y h1`] mp_tac fagt_A_29_aux_9 >>
     impl_tac >- metis_tac[] >> simp[]) >>
  first_x_assum (qspecl_then [`X`,`p`,`C.comp D E X x h1`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 9.17-c1: f + g is in M when pushouts along M exist and M is closed under them and under composition *)
Theorem fagt_9_17_c1_aux_gen:
  !(C : ('o,'m) cat) Mp A B D iA iB A' B' D' iA' iB' f g h.
    is_category C /\
    (!P Q S m k. m IN C.hom P Q /\ k IN C.hom P S /\ Mp P Q m ==>
       ?T n k'. is_pushout C (P,Q,S,T) (m,k) (n,k')) /\
    (!P Q S T m k n k'. is_pushout C (P,Q,S,T) (m,k) (n,k') /\ Mp P Q m ==>
       Mp S T n) /\
    (!P Q S m n. P IN C.obj /\ Q IN C.obj /\ S IN C.obj /\
       m IN C.hom P Q /\ n IN C.hom Q S /\ Mp P Q m /\ Mp Q S n ==>
       Mp P S (C.comp P Q S n m)) /\
    is_coproduct C (A,B,D) (iA,iB) /\
    is_coproduct C (A',B',D') (iA',iB') /\
    f IN C.hom A A' /\ g IN C.hom B B' /\ Mp A A' f /\ Mp B B' g /\
    h IN C.hom D D' /\
    C.comp A D D' h iA = C.comp A A' D' iA' f /\
    C.comp B D D' h iB = C.comp B B' D' iB' g ==>
    Mp D D' h
Proof
  rpt strip_tac >>
  `A IN C.obj /\ B IN C.obj /\ D IN C.obj /\ iA IN C.hom A D /\
   iB IN C.hom B D` by metis_tac[fagt_A_29_aux_7] >>
  `A' IN C.obj /\ B' IN C.obj /\ D' IN C.obj /\ iA' IN C.hom A' D' /\
   iB' IN C.hom B' D'` by metis_tac[fagt_A_29_aux_7] >>
  `?E h1 jA. is_pushout C (A,A',D,E) (f,iA) (h1,jA)` by metis_tac[] >>
  `Mp D E h1` by metis_tac[] >>
  qabbrev_tac `jB = C.comp B D E h1 iB` >>
  `is_coproduct C (A',B,E) (jA,jB)` by
    (qunabbrev_tac `jB` >> irule fagt_9_17_c1_aux_pocp >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `E IN C.obj /\ jA IN C.hom A' E /\ jB IN C.hom B E` by
    metis_tac[fagt_A_29_aux_7] >>
  `h1 IN C.hom D E /\ C.comp A D E h1 iA = C.comp A A' E jA f` by
    (qpat_x_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
     asm_rewrite_tac[]) >>
  `C.comp B B' D' iB' g IN C.hom B D'` by
    (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  qspecl_then [`C`,`A'`,`B`,`E`,`jA`,`jB`,`D'`,`iA'`,`C.comp B B' D' iB' g`]
    mp_tac fagt_A_29_aux_8 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `h2` strip_assume_tac) >>
  `is_coproduct C (B,A',E) (jB,jA) /\ is_coproduct C (B',A',D') (iB',iA')` by
    metis_tac[fagt_11_15_aux_1] >>
  `is_pushout C (B,B',E,D') (g,jB) (h2,iB')` by
    (irule fagt_11_15_aux_2 >> asm_rewrite_tac[] >>
     qexistsl_tac [`A'`,`jA`,`iA'`] >> asm_rewrite_tac[]) >>
  `Mp E D' h2` by metis_tac[] >>
  `C.comp D E D' h2 h1 IN C.hom D D'` by
    (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  `C.comp A D D' (C.comp D E D' h2 h1) iA =
   C.comp A E D' h2 (C.comp A D E h1 iA)` by
    (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
  `C.comp B D D' (C.comp D E D' h2 h1) iB =
   C.comp B E D' h2 (C.comp B D E h1 iB)` by
    (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
  `C.comp A A' D' (C.comp A' E D' h2 jA) f =
   C.comp A E D' h2 (C.comp A A' E jA f)` by
    (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
  `h = C.comp D E D' h2 h1` by
    (qspecl_then [`C`,`A`,`B`,`D`,`iA`,`iB`,`D'`,`h`,`C.comp D E D' h2 h1`]
       mp_tac fagt_A_29_aux_9 >>
     impl_tac >- metis_tac[] >> simp[]) >>
  metis_tac[]
QED

(* aux for 9.17-c1: the claim for one pair of morphisms in AGraphs *)
Theorem fagt_9_17_c1_aux_ag:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     B D iA iB A' B' D' iA' iB' f g h.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_coproduct (AGraphs SIG Sd) (A,B,D) (iA,iB) /\
    is_coproduct (AGraphs SIG Sd) (A',B',D') (iA',iB') /\
    is_M_attr_mor SIG Sd A A' f /\ is_M_attr_mor SIG Sd B B' g /\
    h IN (AGraphs SIG Sd).hom D D' /\
    (AGraphs SIG Sd).comp A D D' h iA = (AGraphs SIG Sd).comp A A' D' iA' f /\
    (AGraphs SIG Sd).comp B D D' h iB = (AGraphs SIG Sd).comp B B' D' iB' g ==>
    is_M_attr_mor SIG Sd D D' h
Proof
  rpt strip_tac >>
  qspecl_then [`AGraphs SIG Sd`,`is_M_attr_mor SIG Sd`,`A`,`B`,`D`,`iA`,`iB`,
               `A'`,`B'`,`D'`,`iA'`,`iB'`,`f`,`g`,`h`]
    mp_tac fagt_9_17_c1_aux_gen >>
  impl_tac >> simp[] >>
  asm_rewrite_tac[fagt_8_12_aux_cat] >>
  `f IN (AGraphs SIG Sd).hom A A' /\ g IN (AGraphs SIG Sd).hom B B'` by
    fs[fagt_8_10_def] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`SIG`,`Sd`,`P`,`Q`,`S'`,`m`,`k`] mp_tac (cj 1 fagt_8_12) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qx_choosel_then [`T'`,`n`,`k'`] assume_tac) >>
      qspecl_then [`SIG`,`Sd`,`P`,`Q`,`S'`,`m`,`k`,`T'`,`n`,`k'`] mp_tac
        (cj 2 fagt_8_12) >>
      impl_tac >- asm_rewrite_tac[] >> metis_tac[])
  >- (rpt strip_tac >> irule fagt_10_7_aux_nM >> asm_rewrite_tac[] >>
      metis_tac[]) >>
  rpt strip_tac >> irule (cj 3 fagt_8_11_c1) >> asm_rewrite_tac[]
QED

(* aux for 9.17-c1: the claim for one pair of morphisms in AGraphs_ATG *)
Theorem fagt_9_17_c1_aux_atg:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     A B D iA iB A' B' D' iA' iB' f g h.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_coproduct (AGraphs_ATG SIG Sd zc TG) (A,B,D) (iA,iB) /\
    is_coproduct (AGraphs_ATG SIG Sd zc TG) (A',B',D') (iA',iB') /\
    f IN (AGraphs_ATG SIG Sd zc TG).hom A A' /\ f IN agraphs_atg_M SIG Sd zc TG /\
    g IN (AGraphs_ATG SIG Sd zc TG).hom B B' /\ g IN agraphs_atg_M SIG Sd zc TG /\
    h IN (AGraphs_ATG SIG Sd zc TG).hom D D' /\
    (AGraphs_ATG SIG Sd zc TG).comp A D D' h iA =
      (AGraphs_ATG SIG Sd zc TG).comp A A' D' iA' f /\
    (AGraphs_ATG SIG Sd zc TG).comp B D D' h iB =
      (AGraphs_ATG SIG Sd zc TG).comp B B' D' iB' g ==>
    h IN agraphs_atg_M SIG Sd zc TG
Proof
  rewrite_tac[fagt_11_11_aux_33] >> rpt strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    (qpat_x_assum `f IN atg_M _ _ _ _` mp_tac >>
     simp[atg_M_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
     rpt strip_tac >> asm_rewrite_tac[]) >>
  `A IN (AGraphs_ATG SIG Sd zc TG).obj` by metis_tac[fagt_A_29_aux_7] >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`\P Q m. m IN atg_M SIG Sd zc TG`,
               `A`,`B`,`D`,`iA`,`iB`,`A'`,`B'`,`D'`,`iA'`,`iB'`,`f`,`g`,`h`]
    mp_tac fagt_9_17_c1_aux_gen >>
  impl_tac >> simp[] >> asm_rewrite_tac[] >> rpt conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`P`,`Q`,`S'`,`m`,`k`] mp_tac
        fagt_4_11_c9_aux_po >>
      impl_tac >- asm_rewrite_tac[] >> metis_tac[])
  >- (rpt strip_tac >> irule fagt_4_11_c9_aux_po_cl >> asm_rewrite_tac[] >>
      metis_tac[]) >>
  rpt strip_tac >> irule (cj 3 fagt_4_11_c8) >> asm_rewrite_tac[]
QED

(* Claim 9.17-c1 p193 l15 | deps: Def 8.10, Def 9.16, Def 9.1, Constr 9.17-u1, Fact 8.12, Claim A.27-c1 | proof: own *)
Theorem fagt_9_17_c1:
  (!(SIG : ('o,'s) alg_sig) Sd (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set)
      (GK1 : ('eea,'eg,'ena,'vd,'vg) egraph) (DK1 : ('vd,'o,'s) alg)
      GL1 DL1 GR1 DR1 GK2 DK2 GL2 DL2 GR2 DR2
      jK1 jL1 jR1 jK2 jL2 jR2 K0 L0 R0 iK1 iK2 iL1 iL2 iR1 iR2 l1 l2 r1 r2.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     is_hom SIG (term_alg SIG X1) DK1 jK1 /\
     (!s. BIJ (jK1 s) ((term_alg SIG X1).carrier s) (DK1.carrier s)) /\
     is_hom SIG (term_alg SIG X1) DL1 jL1 /\
     (!s. BIJ (jL1 s) ((term_alg SIG X1).carrier s) (DL1.carrier s)) /\
     is_hom SIG (term_alg SIG X1) DR1 jR1 /\
     (!s. BIJ (jR1 s) ((term_alg SIG X1).carrier s) (DR1.carrier s)) /\
     is_hom SIG (term_alg SIG X2) DK2 jK2 /\
     (!s. BIJ (jK2 s) ((term_alg SIG X2).carrier s) (DK2.carrier s)) /\
     is_hom SIG (term_alg SIG X2) DL2 jL2 /\
     (!s. BIJ (jL2 s) ((term_alg SIG X2).carrier s) (DL2.carrier s)) /\
     is_hom SIG (term_alg SIG X2) DR2 jR2 /\
     (!s. BIJ (jR2 s) ((term_alg SIG X2).carrier s) (DR2.carrier s)) /\
     is_coproduct (AGraphs SIG Sd) ((GK1,DK1),(GK2,DK2),K0) (iK1,iK2) /\
     is_coproduct (AGraphs SIG Sd) ((GL1,DL1),(GL2,DL2),L0) (iL1,iL2) /\
     is_coproduct (AGraphs SIG Sd) ((GR1,DR1),(GR2,DR2),R0) (iR1,iR2) /\
     is_M_attr_mor SIG Sd (GK1,DK1) (GL1,DL1) l1 /\
     is_M_attr_mor SIG Sd (GK1,DK1) (GR1,DR1) r1 /\
     is_M_attr_mor SIG Sd (GK2,DK2) (GL2,DL2) l2 /\
     is_M_attr_mor SIG Sd (GK2,DK2) (GR2,DR2) r2 ==>
     (?!l. l IN (AGraphs SIG Sd).hom K0 L0 /\
           (AGraphs SIG Sd).comp (GK1,DK1) K0 L0 l iK1 =
             (AGraphs SIG Sd).comp (GK1,DK1) (GL1,DL1) L0 iL1 l1 /\
           (AGraphs SIG Sd).comp (GK2,DK2) K0 L0 l iK2 =
             (AGraphs SIG Sd).comp (GK2,DK2) (GL2,DL2) L0 iL2 l2) /\
     (?!r. r IN (AGraphs SIG Sd).hom K0 R0 /\
           (AGraphs SIG Sd).comp (GK1,DK1) K0 R0 r iK1 =
             (AGraphs SIG Sd).comp (GK1,DK1) (GR1,DR1) R0 iR1 r1 /\
           (AGraphs SIG Sd).comp (GK2,DK2) K0 R0 r iK2 =
             (AGraphs SIG Sd).comp (GK2,DK2) (GR2,DR2) R0 iR2 r2) /\
     (!l. l IN (AGraphs SIG Sd).hom K0 L0 /\
          (AGraphs SIG Sd).comp (GK1,DK1) K0 L0 l iK1 =
            (AGraphs SIG Sd).comp (GK1,DK1) (GL1,DL1) L0 iL1 l1 /\
          (AGraphs SIG Sd).comp (GK2,DK2) K0 L0 l iK2 =
            (AGraphs SIG Sd).comp (GK2,DK2) (GL2,DL2) L0 iL2 l2 ==>
          is_M_attr_mor SIG Sd K0 L0 l) /\
     (!r. r IN (AGraphs SIG Sd).hom K0 R0 /\
          (AGraphs SIG Sd).comp (GK1,DK1) K0 R0 r iK1 =
            (AGraphs SIG Sd).comp (GK1,DK1) (GR1,DR1) R0 iR1 r1 /\
          (AGraphs SIG Sd).comp (GK2,DK2) K0 R0 r iK2 =
            (AGraphs SIG Sd).comp (GK2,DK2) (GR2,DR2) R0 iR2 r2 ==>
          is_M_attr_mor SIG Sd K0 R0 r)) /\
  (!(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
      (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set)
      GK1 DK1 tK1 GL1 DL1 tL1 GR1 DR1 tR1 GK2 DK2 tK2 GL2 DL2 tL2 GR2 DR2 tR2
      jK1 jL1 jR1 jK2 jL2 jR2 K0 L0 R0 iK1 iK2 iL1 iL2 iR1 iR2 l1 l2 r1 r2.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     is_hom SIG (term_alg SIG X1) DK1 jK1 /\
     (!s. BIJ (jK1 s) ((term_alg SIG X1).carrier s) (DK1.carrier s)) /\
     is_hom SIG (term_alg SIG X1) DL1 jL1 /\
     (!s. BIJ (jL1 s) ((term_alg SIG X1).carrier s) (DL1.carrier s)) /\
     is_hom SIG (term_alg SIG X1) DR1 jR1 /\
     (!s. BIJ (jR1 s) ((term_alg SIG X1).carrier s) (DR1.carrier s)) /\
     is_hom SIG (term_alg SIG X2) DK2 jK2 /\
     (!s. BIJ (jK2 s) ((term_alg SIG X2).carrier s) (DK2.carrier s)) /\
     is_hom SIG (term_alg SIG X2) DL2 jL2 /\
     (!s. BIJ (jL2 s) ((term_alg SIG X2).carrier s) (DL2.carrier s)) /\
     is_hom SIG (term_alg SIG X2) DR2 jR2 /\
     (!s. BIJ (jR2 s) ((term_alg SIG X2).carrier s) (DR2.carrier s)) /\
     is_coproduct (AGraphs_ATG SIG Sd zc TG)
       (((GK1,DK1),tK1),((GK2,DK2),tK2),K0) (iK1,iK2) /\
     is_coproduct (AGraphs_ATG SIG Sd zc TG)
       (((GL1,DL1),tL1),((GL2,DL2),tL2),L0) (iL1,iL2) /\
     is_coproduct (AGraphs_ATG SIG Sd zc TG)
       (((GR1,DR1),tR1),((GR2,DR2),tR2),R0) (iR1,iR2) /\
     l1 IN (AGraphs_ATG SIG Sd zc TG).hom ((GK1,DK1),tK1) ((GL1,DL1),tL1) /\
     l1 IN agraphs_atg_M SIG Sd zc TG /\
     r1 IN (AGraphs_ATG SIG Sd zc TG).hom ((GK1,DK1),tK1) ((GR1,DR1),tR1) /\
     r1 IN agraphs_atg_M SIG Sd zc TG /\
     l2 IN (AGraphs_ATG SIG Sd zc TG).hom ((GK2,DK2),tK2) ((GL2,DL2),tL2) /\
     l2 IN agraphs_atg_M SIG Sd zc TG /\
     r2 IN (AGraphs_ATG SIG Sd zc TG).hom ((GK2,DK2),tK2) ((GR2,DR2),tR2) /\
     r2 IN agraphs_atg_M SIG Sd zc TG ==>
     (?!l. l IN (AGraphs_ATG SIG Sd zc TG).hom K0 L0 /\
           (AGraphs_ATG SIG Sd zc TG).comp ((GK1,DK1),tK1) K0 L0 l iK1 =
             (AGraphs_ATG SIG Sd zc TG).comp ((GK1,DK1),tK1) ((GL1,DL1),tL1) L0 iL1 l1 /\
           (AGraphs_ATG SIG Sd zc TG).comp ((GK2,DK2),tK2) K0 L0 l iK2 =
             (AGraphs_ATG SIG Sd zc TG).comp ((GK2,DK2),tK2) ((GL2,DL2),tL2) L0 iL2 l2) /\
     (?!r. r IN (AGraphs_ATG SIG Sd zc TG).hom K0 R0 /\
           (AGraphs_ATG SIG Sd zc TG).comp ((GK1,DK1),tK1) K0 R0 r iK1 =
             (AGraphs_ATG SIG Sd zc TG).comp ((GK1,DK1),tK1) ((GR1,DR1),tR1) R0 iR1 r1 /\
           (AGraphs_ATG SIG Sd zc TG).comp ((GK2,DK2),tK2) K0 R0 r iK2 =
             (AGraphs_ATG SIG Sd zc TG).comp ((GK2,DK2),tK2) ((GR2,DR2),tR2) R0 iR2 r2) /\
     (!l. l IN (AGraphs_ATG SIG Sd zc TG).hom K0 L0 /\
          (AGraphs_ATG SIG Sd zc TG).comp ((GK1,DK1),tK1) K0 L0 l iK1 =
            (AGraphs_ATG SIG Sd zc TG).comp ((GK1,DK1),tK1) ((GL1,DL1),tL1) L0 iL1 l1 /\
          (AGraphs_ATG SIG Sd zc TG).comp ((GK2,DK2),tK2) K0 L0 l iK2 =
            (AGraphs_ATG SIG Sd zc TG).comp ((GK2,DK2),tK2) ((GL2,DL2),tL2) L0 iL2 l2 ==>
          l IN agraphs_atg_M SIG Sd zc TG) /\
     (!r. r IN (AGraphs_ATG SIG Sd zc TG).hom K0 R0 /\
          (AGraphs_ATG SIG Sd zc TG).comp ((GK1,DK1),tK1) K0 R0 r iK1 =
            (AGraphs_ATG SIG Sd zc TG).comp ((GK1,DK1),tK1) ((GR1,DR1),tR1) R0 iR1 r1 /\
          (AGraphs_ATG SIG Sd zc TG).comp ((GK2,DK2),tK2) K0 R0 r iK2 =
            (AGraphs_ATG SIG Sd zc TG).comp ((GK2,DK2),tK2) ((GR2,DR2),tR2) R0 iR2 r2 ==>
          r IN agraphs_atg_M SIG Sd zc TG))
Proof
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `l1 IN (AGraphs SIG Sd).hom (GK1,DK1) (GL1,DL1) /\
       r1 IN (AGraphs SIG Sd).hom (GK1,DK1) (GR1,DR1) /\
       l2 IN (AGraphs SIG Sd).hom (GK2,DK2) (GL2,DL2) /\
       r2 IN (AGraphs SIG Sd).hom (GK2,DK2) (GR2,DR2)` by fs[fagt_8_10_def] >>
      rpt conj_tac
      >- (irule fagt_A_27_c1 >> asm_rewrite_tac[fagt_8_12_aux_cat])
      >- (irule fagt_A_27_c1 >> asm_rewrite_tac[fagt_8_12_aux_cat])
      >- (rpt strip_tac >> irule fagt_9_17_c1_aux_ag >> asm_rewrite_tac[] >>
          qexistsl_tac [`(GK1,DK1)`,`(GL1,DL1)`,`(GK2,DK2)`,`(GL2,DL2)`,
                        `l1`,`l2`,`iK1`,`iL1`,`iK2`,`iL2`] >>
          asm_rewrite_tac[]) >>
      rpt strip_tac >> irule fagt_9_17_c1_aux_ag >> asm_rewrite_tac[] >>
      qexistsl_tac [`(GK1,DK1)`,`(GR1,DR1)`,`(GK2,DK2)`,`(GR2,DR2)`,
                    `r1`,`r2`,`iK1`,`iR1`,`iK2`,`iR2`] >>
      asm_rewrite_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `((GK1,DK1),tK1) IN (AGraphs_ATG SIG Sd zc TG).obj` by
    metis_tac[fagt_A_29_aux_7] >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  rpt conj_tac
  >- (irule fagt_A_27_c1 >> asm_rewrite_tac[])
  >- (irule fagt_A_27_c1 >> asm_rewrite_tac[])
  >- (rpt strip_tac >> irule fagt_9_17_c1_aux_atg >> asm_rewrite_tac[] >>
      qexistsl_tac [`((GK1,DK1),tK1)`,`((GL1,DL1),tL1)`,`((GK2,DK2),tK2)`,
                    `((GL2,DL2),tL2)`,`K0`,`L0`,`l1`,`l2`,`iK1`,`iL1`,`iK2`,`iL2`] >>
      asm_rewrite_tac[]) >>
  rpt strip_tac >> irule fagt_9_17_c1_aux_atg >> asm_rewrite_tac[] >>
  qexistsl_tac [`((GK1,DK1),tK1)`,`((GR1,DR1),tR1)`,`((GK2,DK2),tK2)`,
                `((GR2,DR2),tR2)`,`K0`,`R0`,`r1`,`r2`,`iK1`,`iR1`,`iK2`,`iR2`] >>
  asm_rewrite_tac[]
QED
