Theory hlr6_15c1

Ancestors hlr6_16 hlr6_25c1 hlr7_18c1 hlr6_8c1 hlr5_7c1 hlr5_5c1 hlr6_7 hlr5_2 hlr4_1b graph3_11 graph3_18 graph2_2 graph2_1 catA_1 pred_set

(* aux for 6.15-c1: a pushout along an injection gives the complement facts of 3.18 *)
Theorem fagt_6_15_c1_aux_1:
  !(Kc : ('v,'e) graph) L D G l k f m.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ gmor_inj Kc L l /\
    is_pushout Graphs (Kc,L,D,G) (l,k) (f,m) ==>
    step_facts L Kc D G l k f m
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`Kc`,`L`,`D`,`G`,`l`,`k`,`f`,`m`] mp_tac fagt_3_18_aux_gpo >>
  asm_rewrite_tac[] >> strip_tac >>
  `wf_graph Kc /\ wf_graph L /\ wf_graph D /\ wf_graph G /\ is_gmor Kc D k /\
   is_gmor D G f /\ is_gmor L G m /\ gmor_comp Kc f k = gmor_comp Kc m l`
    by fs[fagt_2_16_def, Graphs_def] >>
  qspecl_then [`Kc`,`L`,`D`,`G`,`l`,`k`,`f`,`m`,`D0`,`f0`,`m0`,`d`]
    mp_tac fagt_3_18_aux_transfer >> asm_rewrite_tac[]
QED

(* aux for 6.15-c1: a pushout transported along an isomorphism of its third corner *)
Theorem fagt_6_15_c1_aux_2:
  !(C : ('o,'m) cat) A B Cc Cc' D f g f' g' h h'.
    is_category C /\ is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    Cc' IN C.obj /\ h IN C.hom Cc Cc' /\ h' IN C.hom Cc' Cc /\
    C.comp Cc Cc' Cc h' h = C.id Cc /\ C.comp Cc' Cc Cc' h h' = C.id Cc' ==>
    is_pushout C (A,B,Cc',D) (f,C.comp A Cc Cc' h g) (C.comp Cc' Cc D f' h',g')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qabbrev_tac `g1 = C.comp A Cc Cc' h g` >> qabbrev_tac `f1 = C.comp Cc' Cc D f' h'` >>
  `g1 IN C.hom A Cc' /\ f1 IN C.hom Cc' D` by
    (unabbrev_all_tac >> metis_tac[fagt_6_25_c1_aux_hom_comp]) >>
  `C.comp A Cc' Cc h' g1 = g` by
    (qunabbrev_tac `g1` >>
     qspecl_then [`C`,`A`,`Cc`,`Cc'`,`Cc`,`g`,`h`,`h'`] mp_tac fagt_6_25_c1_aux_assoc >>
     impl_tac >- asm_rewrite_tac[] >> disch_then (SUBST1_TAC o SYM) >>
     asm_rewrite_tac[] >> irule fagt_6_25_c1_aux_id_r >> asm_rewrite_tac[]) >>
  `C.comp A Cc' D f1 g1 = C.comp A Cc D f' g` by
    (qunabbrev_tac `f1` >>
     qspecl_then [`C`,`A`,`Cc'`,`Cc`,`D`,`g1`,`h'`,`f'`] mp_tac fagt_6_25_c1_aux_assoc >>
     impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >> asm_rewrite_tac[]) >>
  rewrite_tac[fagt_2_16_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (asm_rewrite_tac[] >> NO_TAC) >>
  rpt strip_tac >>
  `C.comp Cc Cc' X k h IN C.hom Cc X` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp A Cc X (C.comp Cc Cc' X k h) g = C.comp A B X h'' f` by
    (qpat_x_assum `C.comp A Cc' X k g1 = _` (SUBST1_TAC o SYM) >> qunabbrev_tac `g1` >>
     irule fagt_6_25_c1_aux_assoc >> asm_rewrite_tac[]) >>
  first_x_assum (qspecl_then [`X`,`h''`,`C.comp Cc Cc' X k h`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  `!y. y IN C.hom D X ==>
       C.comp Cc' D X y f1 = C.comp Cc' Cc X (C.comp Cc D X y f') h'` by
    (rpt strip_tac >> qunabbrev_tac `f1` >> irule (GSYM fagt_6_25_c1_aux_assoc) >>
     asm_rewrite_tac[]) >>
  `C.comp Cc' Cc X (C.comp Cc Cc' X k h) h' = k` by
    (qspecl_then [`C`,`Cc'`,`Cc`,`Cc'`,`X`,`h'`,`h`,`k`] mp_tac fagt_6_25_c1_aux_assoc >>
     impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >> asm_rewrite_tac[] >>
     irule fagt_6_25_c1_aux_id_l >> asm_rewrite_tac[]) >>
  `!y. y IN C.hom D X /\ C.comp Cc' D X y f1 = k ==>
       C.comp Cc D X y f' = C.comp Cc Cc' X k h` by
    (rpt strip_tac >>
     `C.comp Cc D X y f' IN C.hom Cc X` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
     `C.comp Cc Cc X (C.comp Cc D X y f') (C.id Cc) = C.comp Cc D X y f'` by
       (irule fagt_6_25_c1_aux_id_l >> asm_rewrite_tac[]) >>
     `C.comp Cc Cc' X (C.comp Cc' Cc X (C.comp Cc D X y f') h') h =
      C.comp Cc Cc X (C.comp Cc D X y f') (C.comp Cc Cc' Cc h' h)` by
       (irule fagt_6_25_c1_aux_assoc >> asm_rewrite_tac[]) >>
     metis_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `x` >> asm_rewrite_tac[] >> metis_tac[])
  >> rpt strip_tac >> metis_tac[]
QED

(* aux for 6.15-c1: along an injection f, an extension step is unique up to isomorphism *)
Theorem fagt_6_15_c1_aux_3:
  !(D : ('v,'e) graph) G H D1 G1 H1 D2 G2 H2 f g d1 f1 k1 g1 kn1 d2 f2 k2 g2 kn2 i.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ gmor_inj D G f /\
    is_pushout Graphs (D,G,D1,G1) (f,d1) (f1,k1) /\
    is_pushout Graphs (D,H,D1,H1) (g,d1) (g1,kn1) /\
    is_pushout Graphs (D,G,D2,G2) (f,d2) (f2,k2) /\
    is_pushout Graphs (D,H,D2,H2) (g,d2) (g2,kn2) /\
    iso Graphs G1 G2 i /\ Graphs.comp G G1 G2 i k1 = k2 ==>
    ?j. iso Graphs H1 H2 j /\ Graphs.comp H H1 H2 j kn1 = kn2
Proof
  rpt gen_tac >> strip_tac >>
  (* 1: the first pushout moved along i *)
  `is_pushout Graphs (D,G,D1,G2) (f,d1) (Graphs.comp D1 G1 G2 i f1,k2)` by
    (qspecl_then [`Graphs`,`D`,`G`,`D1`,`G1`,`G2`,`f`,`d1`,`f1`,`k1`,
                  `Graphs.comp D1 G1 G2 i f1`,`k2`,`i`] mp_tac fagt_4_2_aux_po_transfer >>
     impl_tac >- asm_rewrite_tac[fagt_2_12_c2] >> disch_then ACCEPT_TAC) >>
  (* 2: D1 and D2 are pushout complements of (f,k2) *)
  `step_facts G D D1 G2 f d1 (Graphs.comp D1 G1 G2 i f1) k2 /\
   step_facts G D D2 G2 f d2 f2 k2` by metis_tac[fagt_6_15_c1_aux_1] >>
  `?e. gmor_iso D1 D2 e /\ gmor_comp D e d1 = d2 /\
       gmor_comp D1 f2 e = Graphs.comp D1 G1 G2 i f1` by metis_tac[fagt_3_11_aux_uniq] >>
  `wf_graph D1 /\ wf_graph D2` by fs[fagt_2_16_def, Graphs_def] >>
  `iso Graphs D1 D2 e` by metis_tac[fagt_2_15_aux_18] >>
  qpat_x_assum `iso Graphs D1 D2 e` (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  (* 3: the second pushout moved along e *)
  qspecl_then [`Graphs`,`D`,`H`,`D1`,`D2`,`H1`,`g`,`d1`,`g1`,`kn1`,`e`,`j`]
    mp_tac fagt_6_15_c1_aux_2 >>
  impl_tac >- asm_rewrite_tac[fagt_2_12_c2] >>
  `Graphs.comp D D1 D2 e d1 = d2` by simp[Graphs_def] >>
  pop_assum SUBST1_TAC >> strip_tac >>
  (* 4: pushouts of the same span agree up to iso *)
  qspecl_then [`Graphs`,`D`,`H`,`D2`,`H1`,`H2`,`g`,`d2`,`Graphs.comp D2 D1 H1 g1 j`,`kn1`,
               `g2`,`kn2`] mp_tac fagt_2_20_aux_3 >>
  impl_tac >- asm_rewrite_tac[fagt_2_12_c2] >> strip_tac >>
  qexists_tac `d` >> asm_rewrite_tac[]
QED

(* aux for 6.15-c1: the inclusions of Ex 6.8 *)
Theorem fagt_6_15_c1_aux_4:
  e57_incl e57_S IN Graphs.hom e57_S e68_S /\ e57_incl e57_G IN Graphs.hom e57_G e68_G /\
  e57_incl e57_D4 IN Graphs.hom e57_D4 e68_D /\
  gmor_inj e57_S e57_S (e57_incl e57_S) /\ gmor_inj e57_D4 e57_G (e57_incl e57_D4) /\
  e68_S IN Graphs.obj
Proof
  simp[Graphs_def, fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_S_def, e57_G_def, e57_D4_def, e57_incl_def, e68_S_def, e68_G_def, e68_D_def, restrict_def]
QED

(* Claim 6.15-c1 p135 l55 | deps: Thm 6.14, Ex 6.13, Ex 6.8, Def 6.7, Ex 5.5 | proof: own *)
Theorem fagt_6_15_c1:
  (?G1' k1 Gn' kn.
     is_extension_step Graphs e57_M
       (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2) (e57_S,e57_S,e57_G)
       (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S)
       e68_S (e57_incl e57_S) G1' k1 /\
     is_extension_step Graphs e57_M
       (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4) (e57_G,e57_D4,e57_D4)
       (e57_m4,e57_incl e57_K4,e57_incl e57_K4,e57_incl e57_D4,e57_incl e57_D4)
       G1' k1 Gn' kn /\
     is_extension_diagram Graphs e57_M
       [(e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2);
        (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)]
       e57_S e68_S (e57_incl e57_S) e57_D4 Gn' kn) /\
  !G1' k1 Gn' kn.
    is_extension_step Graphs e57_M
      (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2) (e57_S,e57_S,e57_G)
      (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S)
      e68_S (e57_incl e57_S) G1' k1 /\
    is_extension_step Graphs e57_M
      (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4) (e57_G,e57_D4,e57_D4)
      (e57_m4,e57_incl e57_K4,e57_incl e57_K4,e57_incl e57_D4,e57_incl e57_D4)
      G1' k1 Gn' kn ==>
    ?i j. iso Graphs e68_G G1' i /\ Graphs.comp e57_G e68_G G1' i (e57_incl e57_G) = k1 /\
          iso Graphs e68_D Gn' j /\ Graphs.comp e57_D4 e68_D Gn' j (e57_incl e57_D4) = kn
Proof
  strip_assume_tac fagt_6_15_c1_aux_4 >>
  strip_assume_tac fagt_6_8_c1 >>
  conj_tac
  >- (qexistsl_tac [`e68_G`,`e57_incl e57_G`,`e68_D`,`e57_incl e57_D4`] >>
      asm_rewrite_tac[fagt_6_16_aux_step_def] >> conj_tac
      >- (qexistsl_tac [`e68_S`,`e57_incl e57_S`,`e57_incl e68_S`,`e57_incl e68_S`] >>
          rewrite_tac[GSYM e68_mk_def, GSYM e68_n1_def] >>
          asm_rewrite_tac[e68_po3, e68_po4])
      >> qexistsl_tac [`e68_D`,`e57_incl e57_D4`,`e57_incl e68_D`,`e57_incl e68_D`] >>
      rewrite_tac[GSYM e68_m4_def, GSYM e68_j2_def] >>
      asm_rewrite_tac[e68_po7, e68_po8]) >>
  rpt gen_tac >> rewrite_tac[fagt_6_16_aux_step_def] >> strip_tac >>
  `iso Graphs e68_S e68_S (Graphs.id e68_S)` by
    (irule fagt_7_18_c1_aux_iso_id >> asm_rewrite_tac[fagt_2_12_c2]) >>
  `Graphs.comp e57_S e68_S e68_S (Graphs.id e68_S) (e57_incl e57_S) = e57_incl e57_S` by
    (irule fagt_6_25_c1_aux_id_r >> asm_rewrite_tac[fagt_2_12_c2] >>
     simp[Graphs_def, fagt_2_1_def, e57_S_def]) >>
  (* 1: the first step *)
  qspecl_then [`e57_S`,`e57_S`,`e57_G`,`e68_S`,`e68_S`,`e68_G`,`D'`,`e68_S`,`G1'`,
               `e57_incl e57_S`,`e57_incl e57_S`,`e57_incl e57_S`,`e57_incl e68_S`,
               `e57_incl e57_S`,`e57_incl e68_S`,`e57_incl e57_G`,`d`,`f'`,`e57_incl e57_S`,
               `g'`,`k1`,`Graphs.id e68_S`] mp_tac fagt_6_15_c1_aux_3 >>
  impl_tac >- asm_rewrite_tac[INFINITE_NUM_UNIV, e68_po3, e68_po4] >>
  strip_tac >> qexists_tac `j` >> asm_rewrite_tac[] >>
  (* 2: the second step *)
  qspecl_then [`e57_D4`,`e57_G`,`e57_D4`,`e68_D`,`e68_G`,`e68_D`,`D''`,`G1'`,`Gn'`,
               `e57_incl e57_D4`,`e57_incl e57_D4`,`e57_incl e57_D4`,`e57_incl e68_D`,
               `e57_incl e57_G`,`e57_incl e68_D`,`e57_incl e57_D4`,`d'`,`f''`,`k1`,
               `g''`,`kn`,`j`] mp_tac fagt_6_15_c1_aux_3 >>
  impl_tac >- asm_rewrite_tac[INFINITE_NUM_UNIV, e68_po7, e68_po8] >>
  strip_tac >> qexists_tac `j'` >> asm_rewrite_tac[]
QED
