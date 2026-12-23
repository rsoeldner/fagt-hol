Theory hlr6_14

Ancestors hlr6_12 hlr6_9 hlr6_7 hlr6_1 hlr6_5c1 hlr6_25c1 hlr5_2 hlr5_1 hlr4_4 graph2_2 graph2_2b catA_1b catA_1 pred_set list

(* aux for 6.14: with inverse isos on both sides, a commuting square turns round *)
Theorem fagt_6_14_aux_sq:
  !(C : ('o,'m) cat) G G' Gn Gn' k kn i i' j j'.
    is_category C /\ G IN C.obj /\ G' IN C.obj /\ Gn IN C.obj /\ Gn' IN C.obj /\
    k IN C.hom G G' /\ kn IN C.hom Gn Gn' /\
    i IN C.hom G Gn /\ j IN C.hom Gn G /\ i' IN C.hom G' Gn' /\ j' IN C.hom Gn' G' /\
    C.comp Gn G Gn i j = C.id Gn /\ C.comp G' Gn' G' j' i' = C.id G' /\
    C.comp G Gn Gn' kn i = C.comp G G' Gn' i' k ==>
    C.comp Gn G G' k j = C.comp Gn Gn' G' j' kn
Proof
  rpt strip_tac >>
  `C.comp Gn G G' k j IN C.hom Gn G'` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp Gn G G' k j = C.comp Gn G' G' (C.id G') (C.comp Gn G G' k j)` by
    metis_tac[fagt_6_25_c1_aux_id_r] >>
  `C.comp Gn G' G' (C.comp G' Gn' G' j' i') (C.comp Gn G G' k j) =
   C.comp Gn Gn' G' j' (C.comp Gn G' Gn' i' (C.comp Gn G G' k j))` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `C.comp Gn G' Gn' i' (C.comp Gn G G' k j) =
   C.comp Gn G Gn' (C.comp G G' Gn' i' k) j` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `C.comp Gn G Gn' (C.comp G Gn Gn' kn i) j =
   C.comp Gn Gn Gn' kn (C.comp Gn G Gn i j)` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `C.comp Gn Gn Gn' kn (C.id Gn) = kn` by metis_tac[fagt_6_25_c1_aux_id_l] >>
  metis_tac[]
QED

(* aux for 6.14: a first step transported along isomorphisms of G and G' *)
Theorem fagt_6_14_aux_iso_step:
  !(C : ('o,'m) cat) M L K0 R l r ps G G' k Gn Gn' kn i i'
     D G1 D' G1' k1 d m j n f g f' g' Gm Gm' km.
    is_category C /\ k IN C.hom G G' /\ kn IN C.hom Gn Gn' /\
    iso C G Gn i /\ iso C G' Gn' i' /\
    C.comp G Gn Gn' kn i = C.comp G G' Gn' i' k /\
    is_direct_trans C M (L,K0,R,l,r) (Gn,D,G1) (m,j,n,f,g) /\
    is_direct_trans C M (L,K0,R,l,r) (Gn',D',G1')
      (C.comp L Gn Gn' kn m, C.comp K0 D D' d j, C.comp R G1 G1' k1 n, f', g') /\
    k1 IN C.hom G1 G1' /\ d IN C.hom D D' /\
    is_pushout C (D,Gn,D',Gn') (f,d) (f',kn) /\
    is_pushout C (D,G1,D',G1') (g,d) (g',k1) /\
    is_extension_diagram C M ps G1 G1' k1 Gm Gm' km ==>
    is_extension_diagram C M ((L,K0,R,l,r)::ps) G G' k Gm Gm' km
Proof
  rpt strip_tac >>
  `?jG. iso C Gn G jG /\ jG IN C.hom Gn G /\
        C.comp Gn G Gn i jG = C.id Gn /\ C.comp G Gn G jG i = C.id G` by
    metis_tac[fagt_6_5_c1_aux_inv] >>
  `?jH. iso C Gn' G' jH /\ jH IN C.hom Gn' G' /\
        C.comp Gn' G' Gn' i' jH = C.id Gn' /\ C.comp G' Gn' G' jH i' = C.id G'` by
    metis_tac[fagt_6_5_c1_aux_inv] >>
  `G IN C.obj /\ Gn IN C.obj /\ G' IN C.obj /\ Gn' IN C.obj /\
   i IN C.hom G Gn /\ i' IN C.hom G' Gn'` by fs[fagt_A_9_def] >>
  `C.comp Gn G G' k jG = C.comp Gn Gn' G' jH kn` by
    (irule fagt_6_14_aux_sq >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexistsl_tac [`i`,`i'`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `L IN C.obj /\ D IN C.obj /\ D' IN C.obj /\ m IN C.hom L Gn /\ f IN C.hom D Gn /\
   f' IN C.hom D' Gn'` by fs[fagt_5_2_def, fagt_5_1_def] >>
  `is_direct_trans C M (L,K0,R,l,r) (G,D,G1)
     (C.comp L Gn G jG m, j, n, C.comp D Gn G jG f, g)` by
    (irule fagt_6_25_c1_aux_direct_iso >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexists_tac `i` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_direct_trans C M (L,K0,R,l,r) (G',D',G1')
     (C.comp L Gn' G' jH (C.comp L Gn Gn' kn m), C.comp K0 D D' d j,
      C.comp R G1 G1' k1 n, C.comp D' Gn' G' jH f', g')` by
    (irule fagt_6_25_c1_aux_direct_iso >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexists_tac `i'` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `C.comp L Gn' G' jH (C.comp L Gn Gn' kn m) =
   C.comp L G G' k (C.comp L Gn G jG m)` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `is_pushout C (Gn,G,Gn',G') (jG,kn) (jH,k)` by
    (irule fagt_6_5_c1_aux_isosq >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `is_pushout C (D,G,D',G') (C.comp D Gn G jG f, d) (C.comp D' Gn' G' jH f', k)` by
    (qspecl_then [`C`,`D`,`Gn`,`D'`,`Gn'`,`G`,`G'`,`f`,`d`,`f'`,`kn`,`jG`,`jH`,`k`]
       mp_tac (CONJUNCT1 fagt_A_21) >> asm_rewrite_tac[]) >>
  qspecl_then [`C`,`M`,`L`,`K0`,`R`,`l`,`r`,`ps`,
               `G`,`D`,`G1`,`G'`,`D'`,`G1'`,`k`,`k1`,`d`,
               `C.comp L Gn G jG m`,`j`,`n`,`C.comp D Gn G jG f`,`g`,
               `C.comp D' Gn' G' jH f'`,`g'`,`Gm`,`Gm'`,`km`]
    mp_tac (CONJUNCT2 (CONJUNCT2 fagt_6_7_rules)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  simp[]
QED

(* aux for 6.14: extension diagrams compose along the list of productions *)
Theorem fagt_6_14_aux_append:
  !(C : ('o,'m) cat) M ps G G' k Gn Gn' kn.
    is_extension_diagram C M ps G G' k Gn Gn' kn ==>
    is_category C ==>
    !qs Gm Gm' km.
      is_extension_diagram C M qs Gn Gn' kn Gm Gm' km ==>
      is_extension_diagram C M (ps ++ qs) G G' k Gm Gm' km
Proof
  ho_match_mp_tac fagt_6_7_ind >> rpt conj_tac
  >- simp[]
  >- (rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
      simp[Once fagt_6_7_cases] >> strip_tac
      >- (gvs[] >> irule (CONJUNCT1 (CONJUNCT2 fagt_6_7_rules)) >> metis_tac[])
      >- (gvs[] >> irule (CONJUNCT1 (CONJUNCT2 fagt_6_7_rules)) >>
          rename1 `iso C Gn Gm i2` >> rename1 `iso C Gn' Gm' i3` >>
          `G IN C.obj /\ Gn IN C.obj /\ G' IN C.obj /\ Gn' IN C.obj /\
           Gm IN C.obj /\ Gm' IN C.obj /\
           i IN C.hom G Gn /\ i' IN C.hom G' Gn' /\
           i2 IN C.hom Gn Gm /\ i3 IN C.hom Gn' Gm'` by fs[fagt_A_9_def] >>
          `C.comp G Gn Gm i2 i IN C.hom G Gm /\
           C.comp G' Gn' Gm' i3 i' IN C.hom G' Gm'` by
            metis_tac[fagt_6_25_c1_aux_hom_comp] >>
          `C.comp G Gm Gm' km (C.comp G Gn Gm i2 i) =
           C.comp G Gn Gm' (C.comp Gn Gm Gm' km i2) i` by
            metis_tac[fagt_6_25_c1_aux_assoc] >>
          `C.comp G Gn Gm' (C.comp Gn Gn' Gm' i3 kn) i =
           C.comp G Gn' Gm' i3 (C.comp G Gn Gn' kn i)` by
            metis_tac[fagt_6_25_c1_aux_assoc] >>
          `C.comp G Gn' Gm' i3 (C.comp G G' Gn' i' k) =
           C.comp G G' Gm' (C.comp G' Gn' Gm' i3 i') k` by
            metis_tac[fagt_6_25_c1_aux_assoc] >>
          simp[] >>
          qexistsl_tac [`C.comp G Gn Gm i2 i`, `C.comp G' Gn' Gm' i3 i'`] >>
          rpt conj_tac
          >- metis_tac[]
          >- metis_tac[fagt_2_14_c1] >>
          metis_tac[fagt_2_14_c1]) >>
      gvs[] >> irule fagt_6_14_aux_iso_step >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  rpt strip_tac >> gvs[] >>
  irule (CONJUNCT2 (CONJUNCT2 fagt_6_7_rules)) >> metis_tac[]
QED

(* aux for 6.14: one step extends the diagram and keeps the boundary pushout *)
Theorem fagt_6_14_aux_step:
  !(C : ('o,'m) cat) M B Cc u Gn Gn' bn cn kn L K0 R l r D Gn1 m j n f g b2.
    is_category C /\ is_adhesive_hlr_category C M /\
    is_pushout C (B,Gn,Cc,Gn') (bn,u) (cn,kn) /\
    is_direct_trans C M (L,K0,R,l,r) (Gn,D,Gn1) (m,j,n,f,g) /\
    b2 IN C.hom B D /\ b2 IN M /\ C.comp B D Gn f b2 = bn ==>
    ?Gn1' kn1 cn1.
      is_extension_diagram C M [(L,K0,R,l,r)] Gn Gn' kn Gn1 Gn1' kn1 /\
      is_pushout C (B,Gn1,Cc,Gn1') (C.comp B D Gn1 g b2,u) (cn1,kn1)
Proof
rpt strip_tac >>
  `is_pushout C (K0,L,D,Gn) (l,j) (f,m) /\ is_pushout C (K0,R,D,Gn1) (r,j) (g,n) /\
   L IN C.obj /\ K0 IN C.obj /\ R IN C.obj /\ Gn IN C.obj /\ D IN C.obj /\ Gn1 IN C.obj /\
   l IN C.hom K0 L /\ r IN C.hom K0 R /\ l IN M /\ r IN M /\
   m IN C.hom L Gn /\ j IN C.hom K0 D /\ n IN C.hom R Gn1 /\
   f IN C.hom D Gn /\ g IN C.hom D Gn1` by fs[fagt_5_2_def, fagt_5_1_def] >>
  `B IN C.obj /\ Cc IN C.obj /\ Gn' IN C.obj /\ u IN C.hom B Cc /\
   cn IN C.hom Cc Gn' /\ kn IN C.hom Gn Gn' /\ bn IN C.hom B Gn /\
   C.comp B Cc Gn' cn u = C.comp B Gn Gn' kn bn` by fs[fagt_A_17_def] >>
  (* pushout of C <- B -> D *)
  `?D' c h. is_pushout C (B,D,Cc,D') (b2,u) (c,h)` by
    (qpat_x_assum `is_adhesive_hlr_category C M` mp_tac >>
     rewrite_tac[fagt_4_9_def] >> rpt strip_tac >>
     metis_tac[]) >>
  `D' IN C.obj /\ c IN C.hom Cc D' /\ h IN C.hom D D' /\
   C.comp B Cc D' c u = C.comp B D D' h b2` by fs[fagt_A_17_def] >>
  (* induced d' : D' -> Gn' *)
  `?d'. d' IN C.hom D' Gn' /\ C.comp D D' Gn' d' h = C.comp D Gn Gn' kn f /\
       C.comp Cc D' Gn' d' c = cn` by
    (qpat_x_assum `is_pushout C (B,D,Cc,D') _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     first_x_assum (qspecl_then [`Gn'`,`C.comp D Gn Gn' kn f`,`cn`] mp_tac) >>
     impl_tac
     >- (qpat_x_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >- metis_tac[] >>
         metis_tac[]) >>
     metis_tac[]) >>
  (* (2) is a pushout by decomposition *)
  `is_pushout C (D,Gn,D',Gn') (f,h) (d',kn)` by
    (qspecl_then [`C`,`B`,`D`,`Cc`,`D'`,`Gn`,`Gn'`,`b2`,`u`,`c`,`h`,`f`,`d'`,`kn`]
       mp_tac (CONJUNCT2 fagt_A_21) >> asm_rewrite_tac[] >> disch_then irule >>
     metis_tac[]) >>
  `g IN M` by
    (qpat_assum `is_adhesive_hlr_category C M` mp_tac >>
     rewrite_tac[fagt_4_9_def] >> rpt strip_tac >>
     metis_tac[]) >>
  (* pushout (3) *)
  `?Gn1' g' kn1. is_pushout C (D,Gn1,D',Gn1') (g,h) (g',kn1)` by
    (qpat_assum `is_adhesive_hlr_category C M` mp_tac >>
     rewrite_tac[fagt_4_9_def] >> rpt strip_tac >>
     metis_tac[]) >>
  `Gn1' IN C.obj /\ g' IN C.hom D' Gn1' /\ kn1 IN C.hom Gn1 Gn1'` by fs[fagt_A_17_def] >>
  qexistsl_tac [`Gn1'`, `kn1`, `C.comp Cc D' Gn1' g' c`] >>
  reverse conj_tac
  >- (qspecl_then [`C`,`B`,`D`,`Cc`,`D'`,`Gn1`,`Gn1'`,`b2`,`u`,`c`,`h`,`g`,`g'`,`kn1`]
        mp_tac (CONJUNCT1 fagt_A_21) >> asm_rewrite_tac[]) >>
  `is_pushout C (K0,L,D',Gn') (l, C.comp K0 D D' h j) (d', C.comp L Gn Gn' kn m)` by
    (ONCE_REWRITE_TAC[fagt_2_27_aux_6] >>
     qspecl_then [`C`,`K0`,`D`,`L`,`Gn`,`D'`,`Gn'`,`j`,`l`,`m`,`f`,`h`,`kn`,`d'`]
       mp_tac (CONJUNCT1 fagt_A_21) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[fagt_2_27_aux_6]) >> simp[]) >>
  `is_pushout C (K0,R,D',Gn1') (r, C.comp K0 D D' h j) (g', C.comp R Gn1 Gn1' kn1 n)` by
    (ONCE_REWRITE_TAC[fagt_2_27_aux_6] >>
     qspecl_then [`C`,`K0`,`D`,`R`,`Gn1`,`D'`,`Gn1'`,`j`,`r`,`n`,`g`,`h`,`kn1`,`g'`]
       mp_tac (CONJUNCT1 fagt_A_21) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[fagt_2_27_aux_6]) >> simp[]) >>
  `is_extension_diagram C M [] Gn1 Gn1' kn1 Gn1 Gn1' kn1` by
    (irule (CONJUNCT1 fagt_6_7_rules) >> asm_rewrite_tac[]) >>
  qspecl_then [`C`,`M`,`L`,`K0`,`R`,`l`,`r`,`[]`,
               `Gn`,`D`,`Gn1`,`Gn'`,`D'`,`Gn1'`,`kn`,`kn1`,`h`,
               `m`,`j`,`n`,`f`,`g`,`d'`,`g'`,`Gn1`,`Gn1'`,`kn1`]
    mp_tac (CONJUNCT2 (CONJUNCT2 fagt_6_7_rules)) >>
  impl_tac
  >- (asm_rewrite_tac[] >> rewrite_tac[fagt_5_2_def, fagt_5_1_def] >>
      asm_rewrite_tac[] >> metis_tac[fagt_6_25_c1_aux_hom_comp]) >>
  simp[]
QED

(* aux for 6.14: the closure properties of M that the proof uses *)
Theorem fagt_6_14_aux_M:
  !(C : ('o,'m) cat) M.
    is_adhesive_hlr_category C M ==>
    (!A B A' B' f i j.
       A IN C.obj /\ B IN C.obj /\ A' IN C.obj /\ B' IN C.obj /\
       f IN C.hom A B /\ f IN M /\
       iso C A' A i /\ iso C B B' j ==>
       C.comp A' B B' j (C.comp A' A B f i) IN M) /\
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ f IN M /\ g IN M ==>
       C.comp A B Cc g f IN M) /\
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\
       C.comp A B Cc g f IN M /\ g IN M ==>
       f IN M) /\
    (!A B Cc D m f n g.
       is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ m IN M ==> n IN M) /\
    (!A B Cc D f g f' g'.
       is_pullback C (A,B,Cc,D) (f,g) (f',g') /\ g IN M ==> g' IN M)
Proof
  rpt gen_tac >> rewrite_tac[fagt_4_9_def] >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]
QED

(* aux for 6.14: objects and morphisms of a derived span *)
Theorem fagt_6_14_aux_span_hom:
  !(C : ('o,'m) cat) M ts G0 D Gn d0 dn.
    derived_span C M ts G0 D Gn d0 dn ==>
    is_category C ==>
    G0 IN C.obj /\ D IN C.obj /\ Gn IN C.obj /\
    d0 IN C.hom D G0 /\ dn IN C.hom D Gn
Proof
  ho_match_mp_tac fagt_6_9_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  strip_tac
  >- fs[fagt_2_10_def]
  >- fs[fagt_2_10_def]
  >- (PairCases_on `p` >> fs[fagt_5_2_def])
  >- (PairCases_on `p` >> gvs[] >> fs[fagt_5_2_def, fagt_A_22_def] >>
      metis_tac[fagt_6_25_c1_aux_hom_comp])
QED

(* aux for 6.14: basis n = 0 with an isomorphic copy of G0 *)
Theorem fagt_6_14_aux_base_iso:
  !(C : ('o,'m) cat) M B Cc u c0 b G H G0' k0 i j.
    is_category C /\ is_adhesive_hlr_category C M /\ H IN C.obj /\
    i IN C.hom G H /\ j IN C.hom H G /\
    C.comp G H G j i = C.id G /\ C.comp H G H i j = C.id H /\
    b IN C.hom B G /\ b IN M /\
    is_pushout C (B,G,Cc,G0') (b,u) (c0,k0) ==>
    ?Gn' kn cn.
      is_extension_diagram C M [] G G0' k0 H Gn' kn /\
      is_pushout C (B,H,Cc,Gn') (C.comp B G H i b,u) (cn,kn) /\
      C.comp B G H i b IN M
Proof
  rpt strip_tac >>
  `B IN C.obj /\ G IN C.obj /\ Cc IN C.obj /\ G0' IN C.obj /\
   k0 IN C.hom G G0' /\ c0 IN C.hom Cc G0'` by fs[fagt_A_17_def] >>
  `iso C G H i` by (rewrite_tac[fagt_A_9_def] >> metis_tac[]) >>
  `C.id G0' IN C.hom G0' G0' /\ C.id B IN C.hom B B` by metis_tac[fagt_2_10_def] >>
  `iso C G0' G0' (C.id G0')` by
    (rewrite_tac[fagt_A_9_def] >> metis_tac[fagt_6_25_c1_aux_id_l]) >>
  `iso C B B (C.id B)` by
    (rewrite_tac[fagt_A_9_def] >> metis_tac[fagt_6_25_c1_aux_id_l]) >>
  qabbrev_tac `kj = C.comp H G G0' k0 j` >>
  `kj IN C.hom H G0'` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp G H G0' kj i = C.comp G G G0' k0 (C.comp G H G j i)` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `C.comp G H G0' kj i = C.comp G G0' G0' (C.id G0') k0` by
    metis_tac[fagt_6_25_c1_aux_id_l, fagt_6_25_c1_aux_id_r] >>
  `is_pushout C (G,H,G0',G0') (i,k0) (C.id G0',kj)` by
    (irule fagt_6_5_c1_aux_isosq >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`G0'`, `kj`, `C.comp Cc G0' G0' (C.id G0') c0`] >>
  rpt conj_tac
  >- (irule (CONJUNCT1 (CONJUNCT2 fagt_6_7_rules)) >> metis_tac[])
  >- (qspecl_then [`C`,`B`,`G`,`Cc`,`G0'`,`H`,`G0'`,`b`,`u`,`c0`,`k0`,`i`,
                   `C.id G0'`,`kj`] mp_tac (CONJUNCT1 fagt_A_21) >>
      asm_rewrite_tac[]) >>
  drule fagt_6_14_aux_M >> strip_tac >>
  `C.comp B B G b (C.id B) = b` by metis_tac[fagt_6_25_c1_aux_id_l] >>
  qpat_x_assum `!A B A' B' f i j. _ ==> C.comp A' B B' j _ IN M`
    (qspecl_then [`B`,`G`,`B`,`H`,`b`,`C.id B`,`i`] mp_tac) >>
  asm_rewrite_tac[]
QED

(* aux for 6.14: the last step of the induction *)
Theorem fagt_6_14_aux_snoc:
  !(C : ('o,'m) cat) M B Cc u b G0 G0' k0 ps D' Gn d1 d2 d3 D
     L K0 R l r Dn Gn1 m k n f g Gn' kn cn.
    is_category C /\ is_adhesive_hlr_category C M /\
    is_direct_trans C M (L,K0,R,l,r) (Gn,Dn,Gn1) (m,k,n,f,g) /\
    is_pullback C (D,Dn,D',Gn) (d1,f) (d3,d2) /\
    b IN C.hom B D /\
    is_extension_diagram C M ps G0 G0' k0 Gn Gn' kn /\
    is_pushout C (B,Gn,Cc,Gn')
      (C.comp B D' Gn d1 (C.comp B D D' d2 b),u) (cn,kn) /\
    C.comp B D' Gn d1 (C.comp B D D' d2 b) IN M ==>
    ?Gn1' kn1 cn1.
      is_extension_diagram C M (ps ++ [(L,K0,R,l,r)]) G0 G0' k0 Gn1 Gn1' kn1 /\
      is_pushout C (B,Gn1,Cc,Gn1')
        (C.comp B D Gn1 (C.comp D Dn Gn1 g d3) b,u) (cn1,kn1) /\
      C.comp B D Gn1 (C.comp D Dn Gn1 g d3) b IN M
Proof
  rpt strip_tac >>
  `is_pushout C (K0,L,Dn,Gn) (l,k) (f,m) /\ is_pushout C (K0,R,Dn,Gn1) (r,k) (g,n) /\
   Gn IN C.obj /\ Dn IN C.obj /\ Gn1 IN C.obj /\ l IN M /\ r IN M /\
   f IN C.hom Dn Gn /\ g IN C.hom Dn Gn1` by fs[fagt_5_2_def, fagt_5_1_def] >>
  `D IN C.obj /\ D' IN C.obj /\ d1 IN C.hom D' Gn /\ d3 IN C.hom D Dn /\
   d2 IN C.hom D D' /\ C.comp D Dn Gn f d3 = C.comp D D' Gn d1 d2` by
    fs[fagt_A_22_def] >>
  `B IN C.obj` by fs[fagt_A_17_def] >>
  drule fagt_6_14_aux_M >> strip_tac >>
  `f IN M /\ g IN M` by metis_tac[] >>
  qabbrev_tac `b2 = C.comp B D Dn d3 b` >>
  `b2 IN C.hom B Dn` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B Dn Gn f b2 = C.comp B D Gn (C.comp D Dn Gn f d3) b` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `C.comp B D Gn (C.comp D D' Gn d1 d2) b =
   C.comp B D' Gn d1 (C.comp B D D' d2 b)` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `C.comp B Dn Gn f b2 = C.comp B D' Gn d1 (C.comp B D D' d2 b)` by metis_tac[] >>
  `b2 IN M` by
    (qpat_x_assum `!A B Cc f g. _ ==> f IN M`
       (qspecl_then [`B`,`Dn`,`Gn`,`b2`,`f`] mp_tac) >> asm_rewrite_tac[]) >>
  qspecl_then [`C`,`M`,`B`,`Cc`,`u`,`Gn`,`Gn'`,`C.comp B Dn Gn f b2`,`cn`,`kn`,
               `L`,`K0`,`R`,`l`,`r`,`Dn`,`Gn1`,`m`,`k`,`n`,`f`,`g`,`b2`]
    mp_tac fagt_6_14_aux_step >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  `C.comp B Dn Gn1 g b2 = C.comp B D Gn1 (C.comp D Dn Gn1 g d3) b` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `C.comp B Dn Gn1 g b2 IN M` by
    (qpat_x_assum `!A B Cc f g. _ ==> C.comp A B Cc g f IN M`
       (qspecl_then [`B`,`Dn`,`Gn1`,`b2`,`g`] mp_tac) >> asm_rewrite_tac[]) >>
  qexistsl_tac [`Gn1'`,`kn1`,`cn1`] >>
  rpt conj_tac
  >- metis_tac[fagt_6_14_aux_append]
  >- metis_tac[] >>
  metis_tac[]
QED

(* aux for 6.14: the stronger claim of the induction, with the pushout (P_n) *)
Theorem fagt_6_14_aux_main:
  !(C : ('o,'m) cat) M ts G0 D Gn d0 dn.
    derived_span C M ts G0 D Gn d0 dn ==>
    is_category C /\ is_adhesive_hlr_category C M ==>
    !B Cc u c0 b G0' k0.
      b IN C.hom B D /\ b IN M /\
      is_pushout C (B,G0,Cc,G0') (C.comp B D G0 d0 b,u) (c0,k0) ==>
      ?Gn' kn cn.
        is_extension_diagram C M (MAP FST ts) G0 G0' k0 Gn Gn' kn /\
        is_pushout C (B,Gn,Cc,Gn') (C.comp B D Gn dn b,u) (cn,kn) /\
        C.comp B D Gn dn b IN M
Proof
  ho_match_mp_tac fagt_6_9_strongind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> rpt gen_tac >> strip_tac
  (* 2 *)
  >- (`B IN C.obj /\ G0' IN C.obj /\ k0 IN C.hom G0 G0'` by fs[fagt_A_17_def] >>
      `C.comp B G0 G0 (C.id G0) b = b` by metis_tac[fagt_6_25_c1_aux_id_r] >>
      qexistsl_tac [`G0'`,`k0`,`c0`] >> simp[] >>
      irule (CONJUNCT1 fagt_6_7_rules) >> metis_tac[])
  >- (`B IN C.obj` by fs[fagt_A_17_def] >>
      `C.comp B G0 G0 (C.id G0) b = b` by metis_tac[fagt_6_25_c1_aux_id_r] >>
      simp[] >> irule fagt_6_14_aux_base_iso >> metis_tac[])
  (* 3 to 5 *)
  >- (PairCases_on `p` >>
      `Gn IN C.obj /\ D IN C.obj /\ dn IN C.hom D Gn /\ p4 IN M /\
       is_pushout C (p1,p2,D,Gn) (p4,k) (dn,n)` by
        fs[fagt_5_2_def, fagt_5_1_def] >>
      `B IN C.obj` by fs[fagt_A_17_def] >>
      drule fagt_6_14_aux_M >> strip_tac >>
      `dn IN M` by metis_tac[] >>
      `C.comp B D Gn dn b IN M` by metis_tac[] >>
      qspecl_then [`C`,`M`,`B`,`Cc`,`u`,`G0`,`G0'`,`C.comp B D G0 d0 b`,`c0`,`k0`,
                   `p0`,`p1`,`p2`,`p3`,`p4`,`D`,`Gn`,`m`,`k`,`n`,`d0`,`dn`,`b`]
        mp_tac fagt_6_14_aux_step >>
      impl_tac >- asm_rewrite_tac[] >>
      strip_tac >> simp[] >> metis_tac[]) >>
  (* 6 to 12 *)
  PairCases_on `p` >>
  `G0 IN C.obj /\ D IN C.obj /\ Gn IN C.obj /\ d0 IN C.hom D G0 /\
   dn IN C.hom D Gn` by metis_tac[fagt_6_14_aux_span_hom] >>
  `is_pushout C (p1,p0,Dn,Gn) (p3,k) (f,m) /\ p3 IN M` by
    fs[fagt_5_2_def, fagt_5_1_def] >>
  `D' IN C.obj /\ d2 IN C.hom D' D` by fs[fagt_A_22_def] >>
  `B IN C.obj` by fs[fagt_A_17_def] >>
  drule fagt_6_14_aux_M >> strip_tac >>
  `f IN M` by metis_tac[] >>
  `d2 IN M` by metis_tac[] >>
  `C.comp B D' D d2 b IN C.hom B D` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B D' D d2 b IN M` by metis_tac[] >>
  `C.comp B D' G0 (C.comp D' D G0 d0 d2) b =
   C.comp B D G0 d0 (C.comp B D' D d2 b)` by metis_tac[fagt_6_25_c1_aux_assoc] >>
  qpat_x_assum `_ ==> !B Cc u c0 b G0' k0. _` mp_tac >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`B`,`Cc`,`u`,`c0`,`C.comp B D' D d2 b`,`G0'`,`k0`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  strip_tac >>
  simp[MAP_SNOC, SNOC_APPEND] >>
  irule fagt_6_14_aux_snoc >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

(* Thm 6.14 p133 l31 | deps: Def 6.7, Def 6.9, Def 6.12, Def 6.1, Def 5.1, Def 5.2, Def 5.4, Lem A.21, Def 4.9, Def 4.13, Def A.17, Def A.22 | proof: book *)
Theorem fagt_6_14:
  !(C : ('o,'m) cat) M ts G0 D Gn d0 dn G0' k0.
    is_category C /\ is_adhesive_hlr_category C M /\
    is_consistent C M ts G0 D Gn d0 dn G0' k0 ==>
    ?Gn' kn. is_extension_diagram C M (MAP FST ts) G0 G0' k0 Gn Gn' kn
Proof
  rpt strip_tac >> fs[fagt_6_12_def, fagt_6_1_def] >>
  (* 1 *)
  drule fagt_6_14_aux_main >> asm_rewrite_tac[] >>
  disch_then (qspecl_then [`B`,`Cc`,`u`,`c`,`b`,`G0'`,`k0`] mp_tac) >>
  asm_rewrite_tac[] >> metis_tac[]
QED
