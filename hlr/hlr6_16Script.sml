Theory hlr6_16

Ancestors hlr6_5 hlr4_27 hlr6_5u1 hlr6_5c1 hlr6_4 hlr6_14 hlr6_25c1 hlr6_12 hlr6_9 hlr6_7 hlr6_6u1 hlr6_1 hlr5_2 hlr5_1 hlr4_13 hlr4_4 graph2_2 graph2_2b catA_1b catA_1 pred_set list

(* aux for 6.16: base case n = 1, items 1-3 from Lemma 6.5 on the pushouts (7), (8) *)
Theorem fagt_6_16_aux_base:
  !(C : ('o,'m) cat) M M' G G' G1 G1' D D' B Cc k f g d f' g' k1 b0 u c0.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    po_closed_along_M C M M' /\ pb_closed_along_M C M M' /\
    (!X Y h. X IN C.obj /\ Y IN C.obj /\ h IN C.hom X Y /\ h IN M' ==>
             ?B0 C0 b1 u0 c1. is_initial_pushout C M X Y h B0 C0 b1 u0 c1) /\
    is_initial_pushout C M G G' k B Cc b0 u c0 /\ k IN M' /\
    is_pushout C (D,G,D',G') (f,d) (f',k) /\ f IN M /\
    is_pushout C (D,G1,D',G1') (g,d) (g',k1) /\ g IN M ==>
    ?b c'. b IN C.hom B D /\ b IN M /\ C.comp B D G f b = b0 /\
           d IN M' /\ k1 IN M' /\
           is_initial_pushout C M D D' d B Cc b u c' /\
           is_initial_pushout C M G1 G1' k1 B Cc
             (C.comp B D G1 g b) u (C.comp Cc D' G1' g' c')
Proof
  rpt strip_tac >>
  qspecl_then [`C`,`M`,`M'`,`G`,`G'`,`G1`,`G1'`,`D`,`D'`,`B`,`Cc`,`k`,`f`,`g`,
                `d`,`f'`,`g'`,`k1`,`b0`,`u`,`c0`] mp_tac fagt_6_5 >>
  impl_tac >- simp[] >> metis_tac[]
QED

(* aux for 6.16: a pushout over a composite splits off the pushout of the first part *)
Theorem fagt_6_16_aux_decomp:
  !(C : ('o,'m) cat) B D Cc X E Y b u c h e cF kF.
    is_category C /\ is_pushout C (B,D,Cc,X) (b,u) (c,h) /\ e IN C.hom D E /\
    is_pushout C (B,E,Cc,Y) (C.comp B D E e b,u) (cF,kF) ==>
    ?r. is_pushout C (D,E,X,Y) (e,h) (r,kF)
Proof
  rpt strip_tac >>
  `B IN C.obj /\ D IN C.obj /\ Cc IN C.obj /\ X IN C.obj /\ b IN C.hom B D /\
   u IN C.hom B Cc /\ c IN C.hom Cc X /\ h IN C.hom D X` by fs[fagt_A_17_def] >>
  `E IN C.obj /\ Y IN C.obj /\ cF IN C.hom Cc Y /\ kF IN C.hom E Y /\
   C.comp B Cc Y cF u = C.comp B E Y kF (C.comp B D E e b)` by fs[fagt_A_17_def] >>
  `C.comp D E Y kF e IN C.hom D Y` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B D Y (C.comp D E Y kF e) b = C.comp B E Y kF (C.comp B D E e b)` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `?r. r IN C.hom X Y /\ C.comp D X Y r h = C.comp D E Y kF e /\
       C.comp Cc X Y r c = cF` by
    (qpat_x_assum `is_pushout C (B,D,Cc,X) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     first_x_assum (qspecl_then [`Y`,`C.comp D E Y kF e`,`cF`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> metis_tac[]) >>
  qexists_tac `r` >>
  qspecl_then [`C`,`B`,`D`,`Cc`,`X`,`E`,`Y`,`b`,`u`,`c`,`h`,`e`,`r`,`kF`]
    mp_tac (CONJUNCT2 fagt_A_21) >>
  impl_tac >- asm_rewrite_tac[] >> simp[]
QED

(* aux for 6.16: one step of t extended along k to a step of t', as in Def 6.7 *)
Definition fagt_6_16_aux_step_def:
  is_extension_step C M (L,K0,R,l,r) (G,D,H) (m,j,n,f,g) G' k H' k1 <=>
    ?D' d f' g'.
      is_direct_trans C M (L,K0,R,l,r) (G,D,H) (m,j,n,f,g) /\
      is_direct_trans C M (L,K0,R,l,r) (G',D',H')
        (C.comp L G G' k m, C.comp K0 D D' d j, C.comp R H H' k1 n, f', g') /\
      k IN C.hom G G' /\ k1 IN C.hom H H' /\ d IN C.hom D D' /\
      is_pushout C (D,G,D',G') (f,d) (f',k) /\
      is_pushout C (D,H,D',H') (g,d) (g',k1)
End

(* aux for 6.16: the extension diagram of Def 6.7 over the transformation t itself, built like its derived span in Def 6.9 *)
Inductive fagt_6_16_aux_over:
  (!C M G G' k. G IN C.obj /\ G' IN C.obj /\ k IN C.hom G G' ==>
     is_extension_over C M [] G G G (C.id G) (C.id G) G' k G' k) /\
  (!C M G H G' H' k kn i j i'.
     G IN C.obj /\ H IN C.obj /\ i IN C.hom G H /\ j IN C.hom H G /\
     C.comp G H G j i = C.id G /\ C.comp H G H i j = C.id H /\
     k IN C.hom G G' /\ kn IN C.hom H H' /\ iso C G' H' i' /\
     C.comp G H H' kn i = C.comp G G' H' i' k ==>
     is_extension_over C M [] G G H (C.id G) i G' k H' kn) /\
  (!C M L K0 R l r G D H m j n f g G' k H' k1.
     is_extension_step C M (L,K0,R,l,r) (G,D,H) (m,j,n,f,g) G' k H' k1 ==>
     is_extension_over C M [((L,K0,R,l,r),(G,D,H),(m,j,n,f,g))] G D H f g G' k H' k1) /\
  (!C M ts G0 D' Gn d0 d1 G0' k0 Gn' kn L K0 R l r Dn Gn1 m j n f g Gn1' kn1 D d2 d3.
     is_extension_over C M ts G0 D' Gn d0 d1 G0' k0 Gn' kn /\
     is_extension_step C M (L,K0,R,l,r) (Gn,Dn,Gn1) (m,j,n,f,g) Gn' kn Gn1' kn1 /\
     is_pullback C (D,Dn,D',Gn) (d1,f) (d3,d2) ==>
     is_extension_over C M (SNOC ((L,K0,R,l,r),(Gn,Dn,Gn1),(m,j,n,f,g)) ts) G0 D Gn1
       (C.comp D D' G0 d0 d2) (C.comp D Dn Gn1 g d3) G0' k0 Gn1' kn1)
End

(* aux for 6.16: the span of a step lies in M *)
Theorem fagt_6_16_aux_step_M:
  !(C : ('o,'m) cat) M L K0 R l r G D H m j n f g G' k H' k1.
    is_weak_adhesive_hlr_category C M /\
    is_extension_step C M (L,K0,R,l,r) (G,D,H) (m,j,n,f,g) G' k H' k1 ==>
    f IN M /\ g IN M /\ f IN C.hom D G /\ g IN C.hom D H /\
    G IN C.obj /\ D IN C.obj /\ H IN C.obj
Proof
  rpt gen_tac >> rewrite_tac[fagt_6_16_aux_step_def] >> strip_tac >>
  `is_pushout C (K0,L,D,G) (l,j) (f,m) /\ is_pushout C (K0,R,D,H) (r,j) (g,n) /\
   l IN M /\ r IN M /\ f IN C.hom D G /\ g IN C.hom D H /\
   G IN C.obj /\ D IN C.obj /\ H IN C.obj` by fs[fagt_5_2_def, fagt_5_1_def] >>
  metis_tac[fagt_6_5_u1_aux_po_M]
QED

(* aux for 6.16: step of the induction, the pushouts (11) and (12) *)
Theorem fagt_6_16_aux_snoc:
  !(C : ('o,'m) cat) M M' B Cc b0 u c0 G0 G0' k0 D' Gn Gn' kn d0 d1 b' cn
     Dn Dn' Gn1 Gn1' kn1 f g d f' g' D d2 d3.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    pb_closed_along_M C M M' /\
    is_pushout C (B,G0,Cc,G0') (b0,u) (c0,k0) /\
    d0 IN C.hom D' G0 /\ d1 IN M /\
    b' IN C.hom B D' /\ C.comp B D' G0 d0 b' = b0 /\
    is_initial_pushout C M Gn Gn' kn B Cc (C.comp B D' Gn d1 b') u cn /\ kn IN M' /\
    is_pushout C (Dn,Gn,Dn',Gn') (f,d) (f',kn) /\ f IN M /\
    is_pushout C (Dn,Gn1,Dn',Gn1') (g,d) (g',kn1) /\
    is_pullback C (D,Dn,D',Gn) (d1,f) (d3,d2) ==>
    ?X h l' r'.
      is_pushout C (D,G0,X,G0') (C.comp D D' G0 d0 d2,h) (l',k0) /\
      is_pushout C (D,Gn1,X,Gn1') (C.comp D Dn Gn1 g d3,h) (r',kn1)
Proof
  rpt strip_tac >>
  (* 8 *)
  qspecl_then [`C`,`M`,`M'`,`Gn`,`Gn'`,`Dn`,`Dn'`,`B`,`Cc`,`kn`,`d`,`f`,`f'`,
               `C.comp B D' Gn d1 b'`,`u`,`cn`] mp_tac fagt_6_5_u1 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`b2`,`c2`] strip_assume_tac) >>
  `is_pushout C (B,Dn,Cc,Dn') (b2,u) (c2,d)` by fs[fagt_6_1_def] >>
  `D IN C.obj /\ Dn IN C.obj /\ D' IN C.obj /\ Gn IN C.obj /\
   d1 IN C.hom D' Gn /\ f IN C.hom Dn Gn /\ d3 IN C.hom D Dn /\
   d2 IN C.hom D D'` by fs[fagt_A_22_def] >>
  `B IN C.obj /\ G0 IN C.obj /\ Cc IN C.obj /\ u IN C.hom B Cc` by
    fs[fagt_A_17_def] >>
  `Gn1 IN C.obj /\ g IN C.hom Dn Gn1` by fs[fagt_A_17_def] >>
  `?b. b IN C.hom B D /\ C.comp B D Dn d3 b = b2 /\ C.comp B D D' d2 b = b'` by
    (qpat_x_assum `is_pullback _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
     first_x_assum (qspecl_then [`B`,`b2`,`b'`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> metis_tac[]) >>
  `d3 IN M` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >> metis_tac[]) >>
  `b IN M` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
     qpat_x_assum `!A B Cc f g. _ ==> f IN M`
       (qspecl_then [`B`,`D`,`Dn`,`b`,`d3`] mp_tac) >> asm_rewrite_tac[]) >>
  (* 9 *)
  `?X c h. is_pushout C (B,D,Cc,X) (b,u) (c,h)` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >> metis_tac[]) >>
  `C.comp D D' G0 d0 d2 IN C.hom D G0 /\ C.comp D Dn Gn1 g d3 IN C.hom D Gn1` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B D G0 (C.comp D D' G0 d0 d2) b = b0` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  (* 10 *)
  `C.comp B D Gn1 (C.comp D Dn Gn1 g d3) b = C.comp B Dn Gn1 g b2` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `is_pushout C (B,Gn1,Cc,Gn1') (C.comp B Dn Gn1 g b2,u)
     (C.comp Cc Dn' Gn1' g' c2,kn1)` by
    (qspecl_then [`C`,`B`,`Dn`,`Cc`,`Dn'`,`Gn1`,`Gn1'`,`b2`,`u`,`c2`,`d`,`g`,`g'`,`kn1`]
       mp_tac (CONJUNCT1 fagt_A_21) >> asm_rewrite_tac[]) >>
  (* 9, 11 *)
  qexistsl_tac [`X`,`h`] >>
  `?l'. is_pushout C (D,G0,X,G0') (C.comp D D' G0 d0 d2,h) (l',k0)` by
    (irule fagt_6_16_aux_decomp >> metis_tac[]) >>
  `?r'. is_pushout C (D,Gn1,X,Gn1') (C.comp D Dn Gn1 g d3,h) (r',kn1)` by
    (irule fagt_6_16_aux_decomp >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 6.16: identities at both ends of an M-morphism lie in M *)
Theorem fagt_6_16_aux_id_M:
  !(C : ('o,'m) cat) M A B f.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\ f IN M ==>
    C.id A IN M /\ C.id B IN M
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  `mono C A B f` by metis_tac[] >>
  `is_pullback C (A,A,A,B) (f,f) (C.id A,C.id A) /\
   is_pushout C (A,B,A,B) (f,C.id A) (f,C.id B)` by metis_tac[fagt_4_27] >>
  `C.id A IN M` by
    (qpat_x_assum `!A B Cc D f g f' g'. is_pullback _ _ _ _ /\ _ ==> _`
       (qspecl_then [`A`,`A`,`A`,`B`,`f`,`f`,`C.id A`,`C.id A`] mp_tac) >>
     asm_rewrite_tac[]) >>
  `is_pushout C (A,A,B,B) (C.id A,f) (C.id B,f)` by metis_tac[fagt_2_27_aux_6] >>
  qpat_x_assum `!A B Cc D m f n g. is_pushout _ _ _ _ /\ _ ==> (_ ==> _) /\ _`
    (qspecl_then [`A`,`A`,`B`,`B`,`C.id A`,`f`,`C.id B`,`f`] mp_tac) >>
  asm_rewrite_tac[]
QED

(* aux for 6.16: an extension over t has the derived span of t and is an extension diagram *)
Theorem fagt_6_16_aux_sound:
  !(C : ('o,'m) cat) M ts G0 D Gn d0 dn G0' k0 Gn' kn.
    is_extension_over C M ts G0 D Gn d0 dn G0' k0 Gn' kn ==>
    is_category C ==>
    derived_span C M ts G0 D Gn d0 dn /\
    is_extension_diagram C M (MAP FST ts) G0 G0' k0 Gn Gn' kn
Proof
  ho_match_mp_tac fagt_6_16_aux_over_ind >> rpt conj_tac
  >- (qx_genl_tac [`C`,`M`,`G0`,`G0'`,`k0`] >> strip_tac >> strip_tac >> conj_tac
      >- (irule (CONJUNCT1 fagt_6_9_rules) >> asm_rewrite_tac[]) >>
      simp[] >> irule (CONJUNCT1 fagt_6_7_rules) >> asm_rewrite_tac[])
  >- (qx_genl_tac [`C`,`M`,`G0`,`Gn`,`G0'`,`Gn'`,`k0`,`kn`,`dn`,`j`,`i'`] >>
      strip_tac >> strip_tac >> conj_tac
      >- (irule (CONJUNCT1 (CONJUNCT2 fagt_6_9_rules)) >> metis_tac[]) >>
      simp[] >> irule (CONJUNCT1 (CONJUNCT2 fagt_6_7_rules)) >>
      asm_rewrite_tac[] >>
      `iso C G0 Gn dn` by (rewrite_tac[fagt_A_9_def] >> metis_tac[]) >>
      metis_tac[])
  >- (qx_genl_tac [`C`,`M`,`L`,`K0`,`R`,`l`,`r`,`G0`,`D`,`Gn`,`m`,`j`,`n`,`d0`,`dn`,`G0'`,`k0`,`Gn'`,`kn`] >>
      strip_tac >> strip_tac >>
      qpat_x_assum `is_extension_step _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [fagt_6_16_aux_step_def]) >>
      conj_tac
      >- (irule (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >>
          asm_rewrite_tac[]) >>
      simp[] >>
      `Gn IN C.obj /\ Gn' IN C.obj` by fs[fagt_A_17_def] >>
      `is_extension_diagram C M [] Gn Gn' kn Gn Gn' kn` by
        (irule (CONJUNCT1 fagt_6_7_rules) >> asm_rewrite_tac[]) >>
      irule (CONJUNCT2 (CONJUNCT2 fagt_6_7_rules)) >> metis_tac[]) >>
  qx_genl_tac [`C`,`M`,`ts`,`G0`,`D'`,`Gn`,`d0`,`d1`,`G0'`,`k0`,`Gn'`,`kn`,`L`,`K0`,`R`,`l`,`r`,
               `Dn`,`Gn1`,`m`,`j`,`n`,`f`,`g`,`Gn1'`,`kn1`,`D`,`d2`,`d3`] >>
  strip_tac >> strip_tac >>
  qpat_x_assum `is_extension_step _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_6_16_aux_step_def]) >>
  qpat_x_assum `is_category C ==> _` mp_tac >> asm_rewrite_tac[] >> strip_tac >>
  conj_tac
  >- (irule (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >> metis_tac[]) >>
  simp[MAP_SNOC, SNOC_APPEND] >>
  `Gn1 IN C.obj /\ Gn1' IN C.obj` by fs[fagt_A_17_def] >>
  `is_extension_diagram C M [] Gn1 Gn1' kn1 Gn1 Gn1' kn1` by
    (irule (CONJUNCT1 fagt_6_7_rules) >> asm_rewrite_tac[]) >>
  `is_extension_diagram C M [(L,K0,R,l,r)] Gn Gn' kn Gn1 Gn1' kn1` by
    (irule (CONJUNCT2 (CONJUNCT2 fagt_6_7_rules)) >> metis_tac[]) >>
  metis_tac[fagt_6_14_aux_append]
QED

(* aux for 6.16: the pushouts (3), (4) over the derived span, by induction on t *)
Theorem fagt_6_16_aux_main:
  !(C : ('o,'m) cat) M ts G0 D Gn d0 dn G0' k0 Gn' kn.
    is_extension_over C M ts G0 D Gn d0 dn G0' k0 Gn' kn ==>
    !M' B Cc b0 u c0.
      is_category C /\ is_weak_adhesive_hlr_category C M /\
      po_closed_along_M C M M' /\ pb_closed_along_M C M M' /\
      (!X Y h. X IN C.obj /\ Y IN C.obj /\ h IN C.hom X Y /\ h IN M' ==>
               ?B0 C0 b1 u0 c1. is_initial_pushout C M X Y h B0 C0 b1 u0 c1) /\
      is_initial_pushout C M G0 G0' k0 B Cc b0 u c0 /\ k0 IN M' ==>
      ?D' h l' r'.
        is_pushout C (D,G0,D',G0') (d0,h) (l',k0) /\
        is_pushout C (D,Gn,D',Gn') (dn,h) (r',kn) /\
        d0 IN M /\ dn IN M
Proof
  ho_match_mp_tac fagt_6_16_aux_over_ind >> rpt conj_tac
  (* 5 *)
  >- (qx_genl_tac [`C`,`M`,`G0`,`G0'`,`k0`] >> strip_tac >> rpt gen_tac >> strip_tac >>
      `B IN C.obj /\ b0 IN C.hom B G0 /\ b0 IN M` by fs[fagt_6_1_def] >>
      `C.id G0 IN M` by metis_tac[fagt_6_16_aux_id_M] >>
      `is_pushout C (G0,G0',G0,G0') (k0,C.id G0) (k0,C.id G0')` by
        metis_tac[fagt_4_27] >>
      qexistsl_tac [`G0'`,`k0`,`C.id G0'`,`C.id G0'`] >> asm_rewrite_tac[] >>
      metis_tac[fagt_2_27_aux_6])
  >- (qx_genl_tac [`C`,`M`,`G0`,`Gn`,`G0'`,`Gn'`,`k0`,`kn`,`dn`,`j`,`i'`] >>
      strip_tac >> rpt gen_tac >> strip_tac >>
      `B IN C.obj /\ b0 IN C.hom B G0 /\ b0 IN M` by fs[fagt_6_1_def] >>
      `C.id G0 IN M` by metis_tac[fagt_6_16_aux_id_M] >>
      `G0' IN C.obj /\ Gn' IN C.obj` by fs[fagt_A_9_def] >>
      `is_pushout C (G0,G0',G0,G0') (k0,C.id G0) (k0,C.id G0')` by
        metis_tac[fagt_4_27] >>
      `iso C G0 Gn dn` by (rewrite_tac[fagt_A_9_def] >> metis_tac[]) >>
      `iso C G0 G0 (C.id G0)` by
        (rewrite_tac[fagt_A_9_def] >>
         metis_tac[fagt_6_25_c1_aux_id_l, fagt_2_10_def]) >>
      `C.id G0 IN C.hom G0 G0` by metis_tac[fagt_2_10_def] >>
      `C.comp G0 G0 G0 (C.id G0) (C.id G0) = C.id G0 /\
       C.comp G0 G0 Gn dn (C.id G0) = dn` by metis_tac[fagt_6_25_c1_aux_id_l] >>
      `dn IN M` by
        (qpat_x_assum `is_weak_adhesive_hlr_category C M`
           (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
         qpat_x_assum `!A B A' B' f i j. _ ==> C.comp A' B B' j _ IN M`
           (qspecl_then [`G0`,`G0`,`G0`,`Gn`,`C.id G0`,`C.id G0`,`dn`] mp_tac) >>
         asm_rewrite_tac[]) >>
      `is_pushout C (G0,Gn,G0',Gn') (dn,k0) (i',kn)` by
        (irule fagt_6_5_c1_aux_isosq >> asm_rewrite_tac[]) >>
      qexistsl_tac [`G0'`,`k0`,`C.id G0'`,`i'`] >> asm_rewrite_tac[] >>
      metis_tac[fagt_2_27_aux_6])
  (* 2, 3 *)
  >- (qx_genl_tac [`C`,`M`,`L`,`K0`,`R`,`l`,`r`,`G0`,`D`,`Gn`,`m`,`j`,`n`,`d0`,`dn`,`G0'`,`k0`,`Gn'`,`kn`] >>
      strip_tac >> rpt gen_tac >> strip_tac >>
      drule_all fagt_6_16_aux_step_M >> strip_tac >>
      qpat_x_assum `is_extension_step _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [fagt_6_16_aux_step_def]) >>
      qexistsl_tac [`D'`,`d`,`f'`,`g'`] >> asm_rewrite_tac[]) >>
  (* 6, 7 *)
  qx_genl_tac [`C`,`M`,`ts`,`G0`,`D'`,`Gn`,`d0`,`d1`,`G0'`,`k0`,`Gn'`,`kn`,`L`,`K0`,`R`,`l`,`r`,
               `Dn`,`Gn1`,`m`,`j`,`n`,`f`,`g`,`Gn1'`,`kn1`,`D`,`d2`,`d3`] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`M'`,`B`,`Cc`,`b0`,`u`,`c0`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`X1`,`h1`,`l1`,`r1`] strip_assume_tac) >>
  qspecl_then [`C`,`M`,`M'`,`G0`,`G0'`,`Gn`,`Gn'`,`D'`,`X1`,`B`,`Cc`,`k0`,`d0`,`d1`,
               `h1`,`l1`,`r1`,`kn`,`b0`,`u`,`c0`] mp_tac fagt_6_16_aux_base >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`b1`,`c1`] strip_assume_tac) >>
  drule_all fagt_6_16_aux_step_M >> strip_tac >>
  qpat_x_assum `is_extension_step _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_6_16_aux_step_def]) >>
  `D IN C.obj /\ D' IN C.obj /\ d3 IN C.hom D Dn /\ d2 IN C.hom D D'` by
    fs[fagt_A_22_def] >>
  `G0 IN C.obj /\ d0 IN C.hom D' G0` by fs[fagt_A_17_def] >>
  `d2 IN M /\ d3 IN M` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >> metis_tac[]) >>
  `C.comp D D' G0 d0 d2 IN M /\ C.comp D Dn Gn1 g d3 IN M` by
    metis_tac[fagt_6_5_u1_aux_M_comp] >>
  asm_rewrite_tac[] >>
  (* 8 to 11 *)
  irule fagt_6_16_aux_snoc >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  `is_pushout C (B,G0,Cc,G0') (b0,u) (c0,k0)` by fs[fagt_6_1_def] >>
  metis_tac[]
QED

(* Thm 6.16 p136 l7 | deps: Def 6.1, Lem 6.5, Def 6.6-u1, Def 6.7, Def 6.9, Def 6.12, Def 5.2, Def 5.4, Thm 4.26, Def 4.9, Def 4.13, Lem A.21, Def A.17, Def A.22 | proof: book *)
Theorem fagt_6_16:
  !(C : ('o,'m) cat) M M' ts G0 D Gn d0 dn G0' k0 Gn' kn B Cc b0 u c0.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    po_closed_along_M C M M' /\ pb_closed_along_M C M M' /\
    (!X Y h. X IN C.obj /\ Y IN C.obj /\ h IN C.hom X Y /\ h IN M' ==>
             ?B0 C0 b1 u0 c1. is_initial_pushout C M X Y h B0 C0 b1 u0 c1) /\
    is_extension_over C M ts G0 D Gn d0 dn G0' k0 Gn' kn /\
    is_initial_pushout C M G0 G0' k0 B Cc b0 u c0 /\ k0 IN M' ==>
    derived_span C M ts G0 D Gn d0 dn /\
    is_extension_diagram C M (MAP FST ts) G0 G0' k0 Gn Gn' kn /\
    is_consistent C M ts G0 D Gn d0 dn G0' k0 /\
    ?b D' h l' r' c cn.
      b IN C.hom B D /\ b IN M /\ C.comp B D G0 d0 b = b0 /\
      is_pushout C (D,G0,D',G0') (d0,h) (l',k0) /\
      is_pushout C (D,Gn,D',Gn') (dn,h) (r',kn) /\
      h IN M' /\ kn IN M' /\
      is_initial_pushout C M D D' h B Cc b u c /\
      is_initial_pushout C M Gn Gn' kn B Cc (C.comp B D Gn dn b) u cn
Proof
  rpt gen_tac >>
  disch_then (fn th => assume_tac (CONJUNCT1 (CONJUNCT2 th)) >>
                       strip_assume_tac (CONJUNCT1 th) >>
                       strip_assume_tac (CONJUNCT2 (CONJUNCT2 th))) >>
  `is_weak_adhesive_hlr_category C M` by metis_tac[fagt_6_4_aux_adh_weak] >>
  qpat_x_assum `_ \/ _` kall_tac >>
  (* 1 *)
  drule fagt_6_16_aux_sound >> asm_rewrite_tac[] >> strip_tac >>
  drule fagt_6_16_aux_main >>
  disch_then (qspecl_then [`M'`,`B`,`Cc`,`b0`,`u`,`c0`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`X`,`h`,`l1`,`r1`] strip_assume_tac) >>
  (* 4, 12 *)
  qspecl_then [`C`,`M`,`M'`,`G0`,`G0'`,`Gn`,`Gn'`,`D`,`X`,`B`,`Cc`,`k0`,`d0`,`dn`,
               `h`,`l1`,`r1`,`kn`,`b0`,`u`,`c0`] mp_tac fagt_6_16_aux_base >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`b`,`c`] strip_assume_tac) >>
  `G0' IN C.obj /\ k0 IN C.hom G0 G0'` by fs[fagt_6_1_def] >>
  asm_rewrite_tac[fagt_6_12_def] >> metis_tac[]
QED
