Theory agraph10_12c1

Ancestors agraph10_4c4 agraph10_4c3 agraph10_10 agraph10_9 agraph10_3c2 agraph10_2 agraph11_17 agraph11_11 agraph11_3 agraph8_16 agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph8_8 agraph8_6 agraph8_4 agraph8_1 hlr6_28a hlr6_21c1 hlr6_16 hlr6_14 hlr6_9 hlr6_7 hlr6_4 hlr6_1 hlr6_25c1 hlr5_2 hlr5_1 catA_28c3 graph2_2 catA_1b catA_1 pred_set list

(* aux for 10.12-c1: a morphism into an object with empty graph part has an empty graph part as source *)
Theorem fagt_10_12_c1_aux_empty:
  !SIG Sd zc TG D S f.
    f IN (AGraphs_ATG SIG Sd zc TG).hom D S /\
    (FST (FST S)).VG = {} /\ (FST (FST S)).EG = {} /\
    (FST (FST S)).ENA = {} /\ (FST (FST S)).EEA = {} ==>
    (FST (FST D)).VG = {} /\ (FST (FST D)).EG = {} /\
    (FST (FST D)).ENA = {} /\ (FST (FST D)).EEA = {}
Proof
  rw[fagt_8_8_def, fagt_A_28_c3_aux_3] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, EXTENSION] >>
  metis_tac[]
QED

(* aux for 10.12-c1: the boundary of an initial pushout over k0 : S -> H has empty graph part when S has *)
Theorem fagt_10_12_c1_aux_bound:
  !SIG Sd zc TG S H k0 B Cc b0 u c.
    is_initial_pushout (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      S H k0 B Cc b0 u c /\
    (FST (FST S)).VG = {} /\ (FST (FST S)).EG = {} /\
    (FST (FST S)).ENA = {} /\ (FST (FST S)).EEA = {} ==>
    (FST (FST B)).VG = {} /\ (FST (FST B)).EG = {} /\
    (FST (FST B)).ENA = {} /\ (FST (FST B)).EEA = {}
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_6_1_def] >>
  irule fagt_10_12_c1_aux_empty >> metis_tac[]
QED

(* aux for 10.12-c1: over a derived span (G0 <- G0 -> Gn), the extension of k0 is the pushout of Gn <- G0 -> G0' and a direct transformation via the span *)
Theorem fagt_10_12_c1_aux_gen:
  !(C : ('o,'m) cat) M ts G0 Gn dn H k0 B Cc b0 u c0.
    is_category C /\ is_adhesive_hlr_category C M /\
    derived_span C M ts G0 G0 Gn (C.id G0) dn /\
    is_initial_pushout C M G0 H k0 B Cc b0 u c0 /\
    C.id G0 IN M /\ dn IN M ==>
    ?H' kn r.
      is_extension_diagram C M (MAP FST ts) G0 H k0 Gn H' kn /\
      is_direct_trans C M (G0,G0,Gn,C.id G0,dn) (H,H,H') (k0,k0,kn,C.id H,r) /\
      is_pushout C (G0,Gn,H,H') (dn,k0) (r,kn)
Proof
  rpt strip_tac >>
  `G0 IN C.obj /\ Gn IN C.obj /\ C.id G0 IN C.hom G0 G0 /\ dn IN C.hom G0 Gn` by
    metis_tac[fagt_6_14_aux_span_hom] >>
  `H IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ k0 IN C.hom G0 H /\ b0 IN C.hom B G0 /\
   b0 IN M /\ is_pushout C (B,G0,Cc,H) (b0,u) (c0,k0)` by fs[fagt_6_1_def] >>
  `C.comp B G0 G0 (C.id G0) b0 = b0` by metis_tac[fagt_6_25_c1_aux_id_r] >>
  drule fagt_6_14_aux_main >> asm_rewrite_tac[] >>
  disch_then (qspecl_then [`B`,`Cc`,`u`,`c0`,`b0`,`H`,`k0`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`C`,`B`,`G0`,`Cc`,`H`,`Gn`,`Gn'`,`b0`,`u`,`c0`,`k0`,`dn`,`cn`,`kn`]
    mp_tac fagt_6_16_aux_decomp >>
  asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`Gn'`,`kn`,`r`] >> asm_rewrite_tac[fagt_5_2_def, fagt_5_1_def] >>
  `Gn' IN C.obj /\ r IN C.hom H Gn' /\ kn IN C.hom Gn Gn'` by fs[fagt_A_17_def] >>
  `C.id H IN C.hom H H` by fs[fagt_2_10_def] >>
  asm_rewrite_tac[] >> irule e6_po_id_left >> asm_rewrite_tac[]
QED

(* aux for 10.12-c1: the transformation t : S => AG_1 => AG_2 => AG_3 of Ex 10.4 *)
Definition c1012_t_def:
  c1012_t =
    [((mm_T,(mm_addMethod_L,mm_addMethod_tL),(mm_addMethod_K,mm_addMethod_tK),
         (mm_addMethod_R,mm_addMethod_tR),mm_addMethod_k,mm_addMethod_k),
        (c915_S, c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv, c915_S,
         (c915_ob mm_T mm_addMethod_F mm_addMethod_typ {} {},
          (c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv, c915_S)),
         (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S, c915_AG1,
         c915_mor mm_T mm_addMethod_R (\v. v) (\e. e) c915_dv,
         (c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x),
                   c915_AG1))));
       ((mm_T,(mm_addClass_L,mm_addClass_tL),(mm_addClass_K,mm_addClass_tK),
         (mm_addClass_R,mm_addClass_tR),mm_addClass_k,mm_addClass_k),
        (c915_AG1, c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv, c915_AG1,
         (c915_ob mm_T mm_addClass_F mm_addClass_typ {} {},
          (c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv, c915_AG1)),
         (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_AG1, c915_AG2,
         c915_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. MM_it 5) c915_dv,
         (c915_AG1, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
                       (\v. v) (\e. e) (\x. x), c915_AG2))));
       ((mm_T,(mm_addParameter_L,mm_addParameter_tL),(mm_addParameter_K,mm_addParameter_tK),
         (mm_addParameter_R,mm_addParameter_tR),mm_addParameter_k,mm_addParameter_k),
        (c915_AG2, c1043_m3 mm_addParameter_L, c1043_D2,
         (c1043_ob mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {} {},
          (c1043_m3 mm_addParameter_K, c1043_D2)),
         (c1043_D2, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
                       (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c915_AG2)),
         c1043_AG3, c1043_m3 mm_addParameter_R,
         (c1043_D2, (c1043_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
                       (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_AG3))))]
End

(* aux for 10.12-c1: the right leg of der(t), the inclusion of S into AG_3 *)
Definition c1012_dn_def:
  c1012_dn =
    (c915_S, (c1043_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {})
                (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_AG3))
End

(* k0 IN M' with M' as in Thm 10.11: the book applies Thm 10.11, which needs it (issue formalisation note) *)
(* Claim 10.12-c1 p214 l43 | deps: Thm 10.10, Thm 10.11, Ex 10.4, Def 10.9, Def 10.5 | proof: own *)
Theorem fagt_10_12_c1:
  !M' H k0.
    po_closed_along_M (AGraphs_ATG mm_sig mm_SD I mm_TG) (agraphs_atg_M mm_sig mm_SD I mm_TG) M' /\
    pb_closed_along_M (AGraphs_ATG mm_sig mm_SD I mm_TG) (agraphs_atg_M mm_sig mm_SD I mm_TG) M' /\
    H IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
    k0 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c915_S H /\ k0 IN M' ==>
    (FST (FST c915_S)).VG = {} /\ (FST (FST c915_S)).EG = {} /\
    (FST (FST c915_S)).ENA = {} /\ (FST (FST c915_S)).EEA = {} /\
    attr_derived_span mm_sig mm_SD I mm_TG c1012_t c915_S c915_S c1043_AG3
      ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S) c1012_dn /\
    (!B Cc b0 u c.
       is_initial_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
         (agraphs_atg_M mm_sig mm_SD I mm_TG) c915_S H k0 B Cc b0 u c ==>
       (FST (FST B)).VG = {} /\ (FST (FST B)).EG = {} /\
       (FST (FST B)).ENA = {} /\ (FST (FST B)).EEA = {}) /\
    attr_consistent mm_sig mm_SD I mm_TG c1012_t c915_S c915_S c1043_AG3
      ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S) c1012_dn H k0 /\
    ?H' kn r.
      is_extension_diagram (AGraphs_ATG mm_sig mm_SD I mm_TG)
        (agraphs_atg_M mm_sig mm_SD I mm_TG)
        (MAP ag1010_prod (MAP FST c1012_t)) c915_S H k0 c1043_AG3 H' kn /\
      is_direct_trans (AGraphs_ATG mm_sig mm_SD I mm_TG) (agraphs_atg_M mm_sig mm_SD I mm_TG)
        (c915_S, c915_S, c1043_AG3, (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S, c1012_dn)
        (H,H,H') (k0,k0,kn,(AGraphs_ATG mm_sig mm_SD I mm_TG).id H,r) /\
      is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
        (c915_S,c1043_AG3,H,H') (c1012_dn,k0) (r,kn)
Proof
  rpt gen_tac >> strip_tac >>
  strip_assume_tac fagt_9_6_u1_aux_norm >>
  `is_category (AGraphs_ATG mm_sig mm_SD I mm_TG)` by
    (irule fagt_11_3_aux_cat >> asm_rewrite_tac[]) >>
  `is_adhesive_hlr_category (AGraphs_ATG mm_sig mm_SD I mm_TG)
     (agraphs_atg_M mm_sig mm_SD I mm_TG)` by
    (irule (CONJUNCT2 fagt_11_11) >> asm_rewrite_tac[]) >>
  `is_weak_adhesive_hlr_category (AGraphs_ATG mm_sig mm_SD I mm_TG)
     (agraphs_atg_M mm_sig mm_SD I mm_TG)` by metis_tac[fagt_6_4_aux_adh_weak] >>
  strip_assume_tac (REWRITE_RULE [GSYM c1012_t_def, GSYM c1012_dn_def] fagt_10_4_c4) >>
  drule fagt_10_10_aux_span >> strip_tac >>
  `c915_S IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by
    metis_tac[fagt_6_14_aux_span_hom] >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S IN agraphs_atg_M mm_sig mm_SD I mm_TG` by
    (REWRITE_TAC[fagt_8_16_aux_10] >> irule (cj 2 fagt_10_3_c2_aux_idM) >>
     simp[INJ_DEF]) >>
  `c1012_dn IN agraphs_atg_M mm_sig mm_SD I mm_TG` by
    metis_tac[fagt_6_28_aux_span_M] >>
  `?B Cc b0 u c. is_initial_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (agraphs_atg_M mm_sig mm_SD I mm_TG) c915_S H k0 B Cc b0 u c` by
    (irule (CONJUNCT2 fagt_11_17) >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> irule fagt_10_12_c1_aux_bound >> metis_tac[])
  >- (REWRITE_TAC[fagt_10_9_def] >> asm_rewrite_tac[] >>
      qexistsl_tac [`B`,`Cc`,`b0`,`u`,`c`,`b0`] >> asm_rewrite_tac[] >>
      `b0 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom B c915_S /\
       b0 IN agraphs_atg_M mm_sig mm_SD I mm_TG /\
       B IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[fagt_6_1_def] >>
      asm_rewrite_tac[] >> metis_tac[fagt_6_25_c1_aux_id_r]) >>
  qspecl_then [`AGraphs_ATG mm_sig mm_SD I mm_TG`,`agraphs_atg_M mm_sig mm_SD I mm_TG`,
               `MAP ag1010_step c1012_t`,`c915_S`,`c1043_AG3`,`c1012_dn`,`H`,`k0`,
               `B`,`Cc`,`b0`,`u`,`c`] mp_tac fagt_10_12_c1_aux_gen >>
  asm_rewrite_tac[fagt_10_10_aux_fst]
QED
