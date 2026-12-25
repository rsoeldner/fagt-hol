Theory agraph10_4c2

Ancestors agraph10_2 agraph9_15c1 agraph9_14 agraph9_6u1 agraph9_6u1a agraph9_2 agraph8_8 hlr4_11c6 graph2_2 catA_1 pred_set list

(* aux for 10.4-c2: rule 4 of Def 10.2 with the left leg given by an equation *)
Theorem fagt_10_4_c2_aux_snoc:
  !SIG Sd zc TG ts G0 D' Gn d0 d1
    Alg GL tL GK tK GR tR l r Gn1 m Dn k f n g D d2 d3 e.
     attr_derived_span SIG Sd zc TG ts G0 D' Gn d0 d1 /\
     attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
       Gn m Dn k f Gn1 n g /\
     is_pullback (AGraphs_ATG SIG Sd zc TG)
       (D,Dn,D',Gn) (d1,f) (d3,d2) /\
     (AGraphs_ATG SIG Sd zc TG).comp D D' G0 d0 d2 = e ==>
     attr_derived_span SIG Sd zc TG
       (ts ++ [((Alg,(GL,tL),(GK,tK),(GR,tR),l,r),
              (Gn,m,Dn,k,f,Gn1,n,g))])
       G0 D Gn1 e
       ((AGraphs_ATG SIG Sd zc TG).comp D Dn Gn1 g d3)
Proof
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  REWRITE_TAC[GSYM SNOC_APPEND] >>
  irule (cj 4 fagt_10_2_rules) >> metis_tac[]
QED

(* Claim 10.4-c2 p209 l38 | deps: Def 10.2, Ex 9.6 | proof: own *)
Theorem fagt_10_4_c2:
  (FST (FST c915_S)).VG = {} /\ (FST (FST c915_S)).EG = {} /\
  (FST (FST c915_S)).ENA = {} /\ (FST (FST c915_S)).EEA = {} /\
  attr_derived_span mm_sig mm_SD I mm_TG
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
                     (\v. v) (\e. e) (\x. x), c915_AG2))))]
    c915_S c915_S c915_AG2
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S)
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp c915_S c915_AG1 c915_AG2
       (c915_AG1, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
                     (\v. v) (\e. e) (\x. x), c915_AG2))
       (c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x),
                 c915_AG1)))
Proof
  rpt conj_tac >~ [`attr_derived_span`]
  >- (assume_tac fagt_9_15_c1_aux_s1 >> assume_tac fagt_9_15_c1_aux_s2 >>
      `is_category (AGraphs_ATG mm_sig mm_SD I mm_TG)` by
        (irule (cj 1 fagt_9_14_aux_adh) >> simp[fagt_9_6_u1_aux_norm]) >>
      `c915_S IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
       c915_AG1 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
       (c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x), c915_AG1)) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c915_S c915_AG1` by
        (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ c915_S _ _ _ _ _ _ _` mp_tac >>
         REWRITE_TAC[fagt_9_2_def, fagt_2_16_def] >> strip_tac >> ASM_REWRITE_TAC[]) >>
      `attr_derived_span mm_sig mm_SD I mm_TG
         [((mm_T,(mm_addMethod_L,mm_addMethod_tL),(mm_addMethod_K,mm_addMethod_tK),
            (mm_addMethod_R,mm_addMethod_tR),mm_addMethod_k,mm_addMethod_k),
           (c915_S, c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv, c915_S,
            (c915_ob mm_T mm_addMethod_F mm_addMethod_typ {} {},
             (c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv, c915_S)),
            (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S, c915_AG1,
            c915_mor mm_T mm_addMethod_R (\v. v) (\e. e) c915_dv, (c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x), c915_AG1))))]
         c915_S c915_S c915_AG1 ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S) (c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x), c915_AG1))` by
        (irule (cj 3 fagt_10_2_rules) >> first_assum ACCEPT_TAC) >>
      `is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (c915_S,c915_AG1,c915_S,c915_AG1)
         ((c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x), c915_AG1)), (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_AG1)
         ((c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x), c915_AG1)), (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S)` by
        (irule fagt_4_11_c6_aux_pb1 >> ASM_REWRITE_TAC[]) >>
      `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp c915_S c915_S c915_S
         ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S)
         ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S) =
       (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S` by
        metis_tac[fagt_2_10_def] >>
      ONCE_REWRITE_TAC[prove(``!x y. [x; y] = [x] ++ [y]``, simp[])] >>
      irule fagt_10_4_c2_aux_snoc >>
      rpt (first_assum (irule_at Any)))
  >> simp[c915_S_def, c915_ob_def, c915_Fa_def, fagt_9_15_c1_aux_gr]
QED
