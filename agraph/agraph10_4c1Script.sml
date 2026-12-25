Theory agraph10_4c1

Ancestors agraph10_2 agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph8_8 catA_1 pred_set

(* Claim 10.4-c1 p209 l29 | deps: Def 10.2, Ex 9.6 | proof: own *)
Theorem fagt_10_4_c1:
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
                 c915_AG1))))]
    c915_S c915_S c915_AG1
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S)
    (c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x), c915_AG1))
Proof
  conj_tac >- simp[c915_S_def, c915_ob_def, c915_Fa_def, fagt_9_15_c1_aux_gr] >>
  conj_tac >- simp[c915_S_def, c915_ob_def, c915_Fa_def, fagt_9_15_c1_aux_gr] >>
  conj_tac >- simp[c915_S_def, c915_ob_def, c915_Fa_def, fagt_9_15_c1_aux_gr] >>
  conj_tac >- simp[c915_S_def, c915_ob_def, c915_Fa_def, fagt_9_15_c1_aux_gr] >>
  irule (List.nth (CONJUNCTS fagt_10_2_rules, 2)) >>
  ACCEPT_TAC fagt_9_15_c1_aux_s1
QED
