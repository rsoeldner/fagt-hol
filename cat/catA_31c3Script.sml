Theory catA_31c3

Ancestors algB_16 algB_15 algB_9 algB_8 algB_7 algB_1 catA_4 catA_1 pred_set

(* Claim A.31-c3 p344 l13 | deps: Def A.30, Def B.9, Def B.13, Def B.15, Fact B.16 | proof: elsewhere *)
Theorem fagt_A_31_c3:
  !SIG. wf_sig SIG ==>
    is_initial (Alg SIG) (term_alg SIG (\s. EMPTY)) /\
    (!A. is_alg SIG A ==>
         is_hom SIG (term_alg SIG (\s. EMPTY)) A (eval_hom SIG A) /\
         (!h. is_hom SIG (term_alg SIG (\s. EMPTY)) A h ==> h = eval_hom SIG A))
Proof
  gen_tac >> strip_tac >>
  conj_tac
  >- (simp[fagt_A_30_def, fagt_B_9_def] >> conj_tac
      >- (simp[] >> metis_tac[fagt_B_16_aux_alg])
      >- (rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >>
          metis_tac[fagt_B_16_aux_evh, fagt_B_16_aux_evu]))
  >- metis_tac[fagt_B_16_aux_evh, fagt_B_16_aux_evu]
QED
