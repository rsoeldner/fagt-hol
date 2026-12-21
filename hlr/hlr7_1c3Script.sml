Theory hlr7_1c3

Ancestors hlr6_29u1 graph2_2 catA_1

(* Claim 7.1-c3 p152 l26 | deps: Def A.15, Assum 6.29-u1 | proof: book *)
Theorem fagt_7_1_c3:
  !(C : ('o,'m) cat) M.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) ==>
    has_weak_epi_mprime_factorization C (\f. T) /\
    mprime_comp_decomp_closed C (\f. T) /\
    mprime_pushpull_closed_along_M C M (\f. T)
Proof
  rpt strip_tac >>
  `has_weak_epi_mprime_factorization C (\f. T)` by (
    simp[fagt_6_29_u1_epi_def] >>
    rpt gen_tac >> strip_tac >>
    qexistsl_tac [`A`, `C.id A`, `f`] >>
    metis_tac[fagt_2_13_def, fagt_2_10_def]) >>
  `mprime_comp_decomp_closed C (\f. T)` by (
    simp[fagt_6_29_u1_comp_def]) >>
  `mprime_pushpull_closed_along_M C M (\f. T)` by (
    simp[fagt_6_29_u1_pp_def]) >>
  simp[]
QED
