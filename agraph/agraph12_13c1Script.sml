Theory agraph12_13c1

Ancestors agraph12_10c1 agraph9_6u1 agraph9_6u1a agraph4_11c9 agraph4_11c8 agraph9_1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 hlr4_27 catA_1 graph2_2 pred_set

(* aux for 12.13-c1: K and L of addParameter as objects of AGraphs_ATG *)
Definition c1213_K_def:
  c1213_K = ((mm_addParameter_K, mm_T), mm_addParameter_tK)
End

(* aux for 12.13-c1 *)
Definition c1213_L_def:
  c1213_L = ((mm_addParameter_L, mm_T), mm_addParameter_tL)
End

(* aux for 12.13-c1: r : K -> R and l : K -> L of addParameter as morphisms of AGraphs_ATG *)
Definition c1213_r_def:
  c1213_r = (c1213_K, (mm_addParameter_k, c1210_R))
End

(* aux for 12.13-c1 *)
Definition c1213_l_def:
  c1213_l = (c1213_K, (mm_addParameter_k, c1213_L))
End

(* aux for 12.13-c1: K, L, R are objects and l, r are morphisms *)
Theorem fagt_12_13_c1_aux_homs:
  c1213_K IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c1213_L IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c1210_R IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c1213_r IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1213_K c1210_R /\
  c1213_l IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1213_K c1213_L
Proof
  assume_tac fagt_9_6_u1_aux_addParameter >>
  fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def] >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  simp[c1213_K_def, c1213_L_def, c1210_R_def, c1213_r_def, c1213_l_def,
       fagt_4_11_c8_aux_hom, fagt_8_7_mor_def] >>
  fs[fagt_8_7_def, fagt_8_8_def, fagt_A_5_def]
QED

(* aux for 12.13-c1: s : R -> S_1 of Ex 12.10 is the identity of R *)
Theorem fagt_12_13_c1_aux_s1:
  c1210_s1 = (AGraphs_ATG mm_sig mm_SD I mm_TG).id c1210_R
Proof
  simp[c1210_s1_def, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, mm_inc_def, c1210_R_def]
QED

(* Claim 12.13-c1 p247 l32 | deps: Def 12.11, Ex 12.10, Ex 9.6, Thm 4.26 | proof: own *)
Theorem fagt_12_13_c1:
  ?Z z zs.
    is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (c1213_K, c1210_R, Z, c1210_R) (c1213_r, z) (zs, c1210_s1) /\
    FST (FST Z) = FST (FST c1213_K) /\ SND (FST Z) = SND (FST c1210_R) /\
    ?Y y1 y2.
      is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
        (c1213_K, c1213_L, Z, Y) (c1213_l, z) (y1, y2) /\
      FST (FST Y) = FST (FST c1213_L) /\ SND (FST Y) = SND (FST c1210_R)
Proof
  assume_tac fagt_12_13_c1_aux_homs >>
  `is_category (AGraphs_ATG mm_sig mm_SD I mm_TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  qexistsl_tac [`c1213_K`, `(AGraphs_ATG mm_sig mm_SD I mm_TG).id c1213_K`, `c1213_r`] >>
  simp[fagt_12_13_c1_aux_s1] >> conj_tac
  >- metis_tac[fagt_4_27] >>
  conj_tac >- simp[c1213_K_def, c1210_R_def] >>
  qexistsl_tac [`c1213_L`, `c1213_l`,
                `(AGraphs_ATG mm_sig mm_SD I mm_TG).id c1213_L`] >>
  conj_tac >- metis_tac[fagt_4_27] >>
  simp[c1213_L_def, c1210_R_def]
QED
