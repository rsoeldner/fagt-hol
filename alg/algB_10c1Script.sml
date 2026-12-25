Theory algB_10c1

Ancestors algB_10u2 algB_10u1 algB_8 algB_7 algB_1 rich_list list arithmetic pred_set

(* aux for B.10-c1: h_nat x = a^x *)
Definition hnat_def:
  hnat = (\(s : nat_sort) (x : num). REPLICATE x LET_a)
End

(* aux for B.10-c1: v^n is n copies of v, so (a^x)^y = a^(x*y) *)
Theorem fagt_B_10_c1_aux_1:
  !n x. FLAT (REPLICATE n (REPLICATE x LET_a)) = REPLICATE (x * n) LET_a
Proof
  Induct >> simp[REPLICATE, MULT_CLAUSES, GSYM REPLICATE_APPEND] >>
  simp[REPLICATE_APPEND]
QED

(* aux for B.10-c1: the NAT signature has the ops zero, succ, add, mult only *)
Theorem fagt_B_10_c1_aux_2:
  !w s op. op IN fagt_B_3_u1.ops (w, s) <=>
    s = NAT_sort_nat /\
    ((w = [] /\ op = NAT_zero) \/ (w = [NAT_sort_nat] /\ op = NAT_succ) \/
     (w = [NAT_sort_nat; NAT_sort_nat] /\ (op = NAT_add \/ op = NAT_mult)))
Proof
  rw[fagt_B_3_u1_def] >> rw[] >> Cases_on `op` >> simp[]
QED

(* aux for B.10-c1: A is a NAT-algebra *)
Theorem fagt_B_10_c1_aux_3:
  is_alg fagt_B_3_u1 fagt_B_10_u1
Proof
  rw[fagt_B_7_def, fagt_B_10_c1_aux_2, fagt_B_10_u1_def]
  >- (Cases_on `s` >> fs[fagt_B_3_u1_def])
  >> Cases_on `op` >> fs[] >>
  Cases_on `args` >> simp[] >>
  TRY (Cases_on `t`) >> simp[] >> TRY (Cases_on `t'`) >> simp[] >>
  fs[] >>
  TRY (FIRST (map (fn w => first_x_assum (qspecl_then [w, `NAT_sort_nat`] mp_tac) >>
                      simp[] >> NO_TAC)
             [`[] : nat_sort list`, `[NAT_sort_nat]`, `[NAT_sort_nat; NAT_sort_nat]`])) >>
  rpt (qpat_x_assum `EL _ _ NOTIN _` mp_tac) >>
  rpt (qpat_x_assum `_ < _` mp_tac) >>
  rename1 `i < _` >> Cases_on `i` >> simp[] >> rename1 `SUC n < _` >> Cases_on `n` >> simp[]
QED

(* aux for B.10-c1: B is a NAT-algebra *)
Theorem fagt_B_10_c1_aux_4:
  is_alg fagt_B_3_u1 fagt_B_10_u2
Proof
  rw[fagt_B_7_def, fagt_B_10_c1_aux_2, fagt_B_10_u2_def]
  >- (Cases_on `s` >> fs[fagt_B_3_u1_def])
  >> Cases_on `op` >> fs[] >>
  Cases_on `args` >> simp[] >>
  TRY (Cases_on `t`) >> simp[] >> TRY (Cases_on `t'`) >> simp[] >>
  fs[] >>
  TRY (FIRST (map (fn w => first_x_assum (qspecl_then [w, `NAT_sort_nat`] mp_tac) >>
                      simp[] >> NO_TAC)
             [`[] : nat_sort list`, `[NAT_sort_nat]`, `[NAT_sort_nat; NAT_sort_nat]`])) >>
  rpt (qpat_x_assum `EL _ _ NOTIN _` mp_tac) >>
  rpt (qpat_x_assum `_ < _` mp_tac) >>
  rename1 `i < _` >> Cases_on `i` >> simp[] >> rename1 `SUC n < _` >> Cases_on `n` >> simp[]
QED

(* aux for B.10-c1: h_nat is a homomorphism A -> B *)
Theorem fagt_B_10_c1_aux_5:
  is_hom fagt_B_3_u1 fagt_B_10_u1 fagt_B_10_u2 hnat
Proof
  rw[fagt_B_8_def, fagt_B_10_c1_aux_3, fagt_B_10_c1_aux_4]
  >- (Cases_on `s` >> simp[fagt_B_10_u2_def])
  >- (Cases_on `s` >> fs[fagt_B_10_u1_def])
  >> fs[fagt_B_10_c1_aux_2] >> rw[] >> fs[LENGTH_EQ_NUM_compute] >> rw[] >>
  simp[fagt_B_10_u1_def, fagt_B_10_u2_def, hnat_def, GENLIST, REPLICATE,
       GSYM ADD1, REPLICATE_APPEND, fagt_B_10_c1_aux_1] >>
  simp[REPLICATE_APPEND, Once ADD_COMM, GSYM REPLICATE_APPEND, MULT_COMM]
QED

(* aux for B.10-c1: every homomorphism A -> B is h_nat *)
Theorem fagt_B_10_c1_aux_6:
  !h. is_hom fagt_B_3_u1 fagt_B_10_u1 fagt_B_10_u2 h ==> h = hnat
Proof
  rw[fagt_B_8_def] >> simp[FUN_EQ_THM] >> Cases >> Induct
  >- (first_x_assum (qspecl_then [`[]`,`NAT_sort_nat`,`NAT_zero`,`[]`] mp_tac) >>
      simp[fagt_B_10_c1_aux_2, fagt_B_10_u1_def, fagt_B_10_u2_def, hnat_def])
  >> rename1 `h NAT_sort_nat (SUC n)` >>
  first_x_assum (qspecl_then [`[NAT_sort_nat]`,`NAT_sort_nat`,`NAT_succ`,`[n]`] mp_tac) >>
  simp[fagt_B_10_c1_aux_2, fagt_B_10_u1_def, fagt_B_10_u2_def, ADD1] >>
  fs[hnat_def] >> simp[GSYM ADD1, REPLICATE]
QED

(* aux for B.10-c1: b is not of the form a^x *)
Theorem fagt_B_10_c1_aux_7:
  !s x. hnat s x <> [LET_b]
Proof
  rw[hnat_def] >> Cases_on `x` >> simp[REPLICATE]
QED

(* Claim B.10-c1 p356 l14 | deps: Def B.7, Def B.8, Def B.10-u1, Def B.10-u2, Def B.3-u1 | proof: own *)
Theorem fagt_B_10_c1:
  is_hom fagt_B_3_u1 fagt_B_10_u1 fagt_B_10_u2 hnat /\
  (!h. is_hom fagt_B_3_u1 fagt_B_10_u1 fagt_B_10_u2 h ==> h = hnat) /\
  ~SURJ (hnat NAT_sort_nat) (fagt_B_10_u1.carrier NAT_sort_nat)
                            (fagt_B_10_u2.carrier NAT_sort_nat) /\
  ~(?h. is_hom fagt_B_3_u1 fagt_B_10_u1 fagt_B_10_u2 h /\
        !s. s IN fagt_B_3_u1.sorts ==>
            BIJ (h s) (fagt_B_10_u1.carrier s) (fagt_B_10_u2.carrier s))
Proof
  `~SURJ (hnat NAT_sort_nat) (fagt_B_10_u1.carrier NAT_sort_nat)
                             (fagt_B_10_u2.carrier NAT_sort_nat)`
    by (simp[SURJ_DEF, fagt_B_10_u1_def, fagt_B_10_u2_def] >>
        qexists_tac `[LET_b]` >> simp[fagt_B_10_c1_aux_7]) >>
  rpt conj_tac
  >- simp[fagt_B_10_c1_aux_5]
  >- simp[fagt_B_10_c1_aux_6]
  >- simp[]
  >> strip_tac >> `h = hnat` by metis_tac[fagt_B_10_c1_aux_6] >>
  first_x_assum (qspec_then `NAT_sort_nat` mp_tac) >>
  fs[BIJ_DEF, fagt_B_3_u1_def]
QED
