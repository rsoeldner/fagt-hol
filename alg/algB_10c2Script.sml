Theory algB_10c2

Ancestors algB_10u2 algB_10u1 algB_8 algB_7 algB_1 rich_list list arithmetic pred_set

(* aux for B.10-c2: g_nat w = |w| *)
Definition gnat_def:
  gnat = (\(s : nat_sort) (w : abc_letter list). LENGTH w)
End

(* aux for B.10-c2: the NAT signature has the ops zero, succ, add, mult only *)
Theorem fagt_B_10_c2_aux_1:
  !w s op. op IN fagt_B_3_u1.ops (w, s) <=>
    s = NAT_sort_nat /\
    ((w = [] /\ op = NAT_zero) \/ (w = [NAT_sort_nat] /\ op = NAT_succ) \/
     (w = [NAT_sort_nat; NAT_sort_nat] /\ (op = NAT_add \/ op = NAT_mult)))
Proof
  rw[fagt_B_3_u1_def] >> rw[] >> Cases_on `op` >> simp[]
QED

(* aux for B.10-c2: A is a NAT-algebra *)
Theorem fagt_B_10_c2_aux_2:
  is_alg fagt_B_3_u1 fagt_B_10_u1
Proof
  rw[fagt_B_7_def, fagt_B_10_c2_aux_1, fagt_B_10_u1_def]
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

(* aux for B.10-c2: B is a NAT-algebra *)
Theorem fagt_B_10_c2_aux_3:
  is_alg fagt_B_3_u1 fagt_B_10_u2
Proof
  rw[fagt_B_7_def, fagt_B_10_c2_aux_1, fagt_B_10_u2_def]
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

(* aux for B.10-c2: |v^n| = n * |v| *)
Theorem fagt_B_10_c2_aux_0:
  !n (v : abc_letter list). LENGTH (FLAT (REPLICATE n v)) = n * LENGTH v
Proof
  Induct >> simp[REPLICATE, MULT_CLAUSES]
QED

(* aux for B.10-c2: g_nat is a homomorphism B -> A *)
Theorem fagt_B_10_c2_aux_4:
  is_hom fagt_B_3_u1 fagt_B_10_u2 fagt_B_10_u1 gnat
Proof
  rw[fagt_B_8_def, fagt_B_10_c2_aux_2, fagt_B_10_c2_aux_3]
  >- (Cases_on `s` >> simp[fagt_B_10_u1_def])
  >- (Cases_on `s` >> fs[fagt_B_10_u2_def])
  >> fs[fagt_B_10_c2_aux_1] >> rw[] >> fs[LENGTH_EQ_NUM_compute] >> rw[] >>
  simp[fagt_B_10_u1_def, fagt_B_10_u2_def, gnat_def, GENLIST,
       fagt_B_10_c2_aux_0, ADD1, MULT_COMM]
QED

(* aux for B.10-c2: a homomorphism B -> A sends a^n to n *)
Theorem fagt_B_10_c2_aux_5:
  !g n. is_hom fagt_B_3_u1 fagt_B_10_u2 fagt_B_10_u1 g ==>
        g NAT_sort_nat (REPLICATE n LET_a) = n
Proof
  rw[fagt_B_8_def] >> Induct_on `n`
  >- (first_x_assum (qspecl_then [`[]`,`NAT_sort_nat`,`NAT_zero`,`[]`] mp_tac) >>
      simp[fagt_B_10_c2_aux_1, fagt_B_10_u1_def, fagt_B_10_u2_def])
  >> first_x_assum (qspecl_then [`[NAT_sort_nat]`,`NAT_sort_nat`,`NAT_succ`,
                                 `[REPLICATE n LET_a]`] mp_tac) >>
  simp[fagt_B_10_c2_aux_1, fagt_B_10_u1_def, fagt_B_10_u2_def, REPLICATE, ADD1]
QED

(* aux for B.10-c2: every homomorphism B -> A is g_nat *)
Theorem fagt_B_10_c2_aux_6:
  !g. is_hom fagt_B_3_u1 fagt_B_10_u2 fagt_B_10_u1 g ==> g = gnat
Proof
  rpt strip_tac >> simp[FUN_EQ_THM] >> Cases >> qx_gen_tac `w` >>
  `g NAT_sort_nat [LET_a] = 1`
    by (drule fagt_B_10_c2_aux_5 >> disch_then (qspec_then `1` mp_tac) >>
        CONV_TAC (DEPTH_CONV numLib.num_CONV) >> simp[REPLICATE]) >>
  `g NAT_sort_nat (FLAT (REPLICATE (LENGTH w) [LET_a])) = LENGTH w`
    by (`FLAT (REPLICATE (LENGTH w) [LET_a]) = REPLICATE (LENGTH w) LET_a`
          by (qspec_tac (`LENGTH w`,`n`) >> Induct >> simp[REPLICATE]) >>
        simp[fagt_B_10_c2_aux_5]) >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  first_x_assum (qspecl_then [`[NAT_sort_nat; NAT_sort_nat]`,`NAT_sort_nat`,`NAT_mult`,
                              `[[LET_a]; w]`] mp_tac) >>
  impl_tac
  >- (simp[fagt_B_10_c2_aux_1, fagt_B_10_u2_def] >>
      Cases >> simp[] >> rename1 `SUC n < 2` >> Cases_on `n` >> simp[]) >>
  simp[fagt_B_10_u1_def, fagt_B_10_u2_def, GENLIST, gnat_def]
QED

(* Claim B.10-c2 p356 l18 | deps: Def B.7, Def B.8, Def B.10-u1, Def B.10-u2, Def B.3-u1 | proof: own *)
Theorem fagt_B_10_c2:
  is_hom fagt_B_3_u1 fagt_B_10_u2 fagt_B_10_u1 gnat /\
  (!g. is_hom fagt_B_3_u1 fagt_B_10_u2 fagt_B_10_u1 g ==> g = gnat)
Proof
  simp[fagt_B_10_c2_aux_4, fagt_B_10_c2_aux_6]
QED
