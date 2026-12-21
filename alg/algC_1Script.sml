Theory algC_1

Ancestors algC_1u1 arithmetic

(* Lem C.1 p361 l14 | deps: Def C.1-u1 | proof: book *)
Theorem fagt_C_1:
  !(R : 'a -> 'a -> bool) P.
    terminating R /\ (!n. (!k. R n k ==> P k) ==> P n) ==> !m. P m
Proof
  rpt strip_tac >> CCONTR_TAC >>
  `?g. !n. ~P n ==> R n (g n) /\ ~P (g n)` by
    (simp[GSYM SKOLEM_THM] >> gen_tac >> Cases_on `P n` >> simp[] >>
     metis_tac[]) >>
  `!i. ~P (FUNPOW g i m)` by
    (Induct >> simp[arithmeticTheory.FUNPOW_SUC] >> metis_tac[]) >>
  qpat_x_assum `terminating R` mp_tac >>
  simp[fagt_C_1_u1_def] >> qexists_tac `\i. FUNPOW g i m` >>
  simp[arithmeticTheory.FUNPOW_SUC] >> metis_tac[]
QED
