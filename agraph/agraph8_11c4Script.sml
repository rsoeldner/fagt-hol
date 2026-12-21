Theory agraph8_11c4

Ancestors algB_8 algB_7 algB_1 pred_set list

(* sortwise inverse of a homomorphism h : A -> B, ARB outside B's carrier *)
Definition alg_inv_def:
  alg_inv A B h = \s y. if y IN B.carrier s then (@x. x IN A.carrier s /\ h s x = y)
                         else ARB
End

(* aux for 8.11-c4 *)
Theorem fagt_8_11_c4_aux_inv:
  (!s. BIJ (h s) (A.carrier s) (B.carrier s)) ==>
  (!s y. y IN B.carrier s ==>
         alg_inv A B h s y IN A.carrier s /\ h s (alg_inv A B h s y) = y) /\
  (!s x. x IN A.carrier s ==> alg_inv A B h s (h s x) = x)
Proof
  strip_tac >> conj_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `s` strip_assume_tac) >>
  fs[BIJ_DEF, INJ_DEF, SURJ_DEF] >> simp[alg_inv_def]
  >- (conj_tac >> SELECT_ELIM_TAC >> metis_tac[])
  >- (`h s x IN B.carrier s` by res_tac >> simp[] >>
      SELECT_ELIM_TAC >> metis_tac[])
QED

(* Claim 8.11-c4 p177 l22 | deps: Def 8.4, Def B.8 | proof: own *)
Theorem fagt_8_11_c4:
  !SIG A B h.
    is_hom SIG A B h /\ (!s. BIJ (h s) (A.carrier s) (B.carrier s)) ==>
    is_hom SIG B A (alg_inv A B h) /\
    (!s x. x IN A.carrier s ==> alg_inv A B h s (h s x) = x) /\
    (!s y. y IN B.carrier s ==> h s (alg_inv A B h s y) = y)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_8_11_c4_aux_inv >> strip_tac >>
  rpt conj_tac
  >- (fs[fagt_B_8_def] >> rpt conj_tac
      >- (rpt strip_tac >> simp[alg_inv_def])
      >- (rpt strip_tac >>
          qabbrev_tac `args' = GENLIST (\i. alg_inv A B h (EL i w) (EL i args)) (LENGTH w)` >>
          `!i. i < LENGTH w ==> EL i args' IN A.carrier (EL i w)` by
            (rw[Abbr`args'`, listTheory.EL_GENLIST] >> metis_tac[]) >>
          `LENGTH args' = LENGTH w` by simp[Abbr`args'`] >>
          `A.opfn op args' IN A.carrier s` by
            (fs[fagt_B_7_def] >> metis_tac[]) >>
          `GENLIST (\i. h (EL i w) (EL i args')) (LENGTH w) = args` by
            (irule listTheory.LIST_EQ >> rw[listTheory.EL_GENLIST, Abbr`args'`] >>
             metis_tac[]) >>
          `h s (A.opfn op args') = B.opfn op args` by
            (qpat_x_assum `!w s op args. _` (qspecl_then [`w`,`s`,`op`,`args'`] mp_tac) >>
             simp[]) >>
          `B.opfn op args IN B.carrier s` by
            (fs[fagt_B_7_def] >> metis_tac[]) >>
          `alg_inv A B h s (h s (A.opfn op args')) = A.opfn op args'` by metis_tac[] >>
          metis_tac[]))
  >- metis_tac[]
  >- metis_tac[]
QED
