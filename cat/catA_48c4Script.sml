Theory catA_48c4

Ancestors catA_48c3 catA_4 catA_1 graph2_2 pred_set

(* aux for A.48-c4: the category N, objects M_n = count n, all functions *)
Definition catN_def:
  catN =
    <| obj := {A | ?n. A = count n} ;
       hom := \A B. {f | (!x. x IN A ==> f x IN B) /\
                         (!x. x NOTIN A ==> f x = ARB)} ;
       id := \A. (\x. if x IN A then x else ARB) ;
       comp := \A B Cc g f. (\x. if x IN A then g (f x) else ARB) |>
     : (num -> num, num set) cat
End

(* aux for A.48-c4: the category FinSets of finite sets (of numbers) *)
Definition FinSets_def:
  FinSets =
    <| obj := {A | FINITE A} ;
       hom := \A B. {f | (!x. x IN A ==> f x IN B) /\
                         (!x. x NOTIN A ==> f x = ARB)} ;
       id := \A. (\x. if x IN A then x else ARB) ;
       comp := \A B Cc g f. (\x. if x IN A then g (f x) else ARB) |>
     : (num -> num, num set) cat
End

(* aux for A.48-c4: chosen bijection count |A| -> A, the identity on M_n *)
Definition a48_dec_def:
  a48_dec (A : num set) =
    if ?n. A = count n then (\x. if x IN A then x else ARB)
    else (\y. if y < CARD A then (@g. BIJ g (count (CARD A)) A) y else ARB)
End

(* aux for A.48-c4: its inverse A -> count |A| *)
Definition a48_enc_def:
  a48_enc (A : num set) =
    \x. if x IN A then LINV (a48_dec A) (count (CARD A)) x else ARB
End

(* aux for A.48-c4 *)
Theorem fagt_A_48_c4_aux_dec:
  !A. FINITE A ==>
      BIJ (a48_dec A) (count (CARD A)) A /\
      (!y. ~(y < CARD A) ==> a48_dec A y = ARB)
Proof
  gen_tac >> strip_tac >> Cases_on `?n. A = count n`
  >- (fs[] >> rw[a48_dec_def, BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[])
  >> `?g. BIJ g (count (CARD A)) A` by (
        `?f n. BIJ f (count n) A` by metis_tac[FINITE_BIJ_COUNT] >>
        `CARD (count n) = CARD A` by metis_tac[FINITE_BIJ_CARD, FINITE_COUNT] >>
        fs[] >> metis_tac[]) >>
  simp[a48_dec_def] >>
  SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for A.48-c4 *)
Theorem fagt_A_48_c4_aux_encdec:
  !A. FINITE A ==>
      (!y. y < CARD A ==> a48_enc A (a48_dec A y) = y) /\
      (!x. x IN A ==> a48_dec A (a48_enc A x) = x /\ a48_enc A x < CARD A) /\
      (!x. x NOTIN A ==> a48_enc A x = ARB)
Proof
  gen_tac >> strip_tac >>
  drule fagt_A_48_c4_aux_dec >> strip_tac >>
  `BIJ (LINV (a48_dec A) (count (CARD A))) A (count (CARD A))` by
    metis_tac[BIJ_LINV_BIJ] >>
  rw[a48_enc_def]
  >- (fs[BIJ_DEF, INJ_DEF] >>
      irule LINV_DEF >> simp[INJ_DEF] >> qexists_tac `A` >> metis_tac[])
  >- (fs[BIJ_DEF, INJ_DEF] >> metis_tac[IN_COUNT])
  >- metis_tac[BIJ_LINV_INV]
  >> fs[BIJ_DEF, INJ_DEF]
QED

(* aux for A.48-c4: on M_n the encoding is the identity *)
Theorem fagt_A_48_c4_aux_count:
  !n x. x < n ==> a48_dec (count n) x = x /\ a48_enc (count n) x = x
Proof
  rpt gen_tac >> strip_tac >>
  `a48_dec (count n) x = x` by (rw[a48_dec_def] >> metis_tac[]) >>
  simp[] >>
  `a48_enc (count n) (a48_dec (count n) x) = x` by
    metis_tac[fagt_A_48_c4_aux_encdec, FINITE_COUNT, CARD_COUNT] >>
  metis_tac[]
QED

(* aux for A.48-c4: inclusion N -> FinSets *)
Definition a48_F1_def:
  a48_F1 =
    <| fobj := \A. if A IN catN.obj then A else ARB ;
       fmor := \A B f. if A IN catN.obj /\ B IN catN.obj /\ f IN catN.hom A B
                       then f else ARB |>
End

(* aux for A.48-c4: FinSets -> N, A to M_|A| along the chosen bijections *)
Definition a48_F2_def:
  a48_F2 =
    <| fobj := \A. if FINITE A then count (CARD A) else ARB ;
       fmor := \A B f.
         if FINITE A /\ FINITE B /\ f IN FinSets.hom A B then
           (\x. if x < CARD A then a48_enc B (f (a48_dec A x)) else ARB)
         else ARB |>
End

(* aux for A.48-c4 *)
Theorem fagt_A_48_c4_aux_F1:
  is_functor catN FinSets a48_F1
Proof
  rw[fagt_A_33_def, a48_F1_def, catN_def, FinSets_def] >> rw[] >> fs[] >>
  metis_tac[]
QED

(* aux for A.48-c4 *)
Theorem fagt_A_48_c4_aux_F2:
  is_functor FinSets catN a48_F2
Proof
  rw[fagt_A_33_def, a48_F2_def, catN_def, FinSets_def] >> fs[] >>
  rw[FUN_EQ_THM] >> rw[] >>
  metis_tac[fagt_A_48_c4_aux_encdec, fagt_A_48_c4_aux_dec, BIJ_DEF,
            INJ_DEF, IN_COUNT]
QED

(* aux for A.48-c4: unit, the identity on M_n *)
Definition a48_alpha_def:
  a48_alpha = \A. if A IN catN.obj then catN.id A else ARB
End

(* aux for A.48-c4: counit, the chosen bijection M_|B| -> B *)
Definition a48_beta_def:
  a48_beta = \B. if FINITE B then a48_dec B else ARB
End

(* aux for A.48-c4 *)
Theorem fagt_A_48_c4_aux_alpha:
  is_nat_trans catN catN (fun_comp catN a48_F1 a48_F2) (id_functor catN)
    a48_alpha /\
  !A. A IN catN.obj ==>
      iso catN ((a48_F2.fobj (a48_F1.fobj A))) A (a48_alpha A)
Proof
  rw[fagt_A_35_def, fagt_A_9_def, a48_alpha_def, fun_comp_def,
     id_functor_def, a48_F1_def, a48_F2_def, catN_def, FinSets_def] >>
  fs[] >> rw[FUN_EQ_THM] >> rw[] >> fs[fagt_A_48_c4_aux_count] >>
  TRY (qexists_tac `\x. if x < n then x else ARB` >> rw[FUN_EQ_THM] >> NO_TAC) >>
  metis_tac[fagt_A_48_c4_aux_count]
QED

(* aux for A.48-c4 *)
Theorem fagt_A_48_c4_aux_beta:
  is_nat_trans FinSets FinSets (fun_comp FinSets a48_F2 a48_F1)
    (id_functor FinSets) a48_beta /\
  !B. B IN FinSets.obj ==>
      iso FinSets ((a48_F1.fobj (a48_F2.fobj B))) B (a48_beta B)
Proof
  rw[fagt_A_35_def, fagt_A_9_def, a48_beta_def, fun_comp_def,
     id_functor_def, a48_F1_def, a48_F2_def, catN_def, FinSets_def] >>
  fs[] >> rw[FUN_EQ_THM] >> rw[] >>
  TRY (qexists_tac `a48_enc B` >> rw[FUN_EQ_THM] >> rw[] >>
       metis_tac[fagt_A_48_c4_aux_encdec, fagt_A_48_c4_aux_dec, BIJ_DEF,
                 INJ_DEF, IN_COUNT] >> NO_TAC) >>
  metis_tac[fagt_A_48_c4_aux_encdec, fagt_A_48_c4_aux_dec, BIJ_DEF,
            INJ_DEF, IN_COUNT]
QED

(* aux for A.48-c4: isomorphic objects of N are equal *)
Theorem fagt_A_48_c4_aux_Niso:
  !A B i. iso catN A B i ==> A = B
Proof
  simp[fagt_A_9_def, catN_def] >> rpt strip_tac >> gvs[] >>
  fs[FUN_EQ_THM] >>
  `INJ i (count n) (count n')` by (rw[INJ_DEF] >> metis_tac[]) >>
  `INJ j (count n') (count n)` by (rw[INJ_DEF] >> metis_tac[]) >>
  `n <= n' /\ n' <= n` by metis_tac[INJ_CARD, FINITE_COUNT, CARD_COUNT] >>
  decide_tac
QED

(* aux for A.48-c4: FinSets has distinct isomorphic objects *)
Theorem fagt_A_48_c4_aux_Fiso:
  iso FinSets {0} {1}
    (\x. if x = 0 then 1 else ARB)
Proof
  rw[fagt_A_9_def, FinSets_def] >>
  qexists_tac `\x. if x = 1 then 0 else ARB` >> rw[FUN_EQ_THM] >> rw[]
QED

(* Claim A.48-c4 p352 l3 | deps: Def A.44, Def A.47 | proof: own *)
Theorem fagt_A_48_c4:
  fagt_A_47 catN FinSets /\ ~fagt_A_44 catN FinSets
Proof
  conj_tac
  >- (rw[fagt_A_47_def] >>
      qexistsl_tac [`a48_F1`, `a48_F2`, `a48_alpha`, `a48_beta`] >>
      metis_tac[fagt_A_48_c4_aux_F1, fagt_A_48_c4_aux_F2,
                fagt_A_48_c4_aux_alpha, fagt_A_48_c4_aux_beta])
  >> simp[fagt_A_44_def] >> CCONTR_TAC >> fs[] >>
  assume_tac fagt_A_48_c4_aux_Fiso >>
  `{0} IN FinSets.obj /\ {1} IN FinSets.obj` by simp[FinSets_def] >>
  qabbrev_tac `i = \x:num. if x = 0 then 1 else ARB` >>
  `i IN FinSets.hom {0} {1}` by fs[fagt_A_9_def] >>
  `iso catN (Fun2.fobj {0}) (Fun2.fobj {1}) (Fun2.fmor {0} {1} i)` by
    (irule fagt_A_48_c3_aux_isopres >> qexists_tac `FinSets` >> simp[]) >>
  `Fun2.fobj {0} = Fun2.fobj {1}` by metis_tac[fagt_A_48_c4_aux_Niso] >>
  `(id_functor FinSets).fobj {0} = (id_functor FinSets).fobj {1}` by (
     qpat_x_assum `fun_comp FinSets _ _ = _` (SUBST1_TAC o SYM) >>
     simp[fun_comp_def]) >>
  pop_assum mp_tac >> simp[id_functor_def] >> simp[FinSets_def]
QED
