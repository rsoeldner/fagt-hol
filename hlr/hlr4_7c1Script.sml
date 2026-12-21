Theory hlr4_7c1

Ancestors graph2_2 catA_1 pred_set

(* aux for 4.7-c1: full subposet of the chain on nat with carrier SS *)
Definition n47_sub_def:
  n47_sub (SS : num set) = (SS, {(x,y) | x IN SS /\ y IN SS /\ x <= y})
End

(* aux for 4.7-c1: inclusion of subsets as a Posets map *)
Definition n47_inc_def:
  n47_inc (SS : num set) = \x:num. if x IN SS then x else ARB
End

(* aux for 4.7-c1 *)
Theorem n47_aux_poset:
  is_poset (n47_sub SS)
Proof
  rw[is_poset_def, n47_sub_def, pred_setTheory.SUBSET_DEF, pairTheory.FORALL_PROD] >> simp[]
QED

(* aux for 4.7-c1 *)
Theorem n47_aux_inc_hom:
  SS SUBSET TT ==> n47_inc SS IN Posets.hom (n47_sub SS) (n47_sub TT)
Proof
  rw[Posets_def, n47_sub_def, n47_inc_def, pred_setTheory.SUBSET_DEF] >> rw[] >> metis_tac[]
QED

(* aux for 4.7-c1 *)
Theorem n47_aux_inc_comp:
  SS SUBSET TT ==>
  Posets.comp (n47_sub SS) (n47_sub TT) (n47_sub UU) (n47_inc TT) (n47_inc SS) =
  n47_inc SS
Proof
  rw[Posets_def, n47_sub_def, n47_inc_def, pred_setTheory.SUBSET_DEF, boolTheory.FUN_EQ_THM] >> rw[] >>
  metis_tac[]
QED

(* aux for 4.7-c1 *)
Theorem n47_aux_pb:
  UU SUBSET WW /\ VV SUBSET WW ==>
  is_pullback Posets (n47_sub (UU INTER VV), n47_sub UU, n47_sub VV, n47_sub WW)
    (n47_inc VV, n47_inc UU) (n47_inc (UU INTER VV), n47_inc (UU INTER VV))
Proof
  strip_tac >>
  rw[fagt_2_22_def]
  >- simp[Posets_def, n47_aux_poset]
  >- simp[Posets_def, n47_aux_poset]
  >- simp[Posets_def, n47_aux_poset]
  >- simp[Posets_def, n47_aux_poset]
  >- (irule n47_aux_inc_hom >> simp[pred_setTheory.SUBSET_DEF])
  >- (irule n47_aux_inc_hom >> simp[pred_setTheory.SUBSET_DEF])
  >- (irule n47_aux_inc_hom >> simp[pred_setTheory.SUBSET_DEF])
  >- (irule n47_aux_inc_hom >> simp[pred_setTheory.SUBSET_DEF])
  >- (rw[Posets_def, n47_sub_def, n47_inc_def, boolTheory.FUN_EQ_THM] >> rw[])
  >> `!a. a IN FST X ==> k a = h a` by
       (rpt strip_tac >> fs[Posets_def, n47_inc_def, n47_sub_def, boolTheory.FUN_EQ_THM] >>
        first_x_assum (qspec_then `a` mp_tac) >> rw[] >> metis_tac[pred_setTheory.SUBSET_DEF])
  >> fs[Posets_def, n47_sub_def, n47_inc_def, pred_setTheory.SUBSET_DEF]
  >> simp[boolTheory.EXISTS_UNIQUE_THM]
  >> conj_tac
  >- (qexists_tac `h` >> rw[boolTheory.FUN_EQ_THM] >> rw[] >> metis_tac[])
  >> rw[boolTheory.FUN_EQ_THM] >> Cases_on `a IN FST X` >> metis_tac[]
QED

(* aux for 4.7-c1: pullback with the intersection given as a set Z *)
Theorem n47_aux_pb2:
  UU SUBSET WW /\ VV SUBSET WW /\ UU INTER VV = Z ==>
  is_pullback Posets (n47_sub Z, n47_sub UU, n47_sub VV, n47_sub WW)
    (n47_inc VV, n47_inc UU) (n47_inc Z, n47_inc Z)
Proof
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> irule n47_aux_pb >> simp[]
QED

(* aux for 4.7-c1 *)
Theorem n47_aux_ite1:
  (!x. x <> 1 /\ x <> 2 /\ x <> 3 ==> h x = ARB) ==>
  (if x = 1 \/ x = 2 \/ x = 3 then (if x = 0 then k0 else h x) else ARB) = h x
Proof
  rw[] >> metis_tac[]
QED

(* aux for 4.7-c1 *)
Theorem n47_aux_ite2:
  (!x. x <> 0 /\ x <> 1 /\ x <> 3 ==> k x = ARB) /\ h 1 = k 1 /\ h 3 = k 3 /\
  h 0 = ARB ==>
  (if x = 0 \/ x = 1 \/ x = 3 then (if x = 0 then k 0 else h x) else ARB) = k x
Proof
  rw[] >> metis_tac[]
QED

(* aux for 4.7-c1: the bottom square is a pushout *)
Theorem n47_aux_bottom:
  is_pushout Posets (n47_sub {1n;3}, n47_sub {1n;2;3}, n47_sub {0n;1;3},
                     n47_sub {0n;1;2;3})
    (n47_inc {1n;3}, n47_inc {1n;3}) (n47_inc {0n;1;3}, n47_inc {1n;2;3})
Proof
  rw[fagt_2_16_def]
  >- simp[Posets_def, n47_aux_poset]
  >- simp[Posets_def, n47_aux_poset]
  >- simp[Posets_def, n47_aux_poset]
  >- simp[Posets_def, n47_aux_poset]
  >- (irule n47_aux_inc_hom >> simp[pred_setTheory.SUBSET_DEF])
  >- (irule n47_aux_inc_hom >> simp[pred_setTheory.SUBSET_DEF])
  >- (irule n47_aux_inc_hom >> simp[pred_setTheory.SUBSET_DEF])
  >- (irule n47_aux_inc_hom >> simp[pred_setTheory.SUBSET_DEF])
  >- (rw[Posets_def, n47_sub_def, n47_inc_def, boolTheory.FUN_EQ_THM] >> rw[])
  >> rpt strip_tac
  >> fs[Posets_def, n47_sub_def, n47_inc_def, boolTheory.FUN_EQ_THM]
  >> `h 1 = k 1 /\ h 3 = k 3` by
       (conj_tac
        >- (first_assum (qspec_then `1` mp_tac) >> simp[] >> metis_tac[])
        >- (first_assum (qspec_then `3` mp_tac) >> simp[] >> metis_tac[]))
  >> fs[is_poset_def]
  >> `(k 0, k 1) IN SND X` by (first_assum (qspecl_then [`0`,`1`] mp_tac) >> simp[])
  >> `(k 0, k 3) IN SND X` by (first_assum (qspecl_then [`0`,`3`] mp_tac) >> simp[])
  >> `(k 1, k 3) IN SND X` by (first_assum (qspecl_then [`1`,`3`] mp_tac) >> simp[])
  >> `(h 1, h 2) IN SND X` by (first_assum (qspecl_then [`1`,`2`] mp_tac) >> simp[])
  >> `(h 2, h 3) IN SND X` by (first_assum (qspecl_then [`2`,`3`] mp_tac) >> simp[])
  >> `(h 1, h 3) IN SND X` by (first_assum (qspecl_then [`1`,`3`] mp_tac) >> simp[])
  >> `h 1 IN FST X /\ h 2 IN FST X /\ h 3 IN FST X /\ k 0 IN FST X` by
       (rpt conj_tac >> first_assum (fn th => first_assum (fn th2 => NO_TAC)) ORELSE
        (first_assum (qspec_then `1` mp_tac) >> simp[]))
  >> `(k 0, k 0) IN SND X /\ (h 1, h 1) IN SND X /\ (h 2, h 2) IN SND X /\
      (h 3, h 3) IN SND X` by metis_tac[]
  >> `(k 0, h 1) IN SND X` by metis_tac[]
  >> `(k 0, h 2) IN SND X` by metis_tac[]
  >> `(k 0, h 3) IN SND X` by metis_tac[]
  >> `h 0 = ARB` by (first_assum (qspec_then `0` mp_tac) >> simp[])
  >> CONV_TAC (HO_REWR_CONV boolTheory.EXISTS_UNIQUE_THM)
  >> conj_tac
  >- (qexists_tac `\a. if a = 0 then k 0 else h a` >> BETA_TAC >>
      rpt conj_tac >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
      TRY (qpat_x_assum `_ <= _` mp_tac >> CONV_TAC numLib.REDUCE_CONV >> NO_TAC) >>
      TRY (HO_MATCH_MP_TAC n47_aux_ite1 >> first_assum ACCEPT_TAC >> NO_TAC) >>
      TRY (HO_MATCH_MP_TAC n47_aux_ite2 >> rpt conj_tac >> first_assum ACCEPT_TAC >> NO_TAC) >>
      SIMP_TAC (srw_ss()) [] >>
      TRY (first_assum ACCEPT_TAC) >> TRY (metis_tac[]))
  >> rpt strip_tac >> irule boolTheory.EQ_EXT >> qx_gen_tac `a`
  >> rpt (first_x_assum (qspec_then `a` assume_tac))
  >> SIMP_TAC (srw_ss()) [] >> rpt (COND_CASES_TAC) >> metis_tac[]
QED

(* aux for 4.7-c1: pushout candidate with 0, 2 incomparable *)
Definition n47_X_def:
  n47_X = ({0n;2;3}, {(0n,0n);(2,2);(3,3);(0,3);(2,3)})
End

(* aux for 4.7-c1 *)
Theorem n47_aux_X_poset:
  is_poset n47_X
Proof
  PURE_REWRITE_TAC[is_poset_def, n47_X_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.SUBSET_DEF, pairTheory.FORALL_PROD,
    pred_setTheory.IN_INSERT, pred_setTheory.IN_CROSS] >>
  rpt strip_tac >> fs[]
QED

(* aux for 4.7-c1 *)
Theorem n47_aux_X_hom:
  n47_inc {2n;3} IN Posets.hom (n47_sub {2n;3}) n47_X /\
  n47_inc {0n;3} IN Posets.hom (n47_sub {0n;3}) n47_X
Proof
  rw[Posets_def, n47_X_def, n47_inc_def, n47_sub_def] >> rw[] >> fs[] >> rw[]
QED

(* aux for 4.7-c1 *)
Theorem n47_aux_X_comm:
  Posets.comp (n47_sub {3n}) (n47_sub {0n;3}) n47_X (n47_inc {0n;3}) (n47_inc {3n}) =
  Posets.comp (n47_sub {3n}) (n47_sub {2n;3}) n47_X (n47_inc {2n;3}) (n47_inc {3n})
Proof
  rw[Posets_def, n47_sub_def, n47_inc_def, boolTheory.FUN_EQ_THM] >> rw[]
QED

(* aux for 4.7-c1: the top square is not a pushout *)
Theorem n47_aux_top:
  ~is_pushout Posets (n47_sub {3n}, n47_sub {2n;3}, n47_sub {0n;3},
                      n47_sub {0n;2;3})
    (n47_inc {3n}, n47_inc {3n}) (n47_inc {0n;3}, n47_inc {2n;3})
Proof
  strip_tac >> fs[fagt_2_16_def] >>
  first_x_assum (qspecl_then [`n47_X`, `n47_inc {2n;3}`, `n47_inc {0n;3}`] mp_tac) >>
  impl_tac
  >- (simp[Posets_def, n47_aux_X_poset] >>
      mp_tac n47_aux_X_hom >> mp_tac n47_aux_X_comm >> simp[Posets_def])
  >> simp[boolTheory.EXISTS_UNIQUE_THM] >> disj1_tac >> rpt strip_tac >>
  `x 0 = 0` by
    (qpat_x_assum `Posets.comp _ _ _ x (n47_inc {0n;3}) = _`
       (mp_tac o C AP_THM ``0n``) >>
     simp[Posets_def, n47_sub_def, n47_inc_def]) >>
  `x 2 = 2` by
    (qpat_x_assum `Posets.comp _ _ _ x (n47_inc {2n;3}) = _`
       (mp_tac o C AP_THM ``2n``) >>
     simp[Posets_def, n47_sub_def, n47_inc_def]) >>
  qpat_x_assum `x IN _` mp_tac >>
  simp[Posets_def, n47_sub_def, n47_X_def] >>
  rpt disj2_tac >> qexistsl_tac [`0`,`2`] >> simp[]
QED

(* aux for 4.7-c1: inclusions are monomorphisms of Posets *)
Theorem n47_aux_mono:
  SS SUBSET TT ==> mono Posets (n47_sub SS) (n47_sub TT) (n47_inc SS)
Proof
  strip_tac >> rw[fagt_A_12_def]
  >- simp[Posets_def, n47_aux_poset]
  >- simp[Posets_def, n47_aux_poset]
  >- (irule n47_aux_inc_hom >> simp[])
  >> fs[Posets_def, n47_sub_def, n47_inc_def, pred_setTheory.SUBSET_DEF]
  >> fs[boolTheory.FUN_EQ_THM]
  >> qx_gen_tac `a`
  >> first_assum (qspec_then `a` mp_tac) >> Cases_on `a IN FST A` >> simp[] >>
  metis_tac[]
QED

(* aux for 4.7-c1: instances of the pullback lemma *)
Theorem n47_aux_faces:
  is_pullback Posets (n47_sub {3n}, n47_sub {0n;3}, n47_sub {1n;3}, n47_sub {0n;1;3})
    (n47_inc {1n;3}, n47_inc {0n;3}) (n47_inc {3n}, n47_inc {3n}) /\
  is_pullback Posets (n47_sub {3n}, n47_sub {2n;3}, n47_sub {1n;3}, n47_sub {1n;2;3})
    (n47_inc {1n;3}, n47_inc {2n;3}) (n47_inc {3n}, n47_inc {3n}) /\
  is_pullback Posets (n47_sub {0n;3}, n47_sub {0n;2;3}, n47_sub {0n;1;3}, n47_sub {0n;1;2;3})
    (n47_inc {0n;1;3}, n47_inc {0n;2;3}) (n47_inc {0n;3}, n47_inc {0n;3}) /\
  is_pullback Posets (n47_sub {2n;3}, n47_sub {0n;2;3}, n47_sub {1n;2;3}, n47_sub {0n;1;2;3})
    (n47_inc {1n;2;3}, n47_inc {0n;2;3}) (n47_inc {2n;3}, n47_inc {2n;3})
Proof
  rpt conj_tac >> irule n47_aux_pb2 >>
  simp[pred_setTheory.SUBSET_DEF, pred_setTheory.EXTENSION] >>
  rw[] >> metis_tac[]
QED

(* Claim 4.7-c1 p85 l12 | deps: Def 4.1, Def 4.5, Ex A.3 | proof: book *)
Theorem fagt_4_7_c1:
  mono Posets (n47_sub {1n;3}) (n47_sub {1n;2;3}) (n47_inc {1n;3}) /\
  mono Posets (n47_sub {1n;3}) (n47_sub {0n;1;3}) (n47_inc {1n;3}) /\
  is_pushout Posets (n47_sub {1n;3}, n47_sub {1n;2;3}, n47_sub {0n;1;3},
                     n47_sub {0n;1;2;3})
    (n47_inc {1n;3}, n47_inc {1n;3}) (n47_inc {0n;1;3}, n47_inc {1n;2;3}) /\
  is_pullback Posets (n47_sub {3n}, n47_sub {0n;3}, n47_sub {1n;3}, n47_sub {0n;1;3})
    (n47_inc {1n;3}, n47_inc {0n;3}) (n47_inc {3n}, n47_inc {3n}) /\
  is_pullback Posets (n47_sub {3n}, n47_sub {2n;3}, n47_sub {1n;3}, n47_sub {1n;2;3})
    (n47_inc {1n;3}, n47_inc {2n;3}) (n47_inc {3n}, n47_inc {3n}) /\
  is_pullback Posets (n47_sub {0n;3}, n47_sub {0n;2;3}, n47_sub {0n;1;3}, n47_sub {0n;1;2;3})
    (n47_inc {0n;1;3}, n47_inc {0n;2;3}) (n47_inc {0n;3}, n47_inc {0n;3}) /\
  is_pullback Posets (n47_sub {2n;3}, n47_sub {0n;2;3}, n47_sub {1n;2;3}, n47_sub {0n;1;2;3})
    (n47_inc {1n;2;3}, n47_inc {0n;2;3}) (n47_inc {2n;3}, n47_inc {2n;3}) /\
  ~is_pushout Posets (n47_sub {3n}, n47_sub {2n;3}, n47_sub {0n;3}, n47_sub {0n;2;3})
    (n47_inc {3n}, n47_inc {3n}) (n47_inc {0n;3}, n47_inc {2n;3})
Proof
  strip_assume_tac n47_aux_faces >> rpt conj_tac >>
  FIRST [irule n47_aux_mono >> simp[pred_setTheory.SUBSET_DEF] >> NO_TAC, ACCEPT_TAC n47_aux_bottom, ACCEPT_TAC n47_aux_top, first_assum ACCEPT_TAC]
QED
