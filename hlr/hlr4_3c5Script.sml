Theory hlr4_3c5

Ancestors hlr4_3c1 hlr4_1 hlr4_1b graph2_2 graph2_2b graph2_3 catA_1 pred_set

(* aux for 4.3-c5: a Sets pushout along an injective map has injective opposite side *)
Theorem fagt_4_3_c5_aux_inj:
  !(A : 'a set) B C D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    (?p q : 'a. p <> q) /\
    is_pushout Sets (A,B,C,D) (m,f) (n,g) /\
    INJ m A B ==>
    INJ n C D
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `m IN Sets.hom A B /\ f IN Sets.hom A C /\
   n IN Sets.hom C D /\ g IN Sets.hom B D /\
   (!a. a IN A ==> g (m a) = n (f a))` by
    metis_tac[fagt_4_2_aux_po] >>
  `!c0. c0 IN C ==> n c0 IN D` by
    (rpt strip_tac >> metis_tac[fagt_4_2_aux_hom_in]) >>
  `!a. a IN A ==> m a IN B` by metis_tac[fagt_4_2_aux_hom_in] >>
  `!a. a IN A ==> f a IN C` by metis_tac[fagt_4_2_aux_hom_in] >>
  simp[INJ_DEF] >>
  CCONTR_TAC >> fs[] >>
  rename1 `n c1 = n c2` >>
  qabbrev_tac `Y = (p INSERT q INSERT EMPTY : 'a set)` >>
  qabbrev_tac `kfn = (\z : 'a. if z IN C then (if z = c1 then p else q) else ARB)` >>
  qabbrev_tac `hfn = (\z : 'a. if z IN B then
        (if (?a1. a1 IN A /\ m a1 = z /\ f a1 = c1) then p else q) else ARB)` >>
  `!a0. a0 IN A ==> hfn (m a0) = kfn (f a0)` by
    (rpt strip_tac >> qunabbrev_tac `hfn` >> qunabbrev_tac `kfn` >>
     `m a0 IN B` by metis_tac[] >> `f a0 IN C` by metis_tac[] >>
     `(?a1. a1 IN A /\ m a1 = m a0 /\ f a1 = c1) <=> f a0 = c1` by
       (eq_tac
        >- (rpt strip_tac >> `a1 = a0` by metis_tac[fagt_4_2_aux_inj_eq] >> metis_tac[])
        >- (strip_tac >> qexists_tac `a0` >> simp[])) >>
     rw[]) >>
  `hfn IN Sets.hom B Y` by
    (rw[fagt_4_2_aux_hom] >> qunabbrev_tac `hfn` >> qunabbrev_tac `Y` >>
     rpt strip_tac >> rw[] >> fs[pred_setTheory.IN_INSERT]) >>
  `kfn IN Sets.hom C Y` by
    (rw[fagt_4_2_aux_hom] >> qunabbrev_tac `kfn` >> qunabbrev_tac `Y` >>
     rpt strip_tac >> rw[] >> fs[pred_setTheory.IN_INSERT]) >>
  `Sets.comp A B Y hfn m = Sets.comp A C Y kfn f` by
    rw[Sets_def, FUN_EQ_THM] >>
  `Y IN Sets.obj` by rw[Sets_def] >>
  `?y. y IN Sets.hom D Y /\
       Sets.comp B D Y y g = hfn /\ Sets.comp C D Y y n = kfn` by
    (qspecl_then [`A`,`B`,`C`,`D`,`m`,`f`,`n`,`g`,`Y`,`hfn`,`kfn`]
       mp_tac fagt_4_3_c1_aux_po_ex >>
     impl_tac >- metis_tac[] >>
     strip_tac >>
     pop_assum (fn th => assume_tac (SIMP_RULE bool_ss [EXISTS_UNIQUE_THM] th)) >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `(Sets.comp C D Y y n) c1 = y (n c1)` by metis_tac[fagt_4_2_aux_comp] >>
  `(Sets.comp C D Y y n) c2 = y (n c2)` by metis_tac[fagt_4_2_aux_comp] >>
  `kfn c1 = p` by (qunabbrev_tac `kfn` >> simp[]) >>
  `kfn c2 = q` by (qunabbrev_tac `kfn` >> simp[]) >>
  metis_tac[]
QED

(* ENCODING allowance 5: (?p q. p <> q) is the weaker size condition, needed for Rem 2.25 *)
(* Claim 4.3-c5 p83 l60 | deps: Def 4.1, Def 2.22, Claim 4.3-c3 | proof: own *)
Theorem fagt_4_3_c5:
  !(A : 'a set) B C D A' B' C' D'
    (m : 'a -> 'a) f (n : 'a -> 'a) g
    (m' : 'a -> 'a) f' (n' : 'a -> 'a) g'
    (a : 'a -> 'a) b c d.
    (?p q : 'a. p <> q) /\
    A' IN Sets.obj /\ B' IN Sets.obj /\ C' IN Sets.obj /\ D' IN Sets.obj /\
    A IN Sets.obj /\ B IN Sets.obj /\ C IN Sets.obj /\ D IN Sets.obj /\
    a IN Sets.hom A' A /\ b IN Sets.hom B' B /\
    c IN Sets.hom C' C /\ d IN Sets.hom D' D /\
    m IN Sets.hom A B /\ f IN Sets.hom A C /\
    g IN Sets.hom B D /\ n IN Sets.hom C D /\
    m' IN Sets.hom A' B' /\ f' IN Sets.hom A' C' /\
    g' IN Sets.hom B' D' /\ n' IN Sets.hom C' D' /\
    Sets.comp A' A C f a = Sets.comp A' C' C c f' /\
    Sets.comp A' A B m a = Sets.comp A' B' B b m' /\
    Sets.comp A' B' D' g' m' = Sets.comp A' C' D' n' f' /\
    Sets.comp C' D' D d n' = Sets.comp C' C D n c /\
    Sets.comp B' D' D d g' = Sets.comp B' B D g b /\
    Sets.comp A B D g m = Sets.comp A C D n f /\
    is_pushout Sets (A,B,C,D) (m,f) (n,g) /\
    mono Sets A B m /\
    is_pullback Sets (A',C',A,C) (f,c) (f',a) /\
    is_pullback Sets (A',B',A,B) (m,b) (m',a) /\
    is_pullback Sets (C',D',C,D) (n,d) (n',c) /\
    is_pullback Sets (B',D',B,D) (g,d) (g',b) ==>
    INJ m' A' B' /\ INJ n' C' D'
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `INJ m A B` by metis_tac[fagt_2_15_aux_1] >>
  `INJ n C D` by
    (qspecl_then [`A`,`B`,`C`,`D`,`m`,`f`,`n`,`g`] mp_tac fagt_4_3_c5_aux_inj >>
     impl_tac >- metis_tac[] >> simp[]) >>
  conj_tac
  >- (qspecl_then [`A'`,`B'`,`A`,`B`,`m`,`b`,`m'`,`a`] mp_tac fagt_4_2_aux_pb_inj >>
      impl_tac >- metis_tac[] >> simp[])
  >- (qspecl_then [`C'`,`D'`,`C`,`D`,`n`,`d`,`n'`,`c`] mp_tac fagt_4_2_aux_pb_inj >>
      impl_tac >- metis_tac[] >> simp[])
QED
