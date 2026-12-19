Theory hlr4_3c1

Ancestors hlr4_1 hlr4_1b graph2_2 graph2_2b graph2_3 catA_1 pred_set

(* aux for 4.3-c1 *)
Theorem fagt_4_3_c1_aux_po_ex:
  !(A : 'a set) B C D (m : 'a -> 'a) f (n : 'a -> 'a) g X h k.
    is_pushout Sets (A,B,C,D) (m,f) (n,g) /\
    X IN Sets.obj /\ h IN Sets.hom B X /\ k IN Sets.hom C X /\
    Sets.comp A C X k f = Sets.comp A B X h m ==>
    ?!x. x IN Sets.hom D X /\
         Sets.comp B D X x g = h /\
         Sets.comp C D X x n = k
Proof
  rw[fagt_2_16_def]
QED

(* aux for 4.3-c1: a Sets pushout along an injective morphism is a pullback *)
Theorem fagt_4_3_c1_aux_po_pb:
  !(A : 'a set) B C D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    (?p q : 'a. p <> q) /\
    is_pushout Sets (A,B,C,D) (m,f) (n,g) /\
    INJ m A B ==>
    is_pullback Sets (A,B,C,D) (n,g) (m,f)
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `m IN Sets.hom A B /\ f IN Sets.hom A C /\
   n IN Sets.hom C D /\ g IN Sets.hom B D /\
   (!a. a IN A ==> g (m a) = n (f a))` by
    metis_tac[fagt_4_2_aux_po] >>
  `!a b. a IN A ==> m a IN B` by
    (rpt strip_tac >> metis_tac[fagt_4_2_aux_hom_in]) >>
  `!a c. a IN A ==> f a IN C` by
    (rpt strip_tac >> metis_tac[fagt_4_2_aux_hom_in]) >>
  `!b0. b0 IN B ==> g b0 IN D` by
    (rpt strip_tac >> metis_tac[fagt_4_2_aux_hom_in]) >>
  `!c0. c0 IN C ==> n c0 IN D` by
    (rpt strip_tac >> metis_tac[fagt_4_2_aux_hom_in]) >>
  `!b c. b IN B /\ c IN C /\ g b = n c ==>
         ?!a. a IN A /\ m a = b /\ f a = c` by
    (rpt strip_tac >>
     `?a. a IN A /\ m a = b /\ f a = c` by
       (Cases_on `?a. a IN A /\ m a = b /\ f a = c`
        >- (pop_assum strip_assume_tac >> qexists_tac `a` >> simp[])
        >- (qabbrev_tac `Y = (p INSERT q INSERT EMPTY : 'a set)` >>
            qabbrev_tac `kfn = (\z : 'a.
              if z IN C then (if z = c then q else p) else ARB)` >>
            qabbrev_tac `hfn = (\z : 'a.
              if z IN B then
                (if z = b then p else
                 if (?a1. a1 IN A /\ m a1 = z /\ f a1 = c) then q else p)
              else ARB)` >>
            `!a0. a0 IN A ==> hfn (m a0) = kfn (f a0)` by
              (rpt strip_tac >>
               qunabbrev_tac `hfn` >> qunabbrev_tac `kfn` >>
               `m a0 IN B` by metis_tac[fagt_4_2_aux_hom_in] >>
               `f a0 IN C` by metis_tac[fagt_4_2_aux_hom_in] >>
               Cases_on `m a0 = b`
               >- (`f a0 <> c` by
                     (spose_not_then strip_assume_tac >> metis_tac[]) >>
                   simp[])
               >- (`(?a1. a1 IN A /\ m a1 = m a0 /\ f a1 = c) <=> f a0 = c` by
                     (eq_tac
                      >- (rpt strip_tac >>
                          `a1 = a0` by metis_tac[fagt_4_2_aux_inj_eq] >>
                          metis_tac[])
                      >- (strip_tac >> qexists_tac `a0` >> simp[])) >>
                   rw[])) >>
            `hfn IN Sets.hom B Y` by
              (rw[fagt_4_2_aux_hom] >>
               qunabbrev_tac `hfn` >> qunabbrev_tac `Y` >>
               rpt strip_tac >> rw[] >> fs[pred_setTheory.IN_INSERT]) >>
            `kfn IN Sets.hom C Y` by
              (rw[fagt_4_2_aux_hom] >>
               qunabbrev_tac `kfn` >> qunabbrev_tac `Y` >>
               rpt strip_tac >> rw[] >> fs[pred_setTheory.IN_INSERT]) >>
            `Sets.comp A B Y hfn m = Sets.comp A C Y kfn f` by
              rw[Sets_def, FUN_EQ_THM] >>
            `Y IN Sets.obj` by (rw[Sets_def]) >>
            `(is_pushout Sets (A,B,C,D) (m,f) (n,g) /\
              Y IN Sets.obj /\
              hfn IN Sets.hom B Y /\ kfn IN Sets.hom C Y /\
              Sets.comp A C Y kfn f = Sets.comp A B Y hfn m)` by
              (rpt conj_tac >> metis_tac[]) >>
            `?y. y IN Sets.hom D Y /\
                 Sets.comp B D Y y g = hfn /\
                 Sets.comp C D Y y n = kfn` by
              (qspecl_then [`A`,`B`,`C`,`D`,`m`,`f`,`n`,`g`,`Y`,`hfn`,`kfn`]
                 mp_tac fagt_4_3_c1_aux_po_ex >>
               impl_tac >- metis_tac[] >>
               strip_tac >>
               pop_assum (fn th => assume_tac
                 (SIMP_RULE bool_ss [EXISTS_UNIQUE_THM] th)) >>
               metis_tac[]) >>
            pop_assum strip_assume_tac >>
            `(Sets.comp B D Y y g) b = y (g b)` by
              metis_tac[fagt_4_2_aux_comp] >>
            `(Sets.comp C D Y y n) c = y (n c)` by
              metis_tac[fagt_4_2_aux_comp] >>
            `hfn b = p` by
              (qunabbrev_tac `hfn` >> fs[]) >>
            `kfn c = q` by
              (qunabbrev_tac `kfn` >> fs[]) >>
            `p = q` by metis_tac[] >>
            metis_tac[])) >>
     pop_assum strip_assume_tac >>
     simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
     >- (qexists_tac `a` >> metis_tac[])
     >- (rpt strip_tac >> metis_tac[fagt_4_2_aux_inj_eq])) >>
  irule fagt_4_2_aux_pb_mk >>
  rpt conj_tac >> metis_tac[]
QED

(* Claim 4.3-c1 p83 l56 | deps: Def 4.1, Fact 4.2, Rem 2.25, Fact 2.23, Fact 2.27 | proof: book *)
Theorem fagt_4_3_c1:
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
    is_pushout Sets (A',B',C',D') (m',f') (n',g') ==>
    mono Sets A' B' m' /\
    is_pullback Sets (A',B',C',D') (n',g') (m',f') /\
    is_pullback Sets (A,B,C,D) (n,g) (m,f) /\
    is_pullback Sets (A',C',A,C) (f,c) (f',a) /\
    is_pullback Sets (A',B',A,B) (m,b) (m',a)
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `m' IN Sets.hom A' B' /\ INJ m' A' B'` by
    (`m IN Sets.hom A B /\ INJ m A B` by metis_tac[fagt_2_15_aux_1] >>
     `INJ m' A' B'` by metis_tac[fagt_4_2_aux_pb_inj] >>
     `m' IN Sets.hom A' B'` by
       (qpat_x_assum `is_pullback Sets (A',B',A,B) (m,b) (m',a)`
          (strip_assume_tac o REWRITE_RULE [fagt_4_2_aux_pb]) >>
        fs[]) >>
     metis_tac[]) >>
  `mono Sets A' B' m'` by metis_tac[fagt_2_15_aux_1] >>
  `INJ m A B` by metis_tac[fagt_2_15_aux_1] >>
  `is_pullback Sets (A,B,C,D) (n,g) (m,f)` by
    (irule fagt_4_3_c1_aux_po_pb >>
     rpt conj_tac >> metis_tac[]) >>
  `is_pullback Sets (A',B',C',D') (n',g') (m',f')` by
    (irule fagt_4_3_c1_aux_po_pb >>
     rpt conj_tac >> metis_tac[]) >>
  rpt conj_tac >> metis_tac[]
QED
