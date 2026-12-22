Theory hlr4_3c4

Ancestors hlr4_3c3 hlr4_3c5 hlr4_3c6 hlr4_1 hlr4_1b graph2_2 graph2_2b catA_1 pred_set

(* Claim 4.3-c4 p83 l60 | deps: Def 4.1, Fact 2.23, Rem 2.25, Def 2.22, Claim 4.3-c3, Claim 4.3-c5, Claim 4.3-c6 | proof: own *)
Theorem fagt_4_3_c4:
  !(A : 'a set) B C D A' B' C' D'
    (m : 'a -> 'a) f (n : 'a -> 'a) g
    (m' : 'a -> 'a) f' (n' : 'a -> 'a) g'
    (a : 'a -> 'a) b c d.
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
    is_pullback Sets (B',D',B,D) (g,d) (g',b) /\
    IMAGE g' B' UNION IMAGE n' C' = D' /\
    (!b1 b2. b1 IN B' /\ b2 IN B' /\ b1 <> b2 /\ g' b1 = g' b2 ==>
             b1 IN IMAGE m' A' /\ b2 IN IMAGE m' A') ==>
    is_pushout Sets (A',B',C',D') (m',f') (n',g')
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `?p q : 'a. p <> q`
  >- (`INJ m' A' B' /\ INJ n' C' D'` by (irule fagt_4_3_c5 >> metis_tac[]) >>
      `is_pullback Sets (A',B',C',D') (n',g') (m',f')`
        by (irule fagt_4_3_c3 >> metis_tac[]) >>
      irule fagt_4_3_c6 >> metis_tac[]) >>
  fs[] >> `!u v : 'a. u = v` by metis_tac[] >>
  `!h k : 'a -> 'a. h = k` by simp[FUN_EQ_THM] >>
  simp[fagt_2_16_def] >> rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >>
  qexists_tac `h` >> qpat_x_assum `h IN _` mp_tac >>
  qpat_x_assum `k IN _` mp_tac >>
  qpat_x_assum `IMAGE g' B' UNION _ = _` mp_tac >>
  simp[Sets_def, EXTENSION] >> metis_tac[]
QED
