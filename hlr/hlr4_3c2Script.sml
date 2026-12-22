Theory hlr4_3c2

Ancestors hlr4_3c4 hlr4_3c3 hlr4_1 hlr4_1b graph2_2 graph2_2b catA_1 pred_set

(* ENCODING allowance 5: (?p q. p <> q) is the weaker size condition, needed for Rem 2.25 *)
(* Claim 4.3-c2 p83 l60 | deps: Def 4.1, Fact 4.2, Fact 2.23, Fact 2.27, Rem 2.25, Def 2.22, Claim 4.3-c3, Claim 4.3-c4 | proof: own *)
Theorem fagt_4_3_c2:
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
    is_pullback Sets (A',B',C',D') (n',g') (m',f') /\
    (IMAGE g' B' UNION IMAGE n' C' = D' /\
     (!b1 b2. b1 IN B' /\ b2 IN B' /\ b1 <> b2 /\ g' b1 = g' b2 ==>
              b1 IN IMAGE m' A' /\ b2 IN IMAGE m' A') ==>
     is_pushout Sets (A',B',C',D') (m',f') (n',g'))
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (irule fagt_4_3_c3 >> metis_tac[])
  >- (strip_tac >> irule fagt_4_3_c4 >> metis_tac[])
QED
