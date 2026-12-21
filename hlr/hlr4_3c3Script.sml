Theory hlr4_3c3

Ancestors hlr4_3c1 hlr4_1 hlr4_1b graph2_2 graph2_2b graph2_3 catA_1 pred_set

(* aux for 4.3-c3: a pullback square may be reflected *)
Theorem fagt_4_3_c3_aux_swap:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_pullback C (A,B,Cc,D) (f,g) (f',g') ==>
    is_pullback C (A,Cc,B,D) (g,f) (g',f')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  rw[fagt_2_22_def] >>
  first_x_assum (qspecl_then [`X`,`k`,`h`] mp_tac) >>
  impl_tac >- simp[] >>
  `!x. (x IN C.hom X A /\ C.comp X A Cc g' x = h /\ C.comp X A B f' x = k) <=>
       (x IN C.hom X A /\ C.comp X A B f' x = k /\ C.comp X A Cc g' x = h)` by metis_tac[] >>
  pop_assum (fn th => REWRITE_TAC [th]) >> simp[]
QED

(* ENCODING allowance 5: (?p q. p <> q) is the weaker size condition, needed for Rem 2.25 *)
(* Claim 4.3-c3 p83 l60 | deps: Def 4.1, Fact 2.23, Fact 2.27, Rem 2.25, Def 2.22 | proof: own *)
Theorem fagt_4_3_c3:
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
    is_pullback Sets (A',B',C',D') (n',g') (m',f')
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `is_category Sets` by simp[fagt_2_12_c1] >>
  `INJ m A B` by metis_tac[fagt_2_15_aux_1] >>
  `is_pullback Sets (A,B,C,D) (n,g) (m,f)` by
    (irule fagt_4_3_c1_aux_po_pb >> rpt conj_tac >> metis_tac[]) >>
  `is_pullback Sets (A',A,C',C) (c,f) (a,f')` by
    metis_tac[fagt_4_3_c3_aux_swap] >>
  `is_pullback Sets (B',B,D',D) (d,g) (b,g')` by
    metis_tac[fagt_4_3_c3_aux_swap] >>
  `is_pullback Sets (A',B,C',D) (Sets.comp C' C D n c, g) (Sets.comp A' A B m a, f')` by
    metis_tac[fagt_2_27] >>
  `is_pullback Sets (A',B,C',D) (Sets.comp C' D' D d n', g) (Sets.comp A' B' B b m', f')` by
    metis_tac[] >>
  qspecl_then [`Sets`,`A'`,`B'`,`C'`,`D'`,`B`,`D`,`n'`,`g'`,`m'`,`f'`,`d`,`g`,`b`]
    mp_tac (el 3 (CONJUNCTS fagt_2_27)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED
