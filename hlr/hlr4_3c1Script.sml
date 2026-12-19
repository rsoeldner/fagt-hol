Theory hlr4_3c1

Ancestors hlr4_1 hlr4_1b graph2_2 graph2_2b graph2_3 pred_set

(* aux for 4.3-c1: a Sets pushout along an injective morphism is a pullback *)
Theorem fagt_4_3_c1_aux_po_pb:
  !(A : 'a set) B C D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    INFINITE univ(:'a) /\
    is_pushout Sets (A,B,C,D) (m,f) (n,g) /\
    INJ m A B ==>
    is_pullback Sets (A,B,C,D) (n,g) (m,f)
Proof
  rpt gen_tac >> strip_tac >>
  `m IN Sets.hom A B /\ f IN Sets.hom A C /\
   n IN Sets.hom C D /\ g IN Sets.hom B D /\
   (!a. a IN A ==> g (m a) = n (f a))` by
    metis_tac[fagt_4_2_aux_po] >>
  qspecl_then [`A`,`B`,`C`,`D`,`m`,`f`,`n`,`g`] mp_tac fagt_4_2_aux_1 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `!b c. b IN B /\ c IN C /\ g b = n c ==>
         ?!a. a IN A /\ m a = b /\ f a = c` by
    (rpt strip_tac >>
     `h (g b) = INR c` by
       (`h (g b) = h (n c)` by
          (qpat_x_assum `g b = n c` (fn th => ACCEPT_TAC (AP_TERM ``h:'a -> 'a + 'a`` th))) >>
        qpat_x_assum `!c. c IN C ==> h (n c) = INR c`
          (fn th => qspec_then `c` mp_tac th) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        metis_tac[]) >>
     `b IN IMAGE m A` by
       (spose_not_then strip_assume_tac >>
        `h (g b) = INL b` by
          (qpat_x_assum `!b. b IN B /\ b NOTIN IMAGE m A ==> h (g b) = INL b`
             (fn th => qspec_then `b` mp_tac th) >>
           impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
           strip_tac >> first_assum ACCEPT_TAC) >>
        `INL b = INR c` by metis_tac[] >>
        metis_tac[sumTheory.INR_neq_INL]) >>
     `?a. a IN A /\ m a = b` by
       (fs[pred_setTheory.IN_IMAGE] >> metis_tac[]) >>
     pop_assum strip_assume_tac >>
     `n (f a) = n c` by
       (qpat_x_assum `!a. a IN A ==> g (m a) = n (f a)`
          (fn th => qspec_then `a` mp_tac th) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        strip_tac >> metis_tac[]) >>
     `f a = c` by metis_tac[fagt_4_2_aux_inj_eq] >>
     simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
     >- (qexists_tac `a` >> rpt conj_tac >> first_assum ACCEPT_TAC)
     >- (rpt strip_tac >>
         `m a' = m a` by metis_tac[] >>
         `a' = a` by metis_tac[fagt_4_2_aux_inj_eq] >>
         metis_tac[])) >>
  irule fagt_4_2_aux_pb_mk >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
QED

(* Claim 4.3-c1 p83 l56 | deps: Def 4.1, Fact 4.2, Rem 2.25, Fact 2.23, Fact 2.27 | proof: book *)
Theorem fagt_4_3_c1:
  !(A : 'a set) B C D A' B' C' D'
    (m : 'a -> 'a) f (n : 'a -> 'a) g
    (m' : 'a -> 'a) f' (n' : 'a -> 'a) g'
    (a : 'a -> 'a) b c d.
    INFINITE univ(:'a) /\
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
  rpt gen_tac >> strip_tac >>
  `m' IN Sets.hom A' B' /\ INJ m' A' B'` by
    (`m IN Sets.hom A B /\ INJ m A B` by metis_tac[fagt_2_15_aux_1] >>
     `INJ m' A' B'` by metis_tac[fagt_4_2_aux_pb_inj] >>
     `m' IN Sets.hom A' B'` by
       (qpat_x_assum `is_pullback Sets (A',B',A,B) (m,b) (m',a)`
          (strip_assume_tac o REWRITE_RULE [fagt_4_2_aux_pb]) >>
        first_assum ACCEPT_TAC) >>
     metis_tac[]) >>
  `mono Sets A' B' m'` by metis_tac[fagt_2_15_aux_1] >>
  `INJ m A B` by metis_tac[fagt_2_15_aux_1] >>
  `is_pullback Sets (A,B,C,D) (n,g) (m,f)` by
    (irule fagt_4_3_c1_aux_po_pb >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >>
  `is_pullback Sets (A',B',C',D') (n',g') (m',f')` by
    (irule fagt_4_3_c1_aux_po_pb >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
QED
