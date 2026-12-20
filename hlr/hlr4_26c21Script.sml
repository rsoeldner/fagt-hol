Theory hlr4_26c21

Ancestors hlr4_13 hlr4_26c3 hlr4_26c5 hlr4_26c20 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c21 p97 l1 | deps: Claim 4.26-c5, Claim 4.26-c3, Claim 4.26-c20 | proof: book *)
Theorem fagt_4_26_c21:
  !(Cat : ('o,'m) cat) M A B Cc C' D U k l s u l' u' x y h.
    is_category Cat /\
    is_weak_adhesive_hlr_category Cat M /\
    A IN Cat.obj /\ B IN Cat.obj /\ Cc IN Cat.obj /\ C' IN Cat.obj /\
    D IN Cat.obj /\ U IN Cat.obj /\
    k IN Cat.hom A B /\ l IN Cat.hom A Cc /\ s IN Cat.hom B D /\
    u IN Cat.hom Cc D /\ l' IN Cat.hom A C' /\ u' IN Cat.hom C' D /\
    x IN Cat.hom U C' /\ y IN Cat.hom U Cc /\ h IN Cat.hom A U /\
    is_pushout Cat (A,B,Cc,D) (k,l) (u,s) /\
    is_pushout Cat (A,B,C',D) (k,l') (u',s) /\
    k IN M /\
    is_pullback Cat (U,C',Cc,D) (u,u') (x,y) /\
    Cat.comp A U C' x h = l' /\ Cat.comp A U Cc y h = l /\
    u' IN M /\ y IN M ==>
    is_pushout Cat (A,A,U,C') (Cat.id A,h) (x,l') /\
    iso Cat U C' x
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`Cat`,`M`,`A`,`B`,`Cc`,`C'`,`D`,`U`,`k`,`l`,`s`,`u`,
     `l'`,`u'`,`x`,`y`,`h`] fagt_4_26_c20) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `Cat.id A IN Cat.hom A A /\ Cat.comp A A A (Cat.id A) (Cat.id A) = Cat.id A /\
   Cat.comp A A B k (Cat.id A) = k` by fs[fagt_2_10_def] >>
  `is_pushout Cat (A,A,U,C') (Cat.id A,h) (x,l')` by
    (qspecl_then [`Cat`,`M`,`A`,`B`,`Cc`,`D`,`k`,`l`,`s`,`u`,
        `A`,`A`,`U`,`C'`,`Cat.id A`,`k`,`y`,`u'`,`Cat.id A`,`h`,`l'`,`x`]
        mp_tac fagt_4_26_c5 >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `iso Cat A A (Cat.id A)` by
    (rw[fagt_A_9_def] >> qexists_tac `Cat.id A` >> simp[]) >>
  metis_tac[fagt_4_26_c3]
QED
