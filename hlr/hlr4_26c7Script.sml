Theory hlr4_26c7

Ancestors hlr4_13 hlr4_27 hlr4_26c1 hlr4_26c2 hlr4_26c5 catA_1 catA_1b pred_set

(* Claim 4.26-c7 p96 l5 | deps: Def 4.13, Def 4.9, Claim 4.26-c5, Claim 4.26-c6 | proof: book *)
Theorem fagt_4_26_c7:
  !(Cat : ('o,'m) cat) M A C Cc D l k n u.
    is_category Cat /\
    is_weak_adhesive_hlr_category Cat M /\
    is_pushout Cat (A,C,Cc,D) (l,k) (n,u) /\
    k IN M ==>
    is_pullback Cat (A,C,Cc,D) (n,u) (l,k)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category Cat`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_2_10_def] th)) >>
  qpat_x_assum `is_weak_adhesive_hlr_category Cat M`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_4_13_def] th)) >>
  qpat_x_assum `is_pushout Cat (A,C,Cc,D) (l,k) (n,u)`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  `mono Cat A Cc k` by metis_tac[] >>
  `u IN M` by metis_tac[] >>
  `is_pushout Cat (A,C,A,C) (l, Cat.id A) (l, Cat.id C) /\
   is_pullback Cat (A,C,A,C) (l, Cat.id C) (l, Cat.id A)` by
    metis_tac[fagt_4_26_c2] >>
  pop_assum strip_assume_tac >>
  `is_pullback Cat (A,A,A,Cc) (k,k) (Cat.id A,Cat.id A)` by
    metis_tac[fagt_4_27] >>
  `Cat.id A IN M` by metis_tac[] >>
  `Cat.id C IN M` by metis_tac[] >>
  `is_pushout Cat (A,A,C,C) (Cat.id A,l) (Cat.id C,l)` by
    metis_tac[fagt_4_26_c1] >>
  `is_pushout Cat (A,Cc,C,D) (k,l) (u,n)` by
    metis_tac[fagt_4_26_c1] >>
  qspecl_then
    [`Cat`,`M`,`A`,`Cc`,`C`,`D`,`k`,`l`,`n`,`u`,
     `A`,`A`,`C`,`C`,
     `Cat.id A`,`k`,`Cat.id C`,`u`,
     `Cat.id A`,`l`,`l`,`Cat.id C`]
    mp_tac fagt_4_26_c5 >>
  impl_tac >- (
    rpt conj_tac >> metis_tac[]) >>
  disch_then assume_tac >>
  `is_pullback Cat (C,C,C,D) (u,u) (Cat.id C,Cat.id C) /\
   is_pullback Cat (A,C,Cc,D) (n,u) (l,k)` by
    metis_tac[] >>
  pop_assum strip_assume_tac >>
  metis_tac[]
QED
