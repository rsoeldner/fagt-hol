Theory hlr4_26c6

Ancestors hlr4_4 hlr4_10u1 hlr4_26c2 hlr4_27 catA_1 catA_1b graph2_2 pred_set

(* Claim 4.26-c6 p96 l5 | deps: Fact 4.27, Def 4.9, Def 4.10-u1, Claim 4.26-c2 | proof: book *)
Theorem fagt_4_26_c6:
  !(Cat : ('o,'m) cat) M A C Cc D l k n u.
    is_category Cat /\
    is_adhesive_hlr_category Cat M /\
    is_pushout Cat (A,C,Cc,D) (l,k) (n,u) /\
    k IN M ==>
    Cat.comp A A Cc k (Cat.id A) = Cat.comp A A Cc k (Cat.id A) /\
    Cat.comp A A C l (Cat.id A) = Cat.comp A C C (Cat.id C) l /\
    Cat.comp A C C (Cat.id C) l = Cat.comp A A C l (Cat.id A) /\
    Cat.comp A C D u l = Cat.comp A Cc D n k /\
    Cat.comp C C D u (Cat.id C) = Cat.comp C C D u (Cat.id C) /\
    Cat.comp A C D u l = Cat.comp A Cc D n k /\
    is_pushout Cat (A,C,A,C) (l,Cat.id A) (l,Cat.id C) /\
    is_pullback Cat (A,A,A,Cc) (k,k) (Cat.id A,Cat.id A) /\
    is_pullback Cat (A,C,A,C) (l,Cat.id C) (l,Cat.id A) /\
    k IN M /\ u IN M /\ Cat.id C IN M
Proof
  rpt strip_tac >>
  qpat_x_assum `is_adhesive_hlr_category Cat M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_9_def]) >>
  qpat_x_assum `is_category Cat`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_2_10_def] th)) >>
  qpat_x_assum `is_pushout Cat (A,C,Cc,D) (l,k) (n,u)`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  `is_pushout Cat (A,C,A,C) (l, Cat.id A) (l, Cat.id C) /\
   is_pullback Cat (A,C,A,C) (l, Cat.id C) (l, Cat.id A)` by
    metis_tac[fagt_4_26_c2] >>
  pop_assum strip_assume_tac >>
  `mono Cat A Cc k` by metis_tac[] >>
  `is_pullback Cat (A,A,A,Cc) (k,k) (Cat.id A,Cat.id A)` by
    metis_tac[fagt_4_27] >>
  `u IN M` by metis_tac[] >>
  `Cat.id A IN M` by metis_tac[] >>
  `Cat.id C IN M` by metis_tac[] >>
  metis_tac[]
QED
