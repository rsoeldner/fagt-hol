Theory hlr4_26c10

Ancestors hlr4_13 hlr4_4 hlr4_10u1 hlr4_26c2 hlr4_27 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c10 p97 l1 | deps: Fact 4.27, Fact 2.27, Claim 4.26-c2, Claim 4.26-c8 | proof: own *)
Theorem fagt_4_26_c10:
  !(Cat : ('o,'m) cat) M A B Cc D E G k l s u r v w.
    is_category Cat /\
    is_weak_adhesive_hlr_category Cat M /\
    A IN Cat.obj /\ B IN Cat.obj /\ Cc IN Cat.obj /\ D IN Cat.obj /\
    E IN Cat.obj /\ G IN Cat.obj /\
    k IN Cat.hom A B /\ l IN Cat.hom A Cc /\ s IN Cat.hom B D /\
    u IN Cat.hom Cc D /\ r IN Cat.hom B E /\ v IN Cat.hom E G /\
    w IN Cat.hom D G /\
    Cat.comp A B D s k = Cat.comp A Cc D u l /\
    Cat.comp B E G v r = Cat.comp B D G w s /\
    is_pullback Cat (B,E,D,G) (w,v) (r,s) /\
    w IN M ==>
    r IN M /\
    Cat.comp A E G v (Cat.comp A B E r k) =
      Cat.comp A Cc G (Cat.comp Cc D G w u) l /\
    is_pullback Cat (A,Cc,A,Cc) (l,Cat.id Cc) (l,Cat.id A) /\
    is_pullback Cat (A,B,A,E) (Cat.comp A B E r k, r) (k, Cat.id A) /\
    is_pullback Cat (Cc,D,Cc,G) (Cat.comp Cc D G w u, w) (u, Cat.id Cc)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category Cat M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  qpat_x_assum `is_category Cat`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_2_10_def] th)) >>
  `r IN M` by metis_tac[] >>
  `mono Cat B E r` by metis_tac[] >>
  `mono Cat D G w` by metis_tac[] >>
  `is_pullback Cat (A,Cc,A,Cc) (l, Cat.id Cc) (l, Cat.id A)` by
    metis_tac[fagt_4_26_c2] >>
  `is_pullback Cat (A,B,A,B) (k, Cat.id B) (k, Cat.id A)` by
    metis_tac[fagt_4_26_c2] >>
  `is_pullback Cat (Cc,D,Cc,D) (u, Cat.id D) (u, Cat.id Cc)` by
    metis_tac[fagt_4_26_c2] >>
  `is_pullback Cat (B,B,B,E) (r,r) (Cat.id B,Cat.id B)` by
    metis_tac[fagt_4_27] >>
  `is_pullback Cat (D,D,D,G) (w,w) (Cat.id D,Cat.id D)` by
    metis_tac[fagt_4_27] >>
  `is_pullback Cat (A,B,A,E) (Cat.comp A B E r k, r) (k, Cat.id A)` by
    metis_tac[fagt_2_27] >>
  `is_pullback Cat (Cc,D,Cc,G) (Cat.comp Cc D G w u, w) (u, Cat.id Cc)` by
    metis_tac[fagt_2_27] >>
  metis_tac[]
QED
