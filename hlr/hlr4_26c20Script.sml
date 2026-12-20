Theory hlr4_26c20

Ancestors hlr4_13 hlr4_27 hlr4_26c1 hlr4_26c2 hlr4_26c7 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c20 p97 l1 | deps: Fact 4.27, Claim 4.26-c2, Claim 4.26-c7, Fact 2.27, Claim 4.26-c19 | proof: book *)
Theorem fagt_4_26_c20:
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
    Cat.comp A U C' x h = l' /\ Cat.comp A U Cc y h = l ==>
    Cat.comp A U C' x h = Cat.comp A A C' l' (Cat.id A) /\
    Cat.comp A U Cc y h = Cat.comp A A Cc l (Cat.id A) /\
    Cat.comp U C' D u' x = Cat.comp U Cc D u y /\
    Cat.comp A C' D u' l' = Cat.comp A B D s k /\
    Cat.comp A B D s k = Cat.comp A Cc D u l /\
    is_pullback Cat (A,A,A,B) (k,k) (Cat.id A,Cat.id A) /\
    is_pullback Cat (A,C',B,D) (s,u') (l',k) /\
    is_pullback Cat (U,C',Cc,D) (u,u') (x,y) /\
    is_pullback Cat (A,U,A,Cc) (l,y) (h,Cat.id A)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category Cat M`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_4_13_def] th)) >>
  qpat_x_assum `is_category Cat`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_2_10_def] th)) >>
  `Cat.comp A B D s k = Cat.comp A Cc D u l` by
    (qpat_x_assum `is_pushout Cat (A,B,Cc,D) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     qpat_x_assum `Cat.comp A Cc D u l = _` (ACCEPT_TAC o SYM)) >>
  `Cat.comp A C' D u' l' = Cat.comp A B D s k` by
    (qpat_x_assum `is_pushout Cat (A,B,C',D) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     qpat_x_assum `Cat.comp A C' D u' l' = _` ACCEPT_TAC) >>
  `Cat.comp U C' D u' x = Cat.comp U Cc D u y` by
    (qpat_x_assum `is_pullback Cat (U,C',Cc,D) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
     FIRST [qpat_x_assum `Cat.comp U C' D u' x = _` ACCEPT_TAC,
            qpat_x_assum `Cat.comp U Cc D u y = _` (ACCEPT_TAC o SYM)]) >>
  `Cat.comp A A C' l' (Cat.id A) = l' /\ Cat.comp A A Cc l (Cat.id A) = l` by
    simp[] >>
  (* back face *)
  `mono Cat A B k` by metis_tac[] >>
  `is_pullback Cat (A,A,A,B) (k,k) (Cat.id A,Cat.id A)` by metis_tac[fagt_4_27] >>
  (* (9) *)
  `is_pushout Cat (A,C',B,D) (l',k) (s,u')` by metis_tac[fagt_4_26_c1] >>
  `is_pullback Cat (A,C',B,D) (s,u') (l',k)` by metis_tac[fagt_4_26_c7] >>
  (* composite *)
  `is_pullback Cat (A,C',A,D) (Cat.comp A B D s k, u')
     (Cat.comp A A C' l' (Cat.id A), Cat.id A)` by
    (irule (el 2 (CONJUNCTS fagt_2_27)) >> simp[] >> metis_tac[]) >>
  `is_pullback Cat (A,C',A,D) (Cat.comp A Cc D u l, u')
     (Cat.comp A U C' x h, Cat.id A)` by metis_tac[] >>
  `is_pullback Cat (A,U,A,Cc) (l,y) (h,Cat.id A)` by
    (irule (el 3 (CONJUNCTS fagt_2_27)) >> simp[] >>
     qexistsl_tac [`C'`,`D`,`x`,`u`,`u'`] >> simp[]) >>
  simp[]
QED
