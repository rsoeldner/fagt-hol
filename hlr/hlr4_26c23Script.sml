Theory hlr4_26c23

Ancestors hlr4_13 hlr4_26c22 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c23 p97 l1 | deps: Claim 4.26-c22 | proof: book *)
Theorem fagt_4_26_c23:
  !(Cat : ('o,'m) cat) M A B Cc C' D k l s u l' u'.
    is_category Cat /\
    is_weak_adhesive_hlr_category Cat M /\
    A IN Cat.obj /\ B IN Cat.obj /\ Cc IN Cat.obj /\ C' IN Cat.obj /\
    D IN Cat.obj /\
    k IN Cat.hom A B /\ l IN Cat.hom A Cc /\ s IN Cat.hom B D /\
    u IN Cat.hom Cc D /\ l' IN Cat.hom A C' /\ u' IN Cat.hom C' D /\
    is_pushout Cat (A,B,Cc,D) (k,l) (u,s) /\
    is_pushout Cat (A,B,C',D) (k,l') (u',s) /\
    k IN M ==>
    ?i. iso Cat Cc C' i /\
        Cat.comp A Cc C' i l = l' /\
        Cat.comp Cc C' D u' i = u
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category Cat M`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_4_13_def] th)) >>
  qpat_x_assum `is_category Cat`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_2_10_def] th)) >>
  `u' IN M` by metis_tac[] >>
  `?U x y. is_pullback Cat (U,C',Cc,D) (u,u') (x,y)` by metis_tac[] >>
  `U IN Cat.obj /\ x IN Cat.hom U C' /\ y IN Cat.hom U Cc /\
   Cat.comp U C' D u' x = Cat.comp U Cc D u y` by
    (qpat_x_assum `is_pullback Cat (U,C',Cc,D) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >> simp[]) >>
  `Cat.comp A B D s k = Cat.comp A Cc D u l /\
   Cat.comp A B D s k = Cat.comp A C' D u' l'` by
    (qpat_x_assum `is_pushout Cat (A,B,Cc,D) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     qpat_x_assum `is_pushout Cat (A,B,C',D) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     conj_tac >> first_assum (ACCEPT_TAC o SYM)) >>
  `?h. h IN Cat.hom A U /\ Cat.comp A U C' x h = l' /\
       Cat.comp A U Cc y h = l` by
    (qpat_x_assum `is_pullback Cat (U,C',Cc,D) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
     first_x_assum (qspecl_then [`A`,`l'`,`l`] mp_tac) >>
     impl_tac >-
       (simp[] >>
        qpat_x_assum `Cat.comp A B D s k = Cat.comp A Cc D u l`
          (fn th => REWRITE_TAC [GSYM th]) >>
        first_assum ACCEPT_TAC) >>
     simp[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  qspecl_then [`Cat`,`M`,`A`,`B`,`Cc`,`C'`,`D`,`U`,`k`,`l`,`s`,`u`,
     `l'`,`u'`,`x`,`y`,`h`] mp_tac fagt_4_26_c22 >>
  impl_tac >- simp[] >>
  strip_tac >>
  qpat_x_assum `iso Cat U Cc y`
    (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  rename1 `Cat.comp Cc U Cc y yi = Cat.id Cc` >>
  qexists_tac `Cat.comp Cc U C' x yi` >>
  rpt conj_tac
  >- (qpat_x_assum `iso Cat U C' x`
        (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
      rw[fagt_A_9_def] >>
      qexists_tac `Cat.comp C' U Cc y j` >> simp[] >>
      metis_tac[])
  >- (`Cat.comp A U Cc y h = l` by simp[] >>
      `Cat.comp A Cc C' (Cat.comp Cc U C' x yi) (Cat.comp A U Cc y h) =
       Cat.comp A U C' x (Cat.comp A Cc U yi (Cat.comp A U Cc y h))` by
        metis_tac[] >>
      `Cat.comp A Cc U yi (Cat.comp A U Cc y h) =
       Cat.comp A U U (Cat.comp U Cc U yi y) h` by metis_tac[] >>
      metis_tac[])
  >> `Cat.comp Cc C' D u' (Cat.comp Cc U C' x yi) =
      Cat.comp Cc U D (Cat.comp U C' D u' x) yi` by metis_tac[] >>
  `Cat.comp Cc U D (Cat.comp U Cc D u y) yi =
   Cat.comp Cc Cc D u (Cat.comp Cc U Cc y yi)` by metis_tac[] >>
  metis_tac[]
QED
