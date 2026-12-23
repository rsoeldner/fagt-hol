Theory hlr6_5c2

Ancestors hlr6_5u1 hlr6_4 hlr6_1 hlr4_13 hlr4_4 catA_1b catA_1 pred_set

(* aux for 6.5-c2: a mono with a left-cancelled section is an iso *)
Theorem fagt_6_5_c2_aux_inv:
  !(C : ('o,'m) cat) A B B' b l' l.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ B' IN C.obj /\
    mono C B A b /\ mono C B' B l' /\
    l' IN C.hom B' B /\ l IN C.hom B B' /\
    C.comp B B' A (C.comp B' B A b l') l = b ==>
    C.comp B B' B l' l = C.id B /\ iso C B' B l'
Proof
  rpt gen_tac >> strip_tac >>
  `b IN C.hom B A` by fs[fagt_A_12_def] >>
  `C.id B IN C.hom B B /\ C.id B' IN C.hom B' B'` by
    metis_tac[fagt_2_10_def] >>
  `C.comp B B' B l' l IN C.hom B B /\ C.comp B' B B' l l' IN C.hom B' B'` by
    metis_tac[fagt_2_10_def] >>
  `C.comp B B' A (C.comp B' B A b l') l =
   C.comp B B A b (C.comp B B' B l' l)` by
    (qpat_x_assum `is_category C` mp_tac >> rewrite_tac[fagt_2_10_def] >>
     strip_tac >> first_x_assum irule >> simp[]) >>
  `C.comp B B A b (C.id B) = b` by metis_tac[fagt_2_10_def] >>
  `C.comp B B' B l' l = C.id B` by
    metis_tac[fagt_6_5_u1_aux_mono_cancel] >>
  `C.comp B' B B (C.comp B B' B l' l) l' =
   C.comp B' B' B l' (C.comp B' B B' l l')` by
    (qpat_x_assum `is_category C` mp_tac >> rewrite_tac[fagt_2_10_def] >>
     strip_tac >> first_x_assum irule >> simp[]) >>
  `C.comp B' B B (C.id B) l' = l' /\ C.comp B' B' B l' (C.id B') = l'` by
    metis_tac[fagt_2_10_def] >>
  `C.comp B' B B' l l' = C.id B'` by
    metis_tac[fagt_6_5_u1_aux_mono_cancel] >>
  simp[fagt_A_9_def] >> qexists_tac `l` >> simp[]
QED

(* Claim 6.5-c2 p129 l16 | deps: Def 6.1, Lemma A.21, Def 4.9, Def 4.13 | proof: book *)
Theorem fagt_6_5_c2:
  !(C : ('o,'m) cat) M M' A A' D D' B Cc B' Cc' a d m n b u c b' u' c'.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    is_initial_pushout C M A A' a B Cc b u c /\ a IN M' /\
    is_pushout C (A,D,A',D') (m,a) (n,d) /\ m IN M /\
    is_initial_pushout C M D D' d B' Cc' b' u' c' /\ d IN M' ==>
    (?l' k' l k.
       l' IN C.hom B' B /\ k' IN C.hom Cc' Cc /\ l' IN M /\ k' IN M /\
       C.comp B' B D (C.comp B A D m b) l' = b' /\
       C.comp Cc' Cc D' (C.comp Cc A' D' n c) k' = c' /\
       is_pushout C (B',B,Cc',Cc) (l',u') (k',u) /\
       l IN C.hom B B' /\ k IN C.hom Cc Cc' /\ l IN M /\ k IN M /\
       C.comp B B' A (C.comp B' B A b l') l = b /\
       C.comp Cc Cc' A' (C.comp Cc' Cc A' c k') k = c /\
       is_pushout C (B,B',Cc,Cc') (l,u) (k,u')) /\
    (!l' k' l k.
       l' IN C.hom B' B /\ k' IN C.hom Cc' Cc /\ l' IN M /\ k' IN M /\
       C.comp B' B D (C.comp B A D m b) l' = b' /\
       C.comp Cc' Cc D' (C.comp Cc A' D' n c) k' = c' /\
       is_pushout C (B',B,Cc',Cc) (l',u') (k',u) /\
       l IN C.hom B B' /\ k IN C.hom Cc Cc' /\ l IN M /\ k IN M /\
       C.comp B B' A (C.comp B' B A b l') l = b /\
       C.comp Cc Cc' A' (C.comp Cc' Cc A' c k') k = c /\
       is_pushout C (B,B',Cc,Cc') (l,u) (k,u') ==>
       C.comp B B' B l' l = C.id B /\ C.comp Cc Cc' Cc k' k = C.id Cc /\
       iso C B' B l' /\ iso C Cc' Cc k')
Proof
  rpt gen_tac >> disch_tac >>
  `is_weak_adhesive_hlr_category C M` by
    metis_tac[fagt_6_4_aux_adh_weak] >>
  fs[] >>
  `is_pushout C (B,A,Cc,A') (b,u) (c,a) /\ b IN M /\
   b IN C.hom B A /\ u IN C.hom B Cc /\ c IN C.hom Cc A' /\
   B IN C.obj /\ Cc IN C.obj /\ A IN C.obj /\ A' IN C.obj` by
    fs[fagt_6_1_def] >>
  `B' IN C.obj /\ Cc' IN C.obj /\ D IN C.obj /\ D' IN C.obj /\
   b' IN C.hom B' D /\ u' IN C.hom B' Cc' /\ c' IN C.hom Cc' D' /\ b' IN M` by
    fs[fagt_6_1_def] >>
  `m IN C.hom A D /\ n IN C.hom A' D' /\ d IN C.hom D D' /\ a IN C.hom A A'` by
    fs[fagt_A_17_def] >>
  `c IN M` by metis_tac[fagt_6_5_u1_aux_po_M] >>
  `mono C B A b /\ mono C Cc A' c` by metis_tac[fagt_6_5_u1_aux_mono] >>
  (* uniqueness half: b, c mono give the two identities, l', k' mono give isos *)
  `!l' k' l k.
     l' IN C.hom B' B /\ k' IN C.hom Cc' Cc /\ l' IN M /\ k' IN M /\
     l IN C.hom B B' /\ k IN C.hom Cc Cc' /\
     C.comp B B' A (C.comp B' B A b l') l = b /\
     C.comp Cc Cc' A' (C.comp Cc' Cc A' c k') k = c ==>
     C.comp B B' B l' l = C.id B /\ C.comp Cc Cc' Cc k' k = C.id Cc /\
     iso C B' B l' /\ iso C Cc' Cc k'` by
    (rpt gen_tac >> strip_tac >>
     `mono C B' B l' /\ mono C Cc' Cc k'` by
       metis_tac[fagt_6_5_u1_aux_mono] >>
     metis_tac[fagt_6_5_c2_aux_inv]) >>
  conj_tac >- (
    (* (5)+(10) is a pushout over d with top m.b in M *)
    `is_pushout C (B,D,Cc,D') (C.comp B A D m b, u) (C.comp Cc A' D' n c, d)` by
      metis_tac[fagt_6_5_u1_aux_po_comp] >>
    `C.comp B A D m b IN M /\ C.comp B A D m b IN C.hom B D /\
     C.comp Cc A' D' n c IN C.hom Cc D'` by
      metis_tac[fagt_6_5_u1_aux_M_comp, fagt_2_10_def] >>
    (* initiality of (11) gives l', k' and the pushout (12) *)
    qpat_x_assum `is_initial_pushout C M D D' d B' Cc' b' u' c'`
      (strip_assume_tac o REWRITE_RULE [fagt_6_1_def]) >>
    first_x_assum (qspecl_then [`B`,`Cc`,`C.comp B A D m b`,`u`,
                                `C.comp Cc A' D' n c`] mp_tac) >>
    impl_tac >- simp[] >>
    simp[EXISTS_UNIQUE_THM, pairTheory.EXISTS_PROD] >> strip_tac >>
    rename1 `is_pushout C (B',B,Cc',Cc) (l',u') (k',u)` >>
    (* (12)+(5) is a pushout over a with top b.l' in M *)
    `is_pushout C (B',A,Cc',A') (C.comp B' B A b l', u') (C.comp Cc' Cc A' c k', a)` by
      metis_tac[fagt_6_5_u1_aux_po_comp] >>
    `C.comp B' B A b l' IN M /\ C.comp B' B A b l' IN C.hom B' A /\
     C.comp Cc' Cc A' c k' IN C.hom Cc' A'` by
      metis_tac[fagt_6_5_u1_aux_M_comp, fagt_2_10_def] >>
    (* initiality of (5) gives l, k *)
    qpat_x_assum `is_initial_pushout C M A A' a B Cc b u c`
      (strip_assume_tac o REWRITE_RULE [fagt_6_1_def]) >>
    first_x_assum (qspecl_then [`B'`,`Cc'`,`C.comp B' B A b l'`,`u'`,
                                `C.comp Cc' Cc A' c k'`] mp_tac) >>
    impl_tac >- simp[] >>
    simp[EXISTS_UNIQUE_THM, pairTheory.EXISTS_PROD] >> strip_tac >>
    metis_tac[]) >>
  rpt strip_tac >> metis_tac[]
QED
