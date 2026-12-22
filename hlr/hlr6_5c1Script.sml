Theory hlr6_5c1

Ancestors hlr6_1 hlr4_13 catA_1b catA_1 pred_set

(* aux for 6.5-c1: an iso has a two-sided inverse that is an iso *)
Theorem fagt_6_5_c1_aux_inv:
  !(C : ('o,'m) cat) A B i.
    is_category C /\ iso C A B i ==>
    ?j. iso C B A j /\ j IN C.hom B A /\
        C.comp B A B i j = C.id B /\ C.comp A B A j i = C.id A
Proof
  rpt strip_tac >> fs[fagt_A_9_def] >> qexists_tac `j` >> simp[] >>
  qexists_tac `i` >> simp[]
QED

(* aux for 6.5-c1: M is closed under precomposition with an iso *)
Theorem fagt_6_5_c1_aux_M_iso:
  !(C : ('o,'m) cat) M A A' B f i.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    B IN C.obj /\ f IN C.hom A B /\ f IN M /\ iso C A' A i ==>
    C.comp A' A B f i IN M
Proof
  rpt strip_tac >>
  `A IN C.obj /\ A' IN C.obj /\ i IN C.hom A' A` by fs[fagt_A_9_def] >>
  `iso C B B (C.id B)` by
    (fs[fagt_A_9_def, fagt_2_10_def] >> qexists_tac `C.id B` >> simp[]) >>
  `C.comp A' B B (C.id B) (C.comp A' A B f i) IN M` by
    (fs[fagt_4_13_def] >> metis_tac[]) >>
  `C.comp A' A B f i IN C.hom A' B` by metis_tac[fagt_2_10_def] >>
  metis_tac[fagt_2_10_def]
QED

(* aux for 6.5-c1: a square with two parallel isos is a pushout *)
Theorem fagt_6_5_c1_aux_isosq:
  !(C : ('o,'m) cat) B B' Cc Cc' p q u u'.
    is_category C /\ iso C B B' p /\ iso C Cc Cc' q /\
    u IN C.hom B Cc /\ u' IN C.hom B' Cc' /\
    C.comp B B' Cc' u' p = C.comp B Cc Cc' q u ==>
    is_pushout C (B,B',Cc,Cc') (p,u) (q,u')
Proof
  rpt strip_tac >>
  drule_all fagt_6_5_c1_aux_inv >> strip_tac >>
  qpat_x_assum `iso C B B' p` mp_tac >>
  drule_all fagt_6_5_c1_aux_inv >> strip_tac >> strip_tac >>
  fs[fagt_A_9_def] >>
  `!A B Cc g f. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       g IN C.hom B Cc /\ f IN C.hom A B ==> C.comp A B Cc g f IN C.hom A Cc`
    by fs[fagt_2_10_def] >>
  `!A B Cc D f g h.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
       C.comp A B D (C.comp B Cc D h g) f =
       C.comp A Cc D h (C.comp A B Cc g f)` by fs[fagt_2_10_def] >>
  `!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       C.comp A A B f (C.id A) = f /\ C.comp A B B (C.id B) f = f`
    by fs[fagt_2_10_def] >>
  simp[fagt_A_17_def] >> rpt strip_tac >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `C.comp Cc' Cc X k j` >> rpt conj_tac
      >- metis_tac[]
      >- metis_tac[]
      >- metis_tac[]) >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 6.5-c1: a comparison pair transported along isos *)
Theorem fagt_6_5_c1_aux_cand:
  !(C : ('o,'m) cat) M A A' B B' Cc Cc' D E p q u u' b'' v c'' x y.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    iso C B B' p /\ iso C Cc Cc' q /\
    u IN C.hom B Cc /\ u' IN C.hom B' Cc' /\
    C.comp B B' Cc' u' p = C.comp B Cc Cc' q u /\
    A IN C.obj /\ A' IN C.obj /\
    b'' IN C.hom D A /\ c'' IN C.hom E A' /\
    x IN M /\ y IN M /\
    is_pushout C (B',D,Cc',E) (x,u') (y,v) ==>
    C.comp B B' D x p IN C.hom B D /\ C.comp Cc Cc' E y q IN C.hom Cc E /\
    C.comp B B' D x p IN M /\ C.comp Cc Cc' E y q IN M /\
    C.comp B D A b'' (C.comp B B' D x p) =
      C.comp B B' A (C.comp B' D A b'' x) p /\
    C.comp Cc E A' c'' (C.comp Cc Cc' E y q) =
      C.comp Cc Cc' A' (C.comp Cc' E A' c'' y) q /\
    is_pushout C (B,D,Cc,E) (C.comp B B' D x p,u) (C.comp Cc Cc' E y q,v)
Proof
  rpt gen_tac >> strip_tac >>
  `is_pushout C (B,B',Cc,Cc') (p,u) (q,u')` by
    (irule fagt_6_5_c1_aux_isosq >> simp[]) >>
  `B IN C.obj /\ B' IN C.obj /\ Cc IN C.obj /\ Cc' IN C.obj /\
   p IN C.hom B B' /\ q IN C.hom Cc Cc'` by fs[fagt_A_9_def] >>
  `D IN C.obj /\ E IN C.obj /\ x IN C.hom B' D /\ y IN C.hom Cc' E /\
   v IN C.hom D E` by fs[fagt_A_17_def] >>
  rpt conj_tac
  >- metis_tac[fagt_2_10_def]
  >- metis_tac[fagt_2_10_def]
  >- (irule fagt_6_5_c1_aux_M_iso >> simp[] >> metis_tac[])
  >- (irule fagt_6_5_c1_aux_M_iso >> simp[] >> metis_tac[])
  >- metis_tac[fagt_2_10_def]
  >- metis_tac[fagt_2_10_def] >>
  metis_tac[fagt_A_21]
QED

(* aux for 6.5-c1: the square of inverses commutes *)
Theorem fagt_6_5_c1_aux_sqinv:
  !(C : ('o,'m) cat) B B' Cc Cc' p q ip iq u u'.
    is_category C /\ B IN C.obj /\ B' IN C.obj /\ Cc IN C.obj /\ Cc' IN C.obj /\
    p IN C.hom B B' /\ ip IN C.hom B' B /\ q IN C.hom Cc Cc' /\
    iq IN C.hom Cc' Cc /\ C.comp B' B B' p ip = C.id B' /\
    C.comp Cc Cc' Cc iq q = C.id Cc /\
    u IN C.hom B Cc /\ u' IN C.hom B' Cc' /\
    C.comp B B' Cc' u' p = C.comp B Cc Cc' q u ==>
    C.comp B' B Cc u ip = C.comp B' Cc' Cc iq u'
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.comp B' B Cc u ip = C.comp B' Cc Cc (C.id Cc) (C.comp B' B Cc u ip)`
    by metis_tac[] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `C.comp Cc Cc' Cc iq q = C.id Cc` (SUBST1_TAC o SYM) >>
  `C.comp B' Cc Cc (C.comp Cc Cc' Cc iq q) (C.comp B' B Cc u ip) =
   C.comp B' Cc' Cc iq (C.comp B' Cc Cc' q (C.comp B' B Cc u ip))`
    by metis_tac[] >>
  pop_assum SUBST1_TAC >>
  `C.comp B' Cc Cc' q (C.comp B' B Cc u ip) =
   C.comp B' B Cc' (C.comp B Cc Cc' q u) ip` by metis_tac[] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `C.comp B B' Cc' u' p = _` (SUBST1_TAC o SYM) >>
  `C.comp B' B Cc' (C.comp B B' Cc' u' p) ip =
   C.comp B' B' Cc' u' (C.comp B' B B' p ip)` by metis_tac[] >>
  pop_assum SUBST1_TAC >> simp[]
QED

(* aux for 6.5-c1: cancel an iso on the right *)
Theorem fagt_6_5_c1_aux_rcancel:
  !(C : ('o,'m) cat) B B' D p ip x y.
    is_category C /\ B IN C.obj /\ B' IN C.obj /\ D IN C.obj /\
    p IN C.hom B B' /\ ip IN C.hom B' B /\ C.comp B' B B' p ip = C.id B' /\
    x IN C.hom B' D /\ y IN C.hom B' D /\
    C.comp B B' D x p = C.comp B B' D y p ==> x = y
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `x = C.comp B' B' D x (C.comp B' B B' p ip)` by metis_tac[] >>
  `y = C.comp B' B' D y (C.comp B' B B' p ip)` by metis_tac[] >>
  `C.comp B' B' D x (C.comp B' B B' p ip) = C.comp B' B D (C.comp B B' D x p) ip`
    by metis_tac[] >>
  `C.comp B' B' D y (C.comp B' B B' p ip) = C.comp B' B D (C.comp B B' D y p) ip`
    by metis_tac[] >>
  metis_tac[]
QED

(* aux for 6.5-c1: composing back along an inverse *)
Theorem fagt_6_5_c1_aux_back:
  !(C : ('o,'m) cat) B B' A p ip b.
    is_category C /\ B IN C.obj /\ B' IN C.obj /\ A IN C.obj /\
    p IN C.hom B B' /\ ip IN C.hom B' B /\ C.comp B B' B ip p = C.id B /\
    b IN C.hom B A ==>
    C.comp B B' A (C.comp B' B A b ip) p = b
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.comp B B' A (C.comp B' B A b ip) p = C.comp B B A b (C.comp B B' B ip p)`
    by metis_tac[] >>
  pop_assum SUBST1_TAC >> simp[]
QED

(* aux for 6.5-c1: unique existence of a pair, unfolded *)
Theorem fagt_6_5_c1_aux_eu:
  !P. (?!p. let bs = FST p; cs = SND p in P bs cs) <=>
      (?bs cs. P bs cs) /\
      (!bs cs bs' cs'. P bs cs /\ P bs' cs' ==> bs = bs' /\ cs = cs')
Proof
  simp[EXISTS_UNIQUE_THM, pairTheory.EXISTS_PROD, pairTheory.FORALL_PROD] >>
  metis_tac[]
QED

(* aux for 6.5-c1: elimination of a unique pair *)
Theorem fagt_6_5_c1_aux_eu_elim:
  !P. (?!p. let bs = FST p; cs = SND p in P bs cs) ==>
      (?bs cs. P bs cs) /\
      (!bs cs bs' cs'. P bs cs /\ P bs' cs' ==> bs = bs' /\ cs = cs')
Proof
  rw[fagt_6_5_c1_aux_eu]
QED

(* aux for 6.5-c1: introduction of a unique pair *)
Theorem fagt_6_5_c1_aux_eu_intro:
  !P. (?bs cs. P bs cs) /\
      (!bs cs bs' cs'. P bs cs /\ P bs' cs' ==> bs = bs' /\ cs = cs') ==>
      (?!p. let bs = FST p; cs = SND p in P bs cs)
Proof
  rw[fagt_6_5_c1_aux_eu] >> metis_tac[]
QED

(* aux for 6.5-c1: the hom of a composite *)
Theorem fagt_6_5_c1_aux_hom:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    g IN C.hom B Cc /\ f IN C.hom A B ==> C.comp A B Cc g f IN C.hom A Cc
Proof
  rw[fagt_2_10_def]
QED

(* Claim 6.5-c1 p129 l16 | deps: Def 6.1, Def A.17 | proof: own *)
Theorem fagt_6_5_c1:
  !(C : ('o,'m) cat) M A A' f B Cc b u c B' Cc' b' u' c' pB pC.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_initial_pushout C M A A' f B Cc b u c /\
    is_pushout C (B',A,Cc',A') (b',u') (c',f) /\
    iso C B B' pB /\ iso C Cc Cc' pC /\
    C.comp B B' A b' pB = b /\ C.comp Cc Cc' A' c' pC = c /\
    C.comp B B' Cc' u' pB = C.comp B Cc Cc' pC u ==>
    is_initial_pushout C M A A' f B' Cc' b' u' c'
Proof
  rpt gen_tac >> strip_tac >>
  `?iB. iso C B' B iB /\ iB IN C.hom B' B /\ C.comp B' B B' pB iB = C.id B' /\
        C.comp B B' B iB pB = C.id B` by metis_tac[fagt_6_5_c1_aux_inv] >>
  `?iC. iso C Cc' Cc iC /\ iC IN C.hom Cc' Cc /\
        C.comp Cc' Cc Cc' pC iC = C.id Cc' /\
        C.comp Cc Cc' Cc iC pC = C.id Cc` by metis_tac[fagt_6_5_c1_aux_inv] >>
  `B IN C.obj /\ B' IN C.obj /\ Cc IN C.obj /\ Cc' IN C.obj /\
   pB IN C.hom B B' /\ pC IN C.hom Cc Cc'` by fs[fagt_A_9_def] >>
  `A IN C.obj /\ A' IN C.obj /\ b' IN C.hom B' A /\ u' IN C.hom B' Cc' /\
   c' IN C.hom Cc' A' /\ f IN C.hom A A'` by fs[fagt_A_17_def] >>
  qpat_x_assum `is_initial_pushout _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_6_1_def]) >>
  `C.comp B' B A b iB = b'` by
    (qpat_x_assum `_ = b` (SUBST1_TAC o SYM) >>
     irule fagt_6_5_c1_aux_back >> simp[]) >>
  `C.comp Cc' Cc A' c iC = c'` by
    (qpat_x_assum `_ = c` (SUBST1_TAC o SYM) >>
     irule fagt_6_5_c1_aux_back >> simp[]) >>
  `b' IN M` by
    (qpat_x_assum `C.comp B' B A b iB = b'` (SUBST1_TAC o SYM) >>
     irule fagt_6_5_c1_aux_M_iso >> simp[]) >>
  `C.comp B' B Cc u iB = C.comp B' Cc' Cc iC u'` by
    (qspecl_then [`C`,`B`,`B'`,`Cc`,`Cc'`,`pB`,`pC`,`iB`,`iC`,`u`,`u'`]
       mp_tac fagt_6_5_c1_aux_sqinv >> simp[]) >>
  rewrite_tac[fagt_6_1_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qx_genl_tac [`D`,`E`,`d`,`v`,`e`] >> strip_tac >>
  first_x_assum (qspecl_then [`D`,`E`,`d`,`v`,`e`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 (qx_choosel_then [`bs`,`cs`] strip_assume_tac)
      assume_tac o BETA_RULE o HO_MATCH_MP fagt_6_5_c1_aux_eu_elim) >>
  HO_MATCH_MP_TAC fagt_6_5_c1_aux_eu_intro >> BETA_TAC >>
  pop_assum (fn uq =>
    conj_tac
    >- (qexistsl_tac [`C.comp B' B D bs iB`, `C.comp Cc' Cc E cs iC`] >>
        qspecl_then [`C`,`M`,`A`,`A'`,`B'`,`B`,`Cc'`,`Cc`,`D`,`E`,`iB`,`iC`,
                     `u'`,`u`,`d`,`v`,`e`,`bs`,`cs`]
          mp_tac fagt_6_5_c1_aux_cand >>
        impl_tac >- simp[] >> strip_tac >> simp[]) >>
    `!x y. x IN C.hom B' D /\ y IN C.hom Cc' E /\ x IN M /\ y IN M /\
           C.comp B' D A d x = b' /\ C.comp Cc' E A' e y = c' /\
           is_pushout C (B',D,Cc',E) (x,u') (y,v) ==>
           x = C.comp B' B D bs iB /\ y = C.comp Cc' Cc E cs iC`
      suffices_by metis_tac[] >>
    rpt gen_tac >> strip_tac >>
    qspecl_then [`C`,`M`,`A`,`A'`,`B`,`B'`,`Cc`,`Cc'`,`D`,`E`,`pB`,`pC`,
                 `u`,`u'`,`d`,`v`,`e`,`x`,`y`]
      mp_tac fagt_6_5_c1_aux_cand >>
    impl_tac >- simp[] >> strip_tac >>
    qspecl_then [`bs`,`cs`,`C.comp B B' D x pB`,`C.comp Cc Cc' E y pC`]
      mp_tac uq >>
    impl_tac >- simp[] >> strip_tac >>
    `C.comp B B' D (C.comp B' B D bs iB) pB = bs` by
      (irule fagt_6_5_c1_aux_back >> simp[]) >>
    `C.comp Cc Cc' E (C.comp Cc' Cc E cs iC) pC = cs` by
      (irule fagt_6_5_c1_aux_back >> simp[]) >>
    `C.comp B' B D bs iB IN C.hom B' D` by
      (irule fagt_6_5_c1_aux_hom >> simp[]) >>
    `C.comp Cc' Cc E cs iC IN C.hom Cc' E` by
      (irule fagt_6_5_c1_aux_hom >> simp[]) >>
    conj_tac
    >- (qspecl_then [`C`,`B`,`B'`,`D`,`pB`,`iB`,`x`,`C.comp B' B D bs iB`]
          mp_tac fagt_6_5_c1_aux_rcancel >> simp[])
    >- (qspecl_then [`C`,`Cc`,`Cc'`,`E`,`pC`,`iC`,`y`,`C.comp Cc' Cc E cs iC`]
          mp_tac fagt_6_5_c1_aux_rcancel >> simp[]))
QED
