Theory hlr4_11c1

Ancestors hlr4_11c6 hlr4_11c7 hlr4_10c1 hlr4_4 hlr4_1 catA_1 catA_1b

(* aux for 4.11-c1 *)
Theorem fagt_4_11_c1_aux_mono_comp:
  !(C : ('o,'m) cat) A B Cc f g.
    is_category C /\ mono C A B f /\ mono C B Cc g ==>
    mono C A Cc (C.comp A B Cc g f)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `mono C A B f`
    (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  qpat_x_assum `mono C B Cc g`
    (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  `C.comp A B Cc g f IN C.hom A Cc` by metis_tac[] >>
  PURE_REWRITE_TAC[fagt_A_12_def] >>
  rpt conj_tac >- simp[] >- simp[] >- simp[] >>
  rpt strip_tac >>
  `C.comp A' B Cc g (C.comp A' A B f f') =
   C.comp A' A Cc (C.comp A B Cc g f) f'` by metis_tac[] >>
  `C.comp A' B Cc g (C.comp A' A B f g') =
   C.comp A' A Cc (C.comp A B Cc g f) g'` by metis_tac[] >>
  `C.comp A' B Cc g (C.comp A' A B f f') =
   C.comp A' B Cc g (C.comp A' A B f g')` by metis_tac[] >>
  `C.comp A' A B f f' = C.comp A' A B f g'` by (
    qpat_assum `!A f g'. A IN C.obj /\ f IN C.hom A B /\ g' IN C.hom A B /\
        C.comp A B Cc g f = C.comp A B Cc g g' ==> f = g'`
      (qspecl_then [`A'`, `C.comp A' A B f f'`, `C.comp A' A B f g'`] mp_tac) >>
    impl_tac >- (rpt conj_tac >> metis_tac[]) >>
    simp[]) >>
  qpat_assum `!A' f' g. A' IN C.obj /\ f' IN C.hom A' A /\ g IN C.hom A' A /\
      C.comp A' A B f f' = C.comp A' A B f g ==> f' = g`
    (qspecl_then [`A'`, `f'`, `g'`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  simp[]
QED

(* aux for 4.11-c1 *)
Theorem fagt_4_11_c1_aux_mono_cancel:
  !(C : ('o,'m) cat) A B Cc f g.
    is_category C /\ f IN C.hom A B /\ g IN C.hom B Cc /\
    mono C A Cc (C.comp A B Cc g f) /\ mono C B Cc g ==>
    mono C A B f
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `mono C A Cc (C.comp A B Cc g f)`
    (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  qpat_x_assum `mono C B Cc g`
    (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  PURE_REWRITE_TAC[fagt_A_12_def] >>
  rpt conj_tac >- simp[] >- simp[] >- simp[] >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 4.11-c1 *)
Theorem fagt_4_11_c1_aux_mono_iso:
  !(C : ('o,'m) cat) A B A' B' f i j.
    is_category C /\ mono C A B f /\
    iso C A' A i /\ iso C B B' j ==>
    mono C A' B' (C.comp A' B B' j (C.comp A' A B f i))
Proof
  rpt strip_tac >>
  qpat_x_assum `iso C A' A i`
    (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  qpat_x_assum `iso C B B' j`
    (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  `mono C A' A i` by metis_tac[fagt_A_10_c1] >>
  `mono C B B' j` by metis_tac[fagt_A_10_c1] >>
  `mono C A' B (C.comp A' A B f i)` by
    metis_tac[fagt_4_11_c1_aux_mono_comp] >>
  metis_tac[fagt_4_11_c1_aux_mono_comp]
QED

(* aux for 4.11-c1 *)
Theorem fagt_4_11_c1_aux_po_swap:
  !(C : ('o,'m) cat) A B Cc D m f n g.
    is_pushout C (A,B,Cc,D) (m,f) (n,g) ==>
    is_pushout C (A,Cc,B,D) (f,m) (g,n)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout C (A,B,Cc,D) (m,f) (n,g)`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  PURE_REWRITE_TAC[fagt_A_17_def] >>
  rpt conj_tac >- simp[] >- simp[] >- simp[] >- simp[] >-
  simp[] >- simp[] >- simp[] >- simp[] >- simp[] >>
  rpt strip_tac >>
  qpat_assum `∀X h k. X IN C.obj ∧ h IN C.hom B X ∧ k IN C.hom Cc X ∧
      C.comp A Cc X k f = C.comp A B X h m ⇒
      ∃!x. x IN C.hom D X ∧ C.comp B D X x g = h ∧
           C.comp Cc D X x n = k`
    (qspecl_then [`X`,`k`,`h`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  simp[] >> metis_tac[]
QED

(* aux for 4.11-c1 *)
Theorem fagt_4_11_c1_aux_pb_mono_f:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_category C /\ is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
    mono C Cc D f ==>
    mono C A B f'
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `is_pullback C (A,B,Cc,D) (f,g) (f',g')`
    (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  qpat_x_assum `mono C Cc D f`
    (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  PURE_REWRITE_TAC[fagt_A_12_def] >>
  rpt conj_tac >- simp[] >- simp[] >- simp[] >>
  rpt strip_tac >>
  `C.comp A' A Cc g' f'' IN C.hom A' Cc` by metis_tac[] >>
  `C.comp A' A Cc g' g'' IN C.hom A' Cc` by metis_tac[] >>
  `C.comp A' A B f' f'' IN C.hom A' B` by metis_tac[] >>
  `C.comp A' B D g (C.comp A' A B f' f'') =
   C.comp A' Cc D f (C.comp A' A Cc g' f'')` by metis_tac[] >>
  `C.comp A' B D g (C.comp A' A B f' g'') =
   C.comp A' Cc D f (C.comp A' A Cc g' g'')` by metis_tac[] >>
  `C.comp A' Cc D f (C.comp A' A Cc g' f'') =
   C.comp A' Cc D f (C.comp A' A Cc g' g'')` by metis_tac[] >>
  `C.comp A' A Cc g' f'' = C.comp A' A Cc g' g''` by (
    qpat_assum `∀X u v. X IN C.obj ∧ u IN C.hom X Cc ∧ v IN C.hom X Cc ∧
        C.comp X Cc D f u = C.comp X Cc D f v ==> u = v`
      (qspecl_then [`A'`, `C.comp A' A Cc g' f''`, `C.comp A' A Cc g' g''`] mp_tac) >>
    impl_tac >- (rpt conj_tac >> metis_tac[]) >>
    simp[]) >>
  qpat_assum `∀X h k. X IN C.obj ∧ h IN C.hom X B ∧ k IN C.hom X Cc ∧
      C.comp X Cc D f k = C.comp X B D g h ==>
      ∃!x. x IN C.hom X A ∧ C.comp X A B f' x = h ∧
           C.comp X A Cc g' x = k`
    (qspecl_then [`A'`, `C.comp A' A B f' f''`, `C.comp A' A Cc g' f''`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  disch_then assume_tac >>
  `C.comp A' A Cc g' g'' = C.comp A' A Cc g' f''` by metis_tac[] >>
  metis_tac[EXISTS_UNIQUE_THM]
QED

(* aux for 4.11-c1 *)
Theorem fagt_4_11_c1_aux_pb_mono_g:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_category C /\ is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
    mono C B D g ==>
    mono C A Cc g'
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `is_pullback C (A,B,Cc,D) (f,g) (f',g')`
    (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  qpat_x_assum `mono C B D g`
    (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  PURE_REWRITE_TAC[fagt_A_12_def] >>
  rpt conj_tac >- simp[] >- simp[] >- simp[] >>
  rpt strip_tac >>
  `C.comp A' A B f' f'' IN C.hom A' B` by metis_tac[] >>
  `C.comp A' A B f' g'' IN C.hom A' B` by metis_tac[] >>
  `C.comp A' A Cc g' f'' IN C.hom A' Cc` by metis_tac[] >>
  `C.comp A' B D g (C.comp A' A B f' f'') =
   C.comp A' Cc D f (C.comp A' A Cc g' f'')` by metis_tac[] >>
  `C.comp A' B D g (C.comp A' A B f' g'') =
   C.comp A' Cc D f (C.comp A' A Cc g' g'')` by metis_tac[] >>
  `C.comp A' B D g (C.comp A' A B f' f'') =
   C.comp A' B D g (C.comp A' A B f' g'')` by metis_tac[] >>
  `C.comp A' A B f' f'' = C.comp A' A B f' g''` by (
    qpat_assum `∀X u v. X IN C.obj ∧ u IN C.hom X B ∧ v IN C.hom X B ∧
        C.comp X B D g u = C.comp X B D g v ==> u = v`
      (qspecl_then [`A'`, `C.comp A' A B f' f''`, `C.comp A' A B f' g''`] mp_tac) >>
    impl_tac >- (rpt conj_tac >> metis_tac[]) >>
    simp[]) >>
  qpat_assum `∀X h k. X IN C.obj ∧ h IN C.hom X B ∧ k IN C.hom X Cc ∧
      C.comp X Cc D f k = C.comp X B D g h ==>
      ∃!x. x IN C.hom X A ∧ C.comp X A B f' x = h ∧
           C.comp X A Cc g' x = k`
    (qspecl_then [`A'`, `C.comp A' A B f' f''`, `C.comp A' A Cc g' f''`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  disch_then assume_tac >>
  metis_tac[EXISTS_UNIQUE_THM]
QED

(* aux for 4.11-c1 *)
Theorem fagt_4_11_c1_aux_to_M:
  !(C : ('o,'m) cat) M A B f.
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
              (f IN M <=> mono C A B f)) /\
    A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\ mono C A B f ==>
    f IN M
Proof
  rpt strip_tac >> metis_tac[]
QED

(* aux for 4.11-c1 *)
Theorem fagt_4_11_c1_aux_from_M:
  !(C : ('o,'m) cat) M A B f.
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
              (f IN M <=> mono C A B f)) /\
    A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\ f IN M ==>
    mono C A B f
Proof
  rpt strip_tac >> metis_tac[]
QED

(* Claim 4.11-c1 p87 l20 | deps: Def 4.5, Def 4.9, Claim 4.11-c6, Claim 4.11-c7 | proof: own *)
Theorem fagt_4_11_c1:
  !(C : ('o,'m) cat) M.
    is_category C /\ is_adhesive_category C /\
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
              (f IN M <=> mono C A B f)) ==>
    is_adhesive_hlr_category C M
Proof
  rpt strip_tac >>
  qpat_assum `is_adhesive_category C`
    (fn th =>
       assume_tac (REWRITE_RULE [fagt_4_5_def] th) >>
       pop_assum strip_assume_tac) >>
  qpat_assum `is_category C`
    (fn th =>
       assume_tac (REWRITE_RULE [fagt_2_10_def] th) >>
       pop_assum strip_assume_tac) >>
  rewrite_tac[fagt_4_9_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> metis_tac[fagt_4_11_c1_aux_from_M])
  >- (rpt strip_tac >>
      `mono C A B f` by metis_tac[fagt_4_11_c1_aux_from_M] >>
      `mono C A' B' (C.comp A' B B' j (C.comp A' A B f i))` by
        metis_tac[fagt_4_11_c1_aux_mono_iso] >>
      qpat_x_assum `iso C A' A i`
        (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
      qpat_x_assum `iso C B B' j`
        (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
      `C.comp A' A B f i IN C.hom A' B` by metis_tac[] >>
      `C.comp A' B B' j (C.comp A' A B f i) IN C.hom A' B'` by
        metis_tac[] >>
      metis_tac[fagt_4_11_c1_aux_to_M])
  >- (rpt strip_tac >>
      `mono C A B f` by metis_tac[fagt_4_11_c1_aux_from_M] >>
      `mono C B Cc g` by metis_tac[fagt_4_11_c1_aux_from_M] >>
      `mono C A Cc (C.comp A B Cc g f)` by
        metis_tac[fagt_4_11_c1_aux_mono_comp] >>
      metis_tac[fagt_4_11_c1_aux_to_M])
  >- (rpt strip_tac >>
      `mono C A Cc (C.comp A B Cc g f)` by
        metis_tac[fagt_4_11_c1_aux_from_M] >>
      `mono C B Cc g` by metis_tac[fagt_4_11_c1_aux_from_M] >>
      `mono C A B f` by metis_tac[fagt_4_11_c1_aux_mono_cancel] >>
      metis_tac[fagt_4_11_c1_aux_to_M])
  >- (rpt strip_tac >>
      `mono C A B m \/ mono C A Cc f` by
        metis_tac[fagt_4_11_c1_aux_from_M] >>
      metis_tac[])
  >- (rpt strip_tac >> metis_tac[])
  >- (rpt gen_tac >> disch_tac >>
      pop_assum (fn th =>
        let val (p, q) = CONJ_PAIR th in
          assume_tac p >> assume_tac q
        end) >>
      qpat_assum `is_pushout C (A,B,Cc,D) (m,f) (n,g)`
        (fn th => assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
      pop_assum strip_assume_tac >>
      conj_tac
      >- (strip_tac >>
          `mono C A B m` by metis_tac[fagt_4_11_c1_aux_from_M] >>
          `mono C Cc D n` by metis_tac[fagt_4_11_c6] >>
          metis_tac[fagt_4_11_c1_aux_to_M])
      >- (strip_tac >>
          `mono C A Cc f` by metis_tac[fagt_4_11_c1_aux_from_M] >>
          `is_pushout C (A,Cc,B,D) (f,m) (g,n)` by
            metis_tac[fagt_4_11_c1_aux_po_swap] >>
          `mono C B D g` by metis_tac[fagt_4_11_c6] >>
          metis_tac[fagt_4_11_c1_aux_to_M]))
  >- (rpt gen_tac >> disch_tac >>
      pop_assum (fn th =>
        let val (p, q) = CONJ_PAIR th in
          assume_tac p >> assume_tac q
        end) >>
      qpat_assum `is_pullback C (A,B,Cc,D) (f,g) (f',g')`
        (fn th => assume_tac (REWRITE_RULE [fagt_A_22_def] th)) >>
      pop_assum strip_assume_tac >>
      conj_tac
      >- (strip_tac >>
          `mono C Cc D f` by metis_tac[fagt_4_11_c1_aux_from_M] >>
          `mono C A B f'` by
            metis_tac[fagt_4_11_c1_aux_pb_mono_f] >>
          metis_tac[fagt_4_11_c1_aux_to_M])
      >- (strip_tac >>
          `mono C B D g` by metis_tac[fagt_4_11_c1_aux_from_M] >>
          `mono C A Cc g'` by
            metis_tac[fagt_4_11_c1_aux_pb_mono_g] >>
          metis_tac[fagt_4_11_c1_aux_to_M]))
  >- (rpt gen_tac >> disch_tac >>
      pop_assum (fn th =>
        let val (p, q) = CONJ_PAIR th in
          assume_tac p >> assume_tac q
        end) >>
      qpat_assum `is_pushout C (A,B,Cc,D) (m,f) (n,g)`
        (fn th => assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
      pop_assum strip_assume_tac >>
      Cases_on `m IN M`
      >- (`mono C A B m` by metis_tac[fagt_4_11_c1_aux_from_M] >>
          `mono C A B m \/ mono C A Cc f` by metis_tac[] >>
          metis_tac[fagt_4_11_c7])
      >- (`f IN M` by metis_tac[] >>
          `mono C A Cc f` by metis_tac[fagt_4_11_c1_aux_from_M] >>
          `mono C A B m \/ mono C A Cc f` by metis_tac[] >>
          metis_tac[fagt_4_11_c7]))
QED
