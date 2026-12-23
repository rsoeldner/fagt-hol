Theory hlr4_8c1

Ancestors hlr4_26 hlr4_13 hlr4_11c1 hlr4_11c6 hlr4_8u1 hlr4_4 hlr4_1 catA_1 catA_1b graph2_2 graph2_2b

(* aux for 4.8-c1: associativity, in the form irule can use *)
Theorem fagt_4_8_c1_aux_0:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)
Proof
  rw[fagt_2_10_def]
QED

(* aux for 4.8-c1: an equalizer is a monomorphism *)
Theorem fagt_4_8_c1_aux_1:
  !(C : ('o,'m) cat) E A B m f g.
    is_category C /\ is_equalizer C E A B m f g ==> mono C E A m
Proof
  rpt strip_tac >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `is_equalizer C E A B m f g`
    (strip_assume_tac o REWRITE_RULE [is_equalizer_def]) >>
  `!X p q. X IN C.obj /\ p IN C.hom X E /\ q IN C.hom X E /\
           C.comp X E A m p = C.comp X E A m q ==> p = q` suffices_by
    (rw[fagt_A_12_def] >> metis_tac[]) >>
  rpt strip_tac >>
  `C.comp X E A m p IN C.hom X A` by metis_tac[] >>
  `C.comp X A B f (C.comp X E A m p) = C.comp X E B (C.comp E A B f m) p /\
   C.comp X A B g (C.comp X E A m p) = C.comp X E B (C.comp E A B g m) p` by
    metis_tac[] >>
  `C.comp X A B f (C.comp X E A m p) = C.comp X A B g (C.comp X E A m p)` by
    metis_tac[] >>
  first_x_assum (qspecl_then [`X`,`C.comp X E A m p`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  first_x_assum irule >> ASM_REWRITE_TAC []
QED

(* aux for 4.8-c1: a regular monomorphism is a monomorphism *)
Theorem fagt_4_8_c1_aux_2:
  !(C : ('o,'m) cat) A B m.
    is_category C /\ regular_mono C A B m ==> mono C A B m
Proof
  rw[fagt_4_8_u1_def] >> metis_tac[fagt_4_8_c1_aux_1]
QED

(* aux for 4.8-c1: regular monomorphisms are closed under decomposition *)
Theorem fagt_4_8_c1_aux_3:
  !(C : ('o,'m) cat) A B Cc f g.
    is_category C /\ f IN C.hom A B /\ g IN C.hom B Cc /\
    regular_mono C A Cc (C.comp A B Cc g f) /\ mono C B Cc g ==>
    regular_mono C A B f
Proof
  rpt strip_tac >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `regular_mono C A Cc _`
    (strip_assume_tac o REWRITE_RULE [fagt_4_8_u1_def, is_equalizer_def]) >>
  qpat_x_assum `mono C B Cc g`
    (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  rename1 `C.comp A Cc P p (C.comp A B Cc g f) = C.comp A Cc P q _` >>
  REWRITE_TAC [fagt_4_8_u1_def] >>
  qexistsl_tac [`P`, `C.comp B Cc P p g`, `C.comp B Cc P q g`] >>
  `C.comp B Cc P p g IN C.hom B P /\ C.comp B Cc P q g IN C.hom B P` by
    metis_tac[] >>
  `C.comp A B P (C.comp B Cc P p g) f = C.comp A Cc P p (C.comp A B Cc g f) /\
   C.comp A B P (C.comp B Cc P q g) f = C.comp A Cc P q (C.comp A B Cc g f)` by
    metis_tac[] >>
  ASM_REWRITE_TAC [is_equalizer_def] >>
  rpt strip_tac >>
  `C.comp X B Cc g h IN C.hom X Cc` by metis_tac[] >>
  `C.comp X B P (C.comp B Cc P p g) h = C.comp X Cc P p (C.comp X B Cc g h) /\
   C.comp X B P (C.comp B Cc P q g) h = C.comp X Cc P q (C.comp X B Cc g h)` by
    metis_tac[] >>
  `C.comp X Cc P p (C.comp X B Cc g h) = C.comp X Cc P q (C.comp X B Cc g h)` by
    metis_tac[] >>
  qpat_x_assum `!X h. _ ==> ?!u. _` (qspecl_then [`X`,`C.comp X B Cc g h`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  `!u. u IN C.hom X A ==>
       C.comp X A Cc (C.comp A B Cc g f) u = C.comp X B Cc g (C.comp X A B f u) /\
       C.comp X A B f u IN C.hom X B` by metis_tac[] >>
  SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `u` >> ASM_REWRITE_TAC [] >> metis_tac[])
  >> rpt strip_tac >> first_x_assum irule >> metis_tac[]
QED

(* aux for 4.8-c1: regular monomorphisms are closed under pullback *)
Theorem fagt_4_8_c1_aux_4:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_category C /\ is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
    regular_mono C Cc D f ==>
    regular_mono C A B f'
Proof
  rpt strip_tac >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `regular_mono C Cc D f`
    (strip_assume_tac o REWRITE_RULE [fagt_4_8_u1_def, is_equalizer_def]) >>
  qpat_x_assum `is_pullback C _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  rename1 `C.comp Cc D P p f = C.comp Cc D P q f` >>
  REWRITE_TAC [fagt_4_8_u1_def] >>
  qexistsl_tac [`P`, `C.comp B D P p g`, `C.comp B D P q g`] >>
  `C.comp B D P p g IN C.hom B P /\ C.comp B D P q g IN C.hom B P` by
    metis_tac[] >>
  `C.comp A B P (C.comp B D P p g) f' = C.comp A D P p (C.comp A B D g f') /\
   C.comp A B P (C.comp B D P q g) f' = C.comp A D P q (C.comp A B D g f') /\
   C.comp A D P p (C.comp A Cc D f g') = C.comp A Cc P (C.comp Cc D P p f) g' /\
   C.comp A D P q (C.comp A Cc D f g') = C.comp A Cc P (C.comp Cc D P q f) g'` by
    (rpt conj_tac >>
     (irule fagt_4_8_c1_aux_0 ORELSE irule (GSYM fagt_4_8_c1_aux_0)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `C.comp A B P (C.comp B D P p g) f' = C.comp A B P (C.comp B D P q g) f'` by
    metis_tac[] >>
  ASM_REWRITE_TAC [is_equalizer_def] >>
  rpt strip_tac >>
  `C.comp X B D g h IN C.hom X D` by metis_tac[] >>
  `C.comp X B P (C.comp B D P p g) h = C.comp X D P p (C.comp X B D g h) /\
   C.comp X B P (C.comp B D P q g) h = C.comp X D P q (C.comp X B D g h)` by
    metis_tac[] >>
  `C.comp X D P p (C.comp X B D g h) = C.comp X D P q (C.comp X B D g h)` by
    metis_tac[] >>
  qpat_x_assum `!X h. X IN C.obj /\ h IN C.hom X D /\ _ ==> _`
    (qspecl_then [`X`,`C.comp X B D g h`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  rename1 `C.comp X Cc D f y = C.comp X B D g h` >>
  `!x. x IN C.hom X A /\ C.comp X A B f' x = h ==> C.comp X A Cc g' x = y` by
    (rpt strip_tac >>
     `C.comp X A Cc g' x IN C.hom X Cc` by metis_tac[] >>
     `C.comp X Cc D f (C.comp X A Cc g' x) = C.comp X A D (C.comp A Cc D f g') x /\
      C.comp X B D g (C.comp X A B f' x) = C.comp X A D (C.comp A B D g f') x` by
       metis_tac[] >>
     metis_tac[]) >>
  qpat_x_assum `!X h k. _ ==> ?!x. _` (qspecl_then [`X`,`h`,`y`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `x` >> ASM_REWRITE_TAC [])
  >> rpt strip_tac >> first_x_assum irule >> metis_tac[]
QED

(* aux for 4.8-c1: a split monomorphism is regular *)
Theorem fagt_4_8_c1_aux_5:
  !(C : ('o,'m) cat) A B s r.
    is_category C /\ A IN C.obj /\ B IN C.obj /\
    s IN C.hom A B /\ r IN C.hom B A /\ C.comp A B A r s = C.id A ==>
    regular_mono C A B s
Proof
  rpt strip_tac >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  REWRITE_TAC [fagt_4_8_u1_def] >>
  qexistsl_tac [`B`, `C.comp B A B s r`, `C.id B`] >>
  `C.comp B A B s r IN C.hom B B /\ C.id B IN C.hom B B` by metis_tac[] >>
  `C.comp A B B (C.comp B A B s r) s = C.comp A B B (C.id B) s` by
    (`C.comp A B B (C.comp B A B s r) s = C.comp A A B s (C.comp A B A r s)` by
       metis_tac[] >>
     metis_tac[]) >>
  ASM_REWRITE_TAC [is_equalizer_def] >>
  rpt strip_tac >>
  `C.comp X B A r h IN C.hom X A` by metis_tac[] >>
  `C.comp X B B (C.comp B A B s r) h = C.comp X A B s (C.comp X B A r h) /\
   C.comp X B B (C.id B) h = h` by metis_tac[] >>
  `!u. u IN C.hom X A ==>
       C.comp X B A r (C.comp X A B s u) = u` by
    (rpt strip_tac >>
     `C.comp X B A r (C.comp X A B s u) = C.comp X A A (C.comp A B A r s) u` by
       metis_tac[] >>
     metis_tac[]) >>
  SIMP_TAC bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `C.comp X B A r h` >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 4.8-c1: an isomorphism is a regular monomorphism *)
Theorem fagt_4_8_c1_aux_6:
  !(C : ('o,'m) cat) A B i.
    is_category C /\ iso C A B i ==> regular_mono C A B i
Proof
  rw[fagt_A_9_def] >> metis_tac[fagt_4_8_c1_aux_5]
QED

(* aux for 4.8-c1: a pullback of a parallel pair along itself is an equalizer *)
Theorem fagt_4_8_c1_aux_7:
  !(C : ('o,'m) cat) A B E m u1 u2.
    is_pullback C (A,B,B,E) (u1,u2) (m,m) ==> is_equalizer C A B E m u1 u2
Proof
  rw[fagt_A_22_def, is_equalizer_def] >>
  first_x_assum (qspecl_then [`X`,`h`,`h`] mp_tac) >> simp[]
QED

(* aux for 4.8-c1: the objects and the hom-set of a regular monomorphism *)
Theorem fagt_4_8_c1_aux_8:
  !(C : ('o,'m) cat) A B m.
    regular_mono C A B m ==> A IN C.obj /\ B IN C.obj /\ m IN C.hom A B
Proof
  rw[fagt_4_8_u1_def, is_equalizer_def] >> simp[]
QED

(* aux for 4.8-c1: quasiadhesive, a pushout along a regular mono is a pullback with mono opposite *)
Theorem fagt_4_8_c1_aux_9:
  !(C : ('o,'m) cat) A B Cc D m f n g.
    is_category C /\ is_quasiadhesive_category C /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ regular_mono C A B m ==>
    mono C Cc D n /\ is_pullback C (A,B,Cc,D) (n,g) (m,f)
Proof
  rpt gen_tac >> strip_tac >>
  `mono C A B m` by metis_tac[fagt_4_8_c1_aux_2] >>
  `is_van_kampen_square C A B Cc D m f g n` by
    (qpat_x_assum `is_quasiadhesive_category C`
       (strip_assume_tac o REWRITE_RULE [fagt_4_8_u1_quasiadhesive_def]) >>
     metis_tac[]) >>
  `A IN C.obj /\ B IN C.obj /\ m IN C.hom A B` by fs[fagt_A_12_def] >>
  qpat_x_assum `is_pushout C (A,B,Cc,D) (m,f) (n,g)`
    (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [fagt_2_16_def] th)) >>
  first_assum (strip_assume_tac o MATCH_MP fagt_4_11_c6_aux_cat) >>
  `is_pushout C (A,A,Cc,Cc) (C.id A,f) (C.id Cc,f)` by
    metis_tac[fagt_4_11_c6_aux_po] >>
  `is_pullback C (A,Cc,A,Cc) (f,C.id Cc) (f,C.id A)` by
    metis_tac[fagt_4_11_c6_aux_pb1] >>
  `is_pullback C (A,A,A,B) (m,m) (C.id A,C.id A)` by
    metis_tac[fagt_4_11_c6_aux_pb2] >>
  `C.comp A A Cc f (C.id A) = f /\ C.comp A Cc Cc (C.id Cc) f = f /\
   C.comp A A B m (C.id A) = m /\ C.comp Cc Cc D n (C.id Cc) = n` by
    metis_tac[] >>
  `is_pullback C (Cc,Cc,Cc,D) (n,n) (C.id Cc,C.id Cc) /\
   is_pullback C (A,Cc,B,D) (g,n) (f,m)` by
    (qpat_x_assum `is_van_kampen_square C A B Cc D m f g n`
       (strip_assume_tac o REWRITE_RULE [fagt_4_1_def]) >>
     first_x_assum (qspecl_then [`A`,`A`,`Cc`,`Cc`,`C.id A`,`m`,`C.id Cc`,`n`,
                                  `C.id A`,`f`,`f`,`C.id Cc`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC ORELSE metis_tac[]) >>
     strip_tac >> metis_tac[]) >>
  conj_tac
  >- (qpat_x_assum `is_pullback C (Cc,Cc,Cc,D) (n,n) (C.id Cc,C.id Cc)`
        (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
      rw[fagt_A_12_def] >>
      `C.comp A' Cc Cc (C.id Cc) f' = f'` by metis_tac[] >>
      `C.comp A' Cc Cc (C.id Cc) g' = g'` by metis_tac[] >>
      first_x_assum (qspecl_then [`A'`,`g'`,`f'`] mp_tac) >>
      impl_tac >- (simp[]) >>
      strip_tac >>
      pop_assum (strip_assume_tac o REWRITE_RULE [EXISTS_UNIQUE_THM]) >>
      metis_tac[])
  >> metis_tac[fagt_2_27_aux_5]
QED

(* aux for 4.8-c1: quasiadhesive, regular monomorphisms are closed under composition *)
Theorem fagt_4_8_c1_aux_10:
  !(C : ('o,'m) cat) A B Cc f g.
    is_category C /\ is_quasiadhesive_category C /\
    regular_mono C A B f /\ regular_mono C B Cc g ==>
    regular_mono C A Cc (C.comp A B Cc g f)
Proof
  rpt strip_tac >>
  `A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
   f IN C.hom A B /\ g IN C.hom B Cc` by metis_tac[fagt_4_8_c1_aux_8] >>
  `C.comp A B Cc g f IN C.hom A Cc` by metis_tac[fagt_4_11_c6_aux_cat] >>
  `?X x1 x2. is_pushout C (A,B,Cc,X) (f, C.comp A B Cc g f) (x1,x2)` by
    (qpat_assum `is_quasiadhesive_category C`
       (strip_assume_tac o REWRITE_RULE [fagt_4_8_u1_quasiadhesive_def]) >>
     metis_tac[]) >>
  `is_pullback C (A,B,Cc,X) (x1,x2) (f, C.comp A B Cc g f)` by
    metis_tac[fagt_4_8_c1_aux_9] >>
  `X IN C.obj /\ x2 IN C.hom B X` by fs[fagt_A_22_def] >>
  `?Y y1 y2. is_pushout C (B,Cc,X,Y) (g,x2) (y1,y2)` by
    (qpat_assum `is_quasiadhesive_category C`
       (strip_assume_tac o REWRITE_RULE [fagt_4_8_u1_quasiadhesive_def]) >>
     metis_tac[]) >>
  `is_pullback C (B,Cc,X,Y) (y1,y2) (g,x2)` by
    metis_tac[fagt_4_8_c1_aux_9] >>
  `is_pullback C (A,Cc,Cc,Y) (C.comp Cc X Y y1 x1, y2)
     (C.comp A B Cc g f, C.comp A B Cc g f)` by
    (qspecl_then [`C`,`A`,`B`,`Cc`,`X`,`Cc`,`Y`,`x1`,`x2`,`f`,
                  `C.comp A B Cc g f`,`y1`,`y2`,`g`] mp_tac (cj 1 fagt_A_25) >>
     ASM_REWRITE_TAC []) >>
  REWRITE_TAC [fagt_4_8_u1_def] >> metis_tac[fagt_4_8_c1_aux_7]
QED

(* aux for 4.8-c1: quasiadhesive, regular monomorphisms are closed under pushout *)
Theorem fagt_4_8_c1_aux_11:
  !(C : ('o,'m) cat) A B Cc D m f n g.
    is_category C /\ is_quasiadhesive_category C /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ regular_mono C A B m ==>
    regular_mono C Cc D n
Proof
  rpt strip_tac >>
  `is_pullback C (A,Cc,B,D) (g,n) (f,m)` by
    metis_tac[fagt_4_8_c1_aux_9, fagt_2_27_aux_5] >>
  qpat_assum `is_category C`
    (strip_assume_tac o MATCH_MP fagt_4_11_c6_aux_cat) >>
  qpat_assum `is_pushout C (A,B,Cc,D) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  `?Kk v1 v2. is_pushout C (A,B,B,Kk) (m,m) (v1,v2)` by
    (qpat_assum `is_quasiadhesive_category C`
       (strip_assume_tac o REWRITE_RULE [fagt_4_8_u1_quasiadhesive_def]) >>
     metis_tac[]) >>
  `is_pullback C (A,B,B,Kk) (v1,v2) (m,m)` by
    metis_tac[fagt_4_8_c1_aux_9] >>
  qpat_assum `is_pushout C (A,B,B,Kk) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  `regular_mono C B Kk v1` by
    (qpat_x_assum `!X h k. _ ==> ?!x. x IN C.hom Kk X /\ _`
       (qspecl_then [`B`,`C.id B`,`C.id B`] mp_tac) >>
     impl_tac >- ASM_SIMP_TAC bool_ss [] >>
     disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
     irule fagt_4_8_c1_aux_5 >> ASM_REWRITE_TAC [] >>
     qexists_tac `x` >> ASM_REWRITE_TAC []) >>
  `?Y w1 t. is_pushout C (B,Kk,D,Y) (v1,g) (w1,t)` by
    (qpat_assum `is_quasiadhesive_category C`
       (strip_assume_tac o REWRITE_RULE [fagt_4_8_u1_quasiadhesive_def]) >>
     metis_tac[]) >>
  `is_van_kampen_square C B Kk D Y v1 g t w1` by
    (qpat_assum `is_quasiadhesive_category C`
       (strip_assume_tac o REWRITE_RULE [fagt_4_8_u1_quasiadhesive_def]) >>
     metis_tac[]) >>
  qpat_x_assum `is_pushout C (B,Kk,D,Y) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  `C.comp B Kk Y t v2 IN C.hom B Y /\ C.comp Cc D Y w1 n IN C.hom Cc Y` by
    (conj_tac >> first_assum irule >> ASM_REWRITE_TAC []) >>
  `C.comp A Cc Y (C.comp Cc D Y w1 n) f =
     C.comp A D Y w1 (C.comp A Cc D n f) /\
   C.comp A B Y (C.comp B Kk Y t v2) m =
     C.comp A Kk Y t (C.comp A B Kk v2 m) /\
   C.comp A B Y (C.comp B Kk Y t v1) m =
     C.comp A Kk Y t (C.comp A B Kk v1 m) /\
   C.comp A B Y (C.comp B D Y w1 g) m =
     C.comp A D Y w1 (C.comp A B D g m)` by
    (rpt conj_tac >> irule fagt_4_8_c1_aux_0 >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `C.comp A Cc Y (C.comp Cc D Y w1 n) f =
   C.comp A B Y (C.comp B Kk Y t v2) m` by metis_tac[] >>
  qpat_x_assum `!X h k. _ ==> ?!x. x IN C.hom D X /\ _`
    (qspecl_then [`Y`,`C.comp B Kk Y t v2`,`C.comp Cc D Y w1 n`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  rename1 `C.comp Cc D Y w2 n = C.comp Cc D Y w1 n` >>
  qpat_x_assum `is_van_kampen_square _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_4_1_def]) >>
  first_x_assum (qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`v2`,`n`,`w2`,
                               `m`,`f`,`g`,`n`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  `is_pushout C (A,B,Cc,D) (m,f) (n,g)` by first_assum ACCEPT_TAC >>
  ASM_REWRITE_TAC [] >> strip_tac >>
  REWRITE_TAC [fagt_4_8_u1_def] >> metis_tac[fagt_4_8_c1_aux_7]
QED

(* aux for 4.8-c1: part (b), quasiadhesive with M = all regular monos *)
Theorem fagt_4_8_c1_aux_12:
  !(C : ('o,'m) cat) M.
    is_category C /\ is_quasiadhesive_category C /\
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
              (f IN M <=> regular_mono C A B f)) ==>
    is_adhesive_hlr_category C M
Proof
  rpt strip_tac >>
  `!A B f. regular_mono C A B f ==> f IN M` by metis_tac[fagt_4_8_c1_aux_8] >>
  `!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\ f IN M ==>
           regular_mono C A B f` by metis_tac[] >>
  qpat_x_assum `!A B f. _ ==> (f IN M <=> _)` kall_tac >>
  qpat_assum `is_quasiadhesive_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_4_8_u1_quasiadhesive_def]) >>
  qpat_assum `is_category C`
    (strip_assume_tac o MATCH_MP fagt_4_11_c6_aux_cat) >>
  PURE_REWRITE_TAC [fagt_4_9_def] >> rpt conj_tac
  >- metis_tac[fagt_4_8_c1_aux_2]
  >- (rpt strip_tac >> first_x_assum irule >>
      qexistsl_tac [`A'`,`B'`] >>
      `regular_mono C A' A i /\ regular_mono C B B' j /\ regular_mono C A B f` by
        metis_tac[fagt_4_8_c1_aux_6] >>
      metis_tac[fagt_4_8_c1_aux_10])
  >- metis_tac[fagt_4_8_c1_aux_10]
  >- (rpt strip_tac >>
      `C.comp A B Cc g f IN C.hom A Cc` by metis_tac[] >>
      `regular_mono C A Cc (C.comp A B Cc g f) /\ mono C B Cc g` by
        metis_tac[fagt_4_8_c1_aux_2] >>
      metis_tac[fagt_4_8_c1_aux_3])
  >- metis_tac[]
  >- metis_tac[]
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `is_pushout _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
      `is_pushout C (A,Cc,B,D) (f,m) (g,n)` by metis_tac[fagt_2_27_aux_6] >>
      metis_tac[fagt_4_8_c1_aux_11])
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `is_pullback _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
      `is_pullback C (A,Cc,B,D) (g,f) (g',f')` by metis_tac[fagt_2_27_aux_5] >>
      metis_tac[fagt_4_8_c1_aux_4])
  >> rpt gen_tac >> strip_tac >>
  qpat_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  metis_tac[]
QED

(* aux for 4.8-c1: an adhesive HLR category is a weak adhesive HLR category *)
Theorem fagt_4_8_c1_aux_13:
  !(C : ('o,'m) cat) M.
    is_adhesive_hlr_category C M ==> is_weak_adhesive_hlr_category C M
Proof
  rpt strip_tac >>
  qpat_x_assum `is_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_9_def]) >>
  PURE_REWRITE_TAC [fagt_4_13_def] >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `is_van_kampen_square C A B Cc D m f g n` by metis_tac[] >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
  rw[fagt_4_13_wvk_def, fagt_4_1_def] >> metis_tac[]
QED

(* aux for 4.8-c1: part (c), the four properties of Thm 4.26 *)
Theorem fagt_4_8_c1_aux_14:
  !(C : ('o,'m) cat) M.
    is_category C /\ is_weak_adhesive_hlr_category C M ==>
    (!A B Cc D k l u s.
       is_pushout C (A,B,Cc,D) (k,l) (u,s) /\ k IN M ==>
       is_pullback C (A,B,Cc,D) (u,s) (k,l)) /\
    (!A B Cc D E F k l s u r v w.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       E IN C.obj /\ F IN C.obj /\
       k IN C.hom A B /\ l IN C.hom A Cc /\ s IN C.hom B D /\
       u IN C.hom Cc D /\ r IN C.hom B E /\ v IN C.hom E F /\
       w IN C.hom D F /\
       C.comp A B D s k = C.comp A Cc D u l /\
       C.comp B E F v r = C.comp B D F w s /\
       is_pushout C (A,E,Cc,F) (C.comp A B E r k, l)
         (C.comp Cc D F w u, v) /\
       is_pullback C (B,E,D,F) (w,v) (r,s) /\
       w IN M /\ (l IN M \/ k IN M) ==>
       is_pushout C (A,B,Cc,D) (k,l) (u,s) /\
       is_pushout C (B,E,D,F) (r,s) (w,v) /\
       is_pullback C (A,B,Cc,D) (u,s) (k,l) /\
       is_pullback C (B,E,D,F) (w,v) (r,s)) /\
    (!A B Cc D A' B' Cc' D' m f n g m' f' n' g' a b c d.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       A' IN C.obj /\ B' IN C.obj /\ Cc' IN C.obj /\ D' IN C.obj /\
       m IN C.hom A B /\ f IN C.hom A Cc /\ n IN C.hom Cc D /\
       g IN C.hom B D /\
       m' IN C.hom A' B' /\ f' IN C.hom A' Cc' /\ n' IN C.hom Cc' D' /\
       g' IN C.hom B' D' /\
       a IN C.hom A' A /\ b IN C.hom B' B /\ c IN C.hom Cc' Cc /\
       d IN C.hom D' D /\
       C.comp A B D g m = C.comp A Cc D n f /\
       C.comp A' B' D' g' m' = C.comp A' Cc' D' n' f' /\
       C.comp A' A B m a = C.comp A' B' B b m' /\
       C.comp A' A Cc f a = C.comp A' Cc' Cc c f' /\
       C.comp Cc' Cc D n c = C.comp Cc' D' D d n' /\
       C.comp B' B D g b = C.comp B' D' D d g' /\
       m IN M /\ f IN M /\ n IN M /\ g IN M /\
       m' IN M /\ f' IN M /\ n' IN M /\ g' IN M /\
       is_pullback C (A',B',Cc',D') (n',g') (m',f') /\
       is_pushout C (Cc',D',Cc,D) (n',c) (n,d) /\
       is_pushout C (B',D',B,D) (g',b) (g,d) ==>
       (is_pullback C (A,B,Cc,D) (n,g) (m,f) <=>
        is_pushout C (A',Cc',A,Cc) (f',a) (f,c) /\
        is_pushout C (A',B',A,B) (m',a) (m,b))) /\
    (!A B Cc C' D k l s u l' u'.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ C' IN C.obj /\
       D IN C.obj /\
       k IN C.hom A B /\ l IN C.hom A Cc /\ s IN C.hom B D /\
       u IN C.hom Cc D /\ l' IN C.hom A C' /\ u' IN C.hom C' D /\
       is_pushout C (A,B,Cc,D) (k,l) (u,s) /\
       is_pushout C (A,B,C',D) (k,l') (u',s) /\
       k IN M ==>
       ?i. iso C Cc C' i /\
           C.comp A Cc C' i l = l' /\
           C.comp Cc C' D u' i = u)
Proof
  rpt gen_tac >> strip_tac >> rpt conj_tac
  >- (qspecl_then [`C`,`M`] mp_tac (cj 1 fagt_4_26) >> ASM_REWRITE_TAC [])
  >- (qspecl_then [`C`,`M`] mp_tac (cj 2 fagt_4_26) >> ASM_REWRITE_TAC [])
  >- (qspecl_then [`C`,`M`] mp_tac (cj 3 fagt_4_26) >> ASM_REWRITE_TAC [])
  >> qspecl_then [`C`,`M`] mp_tac (cj 4 fagt_4_26) >> ASM_REWRITE_TAC []
QED

(* Claim 4.8-c1 p85 l35 | deps: Def 4.5, Def 4.8-u1, Def 4.9, Thm 4.26, Claim 4.11-c1 | proof: own *)
Theorem fagt_4_8_c1:
  !(C : ('o,'m) cat) M.
    is_category C /\
    ((is_adhesive_category C /\
      (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
                (f IN M <=> mono C A B f))) \/
     (is_quasiadhesive_category C /\
      (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
                (f IN M <=> regular_mono C A B f)))) ==>
    is_adhesive_hlr_category C M /\
    (!A B Cc D k l u s.
       is_pushout C (A,B,Cc,D) (k,l) (u,s) /\ k IN M ==>
       is_pullback C (A,B,Cc,D) (u,s) (k,l)) /\
    (!A B Cc D E F k l s u r v w.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       E IN C.obj /\ F IN C.obj /\
       k IN C.hom A B /\ l IN C.hom A Cc /\ s IN C.hom B D /\
       u IN C.hom Cc D /\ r IN C.hom B E /\ v IN C.hom E F /\
       w IN C.hom D F /\
       C.comp A B D s k = C.comp A Cc D u l /\
       C.comp B E F v r = C.comp B D F w s /\
       is_pushout C (A,E,Cc,F) (C.comp A B E r k, l)
         (C.comp Cc D F w u, v) /\
       is_pullback C (B,E,D,F) (w,v) (r,s) /\
       w IN M /\ (l IN M \/ k IN M) ==>
       is_pushout C (A,B,Cc,D) (k,l) (u,s) /\
       is_pushout C (B,E,D,F) (r,s) (w,v) /\
       is_pullback C (A,B,Cc,D) (u,s) (k,l) /\
       is_pullback C (B,E,D,F) (w,v) (r,s)) /\
    (!A B Cc D A' B' Cc' D' m f n g m' f' n' g' a b c d.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       A' IN C.obj /\ B' IN C.obj /\ Cc' IN C.obj /\ D' IN C.obj /\
       m IN C.hom A B /\ f IN C.hom A Cc /\ n IN C.hom Cc D /\
       g IN C.hom B D /\
       m' IN C.hom A' B' /\ f' IN C.hom A' Cc' /\ n' IN C.hom Cc' D' /\
       g' IN C.hom B' D' /\
       a IN C.hom A' A /\ b IN C.hom B' B /\ c IN C.hom Cc' Cc /\
       d IN C.hom D' D /\
       C.comp A B D g m = C.comp A Cc D n f /\
       C.comp A' B' D' g' m' = C.comp A' Cc' D' n' f' /\
       C.comp A' A B m a = C.comp A' B' B b m' /\
       C.comp A' A Cc f a = C.comp A' Cc' Cc c f' /\
       C.comp Cc' Cc D n c = C.comp Cc' D' D d n' /\
       C.comp B' B D g b = C.comp B' D' D d g' /\
       m IN M /\ f IN M /\ n IN M /\ g IN M /\
       m' IN M /\ f' IN M /\ n' IN M /\ g' IN M /\
       is_pullback C (A',B',Cc',D') (n',g') (m',f') /\
       is_pushout C (Cc',D',Cc,D) (n',c) (n,d) /\
       is_pushout C (B',D',B,D) (g',b) (g,d) ==>
       (is_pullback C (A,B,Cc,D) (n,g) (m,f) <=>
        is_pushout C (A',Cc',A,Cc) (f',a) (f,c) /\
        is_pushout C (A',B',A,B) (m',a) (m,b))) /\
    (!A B Cc C' D k l s u l' u'.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ C' IN C.obj /\
       D IN C.obj /\
       k IN C.hom A B /\ l IN C.hom A Cc /\ s IN C.hom B D /\
       u IN C.hom Cc D /\ l' IN C.hom A C' /\ u' IN C.hom C' D /\
       is_pushout C (A,B,Cc,D) (k,l) (u,s) /\
       is_pushout C (A,B,C',D) (k,l') (u',s) /\
       k IN M ==>
       ?i. iso C Cc C' i /\
           C.comp A Cc C' i l = l' /\
           C.comp Cc C' D u' i = u)
Proof
  rpt gen_tac >> strip_tac >>
  `is_adhesive_hlr_category C M` by
    metis_tac[fagt_4_11_c1, fagt_4_8_c1_aux_12] >>
  ASM_REWRITE_TAC [] >>
  irule fagt_4_8_c1_aux_14 >> ASM_REWRITE_TAC [] >>
  irule fagt_4_8_c1_aux_13 >> ASM_REWRITE_TAC []
QED
