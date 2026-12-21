Theory hlr4_11c6

Ancestors hlr4_4 hlr4_1 catA_1b catA_1 graph2_2 pred_set

(* aux for 4.11-c6 *)
Theorem fagt_4_11_c6_aux_cat:
  !(C : ('o,'m) cat).
    is_category C ==>
    (!A. A IN C.obj ==> C.id A IN C.hom A A) /\
    (!A B Cc g f.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       g IN C.hom B Cc /\ f IN C.hom A B ==>
       C.comp A B Cc g f IN C.hom A Cc) /\
    (!A B f.
       A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       C.comp A A B f (C.id A) = f /\ C.comp A B B (C.id B) f = f)
Proof
  rw[fagt_2_10_def]
QED

(* aux for 4.11-c6 *)
Theorem fagt_4_11_c6_aux_po:
  !(C : ('o,'m) cat) A Cc f.
    is_category C /\ A IN C.obj /\ Cc IN C.obj /\ f IN C.hom A Cc ==>
    is_pushout C (A,A,Cc,Cc) (C.id A,f) (C.id Cc,f)
Proof
  rpt strip_tac >>
  first_assum (strip_assume_tac o MATCH_MP fagt_4_11_c6_aux_cat) >>
  rw[fagt_2_16_def] >>
  TRY (`C.comp A Cc Cc (C.id Cc) f = f` by metis_tac[] >>
       `C.comp A A Cc f (C.id A) = f` by metis_tac[] >>
       simp[] >> NO_TAC) >>
  `C.comp A A X h (C.id A) = h` by metis_tac[] >>
  `C.comp Cc Cc X k (C.id Cc) = k` by metis_tac[] >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `k` >> simp[])
  >- (rpt strip_tac >>
      `C.comp Cc Cc X x (C.id Cc) = x` by metis_tac[] >>
      `C.comp Cc Cc X x' (C.id Cc) = x'` by metis_tac[] >>
      metis_tac[])
QED

(* aux for 4.11-c6 *)
Theorem fagt_4_11_c6_aux_pb1:
  !(C : ('o,'m) cat) A Cc f.
    is_category C /\ A IN C.obj /\ Cc IN C.obj /\ f IN C.hom A Cc ==>
    is_pullback C (A,Cc,A,Cc) (f,C.id Cc) (f,C.id A)
Proof
  rpt strip_tac >>
  first_assum (strip_assume_tac o MATCH_MP fagt_4_11_c6_aux_cat) >>
  rw[fagt_2_22_def] >>
  TRY (`C.comp A Cc Cc (C.id Cc) f = f` by metis_tac[] >>
       `C.comp A A Cc f (C.id A) = f` by metis_tac[] >>
       simp[] >> NO_TAC) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `k` >>
      `C.comp X Cc Cc (C.id Cc) h = h` by metis_tac[] >>
      `C.comp X A A (C.id A) k = k` by metis_tac[] >>
      metis_tac[])
  >- (rpt strip_tac >>
      `C.comp X A A (C.id A) x = x` by metis_tac[] >>
      `C.comp X A A (C.id A) x' = x'` by metis_tac[] >>
      metis_tac[])
QED

(* aux for 4.11-c6 *)
Theorem fagt_4_11_c6_aux_pb2:
  !(C : ('o,'m) cat) A B m.
    is_category C /\ mono C A B m ==>
    is_pullback C (A,A,A,B) (m,m) (C.id A,C.id A)
Proof
  rpt strip_tac >>
  `A IN C.obj /\ B IN C.obj /\ m IN C.hom A B` by fs[fagt_A_12_def] >>
  first_assum (strip_assume_tac o MATCH_MP fagt_4_11_c6_aux_cat) >>
  qpat_x_assum `mono C A B m` (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  rw[fagt_2_22_def] >>
  TRY (`C.comp A A B m (C.id A) = m` by metis_tac[] >> simp[] >> NO_TAC) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `k` >>
      `h = k` by metis_tac[] >>
      `C.comp X A A (C.id A) k = k` by metis_tac[] >>
      metis_tac[])
  >- (rpt strip_tac >>
      `C.comp X A A (C.id A) x = x` by metis_tac[] >>
      `C.comp X A A (C.id A) x' = x'` by metis_tac[] >>
      metis_tac[])
QED

(* Claim 4.11-c6 p87 l20 | deps: Def 4.5, Def A.17, Def A.22 | proof: own *)
Theorem fagt_4_11_c6:
  !(C : ('o,'m) cat) A B Cc D m f n g.
    is_category C /\ is_adhesive_category C /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ mono C A B m ==>
    mono C Cc D n
Proof
  rpt strip_tac >>
  `is_van_kampen_square C A B Cc D m f g n` by
    (qpat_x_assum `is_adhesive_category C`
       (strip_assume_tac o REWRITE_RULE [fagt_4_5_def]) >> metis_tac[]) >>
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
  `is_pullback C (Cc,Cc,Cc,D) (n,n) (C.id Cc,C.id Cc)` by
    (qpat_x_assum `is_van_kampen_square C A B Cc D m f g n`
       (strip_assume_tac o REWRITE_RULE [fagt_4_1_def]) >>
     first_x_assum (qspecl_then [`A`,`A`,`Cc`,`Cc`,`C.id A`,`m`,`C.id Cc`,`n`,
                                  `C.id A`,`f`,`f`,`C.id Cc`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC ORELSE metis_tac[]) >>
     strip_tac >> metis_tac[]) >>
  qpat_x_assum `is_pullback C (Cc,Cc,Cc,D) (n,n) (C.id Cc,C.id Cc)`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  rw[fagt_A_12_def] >>
  `C.comp A' Cc Cc (C.id Cc) f' = f'` by metis_tac[] >>
  `C.comp A' Cc Cc (C.id Cc) g' = g'` by metis_tac[] >>
  first_x_assum (qspecl_then [`A'`,`g'`,`f'`] mp_tac) >>
  impl_tac >- (simp[]) >>
  strip_tac >>
  pop_assum (strip_assume_tac o REWRITE_RULE [EXISTS_UNIQUE_THM]) >>
  metis_tac[]
QED
