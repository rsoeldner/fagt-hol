Theory agraph4_11c10

Ancestors agraph8_16 agraph4_11c9 agraph4_11c8 agraph8_14 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph11_9 algB_9 algB_8 algB_7 algB_1 hlr4_1 graph2_2b graph2_2 catA_1b catA_1 pred_set pair

(* aux for 4.11-c10: a pullback of a slice category is a pullback of the base *)
Theorem fagt_4_11_c10_aux_1:
  !(C : ('o,'m) cat) X A a B b Cc c D d f g f' g'.
    is_category C /\ X IN C.obj /\
    is_pullback (slice_cat C X) ((A,a),(B,b),(Cc,c),(D,d))
      (((Cc,c),(f,(D,d))),((B,b),(g,(D,d))))
      (((A,a),(f',(B,b))),((A,a),(g',(Cc,c)))) ==>
    is_pullback C (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `is_pullback _ _ _ _` mp_tac >>
  simp[fagt_2_22_def, fagt_A_5_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`(X',C.comp X' B X b h)`,
     `((X',C.comp X' B X b h),(h,(B,b)))`,
     `((X',C.comp X' B X b h),(k,(Cc,c)))`] mp_tac) >>
  simp[] >>
  `C.comp X' Cc X c k = C.comp X' B X b h` by metis_tac[] >>
  simp[] >>
  `!m. m IN C.hom X' A /\ C.comp X' A B f' m = h ==>
       C.comp X' A X a m = C.comp X' B X b h` by
    (rpt strip_tac >>
     `C.comp X' A X (C.comp A B X b f') m = C.comp X' B X b (C.comp X' A B f' m)` by
       (first_x_assum irule >> simp[]) >>
     metis_tac[]) >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `m` >> qpat_x_assum `x = _` SUBST_ALL_TAC >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >> ASM_REWRITE_TAC []) >>
  rpt strip_tac >>
  qpat_x_assum `!x x'. _ ==> x = x'`
    (qspecl_then [`((X',C.comp X' B X b h),x',A,a)`,
                  `((X',C.comp X' B X b h),x'',A,a)`] mp_tac) >>
  REWRITE_TAC [FST, SND, PAIR_EQ] >> disch_then irule >>
  ASM_REWRITE_TAC [] >> metis_tac[]
QED

(* aux for 4.11-c10: the attributed graph with no graph part over an algebra *)
Definition c10_dg_def:
  c10_dg Sd (X : ('vd,'o,'s) alg) =
    (<| VG := EMPTY; EG := EMPTY; VD := BIGUNION (IMAGE X.carrier Sd);
        ENA := EMPTY; EEA := EMPTY;
        sourceG := (\e. ARB); targetG := (\e. ARB);
        sourceNA := (\e. ARB); targetNA := (\e. ARB);
        sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
       : ('eea,'eg,'ena,'vd,'vg) egraph, X)
End

(* aux for 4.11-c10: the morphism out of it given by a homomorphism *)
Definition c10_dm_def:
  c10_dm Sd (X : ('vd,'o,'s) alg) (h : 's -> 'vd -> 'vd) =
    (<| fVG := (\v. ARB); fEG := (\e. ARB); fENA := (\e. ARB); fEEA := (\e. ARB);
        fVD := (\x. if x IN BIGUNION (IMAGE X.carrier Sd)
                    then h (@s. s IN Sd /\ x IN X.carrier s) x else ARB) |>
       : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor, h)
End

(* aux for 4.11-c10 *)
Theorem fagt_4_11_c10_aux_2:
  !(SIG : ('o,'s) alg_sig) Sd (X : ('vd,'o,'s) alg).
    is_alg SIG X /\ Sd SUBSET SIG.sorts /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
             DISJOINT (X.carrier s1) (X.carrier s2)) ==>
    (c10_dg Sd X : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      IN (AGraphs SIG Sd).obj
Proof
  rw[fagt_8_6_def, c10_dg_def, fagt_8_4_def, fagt_8_1_def]
QED

(* aux for 4.11-c10 *)
Theorem fagt_4_11_c10_aux_3:
  !(SIG : ('o,'s) alg_sig) Sd (X : ('vd,'o,'s) alg) s x.
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
             DISJOINT (X.carrier s1) (X.carrier s2)) /\
    s IN Sd /\ x IN X.carrier s ==>
    (@s. s IN Sd /\ x IN X.carrier s) = s
Proof
  rpt strip_tac >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> CCONTR_TAC >>
  `DISJOINT (X.carrier x') (X.carrier s)` by metis_tac[] >>
  fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 4.11-c10: a homomorphism gives a morphism out of c10_dg *)
Theorem fagt_4_11_c10_aux_4:
  !(SIG : ('o,'s) alg_sig) Sd (X : ('vd,'o,'s) alg)
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) h.
    (c10_dg Sd X : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      IN (AGraphs SIG Sd).obj /\
    P IN (AGraphs SIG Sd).obj /\ is_hom SIG X (SND P) h ==>
    c10_dm Sd X h IN (AGraphs SIG Sd).hom (c10_dg Sd X) P
Proof
  rpt strip_tac >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
           DISJOINT (X.carrier s1) (X.carrier s2)` by
    (fs[fagt_8_4_def, c10_dg_def] >> metis_tac[]) >>
  `!s x. s IN Sd /\ x IN X.carrier s ==> (@s. s IN Sd /\ x IN X.carrier s) = s` by
    metis_tac[fagt_4_11_c10_aux_3] >>
  `!s x. x IN X.carrier s ==> h s x IN (SND P).carrier s` by fs[fagt_B_8_def] >>
  `(FST P).VD = BIGUNION (IMAGE (SND P).carrier Sd)` by fs[fagt_8_4_def] >>
  simp[c10_dm_def, c10_dg_def, fagt_8_1_egmor_def] >>
  conj_tac
  >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  rpt strip_tac >> rw[] >> metis_tac[]
QED

(* aux for 4.11-c10: a morphism out of c10_dg is given by its homomorphism *)
Theorem fagt_4_11_c10_aux_5:
  !(SIG : ('o,'s) alg_sig) Sd (X : ('vd,'o,'s) alg)
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) u.
    u IN (AGraphs SIG Sd).hom (c10_dg Sd X) P ==>
    u = c10_dm Sd X (SND u) /\ is_hom SIG X (SND P) (SND u)
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
           DISJOINT (X.carrier s1) (X.carrier s2)` by
    (fs[fagt_8_4_def, c10_dg_def] >> metis_tac[]) >>
  `!s x. s IN Sd /\ x IN X.carrier s ==> (@s. s IN Sd /\ x IN X.carrier s) = s` by
    metis_tac[fagt_4_11_c10_aux_3] >>
  conj_tac >- (
    Cases_on `u` >> fs[c10_dm_def, c10_dg_def, fagt_8_1_egmor_def] >>
    simp[agraph8_1Theory.egmor_component_equality, FUN_EQ_THM] >>
    rpt strip_tac >> rw[] >> gvs[] >> metis_tac[]) >>
  fs[c10_dg_def]
QED

(* aux for 4.11-c10 *)
Theorem fagt_4_11_c10_aux_6:
  (!(SIG : ('o,'s) alg_sig) Sd (X : ('vd,'o,'s) alg)
      (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) u v.
     u IN (AGraphs SIG Sd).hom (c10_dg Sd X) P /\
     v IN (AGraphs SIG Sd).hom (c10_dg Sd X) P /\ SND u = SND v ==> u = v) /\
  (!(SIG : ('o,'s) alg_sig) Sd
      (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q R a b.
     SND ((AGraphs SIG Sd).comp P Q R a b) =
     (\s x. if x IN (SND P).carrier s then SND a s (SND b s x) else ARB)) /\
  (!Sd (X : ('vd,'o,'s) alg).
     SND (c10_dg Sd X : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) = X) /\
  (!Sd (X : ('vd,'o,'s) alg) h.
     SND (c10_dm Sd X h :
          ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) = h)
Proof
  rpt conj_tac
  >- metis_tac[fagt_4_11_c10_aux_5]
  >> simp[fagt_8_6_def, c10_dg_def, c10_dm_def]
QED

(* aux for 4.11-c10 *)
Theorem fagt_4_11_c10_aux_hom:
  !SIG A B h. is_hom SIG A B h ==>
    (!s x. x IN A.carrier s ==> h s x IN B.carrier s) /\
    (!s x. x NOTIN A.carrier s ==> h s x = ARB)
Proof
  simp[fagt_B_8_def]
QED

(* aux for 4.11-c10: the data part of a pullback of AGraphs is a pullback for
   test algebras with disjoint attribute carriers *)
Theorem fagt_4_11_c10_aux_7:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g' X h k.
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') /\
    is_alg SIG (X : ('vd,'o,'s) alg) /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
             DISJOINT (X.carrier s1) (X.carrier s2)) /\
    is_hom SIG X (SND B) h /\ is_hom SIG X (SND Cc) k /\
    (!s x. x IN X.carrier s ==> SND g s (h s x) = SND f s (k s x)) ==>
    ?!x. is_hom SIG X (SND A) x /\
         (!s e. e IN X.carrier s ==> SND f' s (x s e) = h s e) /\
         (!s e. e IN X.carrier s ==> SND g' s (x s e) = k s e)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  `is_category (AGraphs SIG Sd :
     (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd),
      ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) cat)` by
    simp[fagt_8_12_aux_cat] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `Sd SUBSET SIG.sorts` by
    (qpat_x_assum `A IN _` mp_tac >> simp[fagt_8_6_def, fagt_8_4_def]) >>
  qabbrev_tac `XG = (c10_dg Sd X : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)` >>
  `XG IN (AGraphs SIG Sd).obj` by
    (simp[Abbr`XG`] >> irule fagt_4_11_c10_aux_2 >> ASM_REWRITE_TAC []) >>
  `!P hh. P IN (AGraphs SIG Sd).obj /\ is_hom SIG X (SND P) hh ==>
          c10_dm Sd X hh IN (AGraphs SIG Sd).hom XG P` by
    (rpt strip_tac >> simp[Abbr`XG`] >> irule fagt_4_11_c10_aux_4 >> fs[]) >>
  `!s x. x NOTIN X.carrier s ==> h s x = ARB /\ k s x = ARB` by
    metis_tac[fagt_4_11_c10_aux_hom] >>
  `!P (u:('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) v.
      u IN (AGraphs SIG Sd).hom XG P /\ v IN (AGraphs SIG Sd).hom XG P /\
      SND u = SND v ==> u = v` by
    (simp[Abbr`XG`] >> metis_tac[cj 1 fagt_4_11_c10_aux_6]) >>
  `SND XG = X` by simp[Abbr`XG`, fagt_4_11_c10_aux_6] >>
  `c10_dm Sd X h IN (AGraphs SIG Sd).hom XG B /\
   c10_dm Sd X k IN (AGraphs SIG Sd).hom XG Cc` by
    (conj_tac >> first_x_assum irule >> ASM_REWRITE_TAC []) >>
  qpat_x_assum `!X h k. _ ==> ?!x. _`
    (qspecl_then [`XG`,`c10_dm Sd X h`,`c10_dm Sd X k`] mp_tac) >>
  impl_tac
  >- (ASM_REWRITE_TAC [] >>
      qpat_assum `!P u v. _ ==> u = v` irule >>
      conj_tac >- (simp[fagt_4_11_c10_aux_6, FUN_EQ_THM] >> rw[]) >>
      qexists_tac `D` >> conj_tac >>
      qpat_assum `!A B Cc g f. _ ==> (AGraphs SIG Sd).comp A B Cc g f IN _` irule >>
      ASM_REWRITE_TAC []) >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `SND x` >>
      `is_hom SIG X (SND A) (SND x)` by
        (qunabbrev_tac `XG` >> metis_tac[fagt_4_11_c10_aux_5]) >>
      `!s e. e IN X.carrier s ==> SND x s e IN (SND A).carrier s` by
        metis_tac[fagt_4_11_c10_aux_hom] >>
      ASM_REWRITE_TAC [] >>
      `SND ((AGraphs SIG Sd).comp XG A B f' x) = h /\
       SND ((AGraphs SIG Sd).comp XG A Cc g' x) = k` by
        (ASM_REWRITE_TAC [] >> REWRITE_TAC [fagt_4_11_c10_aux_6]) >>
      pop_assum mp_tac >> pop_assum mp_tac >>
      simp[fagt_4_11_c10_aux_6, FUN_EQ_THM] >> metis_tac[]) >>
  rpt strip_tac >>
  `c10_dm Sd X x' IN (AGraphs SIG Sd).hom XG A /\
   c10_dm Sd X x'' IN (AGraphs SIG Sd).hom XG A` by
    (conj_tac >> qpat_assum `!P hh. _` irule >> ASM_REWRITE_TAC []) >>
  `!s e. e NOTIN X.carrier s ==> x' s e = ARB /\ x'' s e = ARB` by
    metis_tac[fagt_4_11_c10_aux_hom] >>
  `!s e. e IN X.carrier s ==> x' s e IN (SND A).carrier s /\
                              x'' s e IN (SND A).carrier s` by
    metis_tac[fagt_4_11_c10_aux_hom] >>
  `!P (q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) y hh.
      P IN (AGraphs SIG Sd).obj /\ q IN (AGraphs SIG Sd).hom A P /\
      is_hom SIG X (SND A) y /\ is_hom SIG X (SND P) hh /\
      (!s e. e IN X.carrier s ==> SND q s (y s e) = hh s e) ==>
      (AGraphs SIG Sd).comp XG A P q (c10_dm Sd X y) = c10_dm Sd X hh` by
    (rpt strip_tac >>
     qpat_assum `!P u v. _ ==> u = v` irule >>
     conj_tac
     >- (simp[fagt_4_11_c10_aux_6, FUN_EQ_THM] >> rw[] >>
         metis_tac[fagt_4_11_c10_aux_hom]) >>
     qexists_tac `P` >> conj_tac
     >- (qpat_assum `!A B Cc g f. _ ==> (AGraphs SIG Sd).comp A B Cc g f IN _` irule >>
         ASM_REWRITE_TAC [] >> qpat_assum `!P hh. _` irule >> ASM_REWRITE_TAC []) >>
     qpat_assum `!P hh. _` irule >> ASM_REWRITE_TAC []) >>
  `(AGraphs SIG Sd).comp XG A B f' (c10_dm Sd X x') = c10_dm Sd X h /\
   (AGraphs SIG Sd).comp XG A B f' (c10_dm Sd X x'') = c10_dm Sd X h /\
   (AGraphs SIG Sd).comp XG A Cc g' (c10_dm Sd X x') = c10_dm Sd X k /\
   (AGraphs SIG Sd).comp XG A Cc g' (c10_dm Sd X x'') = c10_dm Sd X k` by
    (rpt conj_tac >> first_x_assum irule >> ASM_REWRITE_TAC []) >>
  qpat_x_assum `!a1 a2. _ ==> a1 = a2`
    (qspecl_then [`c10_dm Sd X x'`,`c10_dm Sd X x''`] mp_tac) >>
  ASM_REWRITE_TAC [] >> strip_tac >>
  pop_assum (mp_tac o AP_TERM ``SND : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd) -> 's -> 'vd -> 'vd``) >>
  REWRITE_TAC [fagt_4_11_c10_aux_6]
QED
