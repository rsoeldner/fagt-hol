Theory agraph4_11c10a

Ancestors catA_3 agraph8_16 agraph4_11c9 agraph4_11c8 agraph8_14 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph11_9 algB_9 algB_8 algB_7 algB_1 hlr4_1 graph2_2b graph2_2 catA_1b catA_1 pred_set pair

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

(* aux for 4.11-c10: the data part of a pullback of AGraphs is a pullback of
   sets on every sort, when pairs of data elements can be coded *)
Theorem fagt_4_11_c10_aux_8:
  !(p : 'vd # 'vd -> 'vd) (SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g'.
    pb_inj p /\
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') ==>
    !s b c. b IN (SND B).carrier s /\ c IN (SND Cc).carrier s /\
            SND g s b = SND f s c ==>
            ?!a. a IN (SND A).carrier s /\ SND f' s a = b /\ SND g' s a = c
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_pullback _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  `is_hom SIG (SND B) (SND D) (SND g) /\ is_hom SIG (SND Cc) (SND D) (SND f) /\
   is_hom SIG (SND A) (SND B) (SND f') /\ is_hom SIG (SND A) (SND Cc) (SND g') /\
   is_attr_graph SIG Sd (FST A) (SND A) /\ is_attr_graph SIG Sd (FST B) (SND B)` by
    (rpt (qpat_x_assum `_ IN (AGraphs SIG Sd).hom _ _` mp_tac) >>
     simp[fagt_8_6_def, fagt_8_4_mor_def]) >>
  `!s a. a IN (SND A).carrier s ==>
         SND g s (SND f' s a) = SND f s (SND g' s a)` by
    (qpat_x_assum `(AGraphs SIG Sd).comp A B D g f' = _`
       (mp_tac o AP_TERM ``SND : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd) -> 's -> 'vd -> 'vd``) >>
     REWRITE_TAC [fagt_4_11_c10_aux_6] >> simp[FUN_EQ_THM] >> metis_tac[]) >>
  qabbrev_tac `P = pba p SIG (SND B) (SND Cc) (SND g) (SND f)` >>
  qabbrev_tac `pm = pba_m p (SND B) (SND Cc) (SND g) (SND f)` >>
  qabbrev_tac `pf = pba_f p (SND B) (SND Cc) (SND g) (SND f)` >>
  `is_pullback (Alg SIG) (P,SND B,SND Cc,SND D) (SND f,SND g) (pm,pf)` by
    (simp[Abbr`P`, Abbr`pm`, Abbr`pf`] >> irule fagt_11_9_aux_pba >> simp[]) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  `is_alg SIG P /\ is_hom SIG P (SND B) pm /\ is_hom SIG P (SND Cc) pf /\
   is_alg SIG (SND A)` by
    (rpt (qpat_x_assum `_ IN (Alg SIG).hom _ _` mp_tac) >>
     qpat_x_assum `P IN (Alg SIG).obj` mp_tac >>
     simp[fagt_B_9_def] >> fs[fagt_8_4_def]) >>
  `!s. P.carrier s = pb_set p ((SND Cc).carrier s) ((SND B).carrier s) (SND f s) (SND g s)` by
    simp[Abbr`P`, pba_def] >>
  `!s a. pm s a = pb_pr2 p (P.carrier s) a /\ pf s a = pb_pr1 p (P.carrier s) a` by
    simp[Abbr`pm`, Abbr`pf`, pba_m_def, pba_f_def] >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
           DISJOINT ((SND A).carrier s1) ((SND A).carrier s2)` by
    (qpat_x_assum `is_attr_graph SIG Sd (FST A) (SND A)` mp_tac >>
     simp[fagt_8_4_def]) >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
           DISJOINT ((SND B).carrier s1) ((SND B).carrier s2)` by
    (qpat_x_assum `is_attr_graph SIG Sd (FST B) (SND B)` mp_tac >>
     simp[fagt_8_4_def]) >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
           DISJOINT (P.carrier s1) (P.carrier s2)` by
    (rpt strip_tac >>
     `DISJOINT ((SND B).carrier s1) ((SND B).carrier s2)` by metis_tac[] >>
     simp[DISJOINT_DEF, EXTENSION] >> CCONTR_TAC >> fs[] >>
     rpt (qpat_x_assum `_ IN pb_set _ _ _ _ _` mp_tac) >>
     simp[pb_set_def] >> rpt strip_tac >>
     CCONTR_TAC >> fs[] >>
     `(c,b) = (c',b')` by metis_tac[pb_inj_def] >>
     fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  `!s x. x IN P.carrier s ==> SND g s (pm s x) = SND f s (pf s x)` by
    (rpt strip_tac >>
     qpat_x_assum `x IN P.carrier s` mp_tac >> ASM_REWRITE_TAC [] >> strip_tac >>
     drule_all pb_pr_eq >> simp[]) >>
  (* the mediating homomorphism x : P -> A *)
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`,`P`,`pm`,`pf`]
    mp_tac fagt_4_11_c10_aux_7 >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `x` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  (* the mediating homomorphism u : A -> P *)
  first_x_assum (qspecl_then [`SND A`,`SND f'`,`SND g'`] mp_tac) >>
  impl_tac
  >- (simp[fagt_B_9_def, FUN_EQ_THM] >> rw[] >> metis_tac[]) >>
  disch_then (qx_choose_then `u` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `is_hom SIG (SND A) P u` by
    (qpat_x_assum `u IN _` mp_tac >> simp[fagt_B_9_def]) >>
  `!s a. a IN (SND A).carrier s ==> u s a IN P.carrier s` by
    metis_tac[fagt_4_11_c10_aux_hom] >>
  `!s a. a IN P.carrier s ==> x s a IN (SND A).carrier s` by
    metis_tac[fagt_4_11_c10_aux_hom] >>
  `!s a. a IN (SND A).carrier s ==>
         pm s (u s a) = SND f' s a /\ pf s (u s a) = SND g' s a` by
    (qpat_x_assum `(Alg SIG).comp _ _ _ pm u = _` mp_tac >>
     qpat_x_assum `(Alg SIG).comp _ _ _ pf u = _` mp_tac >>
     simp[fagt_B_9_def, FUN_EQ_THM] >> metis_tac[]) >>
  (* x o u = id by uniqueness over the test algebra SND A *)
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`,`SND A`,`SND f'`,`SND g'`]
    mp_tac fagt_4_11_c10_aux_7 >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (assume_tac o CONJUNCT2 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `is_category (Alg SIG : ('s -> 'vd -> 'vd, ('vd,'o,'s) alg) cat)` by simp[fagt_A_3_c6] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `SND A IN (Alg SIG).obj /\ x IN (Alg SIG).hom P (SND A)` by
    ASM_SIMP_TAC (srw_ss()) [fagt_B_9_def] >>
  `is_hom SIG (SND A) (SND A) (\s a. if a IN (SND A).carrier s then a else ARB)` by
    (`(Alg SIG).id (SND A) IN (Alg SIG).hom (SND A) (SND A)` by
       (first_x_assum irule >> first_assum ACCEPT_TAC) >>
     pop_assum mp_tac >> SIMP_TAC (srw_ss()) [fagt_B_9_def]) >>
  `is_hom SIG (SND A) (SND A)
     (\s a. if a IN (SND A).carrier s then x s (u s a) else ARB)` by
    (`(Alg SIG).comp (SND A) P (SND A) x u IN (Alg SIG).hom (SND A) (SND A)` by
       (qpat_assum `!A B Cc g f. _ ==> (Alg SIG).comp A B Cc g f IN _` irule >>
        ASM_REWRITE_TAC []) >>
     pop_assum mp_tac >> SIMP_TAC (srw_ss()) [fagt_B_9_def]) >>
  `(\s a. if a IN (SND A).carrier s then x s (u s a) else ARB) =
   (\s a. if a IN (SND A).carrier s then a else ARB)` by
    (first_x_assum irule >> ASM_REWRITE_TAC [] >> simp[]) >>
  `!s a. a IN (SND A).carrier s ==> x s (u s a) = a` by
    (rpt strip_tac >>
     pop_assum (fn m => pop_assum (fn th =>
       mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV)
                 (AP_THM (AP_THM th ``s:'s``) ``a:'vd``)) >> assume_tac m)) >>
     ASM_REWRITE_TAC []) >>
  rpt strip_tac >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `x s (p (c,b))` >>
      `SND f s c = SND g s b` by simp[] >>
      `p (c,b) IN P.carrier s /\ pm s (p (c,b)) = b /\ pf s (p (c,b)) = c` by
        (ASM_REWRITE_TAC [] >> metis_tac[pb_pr_p]) >>
      metis_tac[]) >>
  rpt strip_tac >>
  `u s a = u s a'` suffices_by metis_tac[] >>
  `u s a IN pb_set p ((SND Cc).carrier s) ((SND B).carrier s) (SND f s) (SND g s) /\
   u s a' IN pb_set p ((SND Cc).carrier s) ((SND B).carrier s) (SND f s) (SND g s)` by
    metis_tac[] >>
  imp_res_tac pb_pr_inv >>
  `pb_pr1 p (P.carrier s) (u s a) = pb_pr1 p (P.carrier s) (u s a') /\
   pb_pr2 p (P.carrier s) (u s a) = pb_pr2 p (P.carrier s) (u s a')` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 4.11-c10: one graph node over the data of A *)
Definition c10_vg_def:
  c10_vg (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) =
    (<| VG := {ARB}; EG := EMPTY; VD := (FST A).VD; ENA := EMPTY; EEA := EMPTY;
        sourceG := (\e. ARB); targetG := (\e. ARB);
        sourceNA := (\e. ARB); targetNA := (\e. ARB);
        sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
       : ('eea,'eg,'ena,'vd,'vg) egraph, SND A)
End

(* aux for 4.11-c10: the node goes to b, the data along q *)
Definition c10_vm_def:
  c10_vm (q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
         (b : 'vg) =
    (<| fVG := (\v. if v = ARB then b else ARB);
        fEG := (\e. ARB); fENA := (\e. ARB); fEEA := (\e. ARB);
        fVD := (FST q).fVD |>
       : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor, SND q)
End

(* aux for 4.11-c10 *)
Theorem fagt_4_11_c10_aux_9:
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg).
     A IN (AGraphs SIG Sd).obj ==> c10_vg A IN (AGraphs SIG Sd).obj) /\
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      P q b.
     q IN (AGraphs SIG Sd).hom A P /\ b IN (FST P).VG ==>
     c10_vm q b IN (AGraphs SIG Sd).hom (c10_vg A) P) /\
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      P R a q b.
     (AGraphs SIG Sd).comp (c10_vg A) P R a (c10_vm q b) =
     c10_vm ((AGraphs SIG Sd).comp A P R a q) ((FST a).fVG b)) /\
  (!(q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) b.
     (FST (c10_vm q b)).fVG ARB = b)
Proof
  rpt conj_tac
  >- (simp[fagt_8_6_def, c10_vg_def, fagt_8_4_def, fagt_8_1_def])
  >- (simp[fagt_8_6_def, c10_vg_def, c10_vm_def, fagt_8_4_mor_def] >>
      rpt strip_tac
      >- fs[fagt_8_4_def, fagt_8_1_def]
      >> fs[fagt_8_1_egmor_def])
  >- (simp[fagt_8_6_def, c10_vg_def, c10_vm_def, egmor_comp_def,
           agraph8_1Theory.egmor_component_equality, FUN_EQ_THM] >> rw[])
  >> simp[c10_vm_def]
QED

(* aux for 4.11-c10: the graph nodes of a pullback of AGraphs are a pullback
   of sets *)
Theorem fagt_4_11_c10_aux_10:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g'.
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') ==>
    !b c. b IN (FST B).VG /\ c IN (FST Cc).VG /\
          (FST g).fVG b = (FST f).fVG c ==>
          ?!a. a IN (FST A).VG /\ (FST f').fVG a = b /\ (FST g').fVG a = c
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  `is_category (AGraphs SIG Sd :
     (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd),
      ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) cat)` by
    simp[fagt_8_12_aux_cat] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `c10_vg A IN (AGraphs SIG Sd).obj` by
    (irule (cj 1 fagt_4_11_c10_aux_9) >> first_assum ACCEPT_TAC) >>
  `c10_vm f' b IN (AGraphs SIG Sd).hom (c10_vg A) B /\
   c10_vm g' c IN (AGraphs SIG Sd).hom (c10_vg A) Cc` by
    (conj_tac >> irule (cj 2 fagt_4_11_c10_aux_9) >> ASM_REWRITE_TAC []) >>
  first_x_assum (qspecl_then [`c10_vg A`,`c10_vm f' b`,`c10_vm g' c`] mp_tac) >>
  impl_tac
  >- ASM_REWRITE_TAC [cj 3 fagt_4_11_c10_aux_9] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `(FST x).fVG ARB` >>
      qpat_x_assum `(AGraphs SIG Sd).comp _ _ B f' x = _`
        (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fVG ARB``) >>
      qpat_x_assum `(AGraphs SIG Sd).comp _ _ Cc g' x = _`
        (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fVG ARB``) >>
      BETA_TAC >> REWRITE_TAC [cj 4 fagt_4_11_c10_aux_9] >>
      qpat_x_assum `x IN _` mp_tac >>
      simp[fagt_8_6_def, egmor_comp_def, c10_vg_def, fagt_8_4_mor_def,
           fagt_8_1_egmor_def]) >>
  rpt strip_tac >>
  `(AGraphs SIG Sd).id A IN (AGraphs SIG Sd).hom A A /\
   (AGraphs SIG Sd).comp A A B f' ((AGraphs SIG Sd).id A) = f' /\
   (AGraphs SIG Sd).comp A A Cc g' ((AGraphs SIG Sd).id A) = g'` by
    metis_tac[] >>
  `c10_vm ((AGraphs SIG Sd).id A) a IN (AGraphs SIG Sd).hom (c10_vg A) A /\
   c10_vm ((AGraphs SIG Sd).id A) a' IN (AGraphs SIG Sd).hom (c10_vg A) A` by
    (conj_tac >> irule (cj 2 fagt_4_11_c10_aux_9) >> ASM_REWRITE_TAC []) >>
  first_x_assum (qspecl_then [`c10_vm ((AGraphs SIG Sd).id A) a`,
                              `c10_vm ((AGraphs SIG Sd).id A) a'`] mp_tac) >>
  ASM_REWRITE_TAC [cj 3 fagt_4_11_c10_aux_9] >>
  disch_then (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fVG ARB``) >>
  BETA_TAC >> REWRITE_TAC [cj 4 fagt_4_11_c10_aux_9]
QED

(* aux for 4.11-c10: the nodes and data of A with one graph edge sa -> ta *)
Definition c10_eg_def:
  c10_eg (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) sa ta =
    (<| VG := (FST A).VG; EG := {ARB}; VD := (FST A).VD; ENA := EMPTY; EEA := EMPTY;
        sourceG := (\e. sa); targetG := (\e. ta);
        sourceNA := (\e. ARB); targetNA := (\e. ARB);
        sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
       : ('eea,'eg,'ena,'vd,'vg) egraph, SND A)
End

(* aux for 4.11-c10: the edge goes to b, the rest along q *)
Definition c10_em_def:
  c10_em (q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
         (b : 'eg) =
    (<| fVG := (FST q).fVG;
        fEG := (\e. if e = ARB then b else ARB);
        fENA := (\e. ARB); fEEA := (\e. ARB);
        fVD := (FST q).fVD |>
       : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor, SND q)
End

(* aux for 4.11-c10 *)
Theorem fagt_4_11_c10_aux_11:
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      sa ta.
     A IN (AGraphs SIG Sd).obj /\ sa IN (FST A).VG /\ ta IN (FST A).VG ==>
     c10_eg A sa ta IN (AGraphs SIG Sd).obj) /\
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      sa ta P q b.
     q IN (AGraphs SIG Sd).hom A P /\ b IN (FST P).EG /\
     sa IN (FST A).VG /\ ta IN (FST A).VG /\
     (FST q).fVG sa = (FST P).sourceG b /\ (FST q).fVG ta = (FST P).targetG b ==>
     c10_em q b IN (AGraphs SIG Sd).hom (c10_eg A sa ta) P) /\
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      sa ta P R a q b.
     (AGraphs SIG Sd).comp (c10_eg A sa ta) P R a (c10_em q b) =
     c10_em ((AGraphs SIG Sd).comp A P R a q) ((FST a).fEG b)) /\
  (!(q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) b.
     (FST (c10_em q b)).fEG ARB = b)
Proof
  rpt conj_tac
  >- (simp[fagt_8_6_def, c10_eg_def, fagt_8_4_def, fagt_8_1_def])
  >- (simp[fagt_8_6_def, c10_eg_def, c10_em_def, fagt_8_4_mor_def] >>
      rpt strip_tac
      >- fs[fagt_8_4_def, fagt_8_1_def]
      >> fs[fagt_8_1_egmor_def])
  >- (simp[fagt_8_6_def, c10_eg_def, c10_em_def, egmor_comp_def,
           agraph8_1Theory.egmor_component_equality, FUN_EQ_THM] >> rw[])
  >> simp[c10_em_def]
QED

(* aux for 4.11-c10: what membership in a hom-set of AGraphs gives on edges *)
Theorem fagt_4_11_c10_aux_12:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q q.
    q IN (AGraphs SIG Sd).hom P Q ==>
    (!v. v IN (FST P).VG ==> (FST q).fVG v IN (FST Q).VG) /\
    (!e. e IN (FST P).EG ==> (FST q).fEG e IN (FST Q).EG) /\
    (!e. e IN (FST P).EG ==>
         (FST P).sourceG e IN (FST P).VG /\ (FST P).targetG e IN (FST P).VG /\
         (FST q).fVG ((FST P).sourceG e) = (FST Q).sourceG ((FST q).fEG e) /\
         (FST q).fVG ((FST P).targetG e) = (FST Q).targetG ((FST q).fEG e))
Proof
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def, fagt_8_1_def,
       fagt_8_1_egmor_def]
QED

(* aux for 4.11-c10: the graph edges of a pullback of AGraphs are a pullback
   of sets *)
Theorem fagt_4_11_c10_aux_13:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g'.
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') ==>
    !b c. b IN (FST B).EG /\ c IN (FST Cc).EG /\
          (FST g).fEG b = (FST f).fEG c ==>
          ?!a. a IN (FST A).EG /\ (FST f').fEG a = b /\ (FST g').fEG a = c
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule fagt_4_11_c10_aux_10 >> strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  `is_category (AGraphs SIG Sd :
     (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd),
      ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) cat)` by
    simp[fagt_8_12_aux_cat] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  imp_res_tac fagt_4_11_c10_aux_12 >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (`?sa. sa IN (FST A).VG /\ (FST f').fVG sa = (FST B).sourceG b /\
            (FST g').fVG sa = (FST Cc).sourceG c` by
        (`?!a. a IN (FST A).VG /\ (FST f').fVG a = (FST B).sourceG b /\
               (FST g').fVG a = (FST Cc).sourceG c` suffices_by
           metis_tac[EXISTS_UNIQUE_THM] >>
         qpat_assum `!b c. _ ==> ?!a. _` irule >> metis_tac[]) >>
      `?ta. ta IN (FST A).VG /\ (FST f').fVG ta = (FST B).targetG b /\
            (FST g').fVG ta = (FST Cc).targetG c` by
        (`?!a. a IN (FST A).VG /\ (FST f').fVG a = (FST B).targetG b /\
               (FST g').fVG a = (FST Cc).targetG c` suffices_by
           metis_tac[EXISTS_UNIQUE_THM] >>
         qpat_assum `!b c. _ ==> ?!a. _` irule >> metis_tac[]) >>
      `c10_eg A sa ta IN (AGraphs SIG Sd).obj` by
        (irule (cj 1 fagt_4_11_c10_aux_11) >> ASM_REWRITE_TAC []) >>
      `c10_em f' b IN (AGraphs SIG Sd).hom (c10_eg A sa ta) B /\
       c10_em g' c IN (AGraphs SIG Sd).hom (c10_eg A sa ta) Cc` by
        (conj_tac >> irule (cj 2 fagt_4_11_c10_aux_11) >> ASM_REWRITE_TAC []) >>
      qpat_x_assum `!X h k. _ ==> ?!x. _`
        (qspecl_then [`c10_eg A sa ta`,`c10_em f' b`,`c10_em g' c`] mp_tac) >>
      impl_tac
      >- ASM_REWRITE_TAC [cj 3 fagt_4_11_c10_aux_11] >>
      disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
      qexists_tac `(FST x).fEG ARB` >>
      qpat_x_assum `(AGraphs SIG Sd).comp _ _ B f' x = _`
        (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fEG ARB``) >>
      qpat_x_assum `(AGraphs SIG Sd).comp _ _ Cc g' x = _`
        (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fEG ARB``) >>
      BETA_TAC >> REWRITE_TAC [cj 4 fagt_4_11_c10_aux_11] >>
      qpat_x_assum `x IN _` mp_tac >>
      simp[fagt_8_6_def, egmor_comp_def, c10_eg_def, fagt_8_4_mor_def,
           fagt_8_1_egmor_def]) >>
  rpt strip_tac >>
  `(FST g).fVG ((FST B).sourceG b) = (FST f).fVG ((FST Cc).sourceG c) /\
   (FST g).fVG ((FST B).targetG b) = (FST f).fVG ((FST Cc).targetG c)` by
    metis_tac[] >>
  `(FST A).sourceG a = (FST A).sourceG a'` by
    (qpat_assum `!b c. _ ==> ?!a. _`
       (qspecl_then [`(FST B).sourceG b`,`(FST Cc).sourceG c`] mp_tac) >>
     impl_tac >- (ASM_REWRITE_TAC [] >> metis_tac[]) >>
     disch_then (assume_tac o CONJUNCT2 o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
     first_x_assum irule >> metis_tac[]) >>
  `(FST A).targetG a = (FST A).targetG a'` by
    (qpat_assum `!b c. _ ==> ?!a. _`
       (qspecl_then [`(FST B).targetG b`,`(FST Cc).targetG c`] mp_tac) >>
     impl_tac >- (ASM_REWRITE_TAC [] >> metis_tac[]) >>
     disch_then (assume_tac o CONJUNCT2 o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
     first_x_assum irule >> metis_tac[]) >>
  qabbrev_tac `sa = (FST A).sourceG a` >>
  qabbrev_tac `ta = (FST A).targetG a` >>
  `sa IN (FST A).VG /\ ta IN (FST A).VG` by metis_tac[] >>
  `(AGraphs SIG Sd).id A IN (AGraphs SIG Sd).hom A A /\
   (AGraphs SIG Sd).comp A A B f' ((AGraphs SIG Sd).id A) = f' /\
   (AGraphs SIG Sd).comp A A Cc g' ((AGraphs SIG Sd).id A) = g'` by
    metis_tac[] >>
  `!v. v IN (FST A).VG ==> (FST ((AGraphs SIG Sd).id A)).fVG v = v` by
    simp[fagt_8_6_def, egmor_id_def] >>
  `c10_eg A sa ta IN (AGraphs SIG Sd).obj` by
    (irule (cj 1 fagt_4_11_c10_aux_11) >> ASM_REWRITE_TAC []) >>
  `c10_em ((AGraphs SIG Sd).id A) a IN (AGraphs SIG Sd).hom (c10_eg A sa ta) A /\
   c10_em ((AGraphs SIG Sd).id A) a' IN (AGraphs SIG Sd).hom (c10_eg A sa ta) A` by
    (conj_tac >> irule (cj 2 fagt_4_11_c10_aux_11) >> ASM_SIMP_TAC bool_ss [] >>
     simp[Abbr`sa`, Abbr`ta`]) >>
  `c10_em f' b IN (AGraphs SIG Sd).hom (c10_eg A sa ta) B /\
   c10_em g' c IN (AGraphs SIG Sd).hom (c10_eg A sa ta) Cc` by
    (conj_tac >> irule (cj 2 fagt_4_11_c10_aux_11) >> ASM_SIMP_TAC bool_ss [] >>
     simp[Abbr`sa`, Abbr`ta`] >> metis_tac[]) >>
  qpat_x_assum `!X h k. _ ==> ?!x. _`
    (qspecl_then [`c10_eg A sa ta`,`c10_em f' b`,`c10_em g' c`] mp_tac) >>
  impl_tac
  >- ASM_REWRITE_TAC [cj 3 fagt_4_11_c10_aux_11] >>
  disch_then (assume_tac o CONJUNCT2 o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  first_x_assum (qspecl_then [`c10_em ((AGraphs SIG Sd).id A) a`,
                              `c10_em ((AGraphs SIG Sd).id A) a'`] mp_tac) >>
  ASM_REWRITE_TAC [cj 3 fagt_4_11_c10_aux_11] >>
  disch_then (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fEG ARB``) >>
  BETA_TAC >> REWRITE_TAC [cj 4 fagt_4_11_c10_aux_11]
QED

(* aux for 4.11-c10: what membership in a hom-set of AGraphs gives on data
   nodes and attribute edges *)
Theorem fagt_4_11_c10_aux_14:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q q.
    q IN (AGraphs SIG Sd).hom P Q ==>
    (!x. x IN (FST P).VD <=> ?s. s IN Sd /\ x IN (SND P).carrier s) /\
    (!x. x IN (FST Q).VD <=> ?s. s IN Sd /\ x IN (SND Q).carrier s) /\
    (!s1 s2 x. s1 IN Sd /\ s2 IN Sd /\ x IN (SND P).carrier s1 /\
               x IN (SND P).carrier s2 ==> s1 = s2) /\
    (!s1 s2 x. s1 IN Sd /\ s2 IN Sd /\ x IN (SND Q).carrier s1 /\
               x IN (SND Q).carrier s2 ==> s1 = s2) /\
    (!s x. s IN Sd /\ x IN (SND P).carrier s ==>
           (FST q).fVD x = SND q s x /\ SND q s x IN (SND Q).carrier s) /\
    (!e. e IN (FST P).ENA ==>
         (FST q).fENA e IN (FST Q).ENA /\
         (FST P).sourceNA e IN (FST P).VG /\ (FST P).targetNA e IN (FST P).VD /\
         (FST q).fVG ((FST P).sourceNA e) = (FST Q).sourceNA ((FST q).fENA e) /\
         (FST q).fVD ((FST P).targetNA e) = (FST Q).targetNA ((FST q).fENA e)) /\
    (!e. e IN (FST P).EEA ==>
         (FST q).fEEA e IN (FST Q).EEA /\
         (FST P).sourceEA e IN (FST P).EG /\ (FST P).targetEA e IN (FST P).VD /\
         (FST q).fEG ((FST P).sourceEA e) = (FST Q).sourceEA ((FST q).fEEA e) /\
         (FST q).fVD ((FST P).targetEA e) = (FST Q).targetEA ((FST q).fEEA e))
Proof
  rpt gen_tac >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def, fagt_8_1_def,
       fagt_8_1_egmor_def] >> strip_tac >>
  `!s x. x IN (SND P).carrier s ==> SND q s x IN (SND Q).carrier s` by
    metis_tac[fagt_4_11_c10_aux_hom] >>
  rpt conj_tac
  >- (simp[] >> metis_tac[])
  >- (simp[] >> metis_tac[])
  >- (rpt strip_tac >> CCONTR_TAC >>
      `DISJOINT ((SND P).carrier s1) ((SND P).carrier s2)` by metis_tac[] >>
      fs[DISJOINT_DEF, EXTENSION] >> metis_tac[])
  >- (rpt strip_tac >> CCONTR_TAC >>
      `DISJOINT ((SND Q).carrier s1) ((SND Q).carrier s2)` by metis_tac[] >>
      fs[DISJOINT_DEF, EXTENSION] >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 4.11-c10: the data nodes of a pullback of AGraphs are a pullback
   of sets, when pairs of data elements can be coded *)
Theorem fagt_4_11_c10_aux_15:
  !(p : 'vd # 'vd -> 'vd) (SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g'.
    pb_inj p /\
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') ==>
    !b c. b IN (FST B).VD /\ c IN (FST Cc).VD /\
          (FST g).fVD b = (FST f).fVD c ==>
          ?!a. a IN (FST A).VD /\ (FST f').fVD a = b /\ (FST g').fVD a = c
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qspecl_then [`p`,`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
    fagt_4_11_c10_aux_8 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`f'`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`Cc`,`g'`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`B`,`D`,`g`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`Cc`,`D`,`f`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (`?s. s IN Sd /\ b IN (SND B).carrier s` by metis_tac[] >>
      `?s'. s' IN Sd /\ c IN (SND Cc).carrier s'` by metis_tac[] >>
      `SND g s b IN (SND D).carrier s /\ SND f s' c IN (SND D).carrier s' /\
       SND g s b = SND f s' c` by metis_tac[] >>
      `s' = s` by metis_tac[] >>
      `?!a. a IN (SND A).carrier s /\ SND f' s a = b /\ SND g' s a = c` by
        metis_tac[] >>
      pop_assum (strip_assume_tac o CONJUNCT1 o
                 CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
      qexists_tac `a` >> metis_tac[]) >>
  rpt strip_tac >>
  `?s1. s1 IN Sd /\ a IN (SND A).carrier s1` by metis_tac[] >>
  `?s2. s2 IN Sd /\ a' IN (SND A).carrier s2` by metis_tac[] >>
  `SND f' s1 a IN (SND B).carrier s1 /\ SND f' s2 a' IN (SND B).carrier s2 /\
   SND f' s1 a = b /\ SND f' s2 a' = b /\
   SND g' s1 a = c /\ SND g' s2 a' = c` by metis_tac[] >>
  `s2 = s1` by metis_tac[] >>
  `c IN (SND Cc).carrier s1` by metis_tac[] >>
  `SND g s1 b = SND f s1 c` by metis_tac[] >>
  `?!a. a IN (SND A).carrier s1 /\ SND f' s1 a = b /\ SND g' s1 a = c` by
    metis_tac[] >>
  pop_assum (assume_tac o CONJUNCT2 o
             CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  first_x_assum irule >> metis_tac[]
QED

(* aux for 4.11-c10: the nodes and data of A with one node attribute edge *)
Definition c10_na_def:
  c10_na (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) sa ta =
    (<| VG := (FST A).VG; EG := EMPTY; VD := (FST A).VD; ENA := {ARB}; EEA := EMPTY;
        sourceG := (\e. ARB); targetG := (\e. ARB);
        sourceNA := (\e. sa); targetNA := (\e. ta);
        sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
       : ('eea,'eg,'ena,'vd,'vg) egraph, SND A)
End

(* aux for 4.11-c10: the edge goes to b, the rest along q *)
Definition c10_nm_def:
  c10_nm (q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
         (b : 'ena) =
    (<| fVG := (FST q).fVG; fEG := (\e. ARB);
        fENA := (\e. if e = ARB then b else ARB); fEEA := (\e. ARB);
        fVD := (FST q).fVD |>
       : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor, SND q)
End

(* aux for 4.11-c10 *)
Theorem fagt_4_11_c10_aux_16:
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      sa ta.
     A IN (AGraphs SIG Sd).obj /\ sa IN (FST A).VG /\ ta IN (FST A).VD ==>
     c10_na A sa ta IN (AGraphs SIG Sd).obj) /\
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      sa ta P q b.
     q IN (AGraphs SIG Sd).hom A P /\ b IN (FST P).ENA /\
     sa IN (FST A).VG /\ ta IN (FST A).VD /\
     (FST q).fVG sa = (FST P).sourceNA b /\ (FST q).fVD ta = (FST P).targetNA b ==>
     c10_nm q b IN (AGraphs SIG Sd).hom (c10_na A sa ta) P) /\
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      sa ta P R a q b.
     (AGraphs SIG Sd).comp (c10_na A sa ta) P R a (c10_nm q b) =
     c10_nm ((AGraphs SIG Sd).comp A P R a q) ((FST a).fENA b)) /\
  (!(q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) b.
     (FST (c10_nm q b)).fENA ARB = b)
Proof
  rpt conj_tac
  >- (simp[fagt_8_6_def, c10_na_def, fagt_8_4_def, fagt_8_1_def] >>
      rpt strip_tac >> gvs[] >> metis_tac[])
  >- (simp[fagt_8_6_def, c10_na_def, c10_nm_def, fagt_8_4_mor_def] >>
      rpt strip_tac
      >- (fs[fagt_8_4_def, fagt_8_1_def] >> gvs[] >> metis_tac[])
      >> fs[fagt_8_1_egmor_def])
  >- (simp[fagt_8_6_def, c10_na_def, c10_nm_def, egmor_comp_def,
           agraph8_1Theory.egmor_component_equality, FUN_EQ_THM] >> rw[])
  >> simp[c10_nm_def]
QED

(* aux for 4.11-c10: identities of AGraphs *)
Theorem fagt_4_11_c10_aux_17:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg).
    (!v. v IN (FST A).VG ==> (FST ((AGraphs SIG Sd).id A)).fVG v = v) /\
    (!v. v IN (FST A).VD ==> (FST ((AGraphs SIG Sd).id A)).fVD v = v) /\
    (!v. v IN (FST A).EG ==> (FST ((AGraphs SIG Sd).id A)).fEG v = v)
Proof
  simp[fagt_8_6_def, egmor_id_def]
QED

(* aux for 4.11-c10: the node attribute edge of the test object under a
   morphism and a composition *)
Theorem fagt_4_11_c10_aux_19:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) sa ta P R x q.
    x IN (AGraphs SIG Sd).hom (c10_na A sa ta) P ==>
    (FST x).fENA ARB IN (FST P).ENA /\
    (FST ((AGraphs SIG Sd).comp (c10_na A sa ta) P R q x)).fENA ARB =
    (FST q).fENA ((FST x).fENA ARB)
Proof
  simp[fagt_8_6_def, egmor_comp_def, c10_na_def, fagt_8_4_mor_def,
       fagt_8_1_egmor_def]
QED

(* aux for 4.11-c10: the node attribute edges of a pullback of AGraphs are a
   pullback of sets *)
Theorem fagt_4_11_c10_aux_18:
  !(p : 'vd # 'vd -> 'vd) (SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g'.
    pb_inj p /\
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') ==>
    !b c. b IN (FST B).ENA /\ c IN (FST Cc).ENA /\
          (FST g).fENA b = (FST f).fENA c ==>
          ?!a. a IN (FST A).ENA /\ (FST f').fENA a = b /\ (FST g').fENA a = c
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule fagt_4_11_c10_aux_10 >> strip_tac >>
  qspecl_then [`p`,`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
    fagt_4_11_c10_aux_15 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  `is_category (AGraphs SIG Sd :
     (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd),
      ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) cat)` by
    simp[fagt_8_12_aux_cat] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`f'`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`Cc`,`g'`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`B`,`D`,`g`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`Cc`,`D`,`f`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `(FST B).sourceNA b IN (FST B).VG /\ (FST Cc).sourceNA c IN (FST Cc).VG /\
   (FST B).targetNA b IN (FST B).VD /\ (FST Cc).targetNA c IN (FST Cc).VD /\
   (FST g).fVG ((FST B).sourceNA b) = (FST f).fVG ((FST Cc).sourceNA c) /\
   (FST g).fVD ((FST B).targetNA b) = (FST f).fVD ((FST Cc).targetNA c)` by
    metis_tac[] >>
  qpat_x_assum `!b c. _ ==> ?!a. a IN (FST A).VG /\ _`
    (qspecl_then [`(FST B).sourceNA b`,`(FST Cc).sourceNA c`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qpat_x_assum `!b c. _ ==> ?!a. a IN (FST A).VD /\ _`
    (qspecl_then [`(FST B).targetNA b`,`(FST Cc).targetNA c`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  rename1 `ta IN (FST A).VD` >> rename1 `sa IN (FST A).VG` >>
  `c10_na A sa ta IN (AGraphs SIG Sd).obj` by
    (irule (cj 1 fagt_4_11_c10_aux_16) >> ASM_REWRITE_TAC []) >>
  `c10_nm f' b IN (AGraphs SIG Sd).hom (c10_na A sa ta) B /\
   c10_nm g' c IN (AGraphs SIG Sd).hom (c10_na A sa ta) Cc` by
    (conj_tac >> irule (cj 2 fagt_4_11_c10_aux_16) >> ASM_REWRITE_TAC []) >>
  qpat_x_assum `!X h k. _ ==> ?!x. _`
    (qspecl_then [`c10_na A sa ta`,`c10_nm f' b`,`c10_nm g' c`] mp_tac) >>
  impl_tac
  >- ASM_REWRITE_TAC [cj 3 fagt_4_11_c10_aux_16] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `(FST x).fENA ARB` >>
      qpat_x_assum `(AGraphs SIG Sd).comp _ _ B f' x = _`
        (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fENA ARB``) >>
      qpat_x_assum `(AGraphs SIG Sd).comp _ _ Cc g' x = _`
        (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fENA ARB``) >>
      BETA_TAC >> REWRITE_TAC [cj 4 fagt_4_11_c10_aux_16] >>
      drule fagt_4_11_c10_aux_19 >> SIMP_TAC bool_ss []) >>
  rpt strip_tac >>
  `(FST A).sourceNA a = sa /\ (FST A).sourceNA a' = sa /\
   (FST A).targetNA a = ta /\ (FST A).targetNA a' = ta` by
    (rpt conj_tac >> first_x_assum irule >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `(AGraphs SIG Sd).id A IN (AGraphs SIG Sd).hom A A /\
   (AGraphs SIG Sd).comp A A B f' ((AGraphs SIG Sd).id A) = f' /\
   (AGraphs SIG Sd).comp A A Cc g' ((AGraphs SIG Sd).id A) = g'` by
    metis_tac[] >>
  `c10_nm ((AGraphs SIG Sd).id A) a IN (AGraphs SIG Sd).hom (c10_na A sa ta) A /\
   c10_nm ((AGraphs SIG Sd).id A) a' IN (AGraphs SIG Sd).hom (c10_na A sa ta) A` by
    (`(FST ((AGraphs SIG Sd).id A)).fVG sa = sa /\
      (FST ((AGraphs SIG Sd).id A)).fVD ta = ta` by
       (conj_tac
        >- (irule (cj 1 fagt_4_11_c10_aux_17) >> first_assum ACCEPT_TAC) >>
        irule (cj 2 fagt_4_11_c10_aux_17) >> first_assum ACCEPT_TAC) >>
     conj_tac >> irule (cj 2 fagt_4_11_c10_aux_16) >>
     ASM_REWRITE_TAC []) >>
  qpat_x_assum `!a1 a2. _ ==> a1 = a2`
    (qspecl_then [`c10_nm ((AGraphs SIG Sd).id A) a`,
                  `c10_nm ((AGraphs SIG Sd).id A) a'`] mp_tac) >>
  ASM_REWRITE_TAC [cj 3 fagt_4_11_c10_aux_16] >>
  disch_then (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fENA ARB``) >>
  BETA_TAC >> REWRITE_TAC [cj 4 fagt_4_11_c10_aux_16]
QED

(* aux for 4.11-c10: the nodes, graph edges and data of A with one edge
   attribute edge *)
Definition c10_ea_def:
  c10_ea (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) sa ta =
    (<| VG := (FST A).VG; EG := (FST A).EG; VD := (FST A).VD;
        ENA := EMPTY; EEA := {ARB};
        sourceG := (FST A).sourceG; targetG := (FST A).targetG;
        sourceNA := (\e. ARB); targetNA := (\e. ARB);
        sourceEA := (\e. sa); targetEA := (\e. ta) |>
       : ('eea,'eg,'ena,'vd,'vg) egraph, SND A)
End

(* aux for 4.11-c10: the edge goes to b, the rest along q *)
Definition c10_am_def:
  c10_am (q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
         (b : 'eea) =
    (<| fVG := (FST q).fVG; fEG := (FST q).fEG;
        fENA := (\e. ARB); fEEA := (\e. if e = ARB then b else ARB);
        fVD := (FST q).fVD |>
       : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor, SND q)
End

(* aux for 4.11-c10 *)
Theorem fagt_4_11_c10_aux_20:
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      sa ta.
     A IN (AGraphs SIG Sd).obj /\ sa IN (FST A).EG /\ ta IN (FST A).VD ==>
     c10_ea A sa ta IN (AGraphs SIG Sd).obj) /\
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      sa ta P q b.
     q IN (AGraphs SIG Sd).hom A P /\ b IN (FST P).EEA /\
     sa IN (FST A).EG /\ ta IN (FST A).VD /\
     (FST q).fEG sa = (FST P).sourceEA b /\ (FST q).fVD ta = (FST P).targetEA b ==>
     c10_am q b IN (AGraphs SIG Sd).hom (c10_ea A sa ta) P) /\
  (!(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
      sa ta P R a q b.
     (AGraphs SIG Sd).comp (c10_ea A sa ta) P R a (c10_am q b) =
     c10_am ((AGraphs SIG Sd).comp A P R a q) ((FST a).fEEA b)) /\
  (!(q : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) b.
     (FST (c10_am q b)).fEEA ARB = b)
Proof
  rpt conj_tac
  >- (simp[fagt_8_6_def, c10_ea_def, fagt_8_4_def, fagt_8_1_def] >>
      rpt strip_tac >> gvs[] >> metis_tac[])
  >- (simp[fagt_8_6_def, c10_ea_def, c10_am_def, fagt_8_4_mor_def] >>
      rpt strip_tac
      >- (fs[fagt_8_4_def, fagt_8_1_def] >> gvs[] >> metis_tac[])
      >> fs[fagt_8_1_egmor_def])
  >- (simp[fagt_8_6_def, c10_ea_def, c10_am_def, egmor_comp_def,
           agraph8_1Theory.egmor_component_equality, FUN_EQ_THM] >> rw[])
  >> simp[c10_am_def]
QED

(* aux for 4.11-c10: the edge attribute edge of the test object under a
   morphism and a composition *)
Theorem fagt_4_11_c10_aux_21:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) sa ta P R x q.
    x IN (AGraphs SIG Sd).hom (c10_ea A sa ta) P ==>
    (FST x).fEEA ARB IN (FST P).EEA /\
    (FST ((AGraphs SIG Sd).comp (c10_ea A sa ta) P R q x)).fEEA ARB =
    (FST q).fEEA ((FST x).fEEA ARB)
Proof
  simp[fagt_8_6_def, egmor_comp_def, c10_ea_def, fagt_8_4_mor_def,
       fagt_8_1_egmor_def]
QED

(* aux for 4.11-c10: the edge attribute edges of a pullback of AGraphs are a
   pullback of sets *)
Theorem fagt_4_11_c10_aux_22:
  !(p : 'vd # 'vd -> 'vd) (SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g'.
    pb_inj p /\
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') ==>
    !b c. b IN (FST B).EEA /\ c IN (FST Cc).EEA /\
          (FST g).fEEA b = (FST f).fEEA c ==>
          ?!a. a IN (FST A).EEA /\ (FST f').fEEA a = b /\ (FST g').fEEA a = c
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule fagt_4_11_c10_aux_13 >> strip_tac >>
  qspecl_then [`p`,`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
    fagt_4_11_c10_aux_15 >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  `is_category (AGraphs SIG Sd :
     (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd),
      ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) cat)` by
    simp[fagt_8_12_aux_cat] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`f'`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`Cc`,`g'`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`B`,`D`,`g`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`Cc`,`D`,`f`] mp_tac fagt_4_11_c10_aux_14 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `(FST B).sourceEA b IN (FST B).EG /\ (FST Cc).sourceEA c IN (FST Cc).EG /\
   (FST B).targetEA b IN (FST B).VD /\ (FST Cc).targetEA c IN (FST Cc).VD /\
   (FST g).fEG ((FST B).sourceEA b) = (FST f).fEG ((FST Cc).sourceEA c) /\
   (FST g).fVD ((FST B).targetEA b) = (FST f).fVD ((FST Cc).targetEA c)` by
    metis_tac[] >>
  qpat_x_assum `!b c. _ ==> ?!a. a IN (FST A).EG /\ _`
    (qspecl_then [`(FST B).sourceEA b`,`(FST Cc).sourceEA c`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qpat_x_assum `!b c. _ ==> ?!a. a IN (FST A).VD /\ _`
    (qspecl_then [`(FST B).targetEA b`,`(FST Cc).targetEA c`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  rename1 `ta IN (FST A).VD` >> rename1 `sa IN (FST A).EG` >>
  `c10_ea A sa ta IN (AGraphs SIG Sd).obj` by
    (irule (cj 1 fagt_4_11_c10_aux_20) >> ASM_REWRITE_TAC []) >>
  `c10_am f' b IN (AGraphs SIG Sd).hom (c10_ea A sa ta) B /\
   c10_am g' c IN (AGraphs SIG Sd).hom (c10_ea A sa ta) Cc` by
    (conj_tac >> irule (cj 2 fagt_4_11_c10_aux_20) >> ASM_REWRITE_TAC []) >>
  qpat_x_assum `!X h k. _ ==> ?!x. _`
    (qspecl_then [`c10_ea A sa ta`,`c10_am f' b`,`c10_am g' c`] mp_tac) >>
  impl_tac
  >- ASM_REWRITE_TAC [cj 3 fagt_4_11_c10_aux_20] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `(FST x).fEEA ARB` >>
      qpat_x_assum `(AGraphs SIG Sd).comp _ _ B f' x = _`
        (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fEEA ARB``) >>
      qpat_x_assum `(AGraphs SIG Sd).comp _ _ Cc g' x = _`
        (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fEEA ARB``) >>
      BETA_TAC >> REWRITE_TAC [cj 4 fagt_4_11_c10_aux_20] >>
      drule fagt_4_11_c10_aux_21 >> SIMP_TAC bool_ss []) >>
  rpt strip_tac >>
  `(FST A).sourceEA a = sa /\ (FST A).sourceEA a' = sa /\
   (FST A).targetEA a = ta /\ (FST A).targetEA a' = ta` by
    (rpt conj_tac >> first_x_assum irule >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `(AGraphs SIG Sd).id A IN (AGraphs SIG Sd).hom A A /\
   (AGraphs SIG Sd).comp A A B f' ((AGraphs SIG Sd).id A) = f' /\
   (AGraphs SIG Sd).comp A A Cc g' ((AGraphs SIG Sd).id A) = g'` by
    metis_tac[] >>
  `c10_am ((AGraphs SIG Sd).id A) a IN (AGraphs SIG Sd).hom (c10_ea A sa ta) A /\
   c10_am ((AGraphs SIG Sd).id A) a' IN (AGraphs SIG Sd).hom (c10_ea A sa ta) A` by
    (`(FST ((AGraphs SIG Sd).id A)).fEG sa = sa /\
      (FST ((AGraphs SIG Sd).id A)).fVD ta = ta` by
       (conj_tac
        >- (irule (cj 3 fagt_4_11_c10_aux_17) >> first_assum ACCEPT_TAC) >>
        irule (cj 2 fagt_4_11_c10_aux_17) >> first_assum ACCEPT_TAC) >>
     conj_tac >> irule (cj 2 fagt_4_11_c10_aux_20) >>
     ASM_REWRITE_TAC []) >>
  qpat_x_assum `!a1 a2. _ ==> a1 = a2`
    (qspecl_then [`c10_am ((AGraphs SIG Sd).id A) a`,
                  `c10_am ((AGraphs SIG Sd).id A) a'`] mp_tac) >>
  ASM_REWRITE_TAC [cj 3 fagt_4_11_c10_aux_20] >>
  disch_then (mp_tac o AP_TERM ``\(m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)). (FST m).fEEA ARB``) >>
  BETA_TAC >> REWRITE_TAC [cj 4 fagt_4_11_c10_aux_20]
QED
