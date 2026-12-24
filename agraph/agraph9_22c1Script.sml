Theory agraph9_22c1

Ancestors agraph4_11c8 agraph9_21c4 agraph9_21c3 agraph9_21c2 agraph9_21c1 agraph9_22u1 agraph9_17u1 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 catA_3 catA_1 algB_11c1 algB_16 algB_15 algB_14 algB_9 algB_8 algB_7 algB_1 pred_set list rich_list

(* aux for 9.22-c1: terms are equivalent when the data part h of a morphism evaluates them equally *)
Definition c922_equiv_def:
  c922_equiv h s t1 t2 <=> h s t1 = h s t2
End

(* aux for 9.22-c1: the relation is an equivalence on each sort *)
Theorem c922_equiv_equiv:
  !h s. (!t. c922_equiv h s t t) /\
        (!t1 t2. c922_equiv h s t1 t2 ==> c922_equiv h s t2 t1) /\
        (!t1 t2 t3. c922_equiv h s t1 t2 /\ c922_equiv h s t2 t3 ==> c922_equiv h s t1 t3)
Proof
  rw[c922_equiv_def]
QED

(* aux for 9.22-c1: a morphism factors as m o e with e epi and m mono (via 9.21-c1) *)
Theorem fagt_9_22_c1_aux_fact:
  !SIG Sd zc TG A tA C tC f.
    INJ zc SIG.sorts UNIV /\ ((A, tA), (f, (C, tC))) IN (AGraphs_ATG SIG Sd zc TG).hom (A, tA) (C, tC) ==>
    ?KT e m.
      KT IN (AGraphs_ATG SIG Sd zc TG).obj /\
      e IN (AGraphs_ATG SIG Sd zc TG).hom (A, tA) KT /\
      m IN (AGraphs_ATG SIG Sd zc TG).hom KT (C, tC) /\
      epi (AGraphs_ATG SIG Sd zc TG) (A, tA) KT e /\
      mono (AGraphs_ATG SIG Sd zc TG) KT (C, tC) m /\
      (AGraphs_ATG SIG Sd zc TG).comp (A, tA) KT (C, tC) m e =
        ((A, tA), (f, (C, tC)))
Proof
  rpt strip_tac >>
  drule_all (CONJUNCT1 fagt_9_21_c1) >> strip_tac >>
  qexistsl_tac [`KT`, `e`, `m`] >> simp[] >>
  metis_tac[fagt_9_21_c1]
QED

(* aux for 9.22-c1: two E-graph morphisms are jointly surjective on graph nodes and on all edges *)
Definition c922_jsurj_def:
  c922_jsurj G1 G2 G h1 h2 <=>
    (!v. v IN G.VG ==> (?a. a IN G1.VG /\ h1.fVG a = v) \/
                       (?a. a IN G2.VG /\ h2.fVG a = v)) /\
    (!x. x IN G.EG ==> (?a. a IN G1.EG /\ h1.fEG a = x) \/
                       (?a. a IN G2.EG /\ h2.fEG a = x)) /\
    (!x. x IN G.ENA ==> (?a. a IN G1.ENA /\ h1.fENA a = x) \/
                        (?a. a IN G2.ENA /\ h2.fENA a = x)) /\
    (!x. x IN G.EEA ==> (?a. a IN G1.EEA /\ h1.fEEA a = x) \/
                        (?a. a IN G2.EEA /\ h2.fEEA a = x))
End

(* aux for 9.22-c1: m o (e o i) = m_i when m o e = f and f o i = m_i *)
Theorem fagt_9_22_c1_aux_tri:
  !(C : ('o,'m) cat) A Sm Kk Cc i e m.
    is_category C /\ A IN C.obj /\ Sm IN C.obj /\ Kk IN C.obj /\ Cc IN C.obj /\
    i IN C.hom A Sm /\ e IN C.hom Sm Kk /\ m IN C.hom Kk Cc ==>
    C.comp A Kk Cc m (C.comp A Sm Kk e i) = C.comp A Sm Cc (C.comp Sm Kk Cc m e) i
Proof
  rpt strip_tac >> irule EQ_SYM >> irule fagt_9_21_c2_aux_assoc >> simp[]
QED

(* aux for 9.22-c1: an epi after coproduct injections gives a jointly epimorphic pair *)
Theorem fagt_9_22_c1_aux_jepi:
  !(C : ('o,'m) cat) A1 A2 Sm Kk i1 i2 e.
    is_category C /\ is_coproduct C (A1,A2,Sm) (i1,i2) /\ epi C Sm Kk e ==>
    jointly_epi C A1 A2 Kk (C.comp A1 Sm Kk e i1) (C.comp A2 Sm Kk e i2)
Proof
  rpt strip_tac >> fs[fagt_A_26_def, fagt_A_12_epi_def] >>
  simp[fagt_A_16_def] >> rpt conj_tac
  >- (irule fagt_9_21_c2_aux_cc >> simp[])
  >- (irule fagt_9_21_c2_aux_cc >> simp[]) >>
  rpt strip_tac >>
  `C.comp Sm Kk Cc g e IN C.hom Sm Cc /\ C.comp Sm Kk Cc h e IN C.hom Sm Cc` by
    (conj_tac >> irule fagt_9_21_c2_aux_cc >> simp[]) >>
  `C.comp A1 Kk Cc g (C.comp A1 Sm Kk e i1) = C.comp A1 Sm Cc (C.comp Sm Kk Cc g e) i1 /\
   C.comp A1 Kk Cc h (C.comp A1 Sm Kk e i1) = C.comp A1 Sm Cc (C.comp Sm Kk Cc h e) i1 /\
   C.comp A2 Kk Cc g (C.comp A2 Sm Kk e i2) = C.comp A2 Sm Cc (C.comp Sm Kk Cc g e) i2 /\
   C.comp A2 Kk Cc h (C.comp A2 Sm Kk e i2) = C.comp A2 Sm Cc (C.comp Sm Kk Cc h e) i2` by
    (rpt conj_tac >> irule fagt_9_22_c1_aux_tri >> simp[]) >>
  `C.comp Sm Kk Cc g e = C.comp Sm Kk Cc h e` suffices_by metis_tac[] >>
  qpat_x_assum `!X f g. _ ==> ?!h. _` (qspecl_then [`Cc`,
     `C.comp A1 Sm Cc (C.comp Sm Kk Cc g e) i1`,
     `C.comp A2 Sm Cc (C.comp Sm Kk Cc g e) i2`] mp_tac) >>
  impl_tac
  >- (simp[] >> conj_tac >> irule fagt_9_21_c2_aux_cc >> simp[]) >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  qpat_x_assum `!a b. _ /\ _ ==> a = b` irule >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]
QED

(* aux for 9.22-c1: a surjection after a jointly surjective pair is jointly surjective *)
Theorem fagt_9_22_c1_aux_jsurj:
  !SIG Sd A1 A2 Sm Kk j1 j2 e0.
    surj_amor Sm Kk e0 /\
    is_egmor (FST A1) (FST Sm) (FST j1) /\ is_egmor (FST A2) (FST Sm) (FST j2) /\
    c922_jsurj (FST A1) (FST A2) (FST Sm) (FST j1) (FST j2) ==>
    c922_jsurj (FST A1) (FST A2) (FST Kk)
      (FST ((AGraphs SIG Sd).comp A1 Sm Kk e0 j1))
      (FST ((AGraphs SIG Sd).comp A2 Sm Kk e0 j2))
Proof
  rpt gen_tac >>
  simp[surj_amor_def, c922_jsurj_def, SURJ_DEF, fagt_8_6_def, egmor_comp_def] >>
  strip_tac >> rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 9.22-c1: first isomorphism theorem, the data of K is T modulo the kernel of the data part of m o e *)
Theorem fagt_9_22_c1_aux_data:
  !SIG Sd (TA : ('t,'o,'s) alg) Sm Kk Cc iS e0 m0.
    is_hom SIG TA (SND Sm) iS /\
    (!s. SURJ (iS s) (TA.carrier s) ((SND Sm).carrier s)) /\
    e0 IN (AGraphs SIG Sd).hom Sm Kk /\ surj_amor Sm Kk e0 /\
    m0 IN (AGraphs SIG Sd).hom Kk Cc /\ inj_amor Kk Cc m0 ==>
    ?q. is_hom SIG TA (SND Kk) q /\
        (!s. SURJ (q s) (TA.carrier s) ((SND Kk).carrier s)) /\
        (!s t t'. t IN TA.carrier s /\ t' IN TA.carrier s ==>
           (q s t = q s t' <=>
            c922_equiv (\s t. SND ((AGraphs SIG Sd).comp Sm Kk Cc m0 e0) s (iS s t))
              s t t'))
Proof
  rpt strip_tac >>
  `is_hom SIG (SND Sm) (SND Kk) (SND e0) /\ is_hom SIG (SND Kk) (SND Cc) (SND m0)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  qexists_tac `\s x. if x IN TA.carrier s then SND e0 s (iS s x) else ARB` >>
  rpt conj_tac
  >- (fs[fagt_B_8_def] >> rpt strip_tac >> simp[] >>
      `TA.opfn op args IN TA.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
      simp[] >>
      `iS s (TA.opfn op args) =
         (SND Sm).opfn op (GENLIST (\i. iS (EL i w) (EL i args)) (LENGTH w))` by
        metis_tac[] >>
      `SND e0 s ((SND Sm).opfn op (GENLIST (\i. iS (EL i w) (EL i args)) (LENGTH w))) =
       (SND Kk).opfn op (GENLIST (\i. SND e0 (EL i w)
          (EL i (GENLIST (\i. iS (EL i w) (EL i args)) (LENGTH w)))) (LENGTH w))` by
        (qpat_x_assum `!w s op args. _ ==> SND e0 s _ = _` irule >>
         simp[EL_GENLIST]) >>
      simp[] >> AP_TERM_TAC >> simp[LIST_EQ_REWRITE, EL_GENLIST])
  >- (fs[surj_amor_def, SURJ_DEF] >> rpt strip_tac >> simp[] >> metis_tac[])
  >- (rpt strip_tac >> simp[c922_equiv_def, fagt_8_6_def] >>
      `iS s t IN (SND Sm).carrier s /\ iS s t' IN (SND Sm).carrier s` by
        fs[SURJ_DEF] >>
      simp[] >>
      `SND e0 s (iS s t) IN (SND Kk).carrier s /\
       SND e0 s (iS s t') IN (SND Kk).carrier s` by fs[fagt_B_8_def] >>
      fs[inj_amor_def, INJ_DEF] >> metis_tac[])
QED

(* aux for 9.22-c1: the assignment of the variables X1 + X2 given by the data parts of m1 and m2 *)
Definition c922_asg_def:
  c922_asg iX1 iX2 (h1 : 's -> 'a -> 'b) (h2 : 's -> 'a -> 'b) =
    \s x. case x of INL a => h1 s (iX1 s (TVar s a))
                  | INR b => h2 s (iX2 s (TVar s b))
End

(* aux for 9.22-c1: AG1 + AG2 as in 9.17-u1, a coproduct whose injections are jointly surjective on graph nodes and all edges and whose data part is generated by the terms over X1 + X2 *)
Definition c922_coprod_def:
  c922_coprod SIG Sd zc TG X1 X2 iX1 iX2 A1 A2 Sm i1 i2 <=>
    is_coproduct (AGraphs_ATG SIG Sd zc TG) (A1,A2,Sm) (i1,i2) /\
    c922_jsurj (FST (FST A1)) (FST (FST A2)) (FST (FST Sm))
      (FST (FST (SND i1))) (FST (FST (SND i2))) /\
    ?q0. is_hom SIG (term_alg SIG (varsum X1 X2)) (SND (FST Sm)) q0 /\
         (!s. SURJ (q0 s) ((term_alg SIG (varsum X1 X2)).carrier s)
                ((SND (FST Sm)).carrier s)) /\
         (!s x. s IN SIG.sorts /\ x IN varsum X1 X2 s ==>
                q0 s (TVar s x) =
                c922_asg iX1 iX2 (SND (FST (SND i1))) (SND (FST (SND i2))) s x)
End

(* aux for 9.22-c1: the parts of a morphism of AGraphs_ATG *)
Theorem fagt_9_22_c1_aux_hom:
  !SIG Sd zc TG P Q M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
    FST M = P /\ SND (SND M) = Q /\
    P IN (AGraphs_ATG SIG Sd zc TG).obj /\ Q IN (AGraphs_ATG SIG Sd zc TG).obj /\
    FST (SND M) IN (AGraphs SIG Sd).hom (FST P) (FST Q) /\
    SND Q IN (AGraphs SIG Sd).hom (FST Q) (TG, final_alg_on zc SIG)
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> simp[]
QED

(* aux for 9.22-c1: the data part of a composite in AGraphs_ATG, pointwise *)
Theorem fagt_9_22_c1_aux_pt:
  !SIG Sd zc TG A Sm Cc f i mm.
    (AGraphs_ATG SIG Sd zc TG).comp A Sm Cc f i = mm ==>
    FST (SND mm) = (AGraphs SIG Sd).comp (FST A) (FST Sm) (FST Cc) (FST (SND f)) (FST (SND i)) /\
    !s x. x IN (SND (FST A)).carrier s ==>
          SND (FST (SND mm)) s x = SND (FST (SND f)) s (SND (FST (SND i)) s x)
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> simp[fagt_8_6_def]
QED

(* aux for 9.22-c1: the kernel of the data part of [m1,m2] on terms is that of the term evaluation in D3 *)
Theorem fagt_9_22_c1_aux_ker:
  !SIG (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) (D1 : ('a,'o,'s) alg) D2 DS D3
     iX1 iX2 q0 j1 j2 g h1 h2.
    wf_sig SIG /\
    is_hom SIG (term_alg SIG X1) D1 iX1 /\ is_hom SIG (term_alg SIG X2) D2 iX2 /\
    is_hom SIG (term_alg SIG (varsum X1 X2)) DS q0 /\ is_hom SIG DS D3 g /\
    is_hom SIG D1 D3 h1 /\ is_hom SIG D2 D3 h2 /\
    (!s x. s IN SIG.sorts /\ x IN varsum X1 X2 s ==>
           q0 s (TVar s x) = c922_asg iX1 iX2 j1 j2 s x) /\
    (!s x. x IN D1.carrier s ==> h1 s x = g s (j1 s x)) /\
    (!s x. x IN D2.carrier s ==> h2 s x = g s (j2 s x)) ==>
    !s t. t IN (term_alg SIG (varsum X1 X2)).carrier s ==>
          g s (q0 s t) =
          b16_bar SIG (varsum X1 X2) D3 (c922_asg iX1 iX2 h1 h2) s t
Proof
  rpt strip_tac >>
  qabbrev_tac `TT = term_alg SIG (varsum X1 X2)` >>
  qabbrev_tac `gq = \s x. if x IN TT.carrier s then g s (q0 s x) else ARB` >>
  `is_hom SIG TT D3 gq` by
    (simp[Abbr `gq`] >> irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  `gq = b16_bar SIG (varsum X1 X2) D3 (c922_asg iX1 iX2 h1 h2)` by
    (irule fagt_B_16_aux_uniq >> simp[] >>
     rpt gen_tac >> strip_tac >>
     Cases_on `s' IN SIG.sorts`
     >- (`TVar s' x IN TT.carrier s'` by
           simp[Abbr `TT`, fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def] >>
         simp[Abbr `gq`] >>
         qpat_x_assum `x IN varsum _ _ _` mp_tac >>
         simp[varsum_def] >> strip_tac >> gvs[c922_asg_def]
         >- (`iX1 s' (TVar s' x') IN D1.carrier s'` suffices_by metis_tac[] >>
             `TVar s' x' IN (term_alg SIG X1).carrier s'` by
               simp[fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def] >>
             fs[fagt_B_8_def])
         >- (`iX2 s' (TVar s' x') IN D2.carrier s'` suffices_by metis_tac[] >>
             `TVar s' x' IN (term_alg SIG X2).carrier s'` by
               simp[fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def] >>
             fs[fagt_B_8_def])) >>
     `TVar s' x NOTIN TT.carrier s'` by
       simp[Abbr `TT`, fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def] >>
     simp[Abbr `gq`] >>
     `D1.carrier s' = {} /\ D2.carrier s' = {} /\
      (term_alg SIG X1).carrier s' = {} /\ (term_alg SIG X2).carrier s' = {}` by
       fs[fagt_B_8_def, fagt_B_7_def] >>
     Cases_on `x` >> simp[c922_asg_def] >>
     fs[fagt_B_8_def] >> metis_tac[NOT_IN_EMPTY]) >>
  pop_assum (SUBST1_TAC o SYM) >> simp[Abbr `gq`]
QED

(* aux for 9.22-c1: the data part of a morphism of AGraphs_ATG is a homomorphism *)
Theorem fagt_9_22_c1_aux_dhom:
  !SIG Sd zc TG P Q M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
    is_hom SIG (SND (FST P)) (SND (FST Q)) (SND (FST (SND M))) /\
    is_egmor (FST (FST P)) (FST (FST Q)) (FST (FST (SND M))) /\
    (TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> fs[fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 9.22-c1: the shape of a morphism of AGraphs_ATG *)
Theorem fagt_9_22_c1_aux_shape:
  !SIG Sd zc TG P Q M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
    ?S0 tS f0 C0 tC. M = ((S0,tS),(f0,(C0,tC))) /\ P = (S0,tS) /\ Q = (C0,tC)
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> metis_tac[pairTheory.PAIR]
QED

(* aux for 9.22-c1: a subobject of a slice coproduct that contains both injections is the whole object *)
Theorem fagt_9_22_c1_aux_sub:
  !(C : ('o,'m) cat) X P1 t1 P2 t2 S0 tS j1 j2 B inc k1 k2.
    is_category C /\ X IN C.obj /\
    is_coproduct (slice_cat C X) ((P1,t1),(P2,t2),(S0,tS))
      (((P1,t1),(j1,(S0,tS))),((P2,t2),(j2,(S0,tS)))) /\
    B IN C.obj /\ inc IN C.hom B S0 /\ k1 IN C.hom P1 B /\ k2 IN C.hom P2 B /\
    C.comp P1 B S0 inc k1 = j1 /\ C.comp P2 B S0 inc k2 = j2 ==>
    ?h. h IN C.hom S0 B /\ C.comp S0 B S0 inc h = C.id S0
Proof
  rpt strip_tac >>
  qpat_x_assum `is_coproduct _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_26_def]) >>
  `P1 IN C.obj /\ P2 IN C.obj /\ S0 IN C.obj /\ t1 IN C.hom P1 X /\ t2 IN C.hom P2 X /\
   tS IN C.hom S0 X /\ j1 IN C.hom P1 S0 /\ j2 IN C.hom P2 S0 /\
   C.comp P1 S0 X tS j1 = t1 /\ C.comp P2 S0 X tS j2 = t2` by
    (qpat_x_assum `_ IN (slice_cat C X).hom (P1,t1) _` mp_tac >>
     qpat_x_assum `_ IN (slice_cat C X).hom (P2,t2) _` mp_tac >>
     simp[fagt_A_5_def]) >>
  qabbrev_tac `tB = C.comp B S0 X tS inc` >>
  `tB IN C.hom B X` by (qunabbrev_tac `tB` >> irule fagt_9_21_c2_aux_cc >> simp[]) >>
  `C.comp P1 B X tB k1 = t1 /\ C.comp P2 B X tB k2 = t2` by
    (qunabbrev_tac `tB` >> conj_tac
     >- (qspecl_then [`C`,`P1`,`B`,`S0`,`X`,`k1`,`inc`,`tS`] mp_tac fagt_9_21_c2_aux_assoc >>
         simp[])
     >- (qspecl_then [`C`,`P2`,`B`,`S0`,`X`,`k2`,`inc`,`tS`] mp_tac fagt_9_21_c2_aux_assoc >>
         simp[])) >>
  qpat_assum `!X' f g. _` (qspecl_then [`(B,tB)`,`((P1,t1),(k1,(B,tB)))`,
                                        `((P2,t2),(k2,(B,tB)))`] mp_tac) >>
  impl_tac >- simp[fagt_A_5_def] >>
  disch_then (strip_assume_tac o CONJUNCT1 o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  `?h0. h0 IN C.hom S0 B /\ C.comp S0 B X tB h0 = tS /\
        C.comp P1 S0 B h0 j1 = k1 /\ C.comp P2 S0 B h0 j2 = k2` by
    (rpt (qpat_x_assum `(slice_cat C X).comp _ _ _ h _ = _` mp_tac) >>
     qpat_x_assum `h IN _` mp_tac >> simp[fagt_A_5_def] >> rpt strip_tac >>
     gvs[] >> metis_tac[]) >>
  qexists_tac `h0` >> conj_tac >- first_assum ACCEPT_TAC >>
  `C.comp S0 B S0 inc h0 IN C.hom S0 S0` by (irule fagt_9_21_c2_aux_cc >> simp[]) >>
  `C.comp S0 S0 X tS (C.comp S0 B S0 inc h0) = tS` by
    (qspecl_then [`C`,`S0`,`B`,`S0`,`X`,`h0`,`inc`,`tS`] mp_tac fagt_9_21_c2_aux_assoc >>
     simp[]) >>
  `C.comp P1 S0 S0 (C.comp S0 B S0 inc h0) j1 = j1 /\
   C.comp P2 S0 S0 (C.comp S0 B S0 inc h0) j2 = j2` by
    (conj_tac
     >- (qspecl_then [`C`,`P1`,`S0`,`B`,`S0`,`j1`,`h0`,`inc`] mp_tac fagt_9_21_c2_aux_assoc >>
         simp[])
     >- (qspecl_then [`C`,`P2`,`S0`,`B`,`S0`,`j2`,`h0`,`inc`] mp_tac fagt_9_21_c2_aux_assoc >>
         simp[])) >>
  `C.id S0 IN C.hom S0 S0 /\ C.comp S0 S0 X tS (C.id S0) = tS /\
   C.comp P1 S0 S0 (C.id S0) j1 = j1 /\ C.comp P2 S0 S0 (C.id S0) j2 = j2` by
    (qpat_x_assum `is_category C` mp_tac >> simp[fagt_A_1_def]) >>
  qpat_x_assum `!X' f g. _` (qspecl_then [`(S0,tS)`,`((P1,t1),(j1,(S0,tS)))`,
                                          `((P2,t2),(j2,(S0,tS)))`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (strip_assume_tac o CONJUNCT2 o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  `((S0,tS),(C.comp S0 B S0 inc h0,(S0,tS))) = ((S0,tS),(C.id S0,(S0,tS)))` suffices_by
    simp[] >>
  first_x_assum irule >> simp[fagt_A_5_def]
QED

(* aux for 9.22-c1: the image subalgebra of a homomorphism between algebras of different carrier types *)
Definition c922_img_def:
  c922_img SIG (DA : ('t,'o,'s) alg) (DC : ('a,'o,'s) alg) (h : 's -> 't -> 'a) =
    <| carrier := (\s. IMAGE (h s) (DA.carrier s)) ;
       opfn := (\op args.
         if ?w s. op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
                  (!i. i < LENGTH w ==>
                       EL i args IN IMAGE (h (EL i w)) (DA.carrier (EL i w)))
         then DC.opfn op args else ARB) |>
End

(* aux for 9.22-c1: arguments in the image lift *)
Theorem fagt_9_22_c1_aux_ilift:
  !(h : 's -> 't -> 'a) (DA : ('t,'o,'s) alg) w args.
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN IMAGE (h (EL i w)) (DA.carrier (EL i w))) ==>
    ?as. LENGTH as = LENGTH w /\
         (!i. i < LENGTH w ==> EL i as IN DA.carrier (EL i w)) /\
         args = GENLIST (\i. h (EL i w) (EL i as)) (LENGTH w)
Proof
  rw[IN_IMAGE] >>
  qexists_tac `GENLIST (\i. @a. EL i args = h (EL i w) a /\
                                a IN DA.carrier (EL i w)) (LENGTH w)` >>
  simp[EL_GENLIST, LIST_EQ_REWRITE] >> rpt strip_tac >>
  SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for 9.22-c1: the image subalgebra is an algebra *)
Theorem fagt_9_22_c1_aux_ialg:
  !SIG (DA : ('t,'o,'s) alg) (DC : ('a,'o,'s) alg) h.
    is_hom SIG DA DC h ==> is_alg SIG (c922_img SIG DA DC h)
Proof
  rpt strip_tac >> simp[fagt_B_7_def, c922_img_def] >> rpt conj_tac
  >- (fs[fagt_B_8_def, fagt_B_7_def])
  >- (rpt strip_tac >>
      `?as. LENGTH as = LENGTH w /\
            (!i. i < LENGTH w ==> EL i as IN DA.carrier (EL i w)) /\
            args = GENLIST (\i. h (EL i w) (EL i as)) (LENGTH w)` by
        (irule fagt_9_22_c1_aux_ilift >> simp[IN_IMAGE]) >>
      `DA.opfn op as IN DA.carrier s` by
        (fs[fagt_B_8_def, fagt_B_7_def] >> metis_tac[]) >>
      `h s (DA.opfn op as) = DC.opfn op args` by
        (fs[fagt_B_8_def] >> metis_tac[]) >>
      IF_CASES_TAC >- metis_tac[IN_IMAGE] >> metis_tac[])
  >- (rpt strip_tac >> IF_CASES_TAC >> simp[] >> metis_tac[])
QED

(* aux for 9.22-c1: the inclusion of the image subalgebra is a homomorphism *)
Theorem fagt_9_22_c1_aux_imhom:
  !SIG (DA : ('t,'o,'s) alg) (DC : ('a,'o,'s) alg) h.
    is_hom SIG DA DC h ==>
    is_hom SIG (c922_img SIG DA DC h) DC
      (\s x. if x IN (c922_img SIG DA DC h).carrier s then x else ARB)
Proof
  rpt strip_tac >> drule fagt_9_22_c1_aux_ialg >> strip_tac >>
  simp[fagt_B_8_def] >> rpt conj_tac
  >- fs[fagt_B_8_def]
  >- (simp[c922_img_def] >> fs[fagt_B_8_def] >> metis_tac[])
  >- (rpt strip_tac >>
      `(c922_img SIG DA DC h).opfn op args IN (c922_img SIG DA DC h).carrier s` by
        (fs[fagt_B_7_def] >> metis_tac[]) >>
      simp[] >>
      `GENLIST (\i. if EL i args IN (c922_img SIG DA DC h).carrier (EL i w)
                    then EL i args else ARB) (LENGTH w) = args` by
        simp[LIST_EQ_REWRITE, EL_GENLIST] >>
      simp[] >> simp[c922_img_def] >> rw[] >> fs[c922_img_def] >> metis_tac[])
QED

(* aux for 9.22-c1: a homomorphism with values in the image subalgebra corestricts to it *)
Theorem fagt_9_22_c1_aux_icor:
  !SIG (DA : ('t,'o,'s) alg) (DC : ('a,'o,'s) alg) h (D1 : ('b,'o,'s) alg) j.
    is_hom SIG DA DC h /\ is_hom SIG D1 DC j /\
    (!s x. x IN D1.carrier s ==> j s x IN IMAGE (h s) (DA.carrier s)) ==>
    is_hom SIG D1 (c922_img SIG DA DC h) j
Proof
  rpt strip_tac >>
  `is_alg SIG (c922_img SIG DA DC h)` by metis_tac[fagt_9_22_c1_aux_ialg] >>
  fs[fagt_B_8_def] >> simp[c922_img_def] >> rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `if P then _ else _` >>
  `P` by (simp[Abbr`P`] >> qexistsl_tac [`w`,`s`] >> simp[EL_GENLIST]) >>
  simp[]
QED

(* aux for 9.22-c1: the variables of declared sorts only *)
Definition c922_rv_def:
  c922_rv SIG (X : 's -> 'x set) = \s. if s IN SIG.sorts then X s else {}
End

(* aux for 9.22-c1: variables outside the sorts do not occur in terms *)
Theorem fagt_9_22_c1_aux_rv:
  !SIG (X : 's -> 'x set) t.
    wf_term SIG (c922_rv SIG X) t <=> wf_term SIG X t
Proof
  ntac 2 gen_tac >> Induct_on `t` >> rw[wf_term_def]
  >- (simp[c922_rv_def] >> rw[] >> fs[]) >>
  `EVERY (wf_term SIG (c922_rv SIG X)) l = EVERY (wf_term SIG X) l` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  simp[]
QED

(* aux for 9.22-c1: the term algebra only depends on the variables of declared sorts *)
Theorem fagt_9_22_c1_aux_rvt:
  !SIG (X : 's -> 'x set).
    term_alg SIG (c922_rv SIG X) = term_alg SIG X /\
    fagt_B_13 SIG (c922_rv SIG X) = fagt_B_13 SIG X
Proof
  rpt gen_tac >>
  `fagt_B_13 SIG (c922_rv SIG X) = fagt_B_13 SIG X` by
    simp[fagt_B_13_def, FUN_EQ_THM, fagt_9_22_c1_aux_rv] >>
  simp[fagt_B_15_def]
QED

(* aux for 9.22-c1: the image of T(X) under a homomorphism lies in the subalgebra generated by the images of the variables *)
Theorem fagt_9_22_c1_aux_gen:
  !SIG (X : 's -> 'x set) (Y : 's -> 'y set) (D1 : ('b,'o,'s) alg) (DS : ('a,'o,'s) alg)
     iX j asg inj.
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) D1 iX /\ is_hom SIG D1 DS j /\
    (!s y. y IN Y s ==> asg s y IN DS.carrier s) /\
    (!s x. s IN SIG.sorts /\ x IN X s ==>
           inj x IN Y s /\ asg s (inj x) = j s (iX s (TVar s x))) ==>
    !s t. t IN (term_alg SIG X).carrier s ==>
          j s (iX s t) IN IMAGE (b16_bar SIG Y DS asg s) ((term_alg SIG Y).carrier s)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `q0 = b16_bar SIG Y DS asg` >>
  `is_alg SIG DS` by fs[fagt_B_8_def] >>
  `is_hom SIG (term_alg SIG Y) DS q0` by
    (qunabbrev_tac `q0` >> irule fagt_B_16_aux_hom >> simp[]) >>
  qabbrev_tac `SA = c922_img SIG (term_alg SIG Y) DS q0` >>
  `is_alg SIG SA` by metis_tac[fagt_9_22_c1_aux_ialg] >>
  qabbrev_tac `X' = c922_rv SIG X` >>
  qabbrev_tac `asg1 = \s x. asg s (inj x)` >>
  `!s x. x IN X' s ==> s IN SIG.sorts /\ x IN X s` by
    (simp[Abbr `X'`, c922_rv_def] >> rw[] >> fs[]) >>
  `!s x. x IN X' s ==> asg1 s x IN SA.carrier s` by
    (rpt strip_tac >> res_tac >>
     simp[Abbr `SA`, c922_img_def, Abbr `asg1`] >>
     qexists_tac `TVar s (inj x)` >>
     `inj x IN Y s` by metis_tac[] >>
     simp[Abbr `q0`, b16_bar_def, fagt_B_16_aux_car, fagt_B_13_def, wf_term_def,
          term_sort_def, fagt_B_14_def]) >>
  qabbrev_tac `h' = b16_bar SIG X' SA asg1` >>
  `is_hom SIG (term_alg SIG X') SA h'` by
    (qunabbrev_tac `h'` >> irule fagt_B_16_aux_hom >> simp[]) >>
  `is_hom SIG SA DS (\s x. if x IN SA.carrier s then x else ARB)` by
    (qunabbrev_tac `SA` >> irule fagt_9_22_c1_aux_imhom >> simp[]) >>
  qabbrev_tac `TX = term_alg SIG X'` >>
  `is_hom SIG TX D1 iX /\ !s t. t IN (term_alg SIG X).carrier s ==> t IN TX.carrier s` by
    simp[Abbr `TX`, Abbr `X'`, fagt_9_22_c1_aux_rvt] >>
  qabbrev_tac `g1 = \s x. if x IN TX.carrier s
            then (\s x. if x IN SA.carrier s then x else ARB) s (h' s x) else ARB` >>
  qabbrev_tac `g2 = \s x. if x IN TX.carrier s then j s (iX s x) else ARB` >>
  `is_hom SIG TX DS g1` by
    (qunabbrev_tac `g1` >> irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  `is_hom SIG TX DS g2` by
    (qunabbrev_tac `g2` >> irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  `!s x. x IN X' s ==> TVar s x IN TX.carrier s /\ h' s (TVar s x) = asg1 s x` by
    (rpt gen_tac >> strip_tac >> res_tac >>
     simp[Abbr `TX`, Abbr `h'`, b16_bar_def, fagt_B_16_aux_car, fagt_B_13_def,
          wf_term_def, term_sort_def, fagt_B_14_def]) >>
  `g1 = b16_bar SIG X' DS asg1` by
    (irule fagt_B_16_aux_uniq >> conj_tac
     >- (rpt strip_tac >> res_tac >> simp[Abbr `g1`]) >>
     `term_alg SIG X' = TX` by simp[Abbr `TX`] >> pop_assum SUBST1_TAC >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `g2 = b16_bar SIG X' DS asg1` by
    (irule fagt_B_16_aux_uniq >> conj_tac
     >- (rpt strip_tac >> res_tac >> simp[Abbr `g2`, Abbr `asg1`]) >>
     `term_alg SIG X' = TX` by simp[Abbr `TX`] >> pop_assum SUBST1_TAC >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `t IN TX.carrier s` by metis_tac[] >>
  `h' s t IN SA.carrier s` by
    (qpat_x_assum `is_hom SIG TX SA h'` mp_tac >>
     simp[fagt_B_8_def] >> metis_tac[]) >>
  `g2 s t = g1 s t` by metis_tac[] >>
  `j s (iX s t) = h' s t` by
    (pop_assum mp_tac >> simp[Abbr `g1`, Abbr `g2`]) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `h' s t IN _` mp_tac >> simp[Abbr `SA`, c922_img_def]
QED

(* aux for 9.22-c1: the part of GS reached by f1 and f2, with the data nodes of the subalgebra SA *)
Definition c922_sub_def:
  c922_sub Sd GS G1 G2 f1 f2 (SA : ('a,'o,'s) alg) =
    <| VG := IMAGE f1.fVG G1.VG UNION IMAGE f2.fVG G2.VG ;
       EG := IMAGE f1.fEG G1.EG UNION IMAGE f2.fEG G2.EG ;
       VD := BIGUNION (IMAGE SA.carrier Sd) ;
       ENA := IMAGE f1.fENA G1.ENA UNION IMAGE f2.fENA G2.ENA ;
       EEA := IMAGE f1.fEEA G1.EEA UNION IMAGE f2.fEEA G2.EEA ;
       sourceG := GS.sourceG ; targetG := GS.targetG ;
       sourceNA := GS.sourceNA ; targetNA := GS.targetNA ;
       sourceEA := GS.sourceEA ; targetEA := GS.targetEA |>
End

(* aux for 9.22-c1: data nodes reached from G1 lie in the subalgebra *)
Theorem fagt_9_22_c1_aux_vd:
  !SIG Sd G1 D1 GS DS f1 h1 (TT : ('t,'o,'s) alg) q0 v.
    is_attr_gmor SIG Sd G1 D1 GS DS f1 h1 /\
    (!s x. x IN D1.carrier s ==> h1 s x IN IMAGE (q0 s) (TT.carrier s)) /\
    v IN G1.VD ==>
    f1.fVD v IN BIGUNION (IMAGE (c922_img SIG TT DS q0).carrier Sd)
Proof
  rw[fagt_8_4_mor_def, fagt_8_4_def] >> gvs[IN_BIGUNION, PULL_EXISTS] >>
  qexists_tac `x` >> simp[c922_img_def] >>
  `f1.fVD v = h1 x v` by metis_tac[] >>
  pop_assum SUBST1_TAC >> first_x_assum drule >> simp[]
QED

(* aux for 9.22-c1: the subgraph is an E-graph *)
Theorem fagt_9_22_c1_aux_bwf:
  !SIG Sd G1 D1 G2 D2 GS DS f1 h1 f2 h2 (TT : ('t,'o,'s) alg) q0.
    is_attr_gmor SIG Sd G1 D1 GS DS f1 h1 /\ is_attr_gmor SIG Sd G2 D2 GS DS f2 h2 /\
    (!s x. x IN D1.carrier s ==> h1 s x IN IMAGE (q0 s) (TT.carrier s)) /\
    (!s x. x IN D2.carrier s ==> h2 s x IN IMAGE (q0 s) (TT.carrier s)) ==>
    wf_egraph (c922_sub Sd GS G1 G2 f1 f2 (c922_img SIG TT DS q0))
Proof
  rpt strip_tac >>
  `(!v. v IN G1.VD ==> f1.fVD v IN BIGUNION (IMAGE (c922_img SIG TT DS q0).carrier Sd)) /\
   (!v. v IN G2.VD ==> f2.fVD v IN BIGUNION (IMAGE (c922_img SIG TT DS q0).carrier Sd))` by
    (conj_tac >> rpt strip_tac >> irule fagt_9_22_c1_aux_vd >> metis_tac[]) >>
  `wf_egraph G1 /\ wf_egraph G2 /\ is_egmor G1 GS f1 /\ is_egmor G2 GS f2` by
    fs[fagt_8_4_mor_def, fagt_8_4_def] >>
  qabbrev_tac `VDB = BIGUNION (IMAGE (c922_img SIG TT DS q0).carrier Sd)` >>
  rpt (qpat_x_assum `is_attr_gmor _ _ _ _ _ _ _ _` kall_tac) >>
  fs[fagt_8_1_def, fagt_8_1_egmor_def] >>
  simp[c922_sub_def] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 9.22-c1: the subgraph with the subalgebra is an attributed graph, included in the whole *)
Theorem fagt_9_22_c1_aux_bobj:
  !SIG Sd G1 D1 G2 D2 GS DS j1 j2 (TT : ('t,'o,'s) alg) q0.
    j1 IN (AGraphs SIG Sd).hom (G1,D1) (GS,DS) /\
    j2 IN (AGraphs SIG Sd).hom (G2,D2) (GS,DS) /\
    is_hom SIG TT DS q0 /\
    (!s x. x IN D1.carrier s ==> SND j1 s x IN IMAGE (q0 s) (TT.carrier s)) /\
    (!s x. x IN D2.carrier s ==> SND j2 s x IN IMAGE (q0 s) (TT.carrier s)) ==>
    (c922_sub Sd GS G1 G2 (FST j1) (FST j2) (c922_img SIG TT DS q0),
     c922_img SIG TT DS q0) IN (AGraphs SIG Sd).obj /\
    (AGraphs SIG Sd).id (c922_sub Sd GS G1 G2 (FST j1) (FST j2) (c922_img SIG TT DS q0),
                         c922_img SIG TT DS q0) IN
      (AGraphs SIG Sd).hom (c922_sub Sd GS G1 G2 (FST j1) (FST j2) (c922_img SIG TT DS q0),
                            c922_img SIG TT DS q0) (GS,DS)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `SA = c922_img SIG TT DS q0` >>
  qabbrev_tac `Bg = c922_sub Sd GS G1 G2 (FST j1) (FST j2) SA` >>
  `is_attr_gmor SIG Sd G1 D1 GS DS (FST j1) (SND j1) /\
   is_attr_gmor SIG Sd G2 D2 GS DS (FST j2) (SND j2)` by fs[fagt_8_6_def] >>
  `wf_egraph Bg` by
    (qunabbrev_tac `Bg` >> qunabbrev_tac `SA` >>
     irule fagt_9_22_c1_aux_bwf >> metis_tac[]) >>
  `is_alg SIG SA /\ is_hom SIG SA DS (\s x. if x IN SA.carrier s then x else ARB)` by
    metis_tac[fagt_9_22_c1_aux_ialg, fagt_9_22_c1_aux_imhom] >>
  `is_attr_graph SIG Sd GS DS /\ is_egmor G1 GS (FST j1) /\ is_egmor G2 GS (FST j2)` by
    fs[fagt_8_4_mor_def] >>
  `!s x. x IN SA.carrier s ==> x IN DS.carrier s` by
    (qunabbrev_tac `SA` >> simp[c922_img_def] >>
     rpt strip_tac >> fs[fagt_B_8_def]) >>
  `Bg.VD = BIGUNION (IMAGE SA.carrier Sd)` by simp[Abbr `Bg`, c922_sub_def] >>
  `is_attr_graph SIG Sd Bg SA` by
    (qpat_x_assum `is_attr_graph SIG Sd GS DS` mp_tac >>
     simp[fagt_8_4_def] >> strip_tac >> rpt strip_tac >>
     `DISJOINT (DS.carrier s1) (DS.carrier s2)` by metis_tac[] >>
     fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  conj_tac >- simp[fagt_8_6_def] >>
  simp[fagt_8_6_def, fagt_8_4_mor_def] >>
  conj_tac
  >- (qpat_x_assum `wf_egraph Bg` mp_tac >>
      `Bg.sourceG = GS.sourceG /\ Bg.targetG = GS.targetG /\
       Bg.sourceNA = GS.sourceNA /\ Bg.targetNA = GS.targetNA /\
       Bg.sourceEA = GS.sourceEA /\ Bg.targetEA = GS.targetEA` by simp[Abbr `Bg`, c922_sub_def] >>
      `(!v. v IN Bg.VG ==> v IN GS.VG) /\ (!v. v IN Bg.EG ==> v IN GS.EG) /\
       (!v. v IN Bg.ENA ==> v IN GS.ENA) /\ (!v. v IN Bg.EEA ==> v IN GS.EEA) /\
       (!v. v IN Bg.VD ==> v IN GS.VD)` by
        (rpt (qpat_x_assum `is_egmor _ _ _` mp_tac) >>
         qpat_x_assum `is_attr_graph SIG Sd GS DS` mp_tac >>
         simp[fagt_8_1_egmor_def, Abbr `Bg`, c922_sub_def, fagt_8_4_def] >> rpt strip_tac >>
         gvs[PULL_EXISTS] >> metis_tac[]) >>
      simp[fagt_8_1_def, fagt_8_1_egmor_def, egmor_id_def] >>
      rpt strip_tac >> rw[] >> metis_tac[]) >>
  rpt strip_tac >>
  simp[egmor_id_def] >> rw[] >> metis_tac[]
QED

(* aux for 9.22-c1: a morphism into the whole corestricts to the subobject and factors through its inclusion *)
Theorem fagt_9_22_c1_aux_bk:
  !SIG Sd G1 D1 G2 D2 GS DS j1 j2 (TT : ('t,'o,'s) alg) q0.
    j1 IN (AGraphs SIG Sd).hom (G1,D1) (GS,DS) /\
    j2 IN (AGraphs SIG Sd).hom (G2,D2) (GS,DS) /\
    is_hom SIG TT DS q0 /\
    (!s x. x IN D1.carrier s ==> SND j1 s x IN IMAGE (q0 s) (TT.carrier s)) /\
    (!s x. x IN D2.carrier s ==> SND j2 s x IN IMAGE (q0 s) (TT.carrier s)) ==>
    j1 IN (AGraphs SIG Sd).hom (G1,D1)
      (c922_sub Sd GS G1 G2 (FST j1) (FST j2) (c922_img SIG TT DS q0), c922_img SIG TT DS q0) /\
    (AGraphs SIG Sd).comp (G1,D1)
      (c922_sub Sd GS G1 G2 (FST j1) (FST j2) (c922_img SIG TT DS q0), c922_img SIG TT DS q0)
      (GS,DS)
      ((AGraphs SIG Sd).id
         (c922_sub Sd GS G1 G2 (FST j1) (FST j2) (c922_img SIG TT DS q0), c922_img SIG TT DS q0))
      j1 = j1
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G1`,`D1`,`G2`,`D2`,`GS`,`DS`,`j1`,`j2`,`TT`,`q0`]
    mp_tac fagt_9_22_c1_aux_bobj >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `SA = c922_img SIG TT DS q0` >>
  qabbrev_tac `Bg = c922_sub Sd GS G1 G2 (FST j1) (FST j2) SA` >>
  strip_tac >>
  `is_attr_gmor SIG Sd G1 D1 GS DS (FST j1) (SND j1)` by fs[fagt_8_6_def] >>
  `is_hom SIG D1 SA (SND j1)` by
    (qunabbrev_tac `SA` >> irule fagt_9_22_c1_aux_icor >>
     fs[fagt_8_4_mor_def]) >>
  `!v. v IN G1.VD ==> (FST j1).fVD v IN Bg.VD` by
    (rpt strip_tac >>
     `Bg.VD = BIGUNION (IMAGE (c922_img SIG TT DS q0).carrier Sd)` by
       simp[Abbr `Bg`, c922_sub_def, Abbr `SA`] >>
     pop_assum SUBST1_TAC >>
     irule fagt_9_22_c1_aux_vd >> metis_tac[]) >>
  `(!v. v IN G1.VG ==> (FST j1).fVG v IN Bg.VG) /\
   (!v. v IN G1.EG ==> (FST j1).fEG v IN Bg.EG) /\
   (!v. v IN G1.ENA ==> (FST j1).fENA v IN Bg.ENA) /\
   (!v. v IN G1.EEA ==> (FST j1).fEEA v IN Bg.EEA)` by
    (simp[Abbr `Bg`, c922_sub_def] >> metis_tac[]) >>
  `Bg.sourceG = GS.sourceG /\ Bg.targetG = GS.targetG /\
   Bg.sourceNA = GS.sourceNA /\ Bg.targetNA = GS.targetNA /\
   Bg.sourceEA = GS.sourceEA /\ Bg.targetEA = GS.targetEA` by simp[Abbr `Bg`, c922_sub_def] >>
  `is_attr_graph SIG Sd Bg SA` by
    (qpat_x_assum `(Bg,SA) IN _` mp_tac >> simp[fagt_8_6_def]) >>
  `j1 IN (AGraphs SIG Sd).hom (G1,D1) (Bg,SA)` by
    (simp[fagt_8_6_def, fagt_8_4_mor_def] >>
     qpat_x_assum `is_attr_gmor _ _ _ _ _ _ _ _` mp_tac >>
     simp[fagt_8_4_mor_def, fagt_8_1_egmor_def] >> strip_tac >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qspecl_then [`SIG`,`Sd`,`(G1,D1)`,`(GS,DS)`,`j1`] mp_tac fagt_8_12_aux_homarb >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`(G1,D1)`,`(Bg,SA)`,`(GS,DS)`,
               `(AGraphs SIG Sd).id (Bg,SA)`,`j1`,`j1`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then SUBST1_TAC >>
  `!s x. x IN D1.carrier s ==> SND j1 s x IN SA.carrier s` by
    (qpat_x_assum `is_hom SIG D1 SA _` mp_tac >> simp[fagt_B_8_def]) >>
  simp[fagt_8_6_def, egmor_id_def]
QED

(* aux for 9.22-c1: a coproduct in AGraphs_ATG is covered by its injections and by the terms over the generators *)
Theorem fagt_9_22_c1_aux_cover:
  !SIG Sd zc TG G1 D1 t1 G2 D2 t2 GS DS tS j1 j2 (TT : ('t,'o,'s) alg) q0.
    is_coproduct (AGraphs_ATG SIG Sd zc TG) (((G1,D1),t1),((G2,D2),t2),((GS,DS),tS))
      ((((G1,D1),t1),(j1,((GS,DS),tS))),(((G2,D2),t2),(j2,((GS,DS),tS)))) /\
    is_hom SIG TT DS q0 /\
    (!s x. x IN D1.carrier s ==> SND j1 s x IN IMAGE (q0 s) (TT.carrier s)) /\
    (!s x. x IN D2.carrier s ==> SND j2 s x IN IMAGE (q0 s) (TT.carrier s)) ==>
    c922_jsurj G1 G2 GS (FST j1) (FST j2) /\
    (!s. SURJ (q0 s) (TT.carrier s) (DS.carrier s))
Proof
  rpt gen_tac >> strip_tac >>
  `j1 IN (AGraphs SIG Sd).hom (G1,D1) (GS,DS) /\
   j2 IN (AGraphs SIG Sd).hom (G2,D2) (GS,DS) /\
   (TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
    (fs[fagt_A_26_def] >> imp_res_tac fagt_9_22_c1_aux_hom >>
     imp_res_tac fagt_9_22_c1_aux_dhom >> fs[]) >>
  qabbrev_tac `SA = c922_img SIG TT DS q0` >>
  qabbrev_tac `Bg = c922_sub Sd GS G1 G2 (FST j1) (FST j2) SA` >>
  qspecl_then [`SIG`,`Sd`,`G1`,`D1`,`G2`,`D2`,`GS`,`DS`,`j1`,`j2`,`TT`,`q0`]
    mp_tac fagt_9_22_c1_aux_bobj >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qspecl_then [`SIG`,`Sd`,`G1`,`D1`,`G2`,`D2`,`GS`,`DS`,`j1`,`j2`,`TT`,`q0`]
    mp_tac fagt_9_22_c1_aux_bk >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qspecl_then [`SIG`,`Sd`,`G2`,`D2`,`G1`,`D1`,`GS`,`DS`,`j2`,`j1`,`TT`,`q0`]
    mp_tac fagt_9_22_c1_aux_bk >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `c922_sub Sd GS G2 G1 (FST j2) (FST j1) SA = Bg` by
    (simp[Abbr `Bg`, c922_sub_def, UNION_COMM]) >>
  simp[] >> rpt (disch_then strip_assume_tac) >>
  qspecl_then [`AGraphs SIG Sd`,`(TG, final_alg_on zc SIG)`,`(G1,D1)`,`t1`,`(G2,D2)`,`t2`,
               `(GS,DS)`,`tS`,`j1`,`j2`,`(Bg,SA)`,`(AGraphs SIG Sd).id (Bg,SA)`,`j1`,`j2`]
    mp_tac fagt_9_22_c1_aux_sub >>
  impl_tac
  >- (simp[fagt_8_12_aux_cat] >> fs[fagt_8_8_def]) >>
  strip_tac >>
  qspecl_then [`SIG`,`Sd`,`(GS,DS)`,`(Bg,SA)`,`(GS,DS)`,
               `(AGraphs SIG Sd).id (Bg,SA)`,`h`,`(AGraphs SIG Sd).id (GS,DS)`]
    mp_tac fagt_8_12_aux_comp >>
  impl_tac >- simp[fagt_8_6_def, egmor_id_def] >>
  disch_then (fn th => qpat_x_assum `_ = (AGraphs SIG Sd).id (GS,DS)` (mp_tac o REWRITE_RULE [th])) >>
  `is_attr_gmor SIG Sd GS DS Bg SA (FST h) (SND h)` by fs[fagt_8_6_def] >>
  pop_assum mp_tac >>
  simp[fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def] >> strip_tac >>
  simp[fagt_8_6_def, egmor_id_def] >> strip_tac >>
  conj_tac
  >- (`(!v. v IN GS.VG ==> v IN Bg.VG) /\ (!v. v IN GS.EG ==> v IN Bg.EG) /\
       (!v. v IN GS.ENA ==> v IN Bg.ENA) /\ (!v. v IN GS.EEA ==> v IN Bg.EEA)` by
        metis_tac[] >>
      pop_assum mp_tac >> pop_assum mp_tac >> pop_assum mp_tac >> pop_assum mp_tac >>
      simp[Abbr `Bg`, c922_sub_def, c922_jsurj_def] >> metis_tac[]) >>
  simp[SURJ_DEF] >> gen_tac >> conj_tac
  >- (qpat_x_assum `is_hom SIG TT DS q0` mp_tac >> simp[fagt_B_8_def]) >>
  rpt strip_tac >>
  `x IN SA.carrier s` by metis_tac[] >>
  pop_assum mp_tac >> simp[Abbr `SA`, c922_img_def] >> metis_tac[]
QED

(* aux for 9.22-c1: every coproduct of two graphs over term algebras has the properties of the construction 9.17-u1 *)
Theorem fagt_9_22_c1_aux_cop:
  !SIG Sd zc TG (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) iX1 iX2
     G1 D1 t1 G2 D2 t2 Sm i1 i2.
    wf_sig SIG /\
    is_hom SIG (term_alg SIG X1) D1 iX1 /\
    (!s. BIJ (iX1 s) ((term_alg SIG X1).carrier s) (D1.carrier s)) /\
    is_hom SIG (term_alg SIG X2) D2 iX2 /\
    (!s. BIJ (iX2 s) ((term_alg SIG X2).carrier s) (D2.carrier s)) /\
    is_coproduct (AGraphs_ATG SIG Sd zc TG) (((G1,D1),t1),((G2,D2),t2),Sm) (i1,i2) ==>
    c922_coprod SIG Sd zc TG X1 X2 iX1 iX2 ((G1,D1),t1) ((G2,D2),t2) Sm i1 i2
Proof
  rpt gen_tac >> strip_tac >>
  `i1 IN (AGraphs_ATG SIG Sd zc TG).hom ((G1,D1),t1) Sm /\
   i2 IN (AGraphs_ATG SIG Sd zc TG).hom ((G2,D2),t2) Sm` by fs[fagt_A_26_def] >>
  `?j1 j2 GS DS tS. i1 = (((G1,D1),t1),(j1,((GS,DS),tS))) /\
                    i2 = (((G2,D2),t2),(j2,((GS,DS),tS))) /\ Sm = ((GS,DS),tS)` by
    (imp_res_tac fagt_9_22_c1_aux_shape >> gvs[] >> metis_tac[pairTheory.PAIR]) >>
  gvs[] >>
  `is_hom SIG D1 DS (SND j1) /\ is_hom SIG D2 DS (SND j2)` by
    (imp_res_tac fagt_9_22_c1_aux_dhom >> fs[]) >>
  qabbrev_tac `Y = c922_rv SIG (varsum X1 X2)` >>
  qabbrev_tac `asg = c922_asg iX1 iX2 (SND j1) (SND j2)` >>
  qabbrev_tac `q0 = b16_bar SIG Y DS asg` >>
  `term_alg SIG Y = term_alg SIG (varsum X1 X2)` by
    simp[Abbr `Y`, fagt_9_22_c1_aux_rvt] >>
  `is_alg SIG DS` by fs[fagt_B_8_def] >>
  `!s y. y IN Y s ==> s IN SIG.sorts /\ y IN varsum X1 X2 s` by
    (simp[Abbr `Y`, c922_rv_def] >> rw[] >> fs[]) >>
  `(!s x. s IN SIG.sorts /\ x IN X1 s ==>
          INL x IN Y s /\ iX1 s (TVar s x) IN D1.carrier s) /\
   (!s x. s IN SIG.sorts /\ x IN X2 s ==>
          INR x IN Y s /\ iX2 s (TVar s x) IN D2.carrier s)` by
    (conj_tac >> rpt gen_tac >> strip_tac >>
     simp[Abbr `Y`, c922_rv_def, varsum_def]
     >- (`TVar s x IN (term_alg SIG X1).carrier s` by
           simp[fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def] >>
         qpat_x_assum `is_hom SIG (term_alg SIG X1) D1 iX1` mp_tac >>
         simp[fagt_B_8_def])
     >- (`TVar s x IN (term_alg SIG X2).carrier s` by
           simp[fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def] >>
         qpat_x_assum `is_hom SIG (term_alg SIG X2) D2 iX2` mp_tac >>
         simp[fagt_B_8_def])) >>
  `!s y. y IN Y s ==> asg s y IN DS.carrier s` by
    (rpt gen_tac >> strip_tac >> res_tac >>
     Cases_on `y` >> fs[varsum_def, Abbr `asg`, c922_asg_def]
     >- (qpat_x_assum `is_hom SIG D1 DS _` mp_tac >> simp[fagt_B_8_def])
     >- (qpat_x_assum `is_hom SIG D2 DS _` mp_tac >> simp[fagt_B_8_def])) >>
  `is_hom SIG (term_alg SIG Y) DS q0` by
    (qunabbrev_tac `q0` >> irule fagt_B_16_aux_hom >> simp[]) >>
  `!s x. x IN D1.carrier s ==>
         SND j1 s x IN IMAGE (q0 s) ((term_alg SIG Y).carrier s)` by
    (rpt strip_tac >>
     `?t. t IN (term_alg SIG X1).carrier s /\ x = iX1 s t` by
       (qpat_x_assum `!s. BIJ (iX1 s) _ _` (qspec_then `s` mp_tac) >>
        simp[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
     pop_assum SUBST1_TAC >> qunabbrev_tac `q0` >>
     irule fagt_9_22_c1_aux_gen >> simp[] >>
     qexistsl_tac [`D1`,`X1`,`INL`] >>
     simp[Abbr `asg`, c922_asg_def]) >>
  `!s x. x IN D2.carrier s ==>
         SND j2 s x IN IMAGE (q0 s) ((term_alg SIG Y).carrier s)` by
    (rpt strip_tac >>
     `?t. t IN (term_alg SIG X2).carrier s /\ x = iX2 s t` by
       (qpat_x_assum `!s. BIJ (iX2 s) _ _` (qspec_then `s` mp_tac) >>
        simp[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
     pop_assum SUBST1_TAC >> qunabbrev_tac `q0` >>
     irule fagt_9_22_c1_aux_gen >> simp[] >>
     qexistsl_tac [`D2`,`X2`,`INR`] >>
     simp[Abbr `asg`, c922_asg_def]) >>
  `c922_jsurj G1 G2 GS (FST j1) (FST j2) /\
   !s. SURJ (q0 s) ((term_alg SIG Y).carrier s) (DS.carrier s)` by
    (irule fagt_9_22_c1_aux_cover >> rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  simp[c922_coprod_def] >>
  qexists_tac `q0` >>
  `!s x. s IN SIG.sorts /\ x IN varsum X1 X2 s ==> q0 s (TVar s x) = asg s x` by
    (rpt strip_tac >>
     `x IN Y s` by simp[Abbr `Y`, c922_rv_def] >>
     simp[Abbr `q0`, b16_bar_def, fagt_B_13_def, wf_term_def, term_sort_def,
          fagt_B_14_def]) >>
  rpt (qpat_x_assum `is_hom SIG (term_alg SIG Y) DS q0` mp_tac) >>
  qpat_x_assum `!s. SURJ (q0 s) _ _` mp_tac >>
  qpat_x_assum `term_alg SIG Y = _` SUBST1_TAC >>
  simp[]
QED

(* aux for 9.22-c1: the claim for a coproduct with the properties of the construction 9.17-u1 *)
Theorem fagt_9_22_c1_aux_main:
  !SIG Sd zc TG (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) iX1 iX2
     G1 D1 t1 G2 D2 t2 Sm i1 i2 AG3 m1 m2.
    INJ zc SIG.sorts UNIV /\ wf_sig SIG /\
    is_hom SIG (term_alg SIG X1) D1 iX1 /\
    (!s. BIJ (iX1 s) ((term_alg SIG X1).carrier s) (D1.carrier s)) /\
    is_hom SIG (term_alg SIG X2) D2 iX2 /\
    (!s. BIJ (iX2 s) ((term_alg SIG X2).carrier s) (D2.carrier s)) /\
    c922_coprod SIG Sd zc TG X1 X2 iX1 iX2 ((G1,D1),t1) ((G2,D2),t2) Sm i1 i2 /\
    m1 IN (AGraphs_ATG SIG Sd zc TG).hom ((G1,D1),t1) AG3 /\
    m2 IN (AGraphs_ATG SIG Sd zc TG).hom ((G2,D2),t2) AG3 ==>
    (?f Kk e m.
       f IN (AGraphs_ATG SIG Sd zc TG).hom Sm AG3 /\
       (AGraphs_ATG SIG Sd zc TG).comp ((G1,D1),t1) Sm AG3 f i1 = m1 /\
       (AGraphs_ATG SIG Sd zc TG).comp ((G2,D2),t2) Sm AG3 f i2 = m2 /\
       e IN (AGraphs_ATG SIG Sd zc TG).hom Sm Kk /\
       m IN (AGraphs_ATG SIG Sd zc TG).hom Kk AG3 /\
       e IN agE0 SIG Sd zc TG /\ m IN agM0 SIG Sd zc TG /\
       (AGraphs_ATG SIG Sd zc TG).comp Sm Kk AG3 m e = f) /\
    (!f Kk e m e1 e2.
       f IN (AGraphs_ATG SIG Sd zc TG).hom Sm AG3 /\
       (AGraphs_ATG SIG Sd zc TG).comp ((G1,D1),t1) Sm AG3 f i1 = m1 /\
       (AGraphs_ATG SIG Sd zc TG).comp ((G2,D2),t2) Sm AG3 f i2 = m2 /\
       e IN (AGraphs_ATG SIG Sd zc TG).hom Sm Kk /\
       m IN (AGraphs_ATG SIG Sd zc TG).hom Kk AG3 /\
       e IN agE0 SIG Sd zc TG /\ m IN agM0 SIG Sd zc TG /\
       (AGraphs_ATG SIG Sd zc TG).comp Sm Kk AG3 m e = f /\
       e1 = (AGraphs_ATG SIG Sd zc TG).comp ((G1,D1),t1) Sm Kk e i1 /\
       e2 = (AGraphs_ATG SIG Sd zc TG).comp ((G2,D2),t2) Sm Kk e i2 ==>
       (AGraphs_ATG SIG Sd zc TG).comp ((G1,D1),t1) Kk AG3 m e1 = m1 /\
       (AGraphs_ATG SIG Sd zc TG).comp ((G2,D2),t2) Kk AG3 m e2 = m2 /\
       mono (AGraphs_ATG SIG Sd zc TG) Kk AG3 m /\
       jointly_epi (AGraphs_ATG SIG Sd zc TG) ((G1,D1),t1) ((G2,D2),t2) Kk e1 e2 /\
       c922_jsurj G1 G2 (FST (FST Kk)) (FST (FST (SND e1))) (FST (FST (SND e2))) /\
       ?q. is_hom SIG (term_alg SIG (varsum X1 X2)) (SND (FST Kk)) q /\
           (!s. SURJ (q s) ((term_alg SIG (varsum X1 X2)).carrier s)
                  ((SND (FST Kk)).carrier s)) /\
           (!s t t'. t IN (term_alg SIG (varsum X1 X2)).carrier s /\
                     t' IN (term_alg SIG (varsum X1 X2)).carrier s ==>
              (q s t = q s t' <=>
               c922_equiv
                 (b16_bar SIG (varsum X1 X2) (SND (FST AG3))
                    (c922_asg iX1 iX2 (SND (FST (SND m1))) (SND (FST (SND m2)))))
                 s t t')))
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `A1 = ((G1,D1),t1)` >> qabbrev_tac `A2 = ((G2,D2),t2)` >>
  qabbrev_tac `CT = AGraphs_ATG SIG Sd zc TG` >>
  fs[c922_coprod_def] >>
  `is_category CT` by
    (simp[Abbr `CT`, fagt_8_8_def] >> irule fagt_9_21_c4_aux_slice >>
     simp[fagt_8_12_aux_cat] >> metis_tac[fagt_9_22_c1_aux_dhom]) >>
  `A1 IN CT.obj /\ A2 IN CT.obj /\ Sm IN CT.obj /\ AG3 IN CT.obj /\
   i1 IN CT.hom A1 Sm /\ i2 IN CT.hom A2 Sm` by
    (fs[fagt_A_26_def] >> metis_tac[fagt_9_22_c1_aux_hom]) >>
  conj_tac
  (* 1 *)
  >- (qpat_x_assum `is_coproduct _ _ _` mp_tac >> simp[fagt_A_26_def] >>
      strip_tac >>
      first_x_assum (qspecl_then [`AG3`,`m1`,`m2`] mp_tac) >> simp[] >>
      disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
      `?S0 tS f0 C0 tC. h = ((S0,tS),(f0,(C0,tC))) /\ Sm = (S0,tS) /\ AG3 = (C0,tC)` by
        (irule fagt_9_22_c1_aux_shape >> metis_tac[]) >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`S0`,`tS`,`C0`,`tC`,`f0`]
        mp_tac (CONJUNCT1 fagt_9_21_c1) >>
      impl_tac >- metis_tac[] >> strip_tac >>
      qexistsl_tac [`KT`,`e`,`m`] >> qunabbrev_tac `CT` >>
      rpt BasicProvers.VAR_EQ_TAC >> ASM_REWRITE_TAC [])  >>
  (* 2 *)
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `f = CT.comp Sm Kk AG3 m e` >>
  `Kk IN CT.obj` by metis_tac[fagt_9_22_c1_aux_hom] >>
  `mono CT Kk AG3 m /\ epi CT Sm Kk e` by metis_tac[fagt_9_21_c1] >>
  rpt conj_tac
  >- (qpat_x_assum `CT.comp A1 Sm AG3 f i1 = m1` (SUBST1_TAC o SYM) >>
      qunabbrev_tac `f` >>
      irule fagt_9_22_c1_aux_tri >> simp[])
  >- (qpat_x_assum `CT.comp A2 Sm AG3 f i2 = m2` (SUBST1_TAC o SYM) >>
      qunabbrev_tac `f` >>
      irule fagt_9_22_c1_aux_tri >> simp[])
  >- first_assum ACCEPT_TAC
  (* 3 *)
  >- (irule fagt_9_22_c1_aux_jepi >> simp[])
  (* 4 *)
  >- (`FST (SND (CT.comp A1 Sm Kk e i1)) =
         (AGraphs SIG Sd).comp (FST A1) (FST Sm) (FST Kk) (FST (SND e)) (FST (SND i1)) /\
       FST (SND (CT.comp A2 Sm Kk e i2)) =
         (AGraphs SIG Sd).comp (FST A2) (FST Sm) (FST Kk) (FST (SND e)) (FST (SND i2))` by
        metis_tac[fagt_9_22_c1_aux_pt] >>
      ASM_REWRITE_TAC [] >>
      `G1 = FST (FST A1) /\ G2 = FST (FST A2)` by simp[Abbr `A1`, Abbr `A2`] >>
      ASM_REWRITE_TAC [] >>
      irule fagt_9_22_c1_aux_jsurj >>
      `surj_amor (FST Sm) (FST Kk) (FST (SND e))` by
        (qpat_x_assum `e IN agE0 _ _ _ _` mp_tac >> simp[agE0_def] >>
         metis_tac[fagt_9_22_c1_aux_hom]) >>
      `is_egmor (FST (FST A1)) (FST (FST Sm)) (FST (FST (SND i1))) /\
       is_egmor (FST (FST A2)) (FST (FST Sm)) (FST (FST (SND i2)))` by
        metis_tac[fagt_9_22_c1_aux_dhom] >>
      ASM_REWRITE_TAC [] >>
      qpat_x_assum `c922_jsurj _ _ _ _ _` mp_tac >> simp[Abbr `A1`, Abbr `A2`]) >>
  (* 5 *)
  `surj_amor (FST Sm) (FST Kk) (FST (SND e)) /\
   inj_amor (FST Kk) (FST AG3) (FST (SND m))` by
    (qpat_x_assum `e IN agE0 _ _ _ _` mp_tac >>
     qpat_x_assum `m IN agM0 _ _ _ _` mp_tac >> simp[agE0_def, agM0_def] >>
     metis_tac[fagt_9_22_c1_aux_hom]) >>
  `FST (SND e) IN (AGraphs SIG Sd).hom (FST Sm) (FST Kk) /\
   FST (SND m) IN (AGraphs SIG Sd).hom (FST Kk) (FST AG3)` by
    metis_tac[fagt_9_22_c1_aux_hom] >>
  qpat_assum `is_hom SIG _ (SND (FST Sm)) q0`
    (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] fagt_9_22_c1_aux_data)) >>
  rpt (disch_then (fn th => first_assum (mp_tac o MATCH_MP th))) >>
  strip_tac >> qexists_tac `q` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!s t t'. _` (qspecl_then [`s`,`t`,`t'`] mp_tac) >>
  ASM_REWRITE_TAC [] >>
  disch_then SUBST1_TAC >>
  `FST (SND f) = (AGraphs SIG Sd).comp (FST Sm) (FST Kk) (FST AG3)
                   (FST (SND m)) (FST (SND e))` by
    (qunabbrev_tac `f` >> metis_tac[fagt_9_22_c1_aux_pt]) >>
  pop_assum (SUBST1_TAC o SYM) >>
  `!s t. t IN (term_alg SIG (varsum X1 X2)).carrier s ==>
         SND (FST (SND f)) s (q0 s t) =
         b16_bar SIG (varsum X1 X2) (SND (FST AG3))
           (c922_asg iX1 iX2 (SND (FST (SND m1))) (SND (FST (SND m2)))) s t` by
    (`is_hom SIG (SND (FST Sm)) (SND (FST AG3)) (SND (FST (SND f))) /\
      is_hom SIG (SND (FST A1)) (SND (FST AG3)) (SND (FST (SND m1))) /\
      is_hom SIG (SND (FST A2)) (SND (FST AG3)) (SND (FST (SND m2)))` by
       metis_tac[fagt_9_22_c1_aux_dhom] >>
     `(!s x. x IN (SND (FST A1)).carrier s ==>
             SND (FST (SND m1)) s x = SND (FST (SND f)) s (SND (FST (SND i1)) s x)) /\
      (!s x. x IN (SND (FST A2)).carrier s ==>
             SND (FST (SND m2)) s x = SND (FST (SND f)) s (SND (FST (SND i2)) s x))` by
       metis_tac[fagt_9_22_c1_aux_pt] >>
     rpt (qpat_x_assum `is_hom _ (SND (FST _)) _ _` mp_tac) >>
     rpt (qpat_x_assum `!s x. x IN (SND (FST _)).carrier s ==> _` mp_tac) >>
     simp[Abbr `A1`, Abbr `A2`] >> rpt strip_tac >>
     irule fagt_9_22_c1_aux_ker >> simp[] >>
     conj_tac
     >- (qexistsl_tac [`D1`,`D2`,`SND (FST (SND i1))`,`SND (FST (SND i2))`] >> simp[]) >>
     qexists_tac `SND (FST Sm)` >> simp[]) >>
  simp[c922_equiv_def]
QED

(* Claim 9.22-c1 p196 l40 | deps: Rem 9.21, Def 9.20, Lem 11.15, Def A.15, Def A.16, Def 5.26 | proof: own *)
Theorem fagt_9_22_c1:
  !SIG Sd zc TG (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) iX1 iX2
     G1 D1 t1 G2 D2 t2 Sm i1 i2 AG3 m1 m2.
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    is_hom SIG (term_alg SIG X1) D1 iX1 /\
    (!s. BIJ (iX1 s) ((term_alg SIG X1).carrier s) (D1.carrier s)) /\
    is_hom SIG (term_alg SIG X2) D2 iX2 /\
    (!s. BIJ (iX2 s) ((term_alg SIG X2).carrier s) (D2.carrier s)) /\
    is_coproduct (AGraphs_ATG SIG Sd zc TG) (((G1,D1),t1),((G2,D2),t2),Sm) (i1,i2) /\
    m1 IN (AGraphs_ATG SIG Sd zc TG).hom ((G1,D1),t1) AG3 /\
    m2 IN (AGraphs_ATG SIG Sd zc TG).hom ((G2,D2),t2) AG3 ==>
    (?f Kk e m.
       f IN (AGraphs_ATG SIG Sd zc TG).hom Sm AG3 /\
       (AGraphs_ATG SIG Sd zc TG).comp ((G1,D1),t1) Sm AG3 f i1 = m1 /\
       (AGraphs_ATG SIG Sd zc TG).comp ((G2,D2),t2) Sm AG3 f i2 = m2 /\
       e IN (AGraphs_ATG SIG Sd zc TG).hom Sm Kk /\
       m IN (AGraphs_ATG SIG Sd zc TG).hom Kk AG3 /\
       e IN agE0 SIG Sd zc TG /\ m IN agM0 SIG Sd zc TG /\
       (AGraphs_ATG SIG Sd zc TG).comp Sm Kk AG3 m e = f) /\
    (!f Kk e m e1 e2.
       f IN (AGraphs_ATG SIG Sd zc TG).hom Sm AG3 /\
       (AGraphs_ATG SIG Sd zc TG).comp ((G1,D1),t1) Sm AG3 f i1 = m1 /\
       (AGraphs_ATG SIG Sd zc TG).comp ((G2,D2),t2) Sm AG3 f i2 = m2 /\
       e IN (AGraphs_ATG SIG Sd zc TG).hom Sm Kk /\
       m IN (AGraphs_ATG SIG Sd zc TG).hom Kk AG3 /\
       e IN agE0 SIG Sd zc TG /\ m IN agM0 SIG Sd zc TG /\
       (AGraphs_ATG SIG Sd zc TG).comp Sm Kk AG3 m e = f /\
       e1 = (AGraphs_ATG SIG Sd zc TG).comp ((G1,D1),t1) Sm Kk e i1 /\
       e2 = (AGraphs_ATG SIG Sd zc TG).comp ((G2,D2),t2) Sm Kk e i2 ==>
       (AGraphs_ATG SIG Sd zc TG).comp ((G1,D1),t1) Kk AG3 m e1 = m1 /\
       (AGraphs_ATG SIG Sd zc TG).comp ((G2,D2),t2) Kk AG3 m e2 = m2 /\
       mono (AGraphs_ATG SIG Sd zc TG) Kk AG3 m /\
       jointly_epi (AGraphs_ATG SIG Sd zc TG) ((G1,D1),t1) ((G2,D2),t2) Kk e1 e2 /\
       c922_jsurj G1 G2 (FST (FST Kk)) (FST (FST (SND e1))) (FST (FST (SND e2))) /\
       ?q. is_hom SIG (term_alg SIG (varsum X1 X2)) (SND (FST Kk)) q /\
           (!s. SURJ (q s) ((term_alg SIG (varsum X1 X2)).carrier s)
                  ((SND (FST Kk)).carrier s)) /\
           (!s t t'. t IN (term_alg SIG (varsum X1 X2)).carrier s /\
                     t' IN (term_alg SIG (varsum X1 X2)).carrier s ==>
              (q s t = q s t' <=>
               c922_equiv
                 (b16_bar SIG (varsum X1 X2) (SND (FST AG3))
                    (c922_asg iX1 iX2 (SND (FST (SND m1))) (SND (FST (SND m2)))))
                 s t t')))
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_7_atg_def] >>
  irule fagt_9_22_c1_aux_main >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  irule fagt_9_22_c1_aux_cop >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
