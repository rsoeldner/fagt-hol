Theory agraph9_22c1

Ancestors agraph9_21c4 agraph9_21c3 agraph9_21c2 agraph9_21c1 agraph9_22u1 agraph9_17u1 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 catA_3 catA_1 algB_11c1 algB_16 algB_15 algB_9 algB_8 algB_7 algB_1 pred_set list rich_list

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
  !SIG Sd TG A tA C tC f.
    ((A, tA), (f, (C, tC))) IN (AGraphs_ATG SIG Sd TG).hom (A, tA) (C, tC) ==>
    ?KT e m.
      KT IN (AGraphs_ATG SIG Sd TG).obj /\
      e IN (AGraphs_ATG SIG Sd TG).hom (A, tA) KT /\
      m IN (AGraphs_ATG SIG Sd TG).hom KT (C, tC) /\
      epi (AGraphs_ATG SIG Sd TG) (A, tA) KT e /\
      mono (AGraphs_ATG SIG Sd TG) KT (C, tC) m /\
      (AGraphs_ATG SIG Sd TG).comp (A, tA) KT (C, tC) m e =
        ((A, tA), (f, (C, tC)))
Proof
  rpt strip_tac >>
  drule (CONJUNCT1 fagt_9_21_c1) >> strip_tac >>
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
  c922_coprod SIG Sd TG X1 X2 iX1 iX2 A1 A2 Sm i1 i2 <=>
    is_coproduct (AGraphs_ATG SIG Sd TG) (A1,A2,Sm) (i1,i2) /\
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
  !SIG Sd TG P Q M.
    M IN (AGraphs_ATG SIG Sd TG).hom P Q ==>
    FST M = P /\ SND (SND M) = Q /\
    P IN (AGraphs_ATG SIG Sd TG).obj /\ Q IN (AGraphs_ATG SIG Sd TG).obj /\
    FST (SND M) IN (AGraphs SIG Sd).hom (FST P) (FST Q) /\
    SND Q IN (AGraphs SIG Sd).hom (FST Q) (TG, final_alg SIG)
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> simp[]
QED

(* aux for 9.22-c1: the data part of a composite in AGraphs_ATG, pointwise *)
Theorem fagt_9_22_c1_aux_pt:
  !SIG Sd TG A Sm Cc f i mm.
    (AGraphs_ATG SIG Sd TG).comp A Sm Cc f i = mm ==>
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

(* aux for 9.22-c1: a homomorphism after the term evaluation is the term evaluation *)
Theorem fagt_9_22_c1_aux_eval:
  !SIG (X : 's -> 'x set) (TS : ('a,'o,'s) alg) (D3 : ('a,'o,'s) alg) g asg asg'.
    wf_sig SIG /\ is_alg SIG TS /\ is_hom SIG TS D3 g /\
    (!s x. x IN X s ==> asg s x IN TS.carrier s) /\
    (!s x. x IN X s ==> g s (asg s x) = asg' s x) ==>
    !s t. t IN (term_alg SIG X).carrier s ==>
          g s (b16_bar SIG X TS asg s t) = b16_bar SIG X D3 asg' s t
Proof
  rpt strip_tac >> fs[fagt_B_16_aux_car] >>
  irule fagt_B_16_aux_compat >> simp[] >> metis_tac[]
QED

(* aux for 9.22-c1: the data part of a morphism of AGraphs_ATG is a homomorphism *)
Theorem fagt_9_22_c1_aux_dhom:
  !SIG Sd TG P Q M.
    M IN (AGraphs_ATG SIG Sd TG).hom P Q ==>
    is_hom SIG (SND (FST P)) (SND (FST Q)) (SND (FST (SND M))) /\
    is_egmor (FST (FST P)) (FST (FST Q)) (FST (FST (SND M))) /\
    (TG, final_alg SIG) IN (AGraphs SIG Sd).obj
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> fs[fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 9.22-c1: the shape of a morphism of AGraphs_ATG *)
Theorem fagt_9_22_c1_aux_shape:
  !SIG Sd TG P Q M.
    M IN (AGraphs_ATG SIG Sd TG).hom P Q ==>
    ?S0 tS f0 C0 tC. M = ((S0,tS),(f0,(C0,tC))) /\ P = (S0,tS) /\ Q = (C0,tC)
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> metis_tac[pairTheory.PAIR]
QED

(* Claim 9.22-c1 p196 l40 | deps: Rem 9.21, Def 9.20, Lemma 11.15, Def A.15, Def A.16, Def 5.26 | proof: book *)
Theorem fagt_9_22_c1:
  !SIG Sd TG (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) iX1 iX2
     G1 D1 t1 G2 D2 t2 Sm i1 i2 AG3 m1 m2.
    wf_sig SIG /\
    is_hom SIG (term_alg SIG X1) D1 iX1 /\
    (!s. BIJ (iX1 s) ((term_alg SIG X1).carrier s) (D1.carrier s)) /\
    is_hom SIG (term_alg SIG X2) D2 iX2 /\
    (!s. BIJ (iX2 s) ((term_alg SIG X2).carrier s) (D2.carrier s)) /\
    c922_coprod SIG Sd TG X1 X2 iX1 iX2 ((G1,D1),t1) ((G2,D2),t2) Sm i1 i2 /\
    m1 IN (AGraphs_ATG SIG Sd TG).hom ((G1,D1),t1) AG3 /\
    m2 IN (AGraphs_ATG SIG Sd TG).hom ((G2,D2),t2) AG3 ==>
    (?f Kk e m.
       f IN (AGraphs_ATG SIG Sd TG).hom Sm AG3 /\
       (AGraphs_ATG SIG Sd TG).comp ((G1,D1),t1) Sm AG3 f i1 = m1 /\
       (AGraphs_ATG SIG Sd TG).comp ((G2,D2),t2) Sm AG3 f i2 = m2 /\
       e IN (AGraphs_ATG SIG Sd TG).hom Sm Kk /\
       m IN (AGraphs_ATG SIG Sd TG).hom Kk AG3 /\
       e IN agE0 SIG Sd TG /\ m IN agM0 SIG Sd TG /\
       (AGraphs_ATG SIG Sd TG).comp Sm Kk AG3 m e = f) /\
    (!f Kk e m e1 e2.
       f IN (AGraphs_ATG SIG Sd TG).hom Sm AG3 /\
       (AGraphs_ATG SIG Sd TG).comp ((G1,D1),t1) Sm AG3 f i1 = m1 /\
       (AGraphs_ATG SIG Sd TG).comp ((G2,D2),t2) Sm AG3 f i2 = m2 /\
       e IN (AGraphs_ATG SIG Sd TG).hom Sm Kk /\
       m IN (AGraphs_ATG SIG Sd TG).hom Kk AG3 /\
       e IN agE0 SIG Sd TG /\ m IN agM0 SIG Sd TG /\
       (AGraphs_ATG SIG Sd TG).comp Sm Kk AG3 m e = f /\
       e1 = (AGraphs_ATG SIG Sd TG).comp ((G1,D1),t1) Sm Kk e i1 /\
       e2 = (AGraphs_ATG SIG Sd TG).comp ((G2,D2),t2) Sm Kk e i2 ==>
       (AGraphs_ATG SIG Sd TG).comp ((G1,D1),t1) Kk AG3 m e1 = m1 /\
       (AGraphs_ATG SIG Sd TG).comp ((G2,D2),t2) Kk AG3 m e2 = m2 /\
       mono (AGraphs_ATG SIG Sd TG) Kk AG3 m /\
       jointly_epi (AGraphs_ATG SIG Sd TG) ((G1,D1),t1) ((G2,D2),t2) Kk e1 e2 /\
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
  qabbrev_tac `CT = AGraphs_ATG SIG Sd TG` >>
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
      qspecl_then [`SIG`,`Sd`,`TG`,`S0`,`tS`,`C0`,`tC`,`f0`]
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
        (qpat_x_assum `e IN agE0 _ _ _` mp_tac >> simp[agE0_def] >>
         metis_tac[fagt_9_22_c1_aux_hom]) >>
      `is_egmor (FST (FST A1)) (FST (FST Sm)) (FST (FST (SND i1))) /\
       is_egmor (FST (FST A2)) (FST (FST Sm)) (FST (FST (SND i2)))` by
        metis_tac[fagt_9_22_c1_aux_dhom] >>
      ASM_REWRITE_TAC [] >>
      qpat_x_assum `c922_jsurj _ _ _ _ _` mp_tac >> simp[Abbr `A1`, Abbr `A2`]) >>
  (* 5 *)
  `surj_amor (FST Sm) (FST Kk) (FST (SND e)) /\
   inj_amor (FST Kk) (FST AG3) (FST (SND m))` by
    (qpat_x_assum `e IN agE0 _ _ _` mp_tac >>
     qpat_x_assum `m IN agM0 _ _ _` mp_tac >> simp[agE0_def, agM0_def] >>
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
