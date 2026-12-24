Theory agraph9_22c1

Ancestors agraph9_21c4 agraph9_21c3 agraph9_21c2 agraph9_21c1 agraph9_22u1 agraph9_17u1 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 catA_3 catA_1 algB_16 algB_15 algB_9 algB_8 algB_7 algB_1 pred_set list rich_list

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
