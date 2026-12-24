Theory agraph11_12

Ancestors agraph11_12c agraph11_12b agraph11_12a agraph11_12t agraph11_12u1 agraph10_7 agraph11_11 agraph8_12 agraph8_10 agraph8_6 agraph8_4 agraph8_1 hlr4_4 catA_4 catA_1 graph2_2 pred_set pair

(* aux for 11.12: every object of the subcategory is the image of its image *)
Theorem fagt_11_12_aux_27:
  !(SIG : ('o,'s) alg_sig) Sd
     (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
          (num -> 's # 'a -> 's # 'a)) Y f.
    Sd SUBSET SIG.sorts /\
    X IN (ag1112_C SIG Sd).obj /\ Y IN (ag1112_C SIG Sd).obj /\
    f IN (ag1112_C SIG Sd).hom X Y ==>
    ?P Q h. P IN (AGraphs SIG Sd).obj /\ Q IN (AGraphs SIG Sd).obj /\
            h IN (AGraphs SIG Sd).hom P Q /\
            X = ag1112_to Sd P /\ Y = ag1112_to Sd Q /\ f = ag1112_tom Sd P h /\
            P = ag1112_from Sd X /\ Q = ag1112_from Sd Y /\ h = ag1112_fromm Sd X f
Proof
  rpt strip_tac >>
  qexistsl_tac [`ag1112_from Sd X`,`ag1112_from Sd Y`,`ag1112_fromm Sd X f`] >>
  simp[] >>
  metis_tac[fagt_11_12_aux_17, fagt_11_12_aux_18, fagt_11_12_aux_20,
            fagt_11_12_aux_22]
QED

(* aux for 11.12: the functor from AGraphs *)
Theorem fagt_11_12_aux_28:
  !(SIG : ('o,'s) alg_sig) Sd.
    is_functor (AGraphs SIG Sd :
         (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'a,'a,'vg) egmor # ('s -> 'a -> 'a),
          ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg) cat)
      (ag1112_C SIG Sd) (ag1112_F SIG Sd)
Proof
  rpt gen_tac >>
  `is_category (AGraphs SIG Sd :
         (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'a,'a,'vg) egmor # ('s -> 'a -> 'a),
          ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg) cat)` by
    REWRITE_TAC [fagt_8_12_aux_cat] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  simp[fagt_A_33_def, ag1112_F_def] >> rpt conj_tac >> rpt strip_tac >> gvs[]
  >- metis_tac[fagt_11_12_aux_14]
  >- metis_tac[fagt_11_12_aux_15]
  >- (`(AGraphs SIG Sd).comp A B Cc g f IN (AGraphs SIG Sd).hom A Cc` by
        metis_tac[] >>
      simp[] >> irule fagt_11_12_aux_23 >> simp[])
  >> `(AGraphs SIG Sd).id A IN (AGraphs SIG Sd).hom A A` by metis_tac[] >>
  simp[fagt_11_12_aux_24]
QED

(* aux for 11.12: the functor to AGraphs *)
Theorem fagt_11_12_aux_29:
  !(SIG : ('o,'s) alg_sig) Sd.
    Sd SUBSET SIG.sorts ==>
    is_functor (ag1112_C SIG Sd)
      (AGraphs SIG Sd :
         (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'a,'a,'vg) egmor # ('s -> 'a -> 'a),
          ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg) cat)
      (ag1112_G SIG Sd)
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs SIG Sd :
         (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'a,'a,'vg) egmor # ('s -> 'a -> 'a),
          ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg) cat)` by
    REWRITE_TAC [fagt_8_12_aux_cat] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  simp[fagt_A_33_def, ag1112_G_def] >> rpt conj_tac >> rpt strip_tac >> gvs[]
  >- metis_tac[fagt_11_12_aux_17]
  >- metis_tac[fagt_11_12_aux_18]
  >- (`(ag1112_C SIG Sd).comp A B Cc g f IN (ag1112_C SIG Sd).hom A Cc` by
        (qspecl_then [`SIG`,`Sd`,`A`,`B`,`f`] mp_tac fagt_11_12_aux_27 >>
         qspecl_then [`SIG`,`Sd`,`B`,`Cc`,`g`] mp_tac fagt_11_12_aux_27 >>
         simp[] >> rpt strip_tac >>
         qabbrev_tac `P = ag1112_from Sd A` >>
         qabbrev_tac `Q = ag1112_from Sd B` >>
         qabbrev_tac `R = ag1112_from Sd Cc` >>
         qabbrev_tac `h = ag1112_fromm Sd A f` >>
         qabbrev_tac `k = ag1112_fromm Sd B g` >>
         ONCE_ASM_REWRITE_TAC [] >>
         `ag1112_tom Sd P ((AGraphs SIG Sd).comp P Q R k h) =
          (ag1112_C SIG Sd).comp (ag1112_to Sd P) (ag1112_to Sd Q) (ag1112_to Sd R)
            (ag1112_tom Sd Q k) (ag1112_tom Sd P h)` by
           (irule fagt_11_12_aux_23 >> simp[]) >>
         pop_assum (SUBST1_TAC o SYM) >>
         irule fagt_11_12_aux_15 >> metis_tac[]) >>
      simp[] >> irule fagt_11_12_aux_25 >> simp[])
  >> `(ag1112_C SIG Sd).id A IN (ag1112_C SIG Sd).hom A A` by
       (`ag1112_from Sd A IN (AGraphs SIG Sd).obj /\
         A = ag1112_to Sd (ag1112_from Sd A)` by
          metis_tac[fagt_11_12_aux_17, fagt_11_12_aux_20] >>
        qabbrev_tac `P = ag1112_from Sd A` >>
        ONCE_ASM_REWRITE_TAC [] >>
        REWRITE_TAC [GSYM fagt_11_12_aux_24] >>
        irule fagt_11_12_aux_15 >> metis_tac[]) >>
  simp[fagt_11_12_aux_26]
QED

(* Fact 11.12 p230 l53 | deps: Def 8.4, Def 8.6, Def 8.10, Constr 11.12-u1, Def A.44, Def 4.9, Fact 8.12, Fact 8.14, Claim 4.11-c10 | proof: own *)
Theorem fagt_11_12:
  (!(SIG : ('o,'s) alg_sig) Sd.
     Sd SUBSET SIG.sorts ==>
     fagt_A_44
       (AGraphs SIG Sd :
          (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'a,'a,'vg) egmor # ('s -> 'a -> 'a),
           ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg) cat)
       (ag1112_C SIG Sd :
          (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s # 'a,'s # 'a,'vg) egmor #
           ('s -> 'a -> 'a),
           ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
           (num -> 's # 'a -> 's # 'a)) cat)) /\
  (!(SIG : ('o,'s) alg_sig) Sd
      (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
           (num -> 's # 'a -> 's # 'a)).
     (X IN (ag1112_C SIG Sd).obj <=>
      X IN (ComCat_Id SIG Sd).obj /\
      (!e. e NOTIN (FST X).ENA ==> FST ((FST X).targetNA e) = ARB) /\
      (!e. e NOTIN (FST X).EEA ==> FST ((FST X).targetEA e) = ARB) /\
      (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
               DISJOINT ((FST (SND X)).carrier s1) ((FST (SND X)).carrier s2))) /\
     (ag1112_C SIG Sd).hom X = (ComCat_Id SIG Sd).hom X /\
     (ag1112_C SIG Sd).id X = (ComCat_Id SIG Sd).id X /\
     (ag1112_C SIG Sd).comp X = (ComCat_Id SIG Sd).comp X) /\
  (!(SIG : ('o,'s) alg_sig) Sd.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'a) ==>
     is_adhesive_hlr_category
       (tag_cat (AGraphs SIG Sd :
          (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'a,'a,'vg) egmor # ('s -> 'a -> 'a),
           ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg) cat))
       (agraphs_M SIG Sd))
Proof
  rpt conj_tac
  >- (rpt strip_tac >> simp[fagt_A_44_def] >>
      qexistsl_tac [`ag1112_F SIG Sd`,`ag1112_G SIG Sd`] >>
      simp[fagt_11_12_aux_28, fagt_11_12_aux_29] >>
      simp[fun_comp_def, id_functor_def, ag1112_F_def, ag1112_G_def,
           functor_component_equality, FUN_EQ_THM] >>
      rpt strip_tac >> rw[] >> gvs[] >>
      metis_tac[fagt_11_12_aux_14, fagt_11_12_aux_15, fagt_11_12_aux_17,
                fagt_11_12_aux_18, fagt_11_12_aux_19, fagt_11_12_aux_20,
                fagt_11_12_aux_21, fagt_11_12_aux_22])
  >- (simp[ag1112_C_def, ag1112_rep_def] >> metis_tac[])
  >> rpt strip_tac >> irule fagt_11_12_aux_8 >> simp[]
QED
