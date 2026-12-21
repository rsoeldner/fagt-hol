Theory catA_19

Ancestors catA_1 catA_1b catA_28c3 graph2_3 graph2_2 pred_set pair

(* aux for A.19: part 4, product *)
Theorem fagt_A_19_aux_prod:
  !(C : ('o1,'m1) cat) (E : ('o2,'m2) cat)
    A B Cc D f g f' g' A' B' Cc' D' h k h' k'.
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    is_pushout E (A',B',Cc',D') (h,k) (h',k') ==>
    is_pushout (prod_cat C E) ((A,A'),(B,B'),(Cc,Cc'),(D,D'))
      ((f,h),(g,k)) ((f',h'),(g',k'))
Proof
  rpt strip_tac >>
  fs[fagt_A_17_def] >>
  rw[fagt_A_4_def, FORALL_PROD, EXISTS_PROD, IN_CROSS] >>
  first_x_assum (qspecl_then [`SND X`,`SND h''`,`SND k''`] mp_tac) >>
  first_x_assum (qspecl_then [`FST X`,`FST h''`,`FST k''`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  impl_tac >- simp[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM, FORALL_PROD, EXISTS_PROD, FST, SND] >>
  conj_tac
  >- (qexistsl_tac [`x`,`x'`] >> asm_simp_tac bool_ss [PAIR] >>
      Cases_on `h''` >> Cases_on `k''` >> fs[])
  >> rpt gen_tac >> strip_tac >>
  Cases_on `h''` >> Cases_on `k''` >>
  RULE_ASSUM_TAC (REWRITE_RULE [PAIR_EQ, FST, SND]) >>
  REWRITE_TAC [PAIR_EQ] >> metis_tac[]
QED

(* aux for A.19(5): the mediating morphism in C is one over X *)
Theorem fagt_A_19_aux_slice_univ:
  !(C : ('o,'m) cat) A B Cc D m n s t X x q r u v.
    is_category C /\ is_pushout C (A,B,Cc,D) (m,n) (t,s) /\
    X IN C.obj /\ x IN C.hom D X /\ q IN C.obj /\ r IN C.hom q X /\
    u IN C.hom B q /\ v IN C.hom Cc q /\
    C.comp A Cc q v n = C.comp A B q u m /\
    C.comp B q X r u = C.comp B D X x s /\
    C.comp Cc q X r v = C.comp Cc D X x t ==>
    ?!w. w IN C.hom D q /\ C.comp B D q w s = u /\
         C.comp Cc D q w t = v /\ C.comp D q X r w = x
Proof
  rpt strip_tac >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  first_assum (qspecl_then [`q`,`u`,`v`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `C.comp D q X r x' IN C.hom D X` by simp[] >>
  qpat_assum `!A B Cc D f g h. _ ==> _` (qspecl_then [`B`,`D`,`q`,`X`,`s`,`x'`,`r`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `!A B Cc D f g h. _ ==> _` (qspecl_then [`Cc`,`D`,`q`,`X`,`t`,`x'`,`r`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `!A B Cc D f g h. _ ==> _` (qspecl_then [`A`,`B`,`D`,`X`,`m`,`s`,`x`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `!A B Cc D f g h. _ ==> _` (qspecl_then [`A`,`Cc`,`D`,`X`,`n`,`t`,`x`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `C.comp B D X x s IN C.hom B X /\ C.comp Cc D X x t IN C.hom Cc X` by simp[] >>
  `C.comp A Cc X (C.comp Cc D X x t) n = C.comp A B X (C.comp B D X x s) m` by
    (qpat_x_assum `C.comp A Cc D t n = _` (fn th => REWRITE_TAC [GSYM th] >> assume_tac th) >>
     ASM_REWRITE_TAC []) >>
  `C.comp D q X r x' = x` by
    (first_assum (qspecl_then [`X`,`C.comp B D X x s`,`C.comp Cc D X x t`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC [] >>
     disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
     qpat_x_assum `!x x'. (_ IN C.hom D X /\ _) /\ _ ==> _` irule >>
     ASM_REWRITE_TAC []) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `x'` >> ASM_REWRITE_TAC [])
  >> rpt strip_tac >>
  qpat_x_assum `!x x'. (_ IN C.hom D q /\ _) /\ _ ==> _` irule >>
  ASM_REWRITE_TAC []
QED

(* aux for A.19(5): the square over X is a pushout in the slice *)
Theorem fagt_A_19_aux_slice_po:
  !(C : ('o,'m) cat) X A B Cc D m n s t f g h x.
    is_category C /\ is_pushout C (A,B,Cc,D) (m,n) (t,s) /\
    X IN C.obj /\ f IN C.hom A X /\ g IN C.hom B X /\ h IN C.hom Cc X /\
    x IN C.hom D X /\
    C.comp A B X g m = f /\ C.comp A Cc X h n = f /\
    C.comp B D X x s = g /\ C.comp Cc D X x t = h ==>
    is_pushout (slice_cat C X) ((A,f),(B,g),(Cc,h),(D,x))
      (((A,f),(m,(B,g))), ((A,f),(n,(Cc,h))))
      (((Cc,h),(t,(D,x))), ((B,g),(s,(D,x))))
Proof
  rpt strip_tac >>
  `A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
   m IN C.hom A B /\ n IN C.hom A Cc /\ t IN C.hom Cc D /\ s IN C.hom B D /\
   C.comp A Cc D t n = C.comp A B D s m` by
    (qpat_x_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     ASM_REWRITE_TAC []) >>
  REWRITE_TAC [fagt_A_17_def, fagt_A_28_c3_aux_2, fagt_A_28_c3_aux_3,
               fagt_A_28_c3_aux_4, FST, SND, PAIR_EQ] >>
  simp_tac bool_ss [] >> ASM_REWRITE_TAC [] >>
  simp_tac bool_ss [FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ]) >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  qspecl_then [`C`,`A`,`B`,`Cc`,`D`,`m`,`n`,`s`,`t`,`X`,`x`,`p_1`,`p_2`,
               `m'`,`m''`] mp_tac fagt_A_19_aux_slice_univ >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      first_assum (ACCEPT_TAC o SYM)) >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `((D,x),(w,(p_1,p_2)))` >>
      REWRITE_TAC [FST, SND, PAIR_EQ] >>
      conj_tac >- (qexists_tac `w` >> ASM_REWRITE_TAC []) >>
      ASM_REWRITE_TAC [])
  >> rpt gen_tac >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ]) >>
  REWRITE_TAC [PAIR_EQ] >>
  first_x_assum irule >> ASM_REWRITE_TAC []
QED

(* aux for A.19: part 5, slice *)
Theorem fagt_A_19_aux_slice:
  !(C : ('o,'m) cat) X A B Cc D m n s t f g h.
    is_category C /\ is_pushout C (A,B,Cc,D) (m,n) (t,s) /\
    X IN C.obj /\ f IN C.hom A X /\ g IN C.hom B X /\ h IN C.hom Cc X /\
    C.comp A B X g m = f /\ C.comp A Cc X h n = f ==>
    ?d. d IN C.hom D X /\ C.comp B D X d s = g /\ C.comp Cc D X d t = h /\
        is_pushout (slice_cat C X) ((A,f),(B,g),(Cc,h),(D,d))
          (((A,f),(m,(B,g))), ((A,f),(n,(Cc,h))))
          (((Cc,h),(t,(D,d))), ((B,g),(s,(D,d))))
Proof
  rpt strip_tac >>
  `?d. d IN C.hom D X /\ C.comp B D X d s = g /\ C.comp Cc D X d t = h` by
    (qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     first_x_assum (qspecl_then [`X`,`g`,`h`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC [] >>
     disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
     qexists_tac `x` >> ASM_REWRITE_TAC []) >>
  qexists_tac `d` >> ASM_REWRITE_TAC [] >>
  irule fagt_A_19_aux_slice_po >> ASM_REWRITE_TAC [] >> metis_tac[]
QED

(* aux for A.19(5): objects of the coslice *)
Theorem fagt_A_19_aux_co_obj:
  !(C : ('o,'m) cat) X P.
    P IN (coslice_cat C X).obj <=> FST P IN C.obj /\ SND P IN C.hom X (FST P)
Proof
  rw[fagt_A_7_def]
QED

(* aux for A.19(5): morphisms of the coslice *)
Theorem fagt_A_19_aux_co_hom:
  !(C : ('o,'m) cat) X P Q M.
    M IN (coslice_cat C X).hom P Q <=>
    ?m. M = (P,(m,Q)) /\ FST P IN C.obj /\ SND P IN C.hom X (FST P) /\
        FST Q IN C.obj /\ SND Q IN C.hom X (FST Q) /\
        m IN C.hom (FST P) (FST Q) /\
        C.comp X (FST P) (FST Q) m (SND P) = SND Q
Proof
  rw[fagt_A_7_def]
QED

(* aux for A.19(5): composition in the coslice *)
Theorem fagt_A_19_aux_co_comp:
  !(C : ('o,'m) cat) X P Q R N M.
    (coslice_cat C X).comp P Q R N M =
    (P,(C.comp (FST P) (FST Q) (FST R) (FST (SND N)) (FST (SND M)),R))
Proof
  rw[fagt_A_7_def]
QED

(* aux for A.19(5): the mediating morphism preserves the maps from X *)
Theorem fagt_A_19_aux_co_univ:
  !(C : ('o,'m) cat) A B Cc D m n s t X g q r u v.
    is_category C /\ is_pushout C (A,B,Cc,D) (m,n) (t,s) /\
    X IN C.obj /\ g IN C.hom X B /\ q IN C.obj /\ r IN C.hom X q /\
    u IN C.hom B q /\ v IN C.hom Cc q /\
    C.comp A Cc q v n = C.comp A B q u m /\
    C.comp X B q u g = r ==>
    ?!w. w IN C.hom D q /\ C.comp B D q w s = u /\
         C.comp Cc D q w t = v /\
         C.comp X D q w (C.comp X B D s g) = r
Proof
  rpt strip_tac >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  first_assum (qspecl_then [`q`,`u`,`v`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qpat_assum `!A B Cc D f g h. _ ==> _`
    (qspecl_then [`X`,`B`,`D`,`q`,`g`,`s`,`x`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `x` >> ASM_REWRITE_TAC [] >>
      qpat_x_assum `C.comp X B q (C.comp B D q x s) g = _` (SUBST1_TAC o SYM) >>
      ASM_REWRITE_TAC [])
  >> rpt strip_tac >>
  qpat_x_assum `!x x'. (_ IN C.hom D q /\ _) /\ _ ==> _` irule >>
  ASM_REWRITE_TAC []
QED

(* aux for A.19(5): the square under X is a pushout in the coslice *)
Theorem fagt_A_19_aux_coslice_po:
  !(C : ('o,'m) cat) X A B Cc D m n s t f g h.
    is_category C /\ is_pushout C (A,B,Cc,D) (m,n) (t,s) /\
    X IN C.obj /\ f IN C.hom X A /\ g IN C.hom X B /\ h IN C.hom X Cc /\
    C.comp X A B m f = g /\ C.comp X A Cc n f = h /\
    C.comp X B D s g IN C.hom X D /\
    C.comp X Cc D t h = C.comp X B D s g ==>
    is_pushout (coslice_cat C X)
      ((A,f),(B,g),(Cc,h),(D,C.comp X B D s g))
      (((A,f),(m,(B,g))), ((A,f),(n,(Cc,h))))
      (((Cc,h),(t,(D,C.comp X B D s g))), ((B,g),(s,(D,C.comp X B D s g))))
Proof
  rpt strip_tac >>
  `A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
   m IN C.hom A B /\ n IN C.hom A Cc /\ t IN C.hom Cc D /\ s IN C.hom B D /\
   C.comp A Cc D t n = C.comp A B D s m` by
    (qpat_x_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     ASM_REWRITE_TAC []) >>
  REWRITE_TAC [fagt_A_17_def, fagt_A_19_aux_co_obj, fagt_A_19_aux_co_hom,
               fagt_A_19_aux_co_comp, FST, SND, PAIR_EQ] >>
  simp_tac bool_ss [] >> ASM_REWRITE_TAC [] >>
  simp_tac bool_ss [FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ]) >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  rpt (first_x_assum (fn th =>
    let val (l, _) = dest_eq (concl th)
    in if is_var l andalso String.isPrefix "p_" (fst (dest_var l))
       then SUBST_ALL_TAC th else NO_TAC end)) >>
  qspecl_then [`C`,`A`,`B`,`Cc`,`D`,`m`,`n`,`s`,`t`,`X`,`g`,`p_1`,`p_2`,
               `m'`,`m''`] mp_tac fagt_A_19_aux_co_univ >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      first_assum (ACCEPT_TAC o SYM)) >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `((D,C.comp X B D s g),(w,(p_1,p_2)))` >>
      REWRITE_TAC [FST, SND, PAIR_EQ] >>
      conj_tac >- (qexists_tac `w` >> ASM_REWRITE_TAC []) >>
      ASM_REWRITE_TAC [])
  >> rpt gen_tac >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ]) >>
  REWRITE_TAC [PAIR_EQ] >>
  first_x_assum irule >> ASM_REWRITE_TAC []
QED

(* aux for A.19: part 5, coslice *)
Theorem fagt_A_19_aux_coslice:
  !(C : ('o,'m) cat) X A B Cc D m n s t f g h.
    is_category C /\ is_pushout C (A,B,Cc,D) (m,n) (t,s) /\
    X IN C.obj /\ f IN C.hom X A /\ g IN C.hom X B /\ h IN C.hom X Cc /\
    C.comp X A B m f = g /\ C.comp X A Cc n f = h ==>
    C.comp X Cc D t h = C.comp X B D s g /\
    is_pushout (coslice_cat C X)
      ((A,f),(B,g),(Cc,h),(D,C.comp X B D s g))
      (((A,f),(m,(B,g))), ((A,f),(n,(Cc,h))))
      (((Cc,h),(t,(D,C.comp X B D s g))), ((B,g),(s,(D,C.comp X B D s g))))
Proof
  rpt gen_tac >> strip_tac >>
  `A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
   m IN C.hom A B /\ n IN C.hom A Cc /\ t IN C.hom Cc D /\ s IN C.hom B D /\
   C.comp A Cc D t n = C.comp A B D s m` by
    (qpat_x_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     ASM_REWRITE_TAC []) >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.comp X B D s g IN C.hom X D` by metis_tac[] >>
  `C.comp X Cc D t h = C.comp X B D s g` by
    (qpat_x_assum `C.comp X A B m f = g` (SUBST1_TAC o SYM) >>
     qpat_x_assum `C.comp X A Cc n f = h` (SUBST1_TAC o SYM) >>
     qpat_assum `!A B Cc D f g h. _ ==> _`
       (qspecl_then [`X`,`A`,`Cc`,`D`,`f`,`n`,`t`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC [] >> disch_then (SUBST1_TAC o SYM) >>
     qpat_assum `!A B Cc D f g h. _ ==> _`
       (qspecl_then [`X`,`A`,`B`,`D`,`f`,`m`,`s`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC [] >> disch_then (SUBST1_TAC o SYM) >>
     ASM_REWRITE_TAC []) >>
  ASM_REWRITE_TAC [] >>
  irule fagt_A_19_aux_coslice_po >> ASM_REWRITE_TAC [] >> metis_tac[]
QED

(* aux for A.19: part 2, Graphs and GraphsTG *)
Theorem fagt_A_19_aux_graphs:
  (!(A : ('a,'b) graph) B C f g D f' g'.
     wf_graph A /\ wf_graph B /\ wf_graph C /\ is_gmor A B f /\ is_gmor A C g /\
     gpo A B C f g D f' g' ==>
     is_pushout Graphs (A,B,C,D) (f,g) (f',g')) /\
  (!(TG : ('a,'b) graph) (A : ('a,'b) graph) B C f g D f' g' tA tB tC.
     wf_graph TG /\ wf_graph A /\ wf_graph B /\ wf_graph C /\
     is_gmor A B f /\ is_gmor A C g /\ gpo A B C f g D f' g' /\
     is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG A tA C tC g ==>
     is_pushout (GraphsTG TG)
       ((A,tA),(B,tB),(C,tC),(D,gmed B C D f' g' tC tB)) (f,g) (f',g'))
Proof
  metis_tac[fagt_2_17]
QED

(* Fact A.19 p335 l26 | deps: Def A.17, Fact 2.17, Def A.4, Def A.5, Def A.7 | proof: own *)
Theorem fagt_A_19:
  ((!(A : ('a,'b) graph) B C f g D f' g'.
       wf_graph A /\ wf_graph B /\ wf_graph C /\ is_gmor A B f /\ is_gmor A C g /\
       gpo A B C f g D f' g' ==>
       is_pushout Graphs (A,B,C,D) (f,g) (f',g')) /\
    (!(TG : ('a,'b) graph) (A : ('a,'b) graph) B C f g D f' g' tA tB tC.
       wf_graph TG /\ wf_graph A /\ wf_graph B /\ wf_graph C /\
       is_gmor A B f /\ is_gmor A C g /\ gpo A B C f g D f' g' /\
       is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG A tA C tC g ==>
       is_pushout (GraphsTG TG)
         ((A,tA),(B,tB),(C,tC),(D,gmed B C D f' g' tC tB)) (f,g) (f',g'))) /\
  (!(C : ('o1,'m1) cat) (E : ('o2,'m2) cat)
      A B Cc D f g f' g' A' B' Cc' D' h k h' k'.
      is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
      is_pushout E (A',B',Cc',D') (h,k) (h',k') ==>
      is_pushout (prod_cat C E) ((A,A'),(B,B'),(Cc,Cc'),(D,D'))
        ((f,h),(g,k)) ((f',h'),(g',k'))) /\
  (!(C : ('o,'m) cat) X A B Cc D m n s t f g h.
      is_category C /\ is_pushout C (A,B,Cc,D) (m,n) (t,s) /\
      X IN C.obj /\ f IN C.hom A X /\ g IN C.hom B X /\ h IN C.hom Cc X /\
      C.comp A B X g m = f /\ C.comp A Cc X h n = f ==>
      ?d. d IN C.hom D X /\ C.comp B D X d s = g /\ C.comp Cc D X d t = h /\
          is_pushout (slice_cat C X) ((A,f),(B,g),(Cc,h),(D,d))
            (((A,f),(m,(B,g))), ((A,f),(n,(Cc,h))))
            (((Cc,h),(t,(D,d))), ((B,g),(s,(D,d))))) /\
  (!(C : ('o,'m) cat) X A B Cc D m n s t f g h.
      is_category C /\ is_pushout C (A,B,Cc,D) (m,n) (t,s) /\
      X IN C.obj /\ f IN C.hom X A /\ g IN C.hom X B /\ h IN C.hom X Cc /\
      C.comp X A B m f = g /\ C.comp X A Cc n f = h ==>
      C.comp X Cc D t h = C.comp X B D s g /\
      is_pushout (coslice_cat C X)
        ((A,f),(B,g),(Cc,h),(D,C.comp X B D s g))
        (((A,f),(m,(B,g))), ((A,f),(n,(Cc,h))))
        (((Cc,h),(t,(D,C.comp X B D s g))), ((B,g),(s,(D,C.comp X B D s g)))))
Proof
  REWRITE_TAC [fagt_A_19_aux_graphs, fagt_A_19_aux_prod, fagt_A_19_aux_slice,
               fagt_A_19_aux_coslice]
QED
