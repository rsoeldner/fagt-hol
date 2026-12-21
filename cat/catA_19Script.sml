Theory catA_19

Ancestors catA_1 catA_1b catA_28c3 graph2_3 graph2_2 pred_set pair

(* Fact A.19(4) p335 l30 | deps: Def A.17, Def A.4 | proof: own *)
Theorem fagt_A_19_prod:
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

(* Fact A.19(5) p335 l33 | deps: Def A.17, Def A.5 | proof: own *)
Theorem fagt_A_19_slice:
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

(* Fact A.19(5) p336 l3 | deps: Def A.17, Def A.7 | proof: own *)
Theorem fagt_A_19_coslice:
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

(* Fact A.19(2) p335 l26 | deps: Def A.17, Fact 2.17, Def 2.16 | proof: elsewhere *)
Theorem fagt_A_19_graphs:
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

(* aux for A.19(1): the transitive closure of Kern(f) and Kern(g) on A *)
Definition setpo_sim_def:
  setpo_sim A (f : 'a -> 'a) (g : 'a -> 'a) =
    TC (\x y. x IN A /\ y IN A /\ (f x = f y \/ g x = g y))
End

(* aux for A.19(1): the chosen representative of the class [a] *)
Definition setpo_cls_def:
  setpo_cls A f g a = @a'. setpo_sim A f g a a'
End

(* aux for A.19(1): D = A/~ + B\f(A) + C\g(A), tagged into 'a by i *)
Definition setpo_obj_def:
  setpo_obj (i : 'a + 'a + 'a -> 'a) A B C f g =
    IMAGE (\a. i (INL (setpo_cls A f g a))) A UNION
    IMAGE (\b. i (INR (INL b))) (B DIFF IMAGE f A) UNION
    IMAGE (\c. i (INR (INR c))) (C DIFF IMAGE g A)
End

(* aux for A.19(1): f' : C -> D *)
Definition setpo_left_def:
  setpo_left (i : 'a + 'a + 'a -> 'a) A C f g c =
    if c IN C then
      if ?a. a IN A /\ g a = c
      then i (INL (setpo_cls A f g (@a. a IN A /\ g a = c)))
      else i (INR (INR c))
    else ARB
End

(* aux for A.19(1): g' : B -> D *)
Definition setpo_right_def:
  setpo_right (i : 'a + 'a + 'a -> 'a) A B f g b =
    if b IN B then
      if ?a. a IN A /\ f a = b
      then i (INL (setpo_cls A f g (@a. a IN A /\ f a = b)))
      else i (INR (INL b))
    else ARB
End

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_sim_in:
  !x y. setpo_sim A f g x y ==> x IN A /\ y IN A
Proof
  simp[setpo_sim_def] >> ho_match_mp_tac relationTheory.TC_INDUCT >> rw[]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_sim_base:
  x IN A /\ y IN A /\ (f x = f y \/ g x = g y) ==> setpo_sim A f g x y
Proof
  rw[setpo_sim_def] >> irule relationTheory.TC_SUBSET >> simp[]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_sim_sym:
  !x y. setpo_sim A f g x y ==> setpo_sim A f g y x
Proof
  simp[setpo_sim_def] >> ho_match_mp_tac relationTheory.TC_INDUCT >> rw[]
  >- (irule relationTheory.TC_SUBSET >> simp[])
  >- (irule relationTheory.TC_SUBSET >> simp[])
  >> metis_tac[relationTheory.TC_RULES]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_sim_trans:
  setpo_sim A f g x y /\ setpo_sim A f g y z ==> setpo_sim A f g x z
Proof
  metis_tac[setpo_sim_def, relationTheory.TC_RULES]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_cls:
  a IN A ==> setpo_sim A f g a (setpo_cls A f g a)
Proof
  rw[setpo_cls_def] >> SELECT_ELIM_TAC >> metis_tac[fagt_A_19_aux_sim_base]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_cls_eq:
  a IN A /\ b IN A ==>
  (setpo_cls A f g a = setpo_cls A f g b <=> setpo_sim A f g a b)
Proof
  rw[EQ_IMP_THM]
  >- metis_tac[fagt_A_19_aux_cls, fagt_A_19_aux_sim_sym, fagt_A_19_aux_sim_trans]
  >> rw[setpo_cls_def] >> AP_TERM_TAC >> rw[FUN_EQ_THM] >>
  metis_tac[fagt_A_19_aux_sim_sym, fagt_A_19_aux_sim_trans]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_link:
  a IN A ==> EQC (po_rel A f g) (INL (f a)) (INR (g a))
Proof
  rw[] >> irule relationTheory.EQC_R >> rw[po_rel_def] >> metis_tac[]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_sim_eqc:
  !x y. setpo_sim A f g x y ==> EQC (po_rel A f g) (INL (f x)) (INL (f y))
Proof
  simp[setpo_sim_def] >> ho_match_mp_tac relationTheory.TC_INDUCT >> rw[]
  >- simp[relationTheory.EQC_REFL]
  >- metis_tac[fagt_A_19_aux_link, relationTheory.EQC_SYM, relationTheory.EQC_TRANS]
  >> metis_tac[relationTheory.EQC_TRANS]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_right:
  (!x. x IN A ==> f x IN B) /\ b IN B ==>
  (?a. a IN A /\ f a = b /\
       setpo_right i A B f g b = i (INL (setpo_cls A f g a))) \/
  ((!a. a IN A ==> f a <> b) /\ setpo_right i A B f g b = i (INR (INL b)))
Proof
  rw[setpo_right_def] >> metis_tac[]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_left:
  (!x. x IN A ==> g x IN C) /\ c IN C ==>
  (?a. a IN A /\ g a = c /\
       setpo_left i A C f g c = i (INL (setpo_cls A f g a))) \/
  ((!a. a IN A ==> g a <> c) /\ setpo_left i A C f g c = i (INR (INR c)))
Proof
  rw[setpo_left_def] >> metis_tac[]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_right_f:
  (!x. x IN A ==> f x IN B) /\ a IN A ==>
  setpo_right i A B f g (f a) = i (INL (setpo_cls A f g a))
Proof
  rw[setpo_right_def] >- (SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
    rw[] >> AP_TERM_TAC >> AP_TERM_TAC >>
    metis_tac[fagt_A_19_aux_cls_eq, fagt_A_19_aux_sim_base]) >>
  metis_tac[]
QED

(* aux for A.19(1) *)
Theorem fagt_A_19_aux_left_g:
  (!x. x IN A ==> g x IN C) /\ a IN A ==>
  setpo_left i A C f g (g a) = i (INL (setpo_cls A f g a))
Proof
  rw[setpo_left_def] >- (SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
    rw[] >> AP_TERM_TAC >> AP_TERM_TAC >>
    metis_tac[fagt_A_19_aux_cls_eq, fagt_A_19_aux_sim_base]) >>
  metis_tac[]
QED

(* aux for A.19(1): every element of B + C has one of the three shapes *)
Theorem fagt_A_19_aux_shape:
  (!x. x IN A ==> f x IN B) /\ (!x. x IN A ==> g x IN C) /\ po_ok B C u ==>
  (?a. a IN A /\ EQC (po_rel A f g) u (INL (f a)) /\
       po_val (setpo_left i A C f g) (setpo_right i A B f g) u =
       i (INL (setpo_cls A f g a))) \/
  (?b. u = INL b /\ b IN B /\ (!a. a IN A ==> f a <> b) /\
       po_val (setpo_left i A C f g) (setpo_right i A B f g) u = i (INR (INL b))) \/
  (?c. u = INR c /\ c IN C /\ (!a. a IN A ==> g a <> c) /\
       po_val (setpo_left i A C f g) (setpo_right i A B f g) u = i (INR (INR c)))
Proof
  Cases_on `u` >> rw[po_ok_def, po_val_def]
  >- (drule_all fagt_A_19_aux_right >> rw[] >> metis_tac[relationTheory.EQC_REFL])
  >> qpat_x_assum `!x. x IN A ==> f x IN B` kall_tac >>
  drule_all fagt_A_19_aux_left >> rw[] >>
  metis_tac[fagt_A_19_aux_link, relationTheory.EQC_SYM]
QED

(* aux for A.19(1): equal images in D come from related elements *)
Theorem fagt_A_19_aux_fwd:
  (!x y. i x = i y ==> x = y) /\
  (!x. x IN A ==> f x IN B) /\ (!x. x IN A ==> g x IN C) /\
  po_ok B C u /\ po_ok B C v /\
  po_val (setpo_left i A C f g) (setpo_right i A B f g) u =
  po_val (setpo_left i A C f g) (setpo_right i A B f g) v ==>
  EQC (po_rel A f g) u v
Proof
  strip_tac >>
  qspecl_then [`v`,`i`,`g`,`f`,`C`,`B`,`A`] mp_tac
    (GEN_ALL fagt_A_19_aux_shape) >>
  qspecl_then [`u`,`i`,`g`,`f`,`C`,`B`,`A`] mp_tac
    (GEN_ALL fagt_A_19_aux_shape) >>
  ASM_REWRITE_TAC [] >> rpt strip_tac >> rfs[] >>
  res_tac >> fs[] >> rw[relationTheory.EQC_REFL] >>
  `a' IN A /\ a IN A` by simp[] >>
  `setpo_sim A f g a a'` by metis_tac[fagt_A_19_aux_cls_eq] >>
  metis_tac[fagt_A_19_aux_sim_eqc, relationTheory.EQC_SYM,
            relationTheory.EQC_TRANS]
QED

(* aux for A.19(1): the stated D, f', g' satisfy the quotient description of Fact 2.17 *)
Theorem fagt_A_19_aux_spo:
  (!x y. i x = i y ==> x = y) /\
  (!x. x IN A ==> f x IN B) /\ (!x. x IN A ==> g x IN C) ==>
  spo A B C f g (setpo_obj i A B C f g) (setpo_left i A C f g)
      (setpo_right i A B f g)
Proof
  strip_tac >> rw[spo_def]
  >- (drule_all fagt_A_19_aux_left >> rw[setpo_obj_def] >> metis_tac[])
  >- (drule_all fagt_A_19_aux_right >> rw[setpo_obj_def] >> metis_tac[])
  >- rw[setpo_left_def]
  >- rw[setpo_right_def]
  >- (fs[setpo_obj_def]
      >- (disj1_tac >> qexists_tac `f a` >> simp[fagt_A_19_aux_right_f])
      >- (disj1_tac >> qexists_tac `b` >> rw[setpo_right_def] >> metis_tac[])
      >> disj2_tac >> qexists_tac `c` >> rw[setpo_left_def] >> metis_tac[])
  >> eq_tac
  >- metis_tac[fagt_A_19_aux_fwd]
  >> metis_tac[spo_aux_1, fagt_A_19_aux_right_f, fagt_A_19_aux_left_g]
QED

(* aux for A.19(1): a tagging of three copies of 'a into 'a *)
Theorem fagt_A_19_aux_tag:
  INFINITE univ(:'a) ==> ?i : 'a + 'a + 'a -> 'a. !x y. i x = i y ==> x = y
Proof
  strip_tac >> drule fagt_2_17_aux_sum >> strip_tac >>
  qexists_tac `\u. case u of INL a => i (INL a) | INR v => i (INR (i v))` >>
  Cases >> Cases >> simp[] >>
  metis_tac[sumTheory.INR_neq_INL, sumTheory.INR_11, sumTheory.INL_11]
QED

(* Fact A.19(1) p335 l8 | deps: Def A.17, Fact 2.17, Def 2.16 | proof: own *)
Theorem fagt_A_19_sets:
  !(i : 'a + 'a + 'a -> 'a) A B C f g.
    (!x y. i x = i y ==> x = y) /\
    f IN Sets.hom A B /\ g IN Sets.hom A C ==>
    (!x y. setpo_sim A f g x y <=>
           TC (\a1 a2. a1 IN A /\ a2 IN A /\ (f a1 = f a2 \/ g a1 = g a2)) x y) /\
    (!x. x IN A ==> setpo_sim A f g x x) /\
    (!x y. setpo_sim A f g x y ==> setpo_sim A f g y x) /\
    (!x y z. setpo_sim A f g x y /\ setpo_sim A f g y z ==> setpo_sim A f g x z) /\
    is_pushout Sets (A,B,C,setpo_obj i A B C f g) (f,g)
      (setpo_left i A C f g, setpo_right i A B f g)
Proof
  rpt gen_tac >> strip_tac >>
  `(!x. x IN A ==> f x IN B) /\ (!x. x IN A ==> g x IN C)` by fs[Sets_def] >>
  rpt conj_tac
  >- simp[setpo_sim_def]
  >- metis_tac[fagt_A_19_aux_sim_base]
  >- metis_tac[fagt_A_19_aux_sim_sym]
  >- metis_tac[fagt_A_19_aux_sim_trans]
  >> irule spo_sets_pushout >> simp[] >>
  irule fagt_A_19_aux_spo >> simp[]
QED

(* Fact A.19(1) p335 l8, existence form | deps: Def A.17, Fact 2.17 | proof: own *)
Theorem fagt_A_19_sets_exists:
  INFINITE univ(:'a) ==>
  ?i : 'a + 'a + 'a -> 'a.
    (!x y. i x = i y ==> x = y) /\
    !A B C f g. f IN Sets.hom A B /\ g IN Sets.hom A C ==>
      is_pushout Sets (A,B,C,setpo_obj i A B C f g) (f,g)
        (setpo_left i A C f g, setpo_right i A B f g)
Proof
  strip_tac >> drule fagt_A_19_aux_tag >> strip_tac >>
  qexists_tac `i` >> metis_tac[fagt_A_19_sets]
QED
