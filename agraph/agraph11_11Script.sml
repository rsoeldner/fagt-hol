Theory agraph11_11

Ancestors agraph11_10 agraph11_9 agraph11_8 agraph11_7 agraph11_5 agraph11_3 agraph11_3c6 agraph11_3c5
  agraph11_3c4 agraph11_3c3 agraph11_3c2 agraph11_3c1 agraph11_3c0 agraph4_11c9 agraph4_11c8 agraph9_19u1 agraph8_14 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1
  catA_48c3 catA_14c1 catA_4 catA_3 hlr4_26c1 hlr4_4 hlr4_1 algB_11_2 algB_11_1 algB_9 algB_8 algB_7 algB_1
  graph2_2b graph2_2 catA_1 pred_set list

(* aux for 11.11: C with every morphism tagged by its domain and codomain *)
Definition tag_cat_def:
  tag_cat C =
    <| obj := C.obj ;
       hom := (\A B. {h | ?f. h = (A,(f,B)) /\ f IN C.hom A B}) ;
       id := (\A. (A,(C.id A,A))) ;
       comp := (\A B Cc g f.
                  (A,(C.comp A B Cc (FST (SND g)) (FST (SND f)),Cc))) |>
End

(* aux for 11.11 *)
Theorem fagt_11_11_aux_1:
  (tag_cat C).obj = C.obj /\
  (!h A B. h IN (tag_cat C).hom A B <=> ?f. h = (A,(f,B)) /\ f IN C.hom A B) /\
  (!A. (tag_cat C).id A = (A,(C.id A,A))) /\
  (!A B Cc g f. (tag_cat C).comp A B Cc g f =
                (A,(C.comp A B Cc (FST (SND g)) (FST (SND f)),Cc)))
Proof
  simp[tag_cat_def]
QED

(* aux for 11.11 *)
Theorem fagt_11_11_aux_2:
  !C D X P. (?!x. x IN (tag_cat C).hom D X /\ P x) <=>
            (?!f. f IN C.hom D X /\ P (D,(f,X)))
Proof
  simp[EXISTS_UNIQUE_THM, fagt_11_11_aux_1, PULL_EXISTS] >> metis_tac[]
QED

(* aux for 11.11 *)
Theorem fagt_11_11_aux_3:
  !C. is_category C ==> is_category (tag_cat C)
Proof
  rw[fagt_2_10_def, fagt_11_11_aux_1] >> simp[]
QED

(* aux for 11.11 *)
Theorem fagt_11_11_aux_4:
  !C A B f. mono (tag_cat C) A B (A,(f,B)) <=> mono C A B f
Proof
  simp[fagt_A_12_def, fagt_11_11_aux_1, PULL_EXISTS]
QED

(* aux for 11.11 *)
Theorem fagt_11_11_aux_5:
  !C A B h. iso (tag_cat C) A B h <=> ?i. h = (A,(i,B)) /\ iso C A B i
Proof
  simp[fagt_A_9_def, fagt_11_11_aux_1, PULL_EXISTS] >> rpt gen_tac >>
  eq_tac >> strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 11.11 *)
Theorem fagt_11_11_aux_6:
  !C A B Cc D m f n g.
    is_pushout (tag_cat C) (A,B,Cc,D) ((A,(m,B)),(A,(f,Cc))) ((Cc,(n,D)),(B,(g,D))) <=>
    is_pushout C (A,B,Cc,D) (m,f) (n,g)
Proof
  simp[fagt_2_16_def, fagt_11_11_aux_2] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS]
QED

(* aux for 11.11 *)
Theorem fagt_11_11_aux_7:
  !C A B Cc D f g f' g'.
    is_pullback (tag_cat C) (A,B,Cc,D) ((Cc,(f,D)),(B,(g,D))) ((A,(f',B)),(A,(g',Cc))) <=>
    is_pullback C (A,B,Cc,D) (f,g) (f',g')
Proof
  simp[fagt_2_22_def, fagt_11_11_aux_2] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS]
QED

(* aux for 11.11 *)
Theorem fagt_11_11_aux_8:
  !C A B Cc D m f g n.
    is_van_kampen_square C A B Cc D m f g n ==>
    is_van_kampen_square (tag_cat C) A B Cc D (A,(m,B)) (A,(f,Cc)) (B,(g,D)) (Cc,(n,D))
Proof
  rpt gen_tac >> simp[fagt_4_1_def, fagt_11_11_aux_6] >> strip_tac >>
  rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
  gvs[fagt_11_11_aux_1, fagt_11_11_aux_6, fagt_11_11_aux_7] >>
  last_x_assum irule >> simp[] >> metis_tac[]
QED

(* aux for 11.11: a VK square with the legs swapped *)
Theorem fagt_11_11_aux_9:
  !C A B Cc D m f g n.
    is_category C /\ is_van_kampen_square C A B Cc D m f g n ==>
    is_van_kampen_square C A Cc B D f m n g
Proof
  rpt gen_tac >> strip_tac >> pop_assum mp_tac >>
  rw[fagt_4_1_def] >> metis_tac[fagt_4_26_c1]
QED

(* aux for 11.11: the sides of a pushout of the tagged category *)
Theorem fagt_11_11_aux_10:
  !C A B Cc D m f n g.
    is_pushout (tag_cat C) (A,B,Cc,D) (m,f) (n,g) ==>
    ?m0 f0 n0 g0. m = (A,(m0,B)) /\ f = (A,(f0,Cc)) /\ n = (Cc,(n0,D)) /\
                  g = (B,(g0,D)) /\ is_pushout C (A,B,Cc,D) (m0,f0) (n0,g0)
Proof
  rpt strip_tac >>
  `?m0 f0 n0 g0. m = (A,(m0,B)) /\ f = (A,(f0,Cc)) /\ n = (Cc,(n0,D)) /\
                 g = (B,(g0,D))` by
    (fs[fagt_2_16_def, fagt_11_11_aux_1] >> metis_tac[]) >>
  gvs[fagt_11_11_aux_6]
QED

(* aux for 11.11: the sides of a pullback of the tagged category *)
Theorem fagt_11_11_aux_11:
  !C A B Cc D f g f' g'.
    is_pullback (tag_cat C) (A,B,Cc,D) (f,g) (f',g') ==>
    ?f0 g0 f1 g1. f = (Cc,(f0,D)) /\ g = (B,(g0,D)) /\ f' = (A,(f1,B)) /\
                  g' = (A,(g1,Cc)) /\ is_pullback C (A,B,Cc,D) (f0,g0) (f1,g1)
Proof
  rpt strip_tac >>
  `?f0 g0 f1 g1. f = (Cc,(f0,D)) /\ g = (B,(g0,D)) /\ f' = (A,(f1,B)) /\
                 g' = (A,(g1,Cc))` by
    (fs[fagt_2_22_def, fagt_11_11_aux_1] >> metis_tac[]) >>
  gvs[fagt_11_11_aux_7]
QED

(* aux for 11.11: M-morphisms are monomorphisms (Fact A.14) *)
Theorem fagt_11_11_aux_12:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B m.
    is_attr_graph_sig GSIG DSIG /\ (A,(m,B)) IN agsig_M GSIG DSIG ==>
    mono (AGSIG_Alg GSIG DSIG) A B m
Proof
  rpt strip_tac >> drule_all fagt_11_8_aux_34 >> strip_tac >>
  simp[fagt_11_2_cat_def] >> irule (CONJUNCT1 fagt_A_14_c1) >> simp[]
QED

(* aux for 11.11: pushouts along M exist, on either side *)
Theorem fagt_11_11_aux_13:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc m f.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    m IN (AGSIG_Alg GSIG DSIG).hom A B /\ f IN (AGSIG_Alg GSIG DSIG).hom A Cc /\
    ((A,(m,B)) IN agsig_M GSIG DSIG \/ (A,(f,Cc)) IN agsig_M GSIG DSIG) ==>
    ?D n g. is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g)
Proof
  rpt strip_tac
  >- (drule (CONJUNCT1 fagt_11_8) >> disch_then drule_all >> metis_tac[]) >>
  drule (CONJUNCT1 fagt_11_8) >>
  disch_then (qspecl_then [`GSIG`,`DSIG`,`A`,`Cc`,`B`,`f`,`m`] mp_tac) >>
  simp[] >> strip_tac >> metis_tac[fagt_2_27_aux_6]
QED

(* aux for 11.11: M is closed under pushouts, on either side *)
Theorem fagt_11_11_aux_14:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g) ==>
    ((A,(m,B)) IN agsig_M GSIG DSIG ==> (Cc,(n,D)) IN agsig_M GSIG DSIG) /\
    ((A,(f,Cc)) IN agsig_M GSIG DSIG ==> (B,(g,D)) IN agsig_M GSIG DSIG)
Proof
  rpt strip_tac
  >- (drule (CONJUNCT2 (CONJUNCT2 fagt_11_8)) >> disch_then irule >> metis_tac[]) >>
  drule (CONJUNCT2 (CONJUNCT2 fagt_11_8)) >> disch_then irule >>
  metis_tac[fagt_2_27_aux_6]
QED

(* aux for 11.11: M is closed under pullbacks, on either side *)
Theorem fagt_11_11_aux_15:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D f g f' g'.
    INFINITE univ(:'a) /\
    is_pullback (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (f,g) (f',g') ==>
    ((Cc,(f,D)) IN agsig_M GSIG DSIG ==> (A,(f',B)) IN agsig_M GSIG DSIG) /\
    ((B,(g,D)) IN agsig_M GSIG DSIG ==> (A,(g',Cc)) IN agsig_M GSIG DSIG)
Proof
  rpt strip_tac
  >- (drule (CONJUNCT2 (CONJUNCT2 fagt_11_9)) >>
      disch_then (qspecl_then [`GSIG`,`DSIG`,`A`,`B`,`Cc`,`D`,`f'`,`g'`,`g`,`f`] mp_tac) >>
      fs[fagt_11_7_aux_2]) >>
  drule (CONJUNCT2 (CONJUNCT2 fagt_11_9)) >>
  disch_then (qspecl_then [`GSIG`,`DSIG`,`A`,`Cc`,`B`,`D`,`g'`,`f'`,`f`,`g`] mp_tac) >>
  fs[fagt_11_7_aux_2] >> metis_tac[fagt_2_27_aux_5]
QED

(* aux for 11.11: pushouts along M are VK squares, on either side *)
Theorem fagt_11_11_aux_16:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g) /\
    ((A,(m,B)) IN agsig_M GSIG DSIG \/ (A,(f,Cc)) IN agsig_M GSIG DSIG) ==>
    is_van_kampen_square (AGSIG_Alg GSIG DSIG) A B Cc D m f g n
Proof
  rpt strip_tac >- (irule fagt_11_10 >> simp[]) >>
  irule fagt_11_11_aux_9 >>
  conj_tac >- simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
  irule fagt_11_10 >> simp[] >> metis_tac[fagt_2_27_aux_6]
QED

(* aux for 11.11: (AGSIG-Alg, M) is an adhesive HLR category *)
Theorem fagt_11_11_aux_17:
  !(GSIG : ('o,'s) alg_sig) DSIG.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG ==>
    is_adhesive_hlr_category
      (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
      (agsig_M GSIG DSIG)
Proof
  rpt strip_tac >> rewrite_tac[fagt_4_9_def] >> rpt conj_tac
  (* 1 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      simp[fagt_11_11_aux_4] >> irule fagt_11_11_aux_12 >> simp[])
  (* 2 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1, fagt_11_11_aux_5] >> strip_tac >>
      gvs[] >>
      irule (cj 2 (SIMP_RULE (srw_ss()) [LET_THM] fagt_11_7)) >> simp[])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      irule (cj 3 (SIMP_RULE (srw_ss()) [LET_THM] fagt_11_7)) >> simp[])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      irule (cj 4 (SIMP_RULE (srw_ss()) [LET_THM] fagt_11_7)) >> simp[] >>
      metis_tac[])
  (* 3 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      qspecl_then [`GSIG`,`DSIG`,`A`,`B`,`Cc`,`f'`,`f''`] mp_tac fagt_11_11_aux_13 >>
      simp[] >> strip_tac >>
      qexistsl_tac [`D`,`(Cc,(n,D))`,`(B,(g,D))`] >> simp[fagt_11_11_aux_6])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      qspecl_then [`GSIG`,`DSIG`,`B`,`Cc`,`D`,`f''`,`f'`] mp_tac
        (UNDISCH (CONJUNCT1 fagt_11_9)) >>
      simp[] >> strip_tac >>
      qexistsl_tac [`A`,`(A,(m,B))`,`(A,(f,Cc))`] >> simp[fagt_11_11_aux_7])
  >- (rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
      gvs[] >> metis_tac[fagt_11_11_aux_14])
  >- (rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_11 >> strip_tac >>
      gvs[] >> metis_tac[fagt_11_11_aux_15])
  (* 4 *)
  >> rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
  gvs[] >> irule fagt_11_11_aux_8 >> irule fagt_11_11_aux_16 >> simp[]
QED

(* aux for 11.11: a full, faithful and essentially surjective functor, by its two maps *)
Definition equiv_fun_def:
  equiv_fun C D Fo Fm <=>
    (!A. A IN C.obj ==> Fo A IN D.obj) /\
    (!A B Cc f g. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc ==>
       Fm A Cc (C.comp A B Cc g f) =
       D.comp (Fo A) (Fo B) (Fo Cc) (Fm B Cc g) (Fm A B f)) /\
    (!A B. A IN C.obj /\ B IN C.obj ==>
       BIJ (Fm A B) (C.hom A B) (D.hom (Fo A) (Fo B))) /\
    (!X. X IN D.obj ==> ?A i. A IN C.obj /\ iso D (Fo A) X i)
End

(* aux for 11.11 *)
Theorem fagt_11_11_aux_18:
  !C D Fo Fm. equiv_fun C D Fo Fm ==>
    (!A. A IN C.obj ==> Fo A IN D.obj) /\
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       Fm A B f IN D.hom (Fo A) (Fo B)) /\
    (!A B f g. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\ g IN C.hom A B /\
       Fm A B f = Fm A B g ==> f = g) /\
    (!A B h. A IN C.obj /\ B IN C.obj /\ h IN D.hom (Fo A) (Fo B) ==>
       ?f. f IN C.hom A B /\ Fm A B f = h) /\
    (!A B Cc f g. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc ==>
       Fm A Cc (C.comp A B Cc g f) =
       D.comp (Fo A) (Fo B) (Fo Cc) (Fm B Cc g) (Fm A B f))
Proof
  rpt gen_tac >> simp[equiv_fun_def, BIJ_DEF, INJ_DEF, SURJ_DEF] >> strip_tac >>
  rpt conj_tac >> metis_tac[]
QED

(* aux for 11.11: the functor on the opposite categories *)
Theorem fagt_11_11_aux_19:
  !C D Fo Fm. equiv_fun C D Fo Fm ==>
    equiv_fun (op_cat C) (op_cat D) Fo (\A B. Fm B A)
Proof
  rpt gen_tac >> simp[equiv_fun_def, op_cat_def] >> strip_tac >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `A` >> fs[fagt_A_9_def] >> metis_tac[]
QED

(* aux for 11.11: equal composites have equal images *)
Theorem fagt_11_11_aux_20:
  !C D Fo Fm X Y Y' Z f g f' g'.
    equiv_fun C D Fo Fm /\
    X IN C.obj /\ Y IN C.obj /\ Y' IN C.obj /\ Z IN C.obj /\
    f IN C.hom X Y /\ g IN C.hom Y Z /\ f' IN C.hom X Y' /\ g' IN C.hom Y' Z /\
    C.comp X Y Z g f = C.comp X Y' Z g' f' ==>
    D.comp (Fo X) (Fo Y) (Fo Z) (Fm Y Z g) (Fm X Y f) =
    D.comp (Fo X) (Fo Y') (Fo Z) (Fm Y' Z g') (Fm X Y' f')
Proof
  rpt strip_tac >> drule fagt_11_11_aux_18 >> strip_tac >> metis_tac[]
QED

(* aux for 11.11: composites with equal images are equal *)
Theorem fagt_11_11_aux_21:
  !C D Fo Fm X Y Y' Z f g f' g'.
    is_category C /\ equiv_fun C D Fo Fm /\
    X IN C.obj /\ Y IN C.obj /\ Y' IN C.obj /\ Z IN C.obj /\
    f IN C.hom X Y /\ g IN C.hom Y Z /\ f' IN C.hom X Y' /\ g' IN C.hom Y' Z /\
    D.comp (Fo X) (Fo Y) (Fo Z) (Fm Y Z g) (Fm X Y f) =
    D.comp (Fo X) (Fo Y') (Fo Z) (Fm Y' Z g') (Fm X Y' f') ==>
    C.comp X Y Z g f = C.comp X Y' Z g' f'
Proof
  rpt strip_tac >> drule fagt_11_11_aux_18 >> strip_tac >>
  `C.comp X Y Z g f IN C.hom X Z /\ C.comp X Y' Z g' f' IN C.hom X Z` by
    metis_tac[fagt_8_14_aux_cat_comp] >>
  `Fm X Z (C.comp X Y Z g f) = Fm X Z (C.comp X Y' Z g' f')` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 11.11: a composite with an image, read back *)
Theorem fagt_11_11_aux_22:
  !C D Fo Fm X Y Z f g h.
    is_category C /\ equiv_fun C D Fo Fm /\
    X IN C.obj /\ Y IN C.obj /\ Z IN C.obj /\
    f IN C.hom X Y /\ g IN C.hom Y Z /\ h IN C.hom X Z /\
    D.comp (Fo X) (Fo Y) (Fo Z) (Fm Y Z g) (Fm X Y f) = Fm X Z h ==>
    C.comp X Y Z g f = h
Proof
  rpt strip_tac >> drule fagt_11_11_aux_18 >> strip_tac >>
  `C.comp X Y Z g f IN C.hom X Z` by metis_tac[fagt_8_14_aux_cat_comp] >>
  `Fm X Z (C.comp X Y Z g f) = Fm X Z h` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 11.11: the functor reflects pushouts *)
Theorem fagt_11_11_aux_23:
  !C D Fo Fm A B Cc D0 f g f' g'.
    is_category C /\ equiv_fun C D Fo Fm /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D0 IN C.obj /\
    f IN C.hom A B /\ g IN C.hom A Cc /\ f' IN C.hom Cc D0 /\ g' IN C.hom B D0 /\
    is_pushout D (Fo A,Fo B,Fo Cc,Fo D0) (Fm A B f,Fm A Cc g)
                 (Fm Cc D0 f',Fm B D0 g') ==>
    is_pushout C (A,B,Cc,D0) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_11_11_aux_18 >> strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  `C.comp A Cc D0 f' g = C.comp A B D0 g' f` by
    (irule fagt_11_11_aux_21 >> asm_rewrite_tac[] >> metis_tac[]) >>
  asm_rewrite_tac[fagt_2_16_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`Fo X`,`Fm B X h`,`Fm Cc X k`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac >- metis_tac[] >- metis_tac[] >- metis_tac[] >>
      irule fagt_11_11_aux_20 >> asm_rewrite_tac[] >> metis_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >> conj_tac
  >- (`?x0. x0 IN C.hom D0 X /\ Fm D0 X x0 = x` by metis_tac[] >>
      qexists_tac `x0` >> asm_rewrite_tac[] >> conj_tac >>
      irule fagt_11_11_aux_22 >> asm_rewrite_tac[] >> metis_tac[]) >>
  qx_genl_tac [`u`,`v`] >> strip_tac >>
  `Fm D0 X u IN D.hom (Fo D0) (Fo X) /\ Fm D0 X v IN D.hom (Fo D0) (Fo X)` by
    metis_tac[] >>
  `Fm D0 X u = Fm D0 X v` by
    (first_x_assum irule >> asm_rewrite_tac[] >>
     `!w. w IN C.hom D0 X ==>
          D.comp (Fo B) (Fo D0) (Fo X) (Fm D0 X w) (Fm B D0 g') =
            Fm B X (C.comp B D0 X w g') /\
          D.comp (Fo Cc) (Fo D0) (Fo X) (Fm D0 X w) (Fm Cc D0 f') =
            Fm Cc X (C.comp Cc D0 X w f')` by metis_tac[] >>
     metis_tac[]) >>
  metis_tac[]
QED

(* aux for 11.11: cancelling an isomorphism on the left *)
Theorem fagt_11_11_aux_24:
  !C X Y Z i j h.
    is_category C /\ X IN C.obj /\ Y IN C.obj /\ Z IN C.obj /\
    i IN C.hom Y X /\ j IN C.hom X Y /\ C.comp X Y X i j = C.id X /\
    h IN C.hom Z X ==>
    C.comp Z Y X i (C.comp Z X Y j h) = h
Proof
  rpt strip_tac >>
  `C.comp Z X X (C.comp X Y X i j) h = C.comp Z Y X i (C.comp Z X Y j h)` by
    (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
  `C.comp Z X X (C.id X) h = h` by metis_tac[fagt_2_10_def] >>
  metis_tac[]
QED

(* aux for 11.11: the functor preserves pushouts *)
Theorem fagt_11_11_aux_25:
  !C D Fo Fm A B Cc D0 f g f' g'.
    is_category C /\ is_category D /\ equiv_fun C D Fo Fm /\
    is_pushout C (A,B,Cc,D0) (f,g) (f',g') ==>
    is_pushout D (Fo A,Fo B,Fo Cc,Fo D0) (Fm A B f,Fm A Cc g)
                 (Fm Cc D0 f',Fm B D0 g')
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_11_11_aux_18 >> strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  rewrite_tac[fagt_2_16_def] >> rpt conj_tac
  >- metis_tac[] >- metis_tac[] >- metis_tac[] >- metis_tac[]
  >- metis_tac[] >- metis_tac[] >- metis_tac[] >- metis_tac[]
  >- (irule fagt_11_11_aux_20 >> asm_rewrite_tac[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `?X0 i. X0 IN C.obj /\ iso D (Fo X0) X i` by metis_tac[equiv_fun_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  `Fo A IN D.obj /\ Fo B IN D.obj /\ Fo Cc IN D.obj /\ Fo D0 IN D.obj` by
    metis_tac[] >>
  `Fm A B f IN D.hom (Fo A) (Fo B) /\ Fm A Cc g IN D.hom (Fo A) (Fo Cc) /\
   Fm Cc D0 f' IN D.hom (Fo Cc) (Fo D0) /\ Fm B D0 g' IN D.hom (Fo B) (Fo D0)` by
    metis_tac[] >>
  `D.comp (Fo B) X (Fo X0) j h IN D.hom (Fo B) (Fo X0) /\
   D.comp (Fo Cc) X (Fo X0) j k IN D.hom (Fo Cc) (Fo X0)` by
    metis_tac[fagt_8_14_aux_cat_comp] >>
  `?h0. h0 IN C.hom B X0 /\ Fm B X0 h0 = D.comp (Fo B) X (Fo X0) j h` by
    metis_tac[] >>
  `?k0. k0 IN C.hom Cc X0 /\ Fm Cc X0 k0 = D.comp (Fo Cc) X (Fo X0) j k` by
    metis_tac[] >>
  `C.comp A Cc X0 k0 g = C.comp A B X0 h0 f` by
    (irule fagt_11_11_aux_21 >> asm_rewrite_tac[] >>
     qexistsl_tac [`D`,`Fm`,`Fo`] >> asm_rewrite_tac[] >>
     `D.comp (Fo A) (Fo Cc) (Fo X0) (D.comp (Fo Cc) X (Fo X0) j k) (Fm A Cc g) =
      D.comp (Fo A) X (Fo X0) j (D.comp (Fo A) (Fo Cc) X k (Fm A Cc g))` by
       (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     `D.comp (Fo A) (Fo B) (Fo X0) (D.comp (Fo B) X (Fo X0) j h) (Fm A B f) =
      D.comp (Fo A) X (Fo X0) j (D.comp (Fo A) (Fo B) X h (Fm A B f))` by
       (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     asm_rewrite_tac[]) >>
  first_x_assum (qspecl_then [`X0`,`h0`,`k0`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
  `Fm D0 X0 x IN D.hom (Fo D0) (Fo X0)` by metis_tac[] >>
  `!y. y IN D.hom (Fo D0) X /\ D.comp (Fo B) (Fo D0) X y (Fm B D0 g') = h /\
       D.comp (Fo Cc) (Fo D0) X y (Fm Cc D0 f') = k ==>
       y = D.comp (Fo D0) (Fo X0) X i (Fm D0 X0 x)` by
    (rpt strip_tac >>
     `D.comp (Fo D0) X (Fo X0) j y IN D.hom (Fo D0) (Fo X0)` by
       metis_tac[fagt_8_14_aux_cat_comp] >>
     `?y0. y0 IN C.hom D0 X0 /\ Fm D0 X0 y0 = D.comp (Fo D0) X (Fo X0) j y` by
       metis_tac[] >>
     `C.comp B D0 X0 y0 g' = h0` by
       (irule fagt_11_11_aux_22 >> asm_rewrite_tac[] >>
        qexistsl_tac [`D`,`Fm`,`Fo`] >> asm_rewrite_tac[] >>
        qpat_x_assum `_ = h` (fn th => rewrite_tac[GSYM th]) >>
        irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     `C.comp Cc D0 X0 y0 f' = k0` by
       (irule fagt_11_11_aux_22 >> asm_rewrite_tac[] >>
        qexistsl_tac [`D`,`Fm`,`Fo`] >> asm_rewrite_tac[] >>
        qpat_x_assum `_ = k` (fn th => rewrite_tac[GSYM th]) >>
        irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     `y0 = x` by (first_x_assum irule >> asm_rewrite_tac[]) >>
     `D.comp (Fo D0) (Fo X0) X i (D.comp (Fo D0) X (Fo X0) j y) = y` by
       (irule fagt_11_11_aux_24 >> asm_rewrite_tac[]) >>
     metis_tac[]) >>
  reverse conj_tac >- metis_tac[] >>
  qexists_tac `D.comp (Fo D0) (Fo X0) X i (Fm D0 X0 x)` >>
  `D.comp (Fo D0) (Fo X0) X i (Fm D0 X0 x) IN D.hom (Fo D0) X` by
    metis_tac[fagt_8_14_aux_cat_comp] >>
  asm_rewrite_tac[] >> conj_tac
  >- (`D.comp (Fo B) (Fo D0) X (D.comp (Fo D0) (Fo X0) X i (Fm D0 X0 x))
         (Fm B D0 g') =
       D.comp (Fo B) (Fo X0) X i
         (D.comp (Fo B) (Fo D0) (Fo X0) (Fm D0 X0 x) (Fm B D0 g'))` by
        (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
      `D.comp (Fo B) (Fo D0) (Fo X0) (Fm D0 X0 x) (Fm B D0 g') =
       D.comp (Fo B) X (Fo X0) j h` by metis_tac[] >>
      asm_rewrite_tac[] >> irule fagt_11_11_aux_24 >> asm_rewrite_tac[]) >>
  `D.comp (Fo Cc) (Fo D0) X (D.comp (Fo D0) (Fo X0) X i (Fm D0 X0 x))
     (Fm Cc D0 f') =
   D.comp (Fo Cc) (Fo X0) X i
     (D.comp (Fo Cc) (Fo D0) (Fo X0) (Fm D0 X0 x) (Fm Cc D0 f'))` by
    (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
  `D.comp (Fo Cc) (Fo D0) (Fo X0) (Fm D0 X0 x) (Fm Cc D0 f') =
   D.comp (Fo Cc) X (Fo X0) j k` by metis_tac[] >>
  asm_rewrite_tac[] >> irule fagt_11_11_aux_24 >> asm_rewrite_tac[]
QED

(* aux for 11.11: the functor preserves pullbacks *)
Theorem fagt_11_11_aux_26:
  !C D Fo Fm A B Cc D0 f g f' g'.
    is_category C /\ is_category D /\ equiv_fun C D Fo Fm /\
    is_pullback C (A,B,Cc,D0) (f,g) (f',g') ==>
    is_pullback D (Fo A,Fo B,Fo Cc,Fo D0) (Fm Cc D0 f,Fm B D0 g)
                  (Fm A B f',Fm A Cc g')
Proof
  rpt gen_tac >> rewrite_tac[fagt_2_27_aux_2] >> strip_tac >>
  qspecl_then [`op_cat C`,`op_cat D`,`Fo`,`\A B. Fm B A`,`D0`,`B`,`Cc`,`A`,
               `g`,`f`,`g'`,`f'`] mp_tac fagt_11_11_aux_25 >>
  asm_simp_tac bool_ss [fagt_2_27_aux_1, fagt_11_11_aux_19]
QED

(* aux for 11.11: the functor reflects pullbacks *)
Theorem fagt_11_11_aux_27:
  !C D Fo Fm A B Cc D0 f g f' g'.
    is_category C /\ equiv_fun C D Fo Fm /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D0 IN C.obj /\
    f IN C.hom Cc D0 /\ g IN C.hom B D0 /\ f' IN C.hom A B /\ g' IN C.hom A Cc /\
    is_pullback D (Fo A,Fo B,Fo Cc,Fo D0) (Fm Cc D0 f,Fm B D0 g)
                  (Fm A B f',Fm A Cc g') ==>
    is_pullback C (A,B,Cc,D0) (f,g) (f',g')
Proof
  rpt gen_tac >> rewrite_tac[fagt_2_27_aux_2] >> strip_tac >>
  qspecl_then [`op_cat C`,`op_cat D`,`Fo`,`\A B. Fm B A`,`D0`,`B`,`Cc`,`A`,
               `g`,`f`,`g'`,`f'`] mp_tac fagt_11_11_aux_23 >>
  asm_simp_tac bool_ss [fagt_2_27_aux_1, fagt_11_11_aux_19] >>
  disch_then irule >> asm_simp_tac (srw_ss()) [op_cat_def]
QED

(* aux for 11.11: the functor reflects VK squares *)
Theorem fagt_11_11_aux_28:
  !C D Fo Fm A B Cc D0 m f g n.
    is_category C /\ is_category D /\ equiv_fun C D Fo Fm /\
    is_pushout C (A,B,Cc,D0) (m,f) (n,g) /\
    is_van_kampen_square D (Fo A) (Fo B) (Fo Cc) (Fo D0)
      (Fm A B m) (Fm A Cc f) (Fm B D0 g) (Fm Cc D0 n) ==>
    is_van_kampen_square C A B Cc D0 m f g n
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_van_kampen_square _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_4_1_def]) >>
  `A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D0 IN C.obj /\
   m IN C.hom A B /\ f IN C.hom A Cc /\ n IN C.hom Cc D0 /\ g IN C.hom B D0` by
    fs[fagt_2_16_def] >>
  `(!X. X IN C.obj ==> Fo X IN D.obj) /\
   (!X Y h. X IN C.obj /\ Y IN C.obj /\ h IN C.hom X Y ==>
            Fm X Y h IN D.hom (Fo X) (Fo Y))` by
    (drule fagt_11_11_aux_18 >> strip_tac >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[fagt_4_1_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`Fo A'`,`Fo B'`,`Fo Cc'`,`Fo D'`,
     `Fm A' A a`,`Fm B' B b`,`Fm Cc' Cc c`,`Fm D' D0 d`,
     `Fm A' B' m'`,`Fm A' Cc' f'`,`Fm B' D' g'`,`Fm Cc' D' n'`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac >>
      TRY (first_assum irule >> asm_rewrite_tac[] >> NO_TAC) >>
      TRY (irule fagt_11_11_aux_20 >> qexists_tac `C` >> asm_rewrite_tac[] >>
           NO_TAC) >>
      irule fagt_11_11_aux_26 >> asm_rewrite_tac[] >> qexists_tac `C` >>
      asm_rewrite_tac[]) >>
  strip_tac >> eq_tac >> strip_tac
  >- (`is_pushout D (Fo A',Fo B',Fo Cc',Fo D') (Fm A' B' m',Fm A' Cc' f')
                    (Fm Cc' D' n',Fm B' D' g')` by
        (qspecl_then [`C`,`D`,`Fo`,`Fm`,`A'`,`B'`,`Cc'`,`D'`,`m'`,`f'`,`n'`,`g'`]
           mp_tac fagt_11_11_aux_25 >> asm_rewrite_tac[]) >>
      `is_pullback D (Fo Cc',Fo D',Fo Cc,Fo D0) (Fm Cc D0 n,Fm D' D0 d)
                     (Fm Cc' D' n',Fm Cc' Cc c) /\
       is_pullback D (Fo B',Fo D',Fo B,Fo D0) (Fm B D0 g,Fm D' D0 d)
                     (Fm B' D' g',Fm B' B b)` by metis_tac[] >>
      conj_tac
      >- (qspecl_then [`C`,`D`,`Fo`,`Fm`,`Cc'`,`D'`,`Cc`,`D0`,`n`,`d`,`n'`,`c`]
            mp_tac fagt_11_11_aux_27 >> asm_rewrite_tac[]) >>
      qspecl_then [`C`,`D`,`Fo`,`Fm`,`B'`,`D'`,`B`,`D0`,`g`,`d`,`g'`,`b`]
        mp_tac fagt_11_11_aux_27 >> asm_rewrite_tac[]) >>
  `is_pullback D (Fo Cc',Fo D',Fo Cc,Fo D0) (Fm Cc D0 n,Fm D' D0 d)
                 (Fm Cc' D' n',Fm Cc' Cc c)` by
    (qspecl_then [`C`,`D`,`Fo`,`Fm`,`Cc'`,`D'`,`Cc`,`D0`,`n`,`d`,`n'`,`c`]
       mp_tac fagt_11_11_aux_26 >> asm_rewrite_tac[]) >>
  `is_pullback D (Fo B',Fo D',Fo B,Fo D0) (Fm B D0 g,Fm D' D0 d)
                 (Fm B' D' g',Fm B' B b)` by
    (qspecl_then [`C`,`D`,`Fo`,`Fm`,`B'`,`D'`,`B`,`D0`,`g`,`d`,`g'`,`b`]
       mp_tac fagt_11_11_aux_26 >> asm_rewrite_tac[]) >>
  `is_pushout D (Fo A',Fo B',Fo Cc',Fo D') (Fm A' B' m',Fm A' Cc' f')
                (Fm Cc' D' n',Fm B' D' g')` by metis_tac[] >>
  qspecl_then [`C`,`D`,`Fo`,`Fm`,`A'`,`B'`,`Cc'`,`D'`,`m'`,`f'`,`n'`,`g'`]
    mp_tac fagt_11_11_aux_23 >> asm_rewrite_tac[]
QED

(* aux for 11.11: F(f) in M of AGSIG(ATG)-Alg iff f in M of AGraphs_ATG (Rem 11.6) *)
Theorem fagt_11_11_aux_29:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph) P Q M.
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
    (M IN agraphs_atg_M DSIG Sd zc TG <=>
     (fobj DSIG TG P, (fmor TG M, fobj DSIG TG Q)) IN
       agsig_M (agsig_G TG) (dsig_lift DSIG))
Proof
  rpt gen_tac >> strip_tac >>
  `tgdisj DSIG TG` by simp[tgdisj_def] >>
  drule_all fagt_11_3_c2_aux_mor >> strip_tac >>
  `fmor TG M IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom
     (fobj DSIG TG P) (fobj DSIG TG Q)` by metis_tac[fagt_11_3_c2] >>
  gvs[] >>
  simp[fagt_11_7_aux_2, fagt_11_5_ag_def, ag919_M_def, fagt_8_10_typed_def,
       fagt_8_10_def] >>
  `is_typed_attr_gmor DSIG Sd zc TG (G1,D1) t1 (G2,D2) t2 (fG,fD)` by
    (`INJ zc DSIG.sorts UNIV` by fs[fagt_8_7_atg_def] >>
     qpat_x_assum `_ IN (AGraphs_ATG _ _ _ _).hom _ _` mp_tac >>
     pop_assum (fn th => simp[MATCH_MP fagt_4_11_c8_aux_hom th])) >>
  `(fG,fD) IN (AGraphs DSIG Sd).hom (G1,D1) (G2,D2)` by fs[fagt_8_7_mor_def] >>
  simp[fobj_def, falg_def, fmor_def, dsig_lift_def, agsig_G_def] >>
  `wf_egraph TG /\ is_egmor G1 TG (FST t1) /\ is_egmor G2 TG (FST t2) /\
   (!x. x IN TG.VD ==> x IN DSIG.sorts)` by metis_tac[fagt_11_3_c1_aux_typ] >>
  `!s x. x IN fcar TG G1 D1 (FST t1) s ==>
         fmap TG fG fD s x IN fcar TG G2 D2 (FST t2) s` by
    (rpt strip_tac >>
     qspecl_then [`DSIG`,`TG`,`G1`,`D1`,`t1`,`G2`,`D2`,`t2`,`fG`,`fD`,`s`,`x`]
       mp_tac fagt_11_3_c2_aux_car >> simp[]) >>
  `!s. s IN DSIG.sorts ==>
       fcar TG G1 D1 (FST t1) s = D1.carrier s /\
       fcar TG G2 D2 (FST t2) s = D2.carrier s /\
       (!x. fmap TG fG fD s x = fD s x)` by
    (rpt strip_tac >> fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >>
     simp[fcar_def, fmap_def] >> metis_tac[]) >>
  `!s. s IN DSIG.sorts ==>
       (BIJ (\x. if x IN fcar TG G1 D1 (FST t1) s then fmap TG fG fD s x else ARB)
          (fcar TG G1 D1 (FST t1) s) (fcar TG G2 D2 (FST t2) s) <=>
        BIJ (fD s) (D1.carrier s) (D2.carrier s))` by
    (rpt strip_tac >> res_tac >> simp[] >> irule BIJ_CONG >> simp[]) >>
  `!s. s IN DSIG.sorts ==>
       (INJ (\x. if x IN fcar TG G1 D1 (FST t1) s then fmap TG fG fD s x else ARB)
          (fcar TG G1 D1 (FST t1) s) (fcar TG G2 D2 (FST t2) s) <=>
        INJ (fD s) (D1.carrier s) (D2.carrier s))` by
    (rpt strip_tac >> res_tac >> simp[] >> irule INJ_CONG >> simp[]) >>
  simp[] >>
  `!s x. s IN TG.VG ==>
     (x IN fcar TG G1 D1 (FST t1) s <=> x IN G1.VG /\ (FST t1).fVG x = s) /\
     (x IN fcar TG G2 D2 (FST t2) s <=> x IN G2.VG /\ (FST t2).fVG x = s) /\
     fmap TG fG fD s x = fG.fVG x` by
    (rpt gen_tac >> strip_tac >> simp[fmap_def, fcar_def]) >>
  `!s x. s IN TG.EG ==>
     (x IN fcar TG G1 D1 (FST t1) s <=> x IN G1.EG /\ (FST t1).fEG x = s) /\
     (x IN fcar TG G2 D2 (FST t2) s <=> x IN G2.EG /\ (FST t2).fEG x = s) /\
     fmap TG fG fD s x = fG.fEG x` by
    (rpt gen_tac >> strip_tac >>
     `s NOTIN TG.VG` by metis_tac[DISJOINT_DEF, IN_INTER, NOT_IN_EMPTY] >>
     simp[fmap_def, fcar_def]) >>
  `!s x. s IN TG.ENA ==>
     (x IN fcar TG G1 D1 (FST t1) s <=> x IN G1.ENA /\ (FST t1).fENA x = s) /\
     (x IN fcar TG G2 D2 (FST t2) s <=> x IN G2.ENA /\ (FST t2).fENA x = s) /\
     fmap TG fG fD s x = fG.fENA x` by
    (rpt gen_tac >> strip_tac >>
     `s NOTIN TG.VG /\ s NOTIN TG.EG` by
       metis_tac[DISJOINT_DEF, IN_INTER, NOT_IN_EMPTY] >>
     simp[fmap_def, fcar_def]) >>
  `!s x. s IN TG.EEA ==>
     (x IN fcar TG G1 D1 (FST t1) s <=> x IN G1.EEA /\ (FST t1).fEEA x = s) /\
     (x IN fcar TG G2 D2 (FST t2) s <=> x IN G2.EEA /\ (FST t2).fEEA x = s) /\
     fmap TG fG fD s x = fG.fEEA x` by
    (rpt gen_tac >> strip_tac >>
     `s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA` by
       metis_tac[DISJOINT_DEF, IN_INTER, NOT_IN_EMPTY] >>
     simp[fmap_def, fcar_def]) >>
  `!x. x IN G1.VG ==> (FST t1).fVG x IN TG.VG` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.EG ==> (FST t1).fEG x IN TG.EG` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.ENA ==> (FST t1).fENA x IN TG.ENA` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.EEA ==> (FST t1).fEEA x IN TG.EEA` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.VG ==> fG.fVG x IN G2.VG` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.EG ==> fG.fEG x IN G2.EG` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.ENA ==> fG.fENA x IN G2.ENA` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.EEA ==> fG.fEEA x IN G2.EEA` by fs[fagt_8_1_egmor_def] >>
  rpt (qpat_x_assum `DISJOINT _ _` kall_tac) >>
  eq_tac >> strip_tac >> simp[] >>
  rpt strip_tac >>
  TRY (`s IN DSIG.sorts` by metis_tac[] >> metis_tac[BIJ_DEF] >> NO_TAC) >>
  simp[INJ_DEF] >> rpt strip_tac >>
  rpt (first_assum (fn th => irule (cj 2 (REWRITE_RULE[INJ_DEF] th)) >>
         rpt conj_tac >> first_assum ACCEPT_TAC >> NO_TAC)) >>
  TRY (
   `(FST t1).fVG x IN TG.VG` by
     (qpat_x_assum `!x. x IN G1.VG ==> (FST t1).fVG x IN TG.VG`
        (fn th => irule th) >> first_assum ACCEPT_TAC) >>
   `(FST t1).fVG y = (FST t1).fVG x` by
     (qpat_x_assum `!v. v IN G1.VG ==> (FST t2).fVG _ = _`
        (fn th => mp_tac (Q.SPEC `x` th) >> mp_tac (Q.SPEC `y` th)) >>
      asm_simp_tac bool_ss []) >>
   qpat_x_assum `!s. (((s IN TG.VG \/ _) \/ _) \/ _) \/ _ ==> _`
     (qspec_then `(FST t1).fVG x` mp_tac) >>
   asm_simp_tac bool_ss [INJ_DEF] >> strip_tac >> first_x_assum irule >>
   asm_simp_tac bool_ss [] >> NO_TAC) >>
  TRY (
   `(FST t1).fEG x IN TG.EG` by
     (qpat_x_assum `!x. x IN G1.EG ==> (FST t1).fEG x IN TG.EG`
        (fn th => irule th) >> first_assum ACCEPT_TAC) >>
   `(FST t1).fEG y = (FST t1).fEG x` by
     (qpat_x_assum `!v. v IN G1.EG ==> (FST t2).fEG _ = _`
        (fn th => mp_tac (Q.SPEC `x` th) >> mp_tac (Q.SPEC `y` th)) >>
      asm_simp_tac bool_ss []) >>
   qpat_x_assum `!s. (((s IN TG.VG \/ _) \/ _) \/ _) \/ _ ==> _`
     (qspec_then `(FST t1).fEG x` mp_tac) >>
   asm_simp_tac bool_ss [INJ_DEF] >> strip_tac >> first_x_assum irule >>
   asm_simp_tac bool_ss [] >> NO_TAC) >>
  TRY (
   `(FST t1).fENA x IN TG.ENA` by
     (qpat_x_assum `!x. x IN G1.ENA ==> (FST t1).fENA x IN TG.ENA`
        (fn th => irule th) >> first_assum ACCEPT_TAC) >>
   `(FST t1).fENA y = (FST t1).fENA x` by
     (qpat_x_assum `!v. v IN G1.ENA ==> (FST t2).fENA _ = _`
        (fn th => mp_tac (Q.SPEC `x` th) >> mp_tac (Q.SPEC `y` th)) >>
      asm_simp_tac bool_ss []) >>
   qpat_x_assum `!s. (((s IN TG.VG \/ _) \/ _) \/ _) \/ _ ==> _`
     (qspec_then `(FST t1).fENA x` mp_tac) >>
   asm_simp_tac bool_ss [INJ_DEF] >> strip_tac >> first_x_assum irule >>
   asm_simp_tac bool_ss [] >> NO_TAC) >>
  TRY (
   `(FST t1).fEEA x IN TG.EEA` by
     (qpat_x_assum `!x. x IN G1.EEA ==> (FST t1).fEEA x IN TG.EEA`
        (fn th => irule th) >> first_assum ACCEPT_TAC) >>
   `(FST t1).fEEA y = (FST t1).fEEA x` by
     (qpat_x_assum `!v. v IN G1.EEA ==> (FST t2).fEEA _ = _`
        (fn th => mp_tac (Q.SPEC `x` th) >> mp_tac (Q.SPEC `y` th)) >>
      asm_simp_tac bool_ss []) >>
   qpat_x_assum `!s. (((s IN TG.VG \/ _) \/ _) \/ _) \/ _ ==> _`
     (qspec_then `(FST t1).fEEA x` mp_tac) >>
   asm_simp_tac bool_ss [INJ_DEF] >> strip_tac >> first_x_assum irule >>
   asm_simp_tac bool_ss [] >> NO_TAC)
QED


(* aux for 11.11: the functor F of Thm 11.3 is an equivalence, with its witnesses *)
Theorem fagt_11_11_aux_30:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    ?Fun2 alpha beta.
      is_functor (AGraphs_ATG DSIG Sd zc TG)
        (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
           ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat) (ffun DSIG Sd zc TG) /\
      is_functor (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
           ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)
        (AGraphs_ATG DSIG Sd zc TG) Fun2 /\
      is_nat_trans (AGraphs_ATG DSIG Sd zc TG) (AGraphs_ATG DSIG Sd zc TG)
        (fun_comp (AGraphs_ATG DSIG Sd zc TG) (ffun DSIG Sd zc TG) Fun2)
        (id_functor (AGraphs_ATG DSIG Sd zc TG)) alpha /\
      is_nat_trans (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG))
        (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG))
        (fun_comp (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)) Fun2 (ffun DSIG Sd zc TG))
        (id_functor (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG))) beta /\
      (!A. A IN (AGraphs_ATG DSIG Sd zc TG).obj ==>
           iso (AGraphs_ATG DSIG Sd zc TG)
             (Fun2.fobj ((ffun DSIG Sd zc TG).fobj A)) A (alpha A)) /\
      (!B. B IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
           iso (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG))
             ((ffun DSIG Sd zc TG).fobj (Fun2.fobj B)) B (beta B))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`,`TG`] mp_tac fagt_11_3_aux_ffun >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`,`TG`] mp_tac fagt_11_3_aux_gfun >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`,`TG`] mp_tac fagt_11_3_c5 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`,`TG`] mp_tac fagt_11_3_c6 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`,`TG`] mp_tac fagt_11_3_c2 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`,`TG`] mp_tac fagt_11_3_c4 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `!P. P IN (AGraphs_ATG DSIG Sd zc TG).obj ==>
       fobj DSIG TG P IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj` by
    metis_tac[fagt_11_3_aux_fobj] >>
  `!A. A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
       gobj DSIG TG A IN (AGraphs_ATG DSIG Sd zc TG).obj` by
    metis_tac[fagt_11_3_aux_gobj] >>
  qexistsl_tac [`gfun DSIG TG`,
    `\P. if P IN (AGraphs_ATG DSIG Sd zc TG).obj then gfa DSIG TG P else ARB`,
    `\A. if A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj
         then fbeta DSIG TG A else ARB`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (rw[fagt_A_35_def, fun_comp_def, id_functor_def, ffun_def, gfun_def] >>
      metis_tac[fagt_A_9_def])
  >- (rw[fagt_A_35_def, fun_comp_def, id_functor_def, ffun_def, gfun_def] >>
      metis_tac[fagt_A_9_def])
  >- (rw[ffun_def, gfun_def] >> metis_tac[])
  >> rw[ffun_def, gfun_def] >> metis_tac[]
QED

(* aux for 11.11: F as a full, faithful and essentially surjective functor (Thm 11.3) *)
Theorem fagt_11_11_aux_31:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    equiv_fun (AGraphs_ATG DSIG Sd zc TG)
      (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
         ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)
      (ffun DSIG Sd zc TG).fobj (ffun DSIG Sd zc TG).fmor
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`,`TG`] mp_tac fagt_11_11_aux_30 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `is_category (AGraphs_ATG DSIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_category (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
         ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)` by
    simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
  qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,
               `AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
                  ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat`,
               `ffun DSIG Sd zc TG`, `Fun2`, `alpha`, `beta`] mp_tac fagt_A_48_c3 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `is_functor _ _ (ffun DSIG Sd zc TG)`
    (strip_assume_tac o REWRITE_RULE [fagt_A_33_def]) >>
  rewrite_tac[equiv_fun_def] >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >> metis_tac[]
QED

(* aux for 11.11: in AGraphs_ATG a pushout along an M-morphism is a VK square *)
Theorem fagt_11_11_aux_32:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph) A B Cc D m f n g.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    is_pushout (AGraphs_ATG DSIG Sd zc TG) (A,B,Cc,D) (m,f) (n,g) /\
    m IN agraphs_atg_M DSIG Sd zc TG ==>
    is_van_kampen_square (AGraphs_ATG DSIG Sd zc TG) A B Cc D m f g n
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`,`TG`] mp_tac fagt_11_11_aux_31 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `is_category (AGraphs_ATG DSIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_category (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
         ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)` by
    simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
  `is_attr_graph_sig (agsig_G TG : ('o + 's agsig_op, 's) alg_sig) (dsig_lift DSIG)` by
    metis_tac[fagt_11_3_c0] >>
  `A IN (AGraphs_ATG DSIG Sd zc TG).obj /\ B IN (AGraphs_ATG DSIG Sd zc TG).obj /\
   m IN (AGraphs_ATG DSIG Sd zc TG).hom A B` by fs[fagt_2_16_def] >>
  qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,
               `AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
                  ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat`,
               `(ffun DSIG Sd zc TG).fobj`, `(ffun DSIG Sd zc TG).fmor`,
               `A`,`B`,`Cc`,`D`,`m`,`f`,`g`,`n`] mp_tac fagt_11_11_aux_28 >>
  asm_rewrite_tac[] >> disch_then irule >>
  irule fagt_11_10 >> asm_rewrite_tac[] >> conj_tac
  >- (asm_simp_tac (srw_ss()) [ffun_def] >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`,`B`,`m`] mp_tac fagt_11_11_aux_29 >>
      asm_rewrite_tac[]) >>
  qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,
               `AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
                  ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat`,
               `(ffun DSIG Sd zc TG).fobj`, `(ffun DSIG Sd zc TG).fmor`,
               `A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac fagt_11_11_aux_25 >>
  asm_rewrite_tac[]
QED

(* aux for 11.11: the two forms of the class M of AGraphs_ATG agree *)
Theorem fagt_11_11_aux_33:
  !SIG Sd zc TG. agraphs_atg_M SIG Sd zc TG = atg_M SIG Sd zc TG
Proof
  simp[fagt_11_5_ag_def, ag919_M_def, atg_M_def, EXTENSION,
       pairTheory.EXISTS_PROD] >> metis_tac[]
QED

(* Thm 11.11 p230 l30 | deps: Def 11.5, Lem 11.7, Lem 11.8, Lem 11.9, Lem 11.10, Thm 11.3, Def 4.9, Fact A.14, Def 8.10 | proof: book *)
Theorem fagt_11_11:
  (!(GSIG : ('o,'s) alg_sig) DSIG.
     INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG ==>
     is_adhesive_hlr_category
       (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
       (agsig_M GSIG DSIG)) /\
  (!(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph).
     INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
     (!s. s IN DSIG.sorts ==> zc s = s) /\
     DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
     DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
     DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
     is_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG))
Proof
  conj_tac >- (rpt strip_tac >> irule fagt_11_11_aux_17 >> asm_rewrite_tac[]) >>
  rpt gen_tac >> strip_tac >>
  rewrite_tac[fagt_4_9_def] >>
  `INJ zc DSIG.sorts UNIV` by fs[fagt_8_7_atg_def] >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`] strip_assume_tac
    (REWRITE_RULE [GSYM fagt_11_11_aux_33] fagt_4_11_c8) >>
  pop_assum (fn th => first_assum (strip_assume_tac o MATCH_MP th)) >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`] mp_tac
    (REWRITE_RULE [GSYM fagt_11_11_aux_33] fagt_4_11_c9) >>
  asm_rewrite_tac[] >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (first_x_assum irule >> asm_rewrite_tac[] >> NO_TAC) >>
  (* 6, 7 *)
  rpt gen_tac >> strip_tac
  >- (irule fagt_11_11_aux_32 >> asm_rewrite_tac[]) >>
  irule fagt_11_11_aux_9 >>
  conj_tac >- metis_tac[fagt_11_3_aux_cat] >>
  irule fagt_11_11_aux_32 >> asm_rewrite_tac[] >>
  metis_tac[fagt_2_27_aux_6]
QED
