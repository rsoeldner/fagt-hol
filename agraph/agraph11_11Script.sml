Theory agraph11_11

Ancestors agraph11_10 agraph11_9 agraph11_8 agraph11_7 agraph11_5 agraph4_11c9 agraph4_11c8 agraph9_19u1 agraph8_8 catA_14c1 catA_3 hlr4_26c1 hlr4_4 hlr4_1 algB_11_2 algB_11_1 algB_9 algB_8 algB_7 algB_1 graph2_2b graph2_2 catA_1 pred_set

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
