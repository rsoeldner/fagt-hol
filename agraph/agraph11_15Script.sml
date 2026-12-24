Theory agraph11_15

Ancestors agraph11_11 agraph11_8 agraph11_7 agraph11_5 agraph11_3 agraph11_3c0 agraph8_14
  hlr5_14 hlr4_4 catA_48c3 catA_29 catA_19c2 catA_3 catA_1b catA_1
  algB_11_2 algB_11_1 algB_9 algB_8 algB_7 algB_1 graph2_3 graph2_2
  pred_set list cardinal listCardinality

(* aux for 11.15: a coproduct with the summands swapped *)
Theorem fagt_11_15_aux_1:
  !C A B D iA iB.
    is_coproduct C (A,B,D) (iA,iB) ==> is_coproduct C (B,A,D) (iB,iA)
Proof
  rpt gen_tac >> rewrite_tac[fagt_A_26_def] >> strip_tac >>
  asm_rewrite_tac[] >> qx_genl_tac [`X`,`p`,`q`] >> strip_tac >>
  first_x_assum (qspecl_then [`X`,`q`,`p`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  metis_tac[]
QED

(* aux for 11.15: f + id is the pushout of f along the injection of A *)
Theorem fagt_11_15_aux_2:
  !C A B A' D E iA iB jA jB f h1.
    is_category C /\ is_coproduct C (A,B,D) (iA,iB) /\
    is_coproduct C (A',B,E) (jA,jB) /\ f IN C.hom A A' /\ h1 IN C.hom D E /\
    C.comp A D E h1 iA = C.comp A A' E jA f /\ C.comp B D E h1 iB = jB ==>
    is_pushout C (A,A',D,E) (f,iA) (h1,jA)
Proof
  rpt strip_tac >>
  `A IN C.obj /\ B IN C.obj /\ D IN C.obj /\ iA IN C.hom A D /\
   iB IN C.hom B D` by metis_tac[fagt_A_29_aux_7] >>
  `A' IN C.obj /\ E IN C.obj /\ jA IN C.hom A' E /\ jB IN C.hom B E` by
    metis_tac[fagt_A_29_aux_7] >>
  asm_rewrite_tac[fagt_2_16_def] >> qx_genl_tac [`X`,`p`,`q`] >> strip_tac >>
  `C.comp B D X q iB IN C.hom B X` by
    (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  `!x. x IN C.hom E X ==>
       C.comp D E X x h1 IN C.hom D X /\
       C.comp A D X (C.comp D E X x h1) iA =
         C.comp A A' X (C.comp A' E X x jA) f /\
       C.comp B D X (C.comp D E X x h1) iB = C.comp B E X x jB` by
    (gen_tac >> strip_tac >>
     `C.comp D E X x h1 IN C.hom D X` by
       (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
     `C.comp A D X (C.comp D E X x h1) iA =
      C.comp A E X x (C.comp A D E h1 iA)` by
       (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     `C.comp B D X (C.comp D E X x h1) iB =
      C.comp B E X x (C.comp B D E h1 iB)` by
       (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     `C.comp A A' X (C.comp A' E X x jA) f =
      C.comp A E X x (C.comp A A' E jA f)` by
       (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     metis_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qspecl_then [`C`,`A'`,`B`,`E`,`jA`,`jB`,`X`,`p`,`C.comp B D X q iB`]
        mp_tac fagt_A_29_aux_8 >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qx_choose_then `x` strip_assume_tac) >>
      qexists_tac `x` >> asm_rewrite_tac[] >>
      qspecl_then [`C`,`A`,`B`,`D`,`iA`,`iB`,`X`,`C.comp D E X x h1`,`q`]
        mp_tac fagt_A_29_aux_9 >>
      impl_tac >- metis_tac[] >> simp[]) >>
  qx_genl_tac [`x`,`y`] >> strip_tac >>
  qspecl_then [`C`,`A'`,`B`,`E`,`jA`,`jB`,`X`,`x`,`y`] mp_tac fagt_A_29_aux_9 >>
  impl_tac >- metis_tac[] >> simp[]
QED

(* aux for 11.15: what Def 4.9 gives the argument *)
Theorem fagt_11_15_aux_3:
  !C M. is_adhesive_hlr_category C M ==>
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ f IN M /\ g IN M ==>
       C.comp A B Cc g f IN M) /\
    (!A B Cc D m f n g.
       is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ m IN M ==> n IN M)
Proof
  rpt gen_tac >> rewrite_tac[fagt_4_9_def] >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  qpat_x_assum `!A B Cc D m f n g. is_pushout _ _ _ _ /\ _ ==> (_ ==> _) /\ _`
    (qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac
QED

(* aux for 11.15: in an adhesive HLR category binary coproducts are compatible with M *)
Theorem fagt_11_15_aux_4:
  !C M.
    is_category C /\ is_adhesive_hlr_category C M /\
    (!A B. A IN C.obj /\ B IN C.obj ==>
           ?D iA iB. is_coproduct C (A,B,D) (iA,iB)) ==>
    has_M_compatible_coproducts C M
Proof
  rpt strip_tac >> asm_rewrite_tac[fagt_5_14_def] >> rpt strip_tac >>
  drule fagt_11_15_aux_3 >> strip_tac >>
  `A IN C.obj /\ B IN C.obj /\ D IN C.obj /\ iA IN C.hom A D /\
   iB IN C.hom B D` by metis_tac[fagt_A_29_aux_7] >>
  `A' IN C.obj /\ B' IN C.obj /\ D' IN C.obj /\ iA' IN C.hom A' D' /\
   iB' IN C.hom B' D'` by metis_tac[fagt_A_29_aux_7] >>
  `?E jA jB. is_coproduct C (A',B,E) (jA,jB)` by metis_tac[] >>
  `E IN C.obj /\ jA IN C.hom A' E /\ jB IN C.hom B E` by
    metis_tac[fagt_A_29_aux_7] >>
  `C.comp A A' E jA f IN C.hom A E` by
    (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  `C.comp B B' D' iB' g IN C.hom B D'` by
    (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  qspecl_then [`C`,`A`,`B`,`D`,`iA`,`iB`,`E`,`C.comp A A' E jA f`,`jB`]
    mp_tac fagt_A_29_aux_8 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `h1` strip_assume_tac) >>
  qspecl_then [`C`,`A'`,`B`,`E`,`jA`,`jB`,`D'`,`iA'`,`C.comp B B' D' iB' g`]
    mp_tac fagt_A_29_aux_8 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `h2` strip_assume_tac) >>
  `is_pushout C (A,A',D,E) (f,iA) (h1,jA)` by
    (irule fagt_11_15_aux_2 >> asm_rewrite_tac[] >>
     qexistsl_tac [`B`,`iB`,`jB`] >> asm_rewrite_tac[]) >>
  `is_coproduct C (B,A',E) (jB,jA) /\ is_coproduct C (B',A',D') (iB',iA')` by
    metis_tac[fagt_11_15_aux_1] >>
  `is_pushout C (B,B',E,D') (g,jB) (h2,iB')` by
    (irule fagt_11_15_aux_2 >> asm_rewrite_tac[] >>
     qexistsl_tac [`A'`,`jA`,`iA'`] >> asm_rewrite_tac[]) >>
  `h1 IN M /\ h2 IN M` by metis_tac[] >>
  `C.comp D E D' h2 h1 IN C.hom D D'` by
    (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  `C.comp A D D' (C.comp D E D' h2 h1) iA =
   C.comp A E D' h2 (C.comp A D E h1 iA)` by
    (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
  `C.comp B D D' (C.comp D E D' h2 h1) iB =
   C.comp B E D' h2 (C.comp B D E h1 iB)` by
    (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
  `C.comp A A' D' (C.comp A' E D' h2 jA) f =
   C.comp A E D' h2 (C.comp A A' E jA f)` by
    (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
  `h = C.comp D E D' h2 h1` by
    (qspecl_then [`C`,`A`,`B`,`D`,`iA`,`iB`,`D'`,`h`,`C.comp D E D' h2 h1`]
       mp_tac fagt_A_29_aux_9 >>
     impl_tac >- metis_tac[] >> simp[]) >>
  metis_tac[]
QED

(* aux for 11.15: the quotient term algebra over B + C is a coproduct in Alg(SIG) *)
Theorem fagt_11_15_aux_5:
  !(SIG : ('o,'s) alg_sig) (A : ('a,'o,'s) alg) B C u v enc.
    wf_sig SIG /\ apo_inj SIG B C enc /\ (!s. A.carrier s = {}) /\
    is_alg SIG B /\ is_alg SIG C ==>
    is_coproduct (Alg SIG) (B,C,apo_alg SIG A B C u v enc)
      (apo_inl SIG A B C u v enc, apo_inr SIG A B C u v enc)
Proof
  rpt strip_tac >>
  simp[fagt_A_26_def, fagt_B_9_def, fagt_A_19_c2_aux_alg,
       fagt_A_19_c2_aux_inl_hom, fagt_A_19_c2_aux_inr_hom] >>
  qx_genl_tac [`X`,`h`,`k`] >> strip_tac >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `apo_med SIG A B C u v enc X h k` >>
      simp[fagt_A_19_c2_aux_med_hom, fagt_A_19_c2_aux_med_inl,
           fagt_A_19_c2_aux_med_inr]) >>
  rpt strip_tac >>
  `h' = apo_med SIG A B C u v enc X h k /\
   h'' = apo_med SIG A B C u v enc X h k` suffices_by simp[] >>
  conj_tac >> irule fagt_A_19_c2_aux_uniq >> simp[] >> metis_tac[]
QED

(* aux for 11.15: Alg(SIG) has binary coproducts *)
Theorem fagt_11_15_aux_6:
  !(SIG : ('o,'s) alg_sig) (A : ('a,'o,'s) alg) B.
    INFINITE univ(:'a) /\
    (?io : 'o -> 'a. !x y. x IN sig_ops SIG /\ y IN sig_ops SIG /\ io x = io y ==> x = y) /\
    wf_sig SIG /\ A IN (Alg SIG).obj /\ B IN (Alg SIG).obj ==>
    ?D iA iB. is_coproduct (Alg SIG) (A,B,D) (iA,iB)
Proof
  rpt strip_tac >>
  `?enc. apo_inj SIG A B enc` by (irule fagt_A_19_c2_aux_enc >> metis_tac[]) >>
  `is_alg SIG A /\ is_alg SIG B` by fs[fagt_B_9_def] >>
  qexistsl_tac
    [`apo_alg SIG <| carrier := (\s. {}); opfn := ARB |> A B ARB ARB enc`,
     `apo_inl SIG <| carrier := (\s. {}); opfn := ARB |> A B ARB ARB enc`,
     `apo_inr SIG <| carrier := (\s. {}); opfn := ARB |> A B ARB ARB enc`] >>
  irule fagt_11_15_aux_5 >> simp[]
QED

(* aux for 11.15: coproducts of the tagged category *)
Theorem fagt_11_15_aux_7:
  !C A B D iA iB.
    is_coproduct (tag_cat C) (A,B,D) ((A,(iA,D)),(B,(iB,D))) <=>
    is_coproduct C (A,B,D) (iA,iB)
Proof
  simp[fagt_A_26_def, fagt_11_11_aux_2] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS]
QED

(* aux for 11.15: the AGSIG-Alg part, without well-structuredness *)
Theorem fagt_11_15_aux_8:
  !(GSIG : ('o,'s) alg_sig) DSIG.
    INFINITE univ(:'a) /\
    (?io : 'o -> 'a. !x y. x IN sig_ops (agsig_union GSIG DSIG) /\
                           y IN sig_ops (agsig_union GSIG DSIG) /\
                           io x = io y ==> x = y) /\
    is_attr_graph_sig GSIG DSIG ==>
    has_M_compatible_coproducts
      (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
      (agsig_M GSIG DSIG)
Proof
  rpt strip_tac >> irule fagt_11_15_aux_4 >>
  `is_category (tag_cat (AGSIG_Alg GSIG DSIG :
      ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))` by
    (irule fagt_11_11_aux_3 >> simp[fagt_11_2_cat_def, fagt_A_3_c6]) >>
  `is_adhesive_hlr_category
     (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
     (agsig_M GSIG DSIG)` by (irule fagt_11_11_aux_17 >> simp[]) >>
  asm_rewrite_tac[] >>
  rpt strip_tac >> fs[fagt_11_11_aux_1] >>
  drule fagt_11_8_aux_33 >> strip_tac >>
  qspecl_then [`agsig_union GSIG DSIG`,`A`,`B`] mp_tac fagt_11_15_aux_6 >>
  impl_tac >- (fs[fagt_11_2_cat_def] >> metis_tac[]) >> strip_tac >>
  qexistsl_tac [`D`,`(A,(iA,D))`,`(B,(iB,D))`] >>
  simp[fagt_11_15_aux_7, fagt_11_2_cat_def]
QED

(* aux for 11.15: a coproduct moved along an isomorphism of its object *)
Theorem fagt_11_15_aux_9:
  !C A B D Q iA iB i.
    is_category C /\ is_coproduct C (A,B,D) (iA,iB) /\ iso C D Q i ==>
    is_coproduct C (A,B,Q) (C.comp A D Q i iA, C.comp B D Q i iB)
Proof
  rpt strip_tac >>
  `A IN C.obj /\ B IN C.obj /\ D IN C.obj /\ iA IN C.hom A D /\
   iB IN C.hom B D` by metis_tac[fagt_A_29_aux_7] >>
  qpat_assum `iso C D Q i` (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  `C.comp A D Q i iA IN C.hom A Q /\ C.comp B D Q i iB IN C.hom B Q` by
    (conj_tac >> irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[fagt_A_26_def] >> qx_genl_tac [`X`,`p`,`q`] >> strip_tac >>
  `!w. w IN C.hom Q X ==>
       C.comp D Q X w i IN C.hom D X /\
       C.comp A D X (C.comp D Q X w i) iA =
         C.comp A Q X w (C.comp A D Q i iA) /\
       C.comp B D X (C.comp D Q X w i) iB =
         C.comp B Q X w (C.comp B D Q i iB)` by
    (gen_tac >> strip_tac >> rpt conj_tac
     >- (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[])
     >- (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
     irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qspecl_then [`C`,`A`,`B`,`D`,`iA`,`iB`,`X`,`p`,`q`]
        mp_tac fagt_A_29_aux_8 >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qx_choose_then `x` strip_assume_tac) >>
      qexists_tac `C.comp Q D X x j` >>
      `C.comp Q D X x j IN C.hom Q X` by
        (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
      `C.comp A Q X (C.comp Q D X x j) (C.comp A D Q i iA) =
       C.comp A D X x (C.comp A Q D j (C.comp A D Q i iA))` by
        (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
      `C.comp B Q X (C.comp Q D X x j) (C.comp B D Q i iB) =
       C.comp B D X x (C.comp B Q D j (C.comp B D Q i iB))` by
        (irule fagt_8_14_aux_cat_assoc >> asm_rewrite_tac[]) >>
      `C.comp A Q D j (C.comp A D Q i iA) = iA` by
        (irule fagt_11_11_aux_24 >> asm_rewrite_tac[]) >>
      `C.comp B Q D j (C.comp B D Q i iB) = iB` by
        (irule fagt_11_11_aux_24 >> asm_rewrite_tac[]) >>
      metis_tac[]) >>
  qx_genl_tac [`x`,`y`] >> strip_tac >>
  `C.comp D Q X x i = C.comp D Q X y i` by
    (qspecl_then [`C`,`A`,`B`,`D`,`iA`,`iB`,`X`,`C.comp D Q X x i`,
                  `C.comp D Q X y i`] mp_tac fagt_A_29_aux_9 >>
     impl_tac >- metis_tac[] >> simp[]) >>
  qspecl_then [`C`,`D`,`Q`,`X`,`i`,`x`,`y`] mp_tac
    fagt_A_48_c3_aux_rcancel >>
  impl_tac >- asm_rewrite_tac[] >> simp[]
QED

(* aux for 11.15: a full and faithful functor reflects coproducts *)
Theorem fagt_11_15_aux_10:
  !C D Fo Fm A B P a b.
    is_category C /\ equiv_fun C D Fo Fm /\
    A IN C.obj /\ B IN C.obj /\ P IN C.obj /\
    a IN C.hom A P /\ b IN C.hom B P /\
    is_coproduct D (Fo A,Fo B,Fo P) (Fm A P a,Fm B P b) ==>
    is_coproduct C (A,B,P) (a,b)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_11_11_aux_18 >> strip_tac >>
  qpat_x_assum `is_coproduct _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_26_def]) >>
  asm_rewrite_tac[fagt_A_26_def] >> qx_genl_tac [`X`,`p`,`q`] >> strip_tac >>
  qpat_x_assum `!X f g. _ ==> ?!h. _`
    (qspecl_then [`Fo X`,`Fm A X p`,`Fm B X q`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >> conj_tac
  >- (`?k. k IN C.hom P X /\ Fm P X k = h` by metis_tac[] >>
      qexists_tac `k` >> asm_rewrite_tac[] >> conj_tac >>
      irule fagt_11_11_aux_22 >> asm_rewrite_tac[] >> metis_tac[]) >>
  qx_genl_tac [`x`,`y`] >> strip_tac >>
  `Fm P X x IN D.hom (Fo P) (Fo X) /\ Fm P X y IN D.hom (Fo P) (Fo X)` by
    metis_tac[] >>
  `Fm P X x = Fm P X y` by
    (first_x_assum irule >> asm_rewrite_tac[] >>
     `!w. w IN C.hom P X ==>
          D.comp (Fo A) (Fo P) (Fo X) (Fm P X w) (Fm A P a) =
            Fm A X (C.comp A P X w a) /\
          D.comp (Fo B) (Fo P) (Fo X) (Fm P X w) (Fm B P b) =
            Fm B X (C.comp B P X w b)` by metis_tac[] >>
     metis_tac[]) >>
  metis_tac[]
QED

(* aux for 11.15: binary coproducts go back along an equivalence *)
Theorem fagt_11_15_aux_11:
  !C D Fo Fm A B.
    is_category C /\ is_category D /\ equiv_fun C D Fo Fm /\
    (!X Y. X IN D.obj /\ Y IN D.obj ==>
           ?Q iX iY. is_coproduct D (X,Y,Q) (iX,iY)) /\
    A IN C.obj /\ B IN C.obj ==>
    ?P a b. is_coproduct C (A,B,P) (a,b)
Proof
  rpt strip_tac >> drule fagt_11_11_aux_18 >> strip_tac >>
  `?Q iA iB. is_coproduct D (Fo A,Fo B,Q) (iA,iB)` by metis_tac[] >>
  `Fo A IN D.obj /\ Fo B IN D.obj /\ Q IN D.obj /\
   iA IN D.hom (Fo A) Q /\ iB IN D.hom (Fo B) Q` by
    metis_tac[fagt_A_29_aux_7] >>
  `?P i. P IN C.obj /\ iso D (Fo P) Q i` by metis_tac[equiv_fun_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  `iso D Q (Fo P) j` by
    (asm_rewrite_tac[fagt_A_9_def] >> qexists_tac `i` >> asm_rewrite_tac[]) >>
  `is_coproduct D (Fo A,Fo B,Fo P)
     (D.comp (Fo A) Q (Fo P) j iA, D.comp (Fo B) Q (Fo P) j iB)` by
    (irule fagt_11_15_aux_9 >> asm_rewrite_tac[]) >>
  `D.comp (Fo A) Q (Fo P) j iA IN D.hom (Fo A) (Fo P) /\
   D.comp (Fo B) Q (Fo P) j iB IN D.hom (Fo B) (Fo P)` by
    (conj_tac >> irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  `?a. a IN C.hom A P /\ Fm A P a = D.comp (Fo A) Q (Fo P) j iA` by
    metis_tac[] >>
  `?b. b IN C.hom B P /\ Fm B P b = D.comp (Fo B) Q (Fo P) j iB` by
    metis_tac[] >>
  qexistsl_tac [`P`,`a`,`b`] >> irule fagt_11_15_aux_10 >>
  asm_rewrite_tac[] >> qexistsl_tac [`D`,`Fm`,`Fo`] >> asm_rewrite_tac[]
QED

(* aux for 11.15: a code of the symbols src_e, tar_e *)
Definition agop_code_def:
  agop_code (l : 's list -> 's) (q : 's agsig_op) =
    case q of
      SrcG e => l [e]
    | TarG e => l [e; e]
    | SrcNA e => l [e; e; e]
    | TarNA e => l [e; e; e; e]
    | SrcEA e => l [e; e; e; e; e]
    | TarEA e => l [e; e; e; e; e; e]
End

(* aux for 11.15: the operation symbols of AGSIG(ATG) map one-to-one into 's *)
Theorem fagt_11_15_aux_12:
  !(DSIG : ('o,'s) alg_sig) (TG : ('s,'s,'s,'s,'s) egraph).
    INFINITE univ(:'s) /\
    (?io : 'o -> 's. !x y. x IN sig_ops DSIG /\ y IN sig_ops DSIG /\ io x = io y ==> x = y) ==>
    ?k : 'o + 's agsig_op -> 's.
      !x y. x IN sig_ops (agsig_union (agsig_G TG) (dsig_lift DSIG)) /\
            y IN sig_ops (agsig_union (agsig_G TG) (dsig_lift DSIG)) /\
            k x = k y ==> x = y
Proof
  rpt strip_tac >> drule fagt_2_17_aux_sum >> strip_tac >>
  `?l : 's list -> 's. !x y. l x = l y ==> x = y` by
    (`list univ(:'s) =~ univ(:'s)` by metis_tac[INFINITE_A_list_BIJ_A] >>
     fs[cardeq_def, GSYM UNIV_list, BIJ_DEF, INJ_DEF] >> metis_tac[]) >>
  `!q q'. agop_code l q = agop_code l q' ==> q = q'` by
    (Cases >> Cases >> simp[agop_code_def] >> rpt strip_tac >>
     res_tac >> fs[]) >>
  `!p. INL p IN sig_ops (agsig_union (agsig_G TG) (dsig_lift DSIG)) ==>
       p IN sig_ops DSIG` by
    (simp[fagt_B_1_ops_def, fagt_11_2_def, dsig_lift_def, PULL_EXISTS,
          pairTheory.FORALL_PROD, fagt_11_3_c0_aux_ops] >>
     rpt strip_tac >> gvs[] >> metis_tac[]) >>
  qexists_tac `\z. case z of INL p => i (INL (io p))
                           | INR q => i (INR (agop_code l q))` >>
  Cases >> Cases >> simp[] >> rpt strip_tac >> res_tac >> fs[] >>
  metis_tac[]
QED

(* aux for 11.15: the AGraphs_ATG part *)
Theorem fagt_11_15_aux_13:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph).
    INFINITE univ(:'s) /\
    (?io : 'o -> 's. !x y. x IN sig_ops DSIG /\ y IN sig_ops DSIG /\ io x = io y ==> x = y) /\
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    has_M_compatible_coproducts (AGraphs_ATG DSIG Sd zc TG)
      (agraphs_atg_M DSIG Sd zc TG)
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG DSIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  irule fagt_11_15_aux_4 >> asm_rewrite_tac[] >>
  `is_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG)
     (agraphs_atg_M DSIG Sd zc TG)` by
    (irule (cj 2 fagt_11_11) >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`] mp_tac fagt_11_11_aux_31 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `is_attr_graph_sig (agsig_G TG : ('o + 's agsig_op, 's) alg_sig)
     (dsig_lift DSIG)` by metis_tac[fagt_11_3_c0] >>
  drule fagt_11_8_aux_33 >> strip_tac >>
  qspecl_then [`DSIG`,`TG`] mp_tac fagt_11_15_aux_12 >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> strip_tac >>
  qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,
               `AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
                  ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat`,
               `(ffun DSIG Sd zc TG).fobj`, `(ffun DSIG Sd zc TG).fmor`,
               `A`,`B`] mp_tac fagt_11_15_aux_11 >>
  impl_tac
  >- (asm_rewrite_tac[] >> conj_tac
      >- simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
      rewrite_tac[fagt_11_2_cat_def] >> rpt strip_tac >>
      irule fagt_11_15_aux_6 >> asm_rewrite_tac[] >> metis_tac[]) >>
  strip_tac >> metis_tac[]
QED

(* Lem 11.15 p233 l13 | deps: Def 11.1, Def 11.2, Def 11.5, Def 5.14, Def A.26, Thm 11.3, Thm 11.11, Claim A.19-c2 | proof: own *)
Theorem fagt_11_15:
  (!(GSIG : ('o,'s) alg_sig) DSIG.
     INFINITE univ(:'a) /\
     (?io : 'o -> 'a. !x y. x IN sig_ops (agsig_union GSIG DSIG) /\
                            y IN sig_ops (agsig_union GSIG DSIG) /\
                            io x = io y ==> x = y) /\
     is_attr_graph_sig GSIG DSIG /\ is_well_structured GSIG DSIG ==>
     has_M_compatible_coproducts
       (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
       (agsig_M GSIG DSIG)) /\
  (!(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph).
     INFINITE univ(:'s) /\
     (?io : 'o -> 's. !x y. x IN sig_ops DSIG /\ y IN sig_ops DSIG /\
                            io x = io y ==> x = y) /\
     wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
     (!s. s IN DSIG.sorts ==> zc s = s) /\
     DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
     DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
     DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
     has_M_compatible_coproducts (AGraphs_ATG DSIG Sd zc TG)
       (agraphs_atg_M DSIG Sd zc TG))
Proof
  conj_tac
  >- (rpt strip_tac >> irule fagt_11_15_aux_8 >> asm_rewrite_tac[] >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >> irule fagt_11_15_aux_13 >> asm_rewrite_tac[] >>
  metis_tac[]
QED
