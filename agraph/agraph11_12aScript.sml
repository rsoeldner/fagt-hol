Theory agraph11_12a

Ancestors agraph10_7 agraph11_11 agraph4_11c10 agraph4_11c10b agraph4_11c10a agraph4_11c9 agraph4_11c8 agraph8_14 agraph8_12 agraph8_11c2 agraph8_11c1 agraph8_10 agraph8_6 agraph8_4 agraph8_1 hlr4_26c1 hlr4_4 hlr4_1 graph2_3 graph2_2 catA_1 pred_set pair

(* aux for 11.12: an isomorphism of AGraphs is in M *)
Theorem fagt_11_12_aux_1:
  !(SIG : ('o,'s) alg_sig) Sd
     (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q i.
    iso (AGraphs SIG Sd) P Q i ==> is_M_attr_mor SIG Sd P Q i
Proof
  rpt gen_tac >> REWRITE_TAC [fagt_A_9_def] >> strip_tac >>
  irule fagt_4_11_c8_aux_inv_M >> metis_tac[]
QED

(* aux for 11.12: pushouts along M exist in AGraphs *)
Theorem fagt_11_12_aux_2:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc m f.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    m IN (AGraphs SIG Sd).hom A B /\ f IN (AGraphs SIG Sd).hom A Cc /\
    (is_M_attr_mor SIG Sd A B m \/ is_M_attr_mor SIG Sd A Cc f) ==>
    ?D n g. is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g)
Proof
  rpt strip_tac
  >- (qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`] mp_tac (cj 1 fagt_8_12) >>
      impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
      qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`m`,`f`,`AG3`,`f'`,`g'`]
        mp_tac (cj 2 fagt_8_12) >>
      impl_tac >- ASM_REWRITE_TAC [] >> metis_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`A`,`Cc`,`B`,`f`,`m`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`Cc`,`B`,`f`,`m`,`AG3`,`f'`,`g'`]
    mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  metis_tac[fagt_4_26_c1, fagt_8_12_aux_cat]
QED

(* aux for 11.12: pullbacks along M exist in AGraphs *)
Theorem fagt_11_12_aux_3:
  !(SIG : ('o,'s) alg_sig) Sd
     (B : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Cc D f g.
    f IN (AGraphs SIG Sd).hom Cc D /\ g IN (AGraphs SIG Sd).hom B D /\
    (is_M_attr_mor SIG Sd Cc D f \/ is_M_attr_mor SIG Sd B D g) ==>
    ?A f' g'. is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt strip_tac
  >- (qspecl_then [`SIG`,`Sd`,`B`,`Cc`,`D`,`f`,`g`] mp_tac (cj 1 fagt_8_14) >>
      impl_tac >- ASM_REWRITE_TAC [] >> metis_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`Cc`,`B`,`D`,`g`,`f`] mp_tac (cj 1 fagt_8_14) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  metis_tac[fagt_4_26_c1, fagt_8_12_aux_cat]
QED

(* aux for 11.12: M of AGraphs is closed under pushouts, both legs *)
Theorem fagt_11_12_aux_4:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) ==>
    (is_M_attr_mor SIG Sd A B m ==> is_M_attr_mor SIG Sd Cc D n) /\
    (is_M_attr_mor SIG Sd A Cc f ==> is_M_attr_mor SIG Sd B D g)
Proof
  rpt strip_tac
  >- (irule fagt_4_11_c10_aux_41 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `is_pushout (AGraphs SIG Sd) (A,Cc,B,D) (f,m) (g,n)` by
    metis_tac[fagt_4_26_c1, fagt_8_12_aux_cat] >>
  irule fagt_4_11_c10_aux_41 >> ASM_REWRITE_TAC [] >> metis_tac[]
QED

(* aux for 11.12: M of AGraphs is closed under pullbacks, both legs *)
Theorem fagt_11_12_aux_5:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D f g f' g'.
    INFINITE univ(:'vd) /\
    is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g') ==>
    (is_M_attr_mor SIG Sd Cc D f ==> is_M_attr_mor SIG Sd A B f') /\
    (is_M_attr_mor SIG Sd B D g ==> is_M_attr_mor SIG Sd A Cc g')
Proof
  rpt strip_tac
  >- (irule fagt_4_11_c10_aux_43 >> ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `is_pullback (AGraphs SIG Sd) (A,Cc,B,D) (g,f) (g',f')` by
    metis_tac[fagt_4_26_c1, fagt_8_12_aux_cat] >>
  irule fagt_4_11_c10_aux_43 >> ASM_REWRITE_TAC [] >> metis_tac[]
QED

(* aux for 11.12: a pushout of AGraphs along M is a van Kampen square *)
Theorem fagt_11_12_aux_6:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'vd) /\
    is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) /\
    is_M_attr_mor SIG Sd A B m ==>
    is_van_kampen_square (AGraphs SIG Sd) A B Cc D m f g n
Proof
  rpt gen_tac >> strip_tac >>
  REWRITE_TAC [fagt_4_1_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> eq_tac
  >- (strip_tac >> conj_tac
      >- (qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,
            `A'`,`B'`,`Cc'`,`D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`n'`,`g'`]
            mp_tac fagt_4_11_c10_aux_47 >>
          impl_tac >- ASM_REWRITE_TAC [] >> REWRITE_TAC [])
      >> qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,
            `A'`,`B'`,`Cc'`,`D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`n'`,`g'`]
            mp_tac fagt_4_11_c10_aux_58 >>
      impl_tac >- ASM_REWRITE_TAC [] >> REWRITE_TAC []) >>
  strip_tac >>
  qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,
        `A'`,`B'`,`Cc'`,`D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`n'`,`g'`]
        mp_tac fagt_4_11_c10_aux_45 >>
  impl_tac >- ASM_REWRITE_TAC [] >> REWRITE_TAC []
QED

(* aux for 11.12: the same for either leg in M *)
Theorem fagt_11_12_aux_7:
  !(SIG : ('o,'s) alg_sig) Sd
     (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'vd) /\
    is_pushout (AGraphs SIG Sd) (A,B,Cc,D) (m,f) (n,g) /\
    (is_M_attr_mor SIG Sd A B m \/ is_M_attr_mor SIG Sd A Cc f) ==>
    is_van_kampen_square (AGraphs SIG Sd) A B Cc D m f g n
Proof
  rpt strip_tac
  >- (irule fagt_11_12_aux_6 >> ASM_REWRITE_TAC []) >>
  irule fagt_4_11_c10_aux_60 >> REWRITE_TAC [fagt_8_12_aux_cat] >>
  irule fagt_11_12_aux_6 >> ASM_REWRITE_TAC [] >>
  metis_tac[fagt_4_26_c1, fagt_8_12_aux_cat]
QED

(* aux for 11.12: (AGraphs, M) with M of Def 8.10 is an adhesive HLR category *)
Theorem fagt_11_12_aux_8:
  !(SIG : ('o,'s) alg_sig) Sd.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'vd) ==>
    is_adhesive_hlr_category
      (tag_cat (AGraphs SIG Sd :
         (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd),
          ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) cat))
      (agraphs_M SIG Sd)
Proof
  rpt strip_tac >> rewrite_tac[fagt_4_9_def] >> rpt conj_tac
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      gvs[fagt_11_11_aux_4, fagt_10_7_aux_memM] >>
      irule (cj 1 fagt_8_11_c1) >> metis_tac[])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1, fagt_11_11_aux_5] >> strip_tac >>
      gvs[fagt_10_7_aux_memM] >>
      irule (cj 3 fagt_8_11_c1) >>
      conj_tac >- (irule (cj 3 fagt_8_11_c1) >> metis_tac[fagt_11_12_aux_1]) >>
      metis_tac[fagt_11_12_aux_1])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >>
      gvs[fagt_10_7_aux_memM] >>
      irule (cj 3 fagt_8_11_c1) >> metis_tac[])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >>
      gvs[fagt_10_7_aux_memM] >>
      irule fagt_4_11_c8_aux_decomp >> metis_tac[])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >>
      gvs[fagt_10_7_aux_memM] >>
      qspecl_then [`SIG`,`Sd`,`A`,`B`,`Cc`,`f'`,`f''`] mp_tac fagt_11_12_aux_2 >>
      simp[] >> strip_tac >>
      qexistsl_tac [`D`,`(Cc,(n,D))`,`(B,(g,D))`] >> simp[fagt_11_11_aux_6])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >>
      gvs[fagt_10_7_aux_memM] >>
      qspecl_then [`SIG`,`Sd`,`B`,`Cc`,`D`,`f'`,`f''`] mp_tac fagt_11_12_aux_3 >>
      simp[] >> strip_tac >>
      qexistsl_tac [`A`,`(A,(f''',B))`,`(A,(g',Cc))`] >> simp[fagt_11_11_aux_7])
  >- (rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
      gvs[fagt_10_7_aux_memM] >> metis_tac[fagt_11_12_aux_4])
  >- (rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_11 >> strip_tac >>
      gvs[fagt_10_7_aux_memM] >> metis_tac[fagt_11_12_aux_5])
  >> rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
  gvs[fagt_10_7_aux_memM] >> irule fagt_11_11_aux_8 >>
  irule fagt_11_12_aux_7 >> simp[]
QED
