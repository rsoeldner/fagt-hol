Theory graph3_13

Ancestors graph2_1 graph3_33t graph3_11 graph3_12u1 graph3_2 graph3_1 graph2_3 graph2_2 hlr6_25c1 catA_1b catA_1 pred_set

(* aux for 3.13: a pushout stays a pushout when one corner is replaced by an isomorphic object *)
Theorem fagt_3_13_aux_transport:
  !(C : ('o,'m) cat) A B Cc Cc' H f g f' g' i j.
    is_category C /\ is_pushout C (A,B,Cc,H) (f,g) (f',g') /\
    Cc' IN C.obj /\ i IN C.hom Cc Cc' /\ j IN C.hom Cc' Cc /\
    C.comp Cc Cc' Cc j i = C.id Cc /\ C.comp Cc' Cc Cc' i j = C.id Cc' ==>
    is_pushout C (A,B,Cc',H) (f, C.comp A Cc Cc' i g)
      (C.comp Cc' Cc H f' j, g')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  `C.comp A Cc Cc' i g IN C.hom A Cc'` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp Cc' Cc H f' j IN C.hom Cc' H` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp Cc Cc' H (C.comp Cc' Cc H f' j) i = f'` by
    (qspecl_then [`C`,`Cc`,`Cc'`,`Cc`,`H`,`i`,`j`,`f'`] mp_tac fagt_6_25_c1_aux_assoc >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (fn th => REWRITE_TAC [th]) >>
     asm_rewrite_tac[] >> irule fagt_6_25_c1_aux_id_l >> asm_rewrite_tac[]) >>
  `C.comp A Cc' H (C.comp Cc' Cc H f' j) (C.comp A Cc Cc' i g) =
   C.comp A Cc H f' g` by
    (qspecl_then [`C`,`A`,`Cc`,`Cc'`,`H`,`g`,`i`,`C.comp Cc' Cc H f' j`] mp_tac
       fagt_6_25_c1_aux_assoc >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (fn th => REWRITE_TAC [GSYM th]) >> asm_rewrite_tac[]) >>
  rw[fagt_A_17_def] >> rpt strip_tac >>
  `C.comp Cc Cc' X k i IN C.hom Cc X` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp A Cc X (C.comp Cc Cc' X k i) g = C.comp A B X h f` by
    (qspecl_then [`C`,`A`,`Cc`,`Cc'`,`X`,`g`,`i`,`k`] mp_tac fagt_6_25_c1_aux_assoc >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (fn th => REWRITE_TAC [th]) >> asm_rewrite_tac[]) >>
  first_x_assum (qspecl_then [`X`,`h`,`C.comp Cc Cc' X k i`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >>
  conj_tac
  >- (qexists_tac `x` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qspecl_then [`C`,`Cc'`,`Cc`,`H`,`X`,`j`,`f'`,`x`] mp_tac fagt_6_25_c1_aux_assoc >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (fn th => REWRITE_TAC [GSYM th]) >> asm_rewrite_tac[] >>
      qspecl_then [`C`,`Cc'`,`Cc`,`Cc'`,`X`,`j`,`i`,`k`] mp_tac fagt_6_25_c1_aux_assoc >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (fn th => REWRITE_TAC [th]) >> asm_rewrite_tac[] >>
      irule fagt_6_25_c1_aux_id_l >> asm_rewrite_tac[])
  >> `!y. y IN C.hom H X /\
          C.comp Cc' H X y (C.comp Cc' Cc H f' j) = k ==>
          C.comp Cc H X y f' = C.comp Cc Cc' X k i` by
    (rpt strip_tac >>
     pop_assum (SUBST_ALL_TAC o SYM) >>
     qspecl_then [`C`,`Cc`,`Cc'`,`H`,`X`,`i`,`C.comp Cc' Cc H f' j`,`y`] mp_tac
       fagt_6_25_c1_aux_assoc >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (fn th => REWRITE_TAC [th]) >> asm_rewrite_tac[]) >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`x'`,`x''`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_x_assum irule >> asm_rewrite_tac[]) >>
  simp[]
QED

(* aux for 3.13: the second pushout is unique, compatibly with an isomorphism of the contexts *)
Theorem fagt_3_13_aux_unique:
  !(C : ('o,'m) cat) K0 R D D' H H' r k k' g n g' n' i.
    is_category C /\
    is_pushout C (K0,R,D,H) (r,k) (g,n) /\
    is_pushout C (K0,R,D',H') (r,k') (g',n') /\
    iso C D D' i /\ C.comp K0 D D' i k = k' ==>
    ?x. iso C H H' x /\ C.comp R H H' x n = n' /\
        C.comp D H H' x g = C.comp D D' H' g' i
Proof
  rpt strip_tac >>
  `?j. j IN C.hom D' D /\ C.comp D D' D j i = C.id D /\
       C.comp D' D D' i j = C.id D'` by
    (fs[fagt_A_9_def] >> metis_tac[]) >>
  `D' IN C.obj /\ i IN C.hom D D'` by fs[fagt_A_9_def] >>
  qspecl_then [`C`,`K0`,`R`,`D`,`D'`,`H`,`r`,`k`,`g`,`n`,`i`,`j`] mp_tac
    fagt_3_13_aux_transport >>
  impl_tac >- asm_rewrite_tac[] >>
  qpat_x_assum `C.comp K0 D D' i k = k'` (fn th => REWRITE_TAC [th]) >>
  strip_tac >>
  qspecl_then [`C`,`K0`,`R`,`D'`,`H`,`H'`,`r`,`k'`,`C.comp D' D H g j`,`n`,`g'`,`n'`]
    mp_tac (CONJUNCT1 fagt_A_18_c1) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qexists_tac `x` >> asm_rewrite_tac[] >>
  `D IN C.obj /\ H IN C.obj /\ H' IN C.obj /\ R IN C.obj /\ K0 IN C.obj /\
   g IN C.hom D H /\ g' IN C.hom D' H' /\ x IN C.hom H H'` by
    metis_tac[fagt_A_17_def, fagt_A_9_def] >>
  `C.comp D' D H g j IN C.hom D' H` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp D D' H (C.comp D' D H g j) i = g` by
    (qspecl_then [`C`,`D`,`D'`,`D`,`H`,`i`,`j`,`g`] mp_tac fagt_6_25_c1_aux_assoc >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (fn th => REWRITE_TAC [th]) >> asm_rewrite_tac[] >>
     irule fagt_6_25_c1_aux_id_l >> asm_rewrite_tac[]) >>
  qspecl_then [`C`,`D`,`D'`,`H`,`H'`,`i`,`C.comp D' D H g j`,`x`] mp_tac
    fagt_6_25_c1_aux_assoc >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  pop_assum mp_tac >> asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 3.13: existence of the direct transformation in Graphs *)
Theorem fagt_3_13_aux_ex:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !L K0 R l r (G : ('v,'e) graph) m.
    gluing_condition L K0 R l r G m ==>
    ?D k f H n g. dpo_step L K0 R l r G m D k f H n g
Proof
  rpt strip_tac >>
  `is_prod L K0 R l r /\ wf_graph G /\ is_gmor L G m` by fs[fagt_3_9_def] >>
  mp_tac (CONJUNCT1 fagt_3_11) >>
  disch_then (qspecl_then [`L`,`K0`,`R`,`l`,`r`,`G`,`m`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (drule_then strip_assume_tac) >>
  `is_gmor K0 D k /\ wf_graph D` by
    (qpat_x_assum `is_pushout Graphs _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     fs[Graphs_def]) >>
  `is_gmor K0 R r /\ wf_graph K0 /\ wf_graph R` by
    (qpat_x_assum `is_prod _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_3_1_def, fagt_2_4_inj_def]) >>
     asm_rewrite_tac[]) >>
  `?H f' g'. gpo K0 R D r k H f' g'` by metis_tac[fagt_2_17] >>
  pop_assum strip_assume_tac >>
  `is_pushout Graphs (K0,R,D,H) (r,k) (f',g')` by metis_tac[fagt_2_17] >>
  qexistsl_tac [`D`,`k`,`f`,`H`,`g'`,`f'`] >>
  simp[fagt_3_2_def, Graphs_def]
QED

(* aux for 3.13: existence of the typed direct transformation in GraphsTG *)
Theorem fagt_3_13_aux_tex:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !TG L tL K0 tK R tR l r (G : ('v,'e) graph) tG m.
    wf_graph TG /\ is_tprod TG L tL K0 tK R tR l r /\
    is_typed_graph TG G tG /\ wf_graph G /\ is_typed_gmor TG L tL G tG m /\
    tgluing_condition TG L tL K0 tK R tR l r G tG m ==>
    ?D tD k f H tH n g. tdpo_step TG L tL K0 tK R tR l r G tG m D tD k f H tH n g
Proof
  rpt strip_tac >>
  `?D tD k f. is_pushout (GraphsTG TG) ((K0,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m)` by
    metis_tac[fagt_3_11] >>
  pop_assum strip_assume_tac >>
  `is_typed_gmor TG K0 tK D tD k /\ wf_graph D /\ is_typed_graph TG D tD /\
   is_typed_gmor TG K0 tK R tR r /\ wf_graph K0 /\ wf_graph R` by
    (fs[fagt_A_17_def, GraphsTG_def, is_tprod_def] >> metis_tac[]) >>
  `is_gmor K0 D k /\ is_gmor K0 R r` by fs[fagt_2_6_mor_def] >>
  `?H f' g'. gpo K0 R D r k H f' g'` by metis_tac[fagt_2_17] >>
  pop_assum strip_assume_tac >>
  `is_pushout (GraphsTG TG) ((K0,tK),(R,tR),(D,tD),(H,gmed R D H f' g' tD tR))
     (r,k) (f',g')` by
    (irule fagt_3_33_aux_12 >> asm_rewrite_tac[] >> qexistsl_tac [`H`] >>
     asm_rewrite_tac[] >> qexistsl_tac [`f'`,`g'`] >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  qexistsl_tac [`D`,`tD`,`k`,`f`,`H`,`gmed R D H f' g' tD tR`,`g'`,`f'`] >>
  simp[tdpo_step_def, GraphsTG_def]
QED

(* aux for 3.13: facts read off one direct step in Graphs *)
Theorem fagt_3_13_aux_step:
  dpo_step L K0 R l r G m D k f H n g ==>
  is_prod L K0 R l r /\ is_gmor L G m /\ wf_graph G /\ wf_graph D /\ wf_graph H /\
  is_pushout Graphs (K0,L,D,G) (l,k) (f,m) /\
  is_pushout Graphs (K0,R,D,H) (r,k) (g,n)
Proof
  strip_tac >>
  `is_prod L K0 R l r /\ m IN Graphs.hom L G /\
   is_pushout Graphs (K0,L,D,G) (l,k) (f,m) /\
   is_pushout Graphs (K0,R,D,H) (r,k) (g,n)` by
    fs[fagt_3_2_def] >>
  asm_rewrite_tac[] >>
  `G IN Graphs.obj /\ D IN Graphs.obj /\ H IN Graphs.obj` by
    (rpt conj_tac >>
     metis_tac[fagt_A_17_def]) >>
  `is_gmor L G m` by fs[Graphs_def] >>
  fs[Graphs_def]
QED

(* aux for 3.13: uniqueness of the direct transformation in Graphs *)
Theorem fagt_3_13_aux_uniq:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !L K0 R l r (G : ('v,'e) graph) m D k f H n g D' k' f' H' n' g'.
    dpo_step L K0 R l r G m D k f H n g /\
    dpo_step L K0 R l r G m D' k' f' H' n' g' ==>
    ?i j. gmor_iso D D' i /\ gmor_iso H H' j /\
          gmor_comp K0 i k = k' /\ gmor_comp D f' i = f /\
          gmor_comp R j n = n' /\ gmor_comp D j g = gmor_comp D g' i
Proof
  rpt strip_tac >>
  imp_res_tac fagt_3_13_aux_step >>
  `?i. gmor_iso D D' i /\ gmor_comp K0 i k = k' /\ gmor_comp D f' i = f` by
    (metis_tac[fagt_3_11]) >>
  pop_assum strip_assume_tac >>
  `iso Graphs D D' i` by metis_tac[fagt_2_15_aux_18] >>
  `is_category Graphs` by simp[fagt_2_12_c2] >>
  `Graphs.comp K0 D D' i k = k'` by
    (qpat_x_assum `gmor_comp K0 i k = k'` (SUBST1_TAC o SYM) >> simp[Graphs_def]) >>
  `?x. iso Graphs H H' x /\ Graphs.comp R H H' x n = n' /\
       Graphs.comp D H H' x g = Graphs.comp D D' H' g' i` by
    (qspecl_then [`Graphs`,`K0`,`R`,`D`,`D'`,`H`,`H'`,`r`,`k`,`k'`,`g`,`n`,`g'`,`n'`,`i`]
       mp_tac fagt_3_13_aux_unique >>
     impl_tac >- asm_rewrite_tac[fagt_2_12_c2] >>
     strip_tac >> qexists_tac `x` >> asm_rewrite_tac[]) >>
  `gmor_comp R x n = n' /\ gmor_comp D x g = gmor_comp D g' i` by
    (qpat_x_assum `Graphs.comp R H H' x n = n'` (SUBST1_TAC o SYM) >>
     qpat_x_assum `Graphs.comp D H H' x g = _` mp_tac >> simp[Graphs_def]) >>
  qexistsl_tac [`i`,`x`] >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (`wf_graph H /\ wf_graph H'` by simp[] >>
      metis_tac[fagt_2_15_aux_18])
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
QED

(* aux for 3.13: facts read off one typed direct step in GraphsTG *)
Theorem fagt_3_13_aux_tstep:
  tdpo_step TG L tL K0 tK R tR l r G tG m D tD k f H tH n g ==>
  is_tprod TG L tL K0 tK R tR l r /\
  is_pushout (GraphsTG TG) ((K0,tK),(L,tL),(D,tD),(G,tG)) (l,k) (f,m) /\
  is_pushout (GraphsTG TG) ((K0,tK),(R,tR),(D,tD),(H,tH)) (r,k) (g,n)
Proof
  simp[tdpo_step_def]
QED

(* aux for 3.13: uniqueness of the typed direct transformation in GraphsTG *)
Theorem fagt_3_13_aux_tuniq:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !TG L tL K0 tK R tR l r (G : ('v,'e) graph) tG m
   D tD k f H tH n g D' tD' k' f' H' tH' n' g'.
    wf_graph TG /\ is_typed_graph TG G tG /\ wf_graph G /\
    tdpo_step TG L tL K0 tK R tR l r G tG m D tD k f H tH n g /\
    tdpo_step TG L tL K0 tK R tR l r G tG m D' tD' k' f' H' tH' n' g' ==>
    ?i j. is_typed_gmor TG D tD D' tD' i /\ gmor_iso D D' i /\
          is_typed_gmor TG H tH H' tH' j /\ gmor_iso H H' j /\
          gmor_comp K0 i k = k' /\ gmor_comp D f' i = f /\
          gmor_comp R j n = n' /\ gmor_comp D j g = gmor_comp D g' i
Proof
  rpt strip_tac >>
  imp_res_tac fagt_3_13_aux_tstep >>
  `is_tprod TG L tL K0 tK R tR l r` by fs[tdpo_step_def] >>
  `is_typed_gmor TG L tL G tG m` by
    (fs[tdpo_step_def, GraphsTG_def]) >>
  `?i. is_typed_gmor TG D tD D' tD' i /\ gmor_iso D D' i /\
       gmor_comp K0 i k = k' /\ gmor_comp D f' i = f` by
    (`INFINITE univ(:'v) /\ INFINITE univ(:'e)` by asm_rewrite_tac[] >>
     metis_tac[fagt_3_11]) >>
  pop_assum strip_assume_tac >>
  `(D,tD) IN (GraphsTG TG).obj /\ (D',tD') IN (GraphsTG TG).obj /\
   (H,tH) IN (GraphsTG TG).obj /\ (H',tH') IN (GraphsTG TG).obj` by
    (rpt conj_tac >> metis_tac[fagt_A_17_def]) >>
  `wf_graph D /\ wf_graph D' /\ wf_graph H /\ wf_graph H' /\
   is_typed_graph TG D tD /\ is_typed_graph TG D' tD' /\
   is_typed_graph TG H tH /\ is_typed_graph TG H' tH'` by
    fs[GraphsTG_def] >>
  `iso (GraphsTG TG) (D,tD) (D',tD') i` by
    metis_tac[fagt_2_15_aux_21] >>
  `is_category (GraphsTG TG)` by simp[fagt_2_12_c3] >>
  `(GraphsTG TG).comp (K0,tK) (D,tD) (D',tD') i k = k'` by
    (qpat_x_assum `gmor_comp K0 i k = k'` (SUBST1_TAC o SYM) >> simp[GraphsTG_def]) >>
  `?x. iso (GraphsTG TG) (H,tH) (H',tH') x /\
       (GraphsTG TG).comp (R,tR) (H,tH) (H',tH') x n = n' /\
       (GraphsTG TG).comp (D,tD) (H,tH) (H',tH') x g =
       (GraphsTG TG).comp (D,tD) (D',tD') (H',tH') g' i` by
    (qspecl_then [`GraphsTG TG`,`(K0,tK)`,`(R,tR)`,`(D,tD)`,`(D',tD')`,`(H,tH)`,`(H',tH')`,
                  `r`,`k`,`k'`,`g`,`n`,`g'`,`n'`,`i`] mp_tac fagt_3_13_aux_unique >>
     impl_tac >- asm_rewrite_tac[fagt_2_12_c3] >>
     strip_tac >> qexists_tac `x` >> asm_rewrite_tac[]) >>
  qexistsl_tac [`i`,`x`] >>
  `is_typed_gmor TG D tD D' tD' i /\ gmor_iso D D' i` by metis_tac[fagt_2_15_aux_21] >>
  `is_typed_gmor TG H tH H' tH' x /\ gmor_iso H H' x` by metis_tac[fagt_2_15_aux_21] >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (qpat_x_assum `(GraphsTG TG).comp (R,tR) _ _ x n = n'` (SUBST1_TAC o SYM) >>
      simp[GraphsTG_def])
  >- (qpat_x_assum `(GraphsTG TG).comp (D,tD) (H,tH) _ x g = _` mp_tac >>
      simp[GraphsTG_def])
QED

(* Fact 3.13 p46 l38 | deps: Def 3.1, Def 3.2, Def 3.7, Fact 3.11, Fact 2.17, Fact 2.20, Def 3.12-u1 | proof: own *)
Theorem fagt_3_13:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  (!L K0 R l r (G : ('v,'e) graph) m.
     gluing_condition L K0 R l r G m ==>
     (?D k f H n g. dpo_step L K0 R l r G m D k f H n g) /\
     (!D k f H n g D' k' f' H' n' g'.
        dpo_step L K0 R l r G m D k f H n g /\
        dpo_step L K0 R l r G m D' k' f' H' n' g' ==>
        ?i j. gmor_iso D D' i /\ gmor_iso H H' j /\
              gmor_comp K0 i k = k' /\ gmor_comp D f' i = f /\
              gmor_comp R j n = n' /\ gmor_comp D j g = gmor_comp D g' i)) /\
  (!TG L tL K0 tK R tR l r (G : ('v,'e) graph) tG m.
     wf_graph TG /\ is_tprod TG L tL K0 tK R tR l r /\
     is_typed_graph TG G tG /\ wf_graph G /\ is_typed_gmor TG L tL G tG m /\
     tgluing_condition TG L tL K0 tK R tR l r G tG m ==>
     (?D tD k f H tH n g. tdpo_step TG L tL K0 tK R tR l r G tG m D tD k f H tH n g) /\
     (!D tD k f H tH n g D' tD' k' f' H' tH' n' g'.
        tdpo_step TG L tL K0 tK R tR l r G tG m D tD k f H tH n g /\
        tdpo_step TG L tL K0 tK R tR l r G tG m D' tD' k' f' H' tH' n' g' ==>
        ?i j. is_typed_gmor TG D tD D' tD' i /\ gmor_iso D D' i /\
              is_typed_gmor TG H tH H' tH' j /\ gmor_iso H H' j /\
              gmor_comp K0 i k = k' /\ gmor_comp D f' i = f /\
              gmor_comp R j n = n' /\ gmor_comp D j g = gmor_comp D g' i))
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac
      >- metis_tac[fagt_3_13_aux_ex]
      >- metis_tac[fagt_3_13_aux_uniq])
  >- (rpt strip_tac
      >- metis_tac[fagt_3_13_aux_tex]
      >- metis_tac[fagt_3_13_aux_tuniq])
QED
