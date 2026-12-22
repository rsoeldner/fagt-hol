Theory hlr7_1c6

Ancestors graph2_2 graph2_1 catA_1 pred_set

(* aux for 7.1-c6: the image of f : A -> B as a subgraph of B *)
Definition img_graph_def:
  img_graph (B : ('v,'e) graph) (A : ('w,'d) graph) (f : ('w,'v,'d,'e) gmor) =
    <| V := IMAGE f.fV A.V ; E := IMAGE f.fE A.E ; s := B.s ; t := B.t |>
End

(* aux for 7.1-c6: comparison map D -> D' of two surjective-injective factorizations *)
Definition fct_iso_def:
  fct_iso (D : ('v,'e) graph) (D' : ('v,'e) graph)
          (m : ('v,'u,'e,'c) gmor) (m' : ('v,'u,'e,'c) gmor) =
    <| fV := restrict D.V (\d. @d'. d' IN D'.V /\ m'.fV d' = m.fV d) ;
       fE := restrict D.E (\x. @x'. x' IN D'.E /\ m'.fE x' = m.fE x) |>
End

(* aux for 7.1-c6: the image factorization exists *)
Theorem fagt_7_1_c6_aux_img:
  !A B f.
    wf_graph A /\ is_gmor A B f ==>
    wf_graph (img_graph B A f) /\
    gmor_surj A (img_graph B A f) f /\
    gmor_inj (img_graph B A f) B (gmor_id (img_graph B A f)) /\
    gmor_comp A (gmor_id (img_graph B A f)) f = f
Proof
  rw[img_graph_def, fagt_2_1_def, fagt_2_4_surj_def, fagt_2_4_inj_def,
     fagt_2_4_def, gmor_id_def, gmor_comp_def, restrict_def,
     gmor_component_equality, FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 7.1-c6: surjective morphisms are right-cancellable *)
Theorem fagt_7_1_c6_aux_epi:
  !A D X e g h.
    gmor_surj A D e /\ is_gmor D X g /\ is_gmor D X h /\
    gmor_comp A g e = gmor_comp A h e ==> g = h
Proof
  rw[fagt_2_4_surj_def, fagt_2_4_def, gmor_comp_def, restrict_def,
     gmor_component_equality, FUN_EQ_THM] >>
  rpt strip_tac >>
  FIRST [Cases_on `x IN D.V` >- metis_tac[] >> metis_tac[],
         Cases_on `x IN D.E` >- metis_tac[] >> metis_tac[]]
QED

(* aux for 7.1-c6: the comparison map hits D' and commutes with m, m' *)
Theorem fagt_7_1_c6_aux_pt:
  !A B D D' e m e' m'.
    gmor_surj A D e /\ is_gmor D B m /\
    is_gmor A D' e' /\ is_gmor D' B m' /\
    gmor_comp A m e = gmor_comp A m' e' ==>
    (!d. d IN D.V ==> (fct_iso D D' m m').fV d IN D'.V /\
                      m'.fV ((fct_iso D D' m m').fV d) = m.fV d) /\
    (!x. x IN D.E ==> (fct_iso D D' m m').fE x IN D'.E /\
                      m'.fE ((fct_iso D D' m m').fE x) = m.fE x)
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_2_4_surj_def, fagt_2_4_def, gmor_comp_def, restrict_def,
     gmor_component_equality, FUN_EQ_THM, fct_iso_def] >>
  rw[] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for 7.1-c6: the comparison map is a graph morphism *)
Theorem fagt_7_1_c6_aux_mor:
  !A B D D' e m e' m'.
    wf_graph D /\ wf_graph D' /\
    gmor_surj A D e /\ gmor_inj D B m /\
    is_gmor A D' e' /\ gmor_inj D' B m' /\
    gmor_comp A m e = gmor_comp A m' e' ==>
    is_gmor D D' (fct_iso D D' m m')
Proof
  rpt gen_tac >> strip_tac >>
  `is_gmor D B m /\ is_gmor D' B m'` by fs[fagt_2_4_inj_def] >>
  drule_all fagt_7_1_c6_aux_pt >> strip_tac >>
  simp[fagt_2_4_def] >> rpt conj_tac >>
  TRY (simp[fct_iso_def, restrict_def] >> NO_TAC) >>
  TRY (metis_tac[] >> NO_TAC) >>
  rpt strip_tac >> qpat_x_assum `gmor_inj D' B m'` mp_tac >>
  simp[fagt_2_4_inj_def] >> strip_tac >> first_x_assum irule >>
  fs[fagt_2_1_def, fagt_2_4_def] >> metis_tac[]
QED

(* aux for 7.1-c6: two surjective-injective factorizations are isomorphic *)
Theorem fagt_7_1_c6_aux_uniq:
  !A B D D' e m e' m'.
    wf_graph D /\ wf_graph D' /\
    gmor_surj A D e /\ gmor_inj D B m /\
    gmor_surj A D' e' /\ gmor_inj D' B m' /\
    gmor_comp A m e = gmor_comp A m' e' ==>
    is_gmor D D' (fct_iso D D' m m') /\ is_gmor D' D (fct_iso D' D m' m) /\
    gmor_comp D (fct_iso D' D m' m) (fct_iso D D' m m') = gmor_id D /\
    gmor_comp D' (fct_iso D D' m m') (fct_iso D' D m' m) = gmor_id D' /\
    gmor_comp A (fct_iso D D' m m') e = e' /\
    gmor_comp D m' (fct_iso D D' m m') = m
Proof
  rpt gen_tac >> strip_tac >>
  `is_gmor A D e /\ is_gmor A D' e'` by fs[fagt_2_4_surj_def] >>
  `is_gmor D B m /\ is_gmor D' B m'` by fs[fagt_2_4_inj_def] >>
  `is_gmor D D' (fct_iso D D' m m')` by metis_tac[fagt_7_1_c6_aux_mor] >>
  `is_gmor D' D (fct_iso D' D m' m)` by metis_tac[fagt_7_1_c6_aux_mor] >>
  qspecl_then [`A`,`B`,`D`,`D'`,`e`,`m`,`e'`,`m'`] mp_tac fagt_7_1_c6_aux_pt >>
  impl_tac >- simp[] >> strip_tac >>
  qspecl_then [`A`,`B`,`D'`,`D`,`e'`,`m'`,`e`,`m`] mp_tac fagt_7_1_c6_aux_pt >>
  impl_tac >- simp[] >> strip_tac >>
  qabbrev_tac `i = fct_iso D D' m m'` >> qabbrev_tac `j = fct_iso D' D m' m` >>
  fs[fagt_2_4_inj_def] >>
  `!a. a IN A.V ==> m.fV (e.fV a) = m'.fV (e'.fV a)`
    by (fs[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
        metis_tac[]) >>
  `!a. a IN A.E ==> m.fE (e.fE a) = m'.fE (e'.fE a)`
    by (fs[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
        metis_tac[]) >>
  fs[fagt_2_4_def] >>
  simp[gmor_comp_def, gmor_id_def, restrict_def, gmor_component_equality,
       FUN_EQ_THM] >>
  rpt conj_tac >> gen_tac >> rw[] >> metis_tac[]
QED

(* aux for 7.1-c6: e surjective and m injective with f = m.e, in Graphs *)
Definition g_si_fact_def:
  g_si_fact A B D e m f <=>
    D IN Graphs.obj /\ e IN Graphs.hom A D /\ m IN Graphs.hom D B /\
    gmor_surj A D e /\ epi Graphs A D e /\ gmor_inj D B m /\
    Graphs.comp A D B m e = f
End

(* aux for 7.1-c6: e surjective and m injective with f = m.e, in Graphs_TG *)
Definition tg_si_fact_def:
  tg_si_fact TG A B D e m f <=>
    D IN (GraphsTG TG).obj /\ e IN (GraphsTG TG).hom A D /\
    m IN (GraphsTG TG).hom D B /\
    gmor_surj (FST A) (FST D) e /\ epi (GraphsTG TG) A D e /\
    gmor_inj (FST D) (FST B) m /\
    (GraphsTG TG).comp A D B m e = f
End

(* aux for 7.1-c6: surjective morphisms are epimorphisms of Graphs *)
Theorem fagt_7_1_c6_aux_gepi:
  !A D e. gmor_surj A D e /\ wf_graph A /\ wf_graph D ==> epi Graphs A D e
Proof
  rw[fagt_A_12_epi_def, Graphs_def]
  >- fs[fagt_2_4_surj_def]
  >> qspecl_then [`A`, `D`, `Cc`, `e`, `f`, `g`] mp_tac fagt_7_1_c6_aux_epi >>
  simp[]
QED

(* aux for 7.1-c6: surjective typed morphisms are epimorphisms of Graphs_TG *)
Theorem fagt_7_1_c6_aux_tepi:
  !TG A D e. gmor_surj (FST A) (FST D) e /\ A IN (GraphsTG TG).obj /\
             D IN (GraphsTG TG).obj /\ e IN (GraphsTG TG).hom A D ==>
             epi (GraphsTG TG) A D e
Proof
  rw[fagt_A_12_epi_def, GraphsTG_def, fagt_2_6_mor_def] >>
  qspecl_then [`FST A`, `FST D`, `FST Cc`, `e`, `f`, `g`] mp_tac
    fagt_7_1_c6_aux_epi >> simp[]
QED

(* aux for 7.1-c6: the Graphs half *)
Theorem fagt_7_1_c6_aux_g:
  !(A : ('v,'e) graph) B f.
     A IN Graphs.obj /\ B IN Graphs.obj /\ f IN Graphs.hom A B ==>
     (?D e m. g_si_fact A B D e m f) /\
     (!D D' e m e' m'.
        g_si_fact A B D e m f /\ g_si_fact A B D' e' m' f ==>
        ?i. iso Graphs D D' i /\
            Graphs.comp A D D' i e = e' /\ Graphs.comp D D' B m' i = m)
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (fs[Graphs_def] >>
      drule_all fagt_7_1_c6_aux_img >> strip_tac >>
      qexistsl_tac [`img_graph B A f`, `f`, `gmor_id (img_graph B A f)`] >>
      simp[g_si_fact_def, Graphs_def] >>
      `is_gmor A (img_graph B A f) f` by fs[fagt_2_4_surj_def] >>
      `is_gmor (img_graph B A f) B (gmor_id (img_graph B A f))`
        by fs[fagt_2_4_inj_def] >>
      simp[] >>
      `epi Graphs A (img_graph B A f) f` by simp[fagt_7_1_c6_aux_gepi] >>
      fs[Graphs_def]) >>
  rpt gen_tac >> simp[g_si_fact_def] >> strip_tac >>
  fs[Graphs_def] >>
  `gmor_comp A m e = gmor_comp A m' e'` by simp[] >>
  drule_all fagt_7_1_c6_aux_uniq >> strip_tac >>
  simp[fagt_A_9_def] >> metis_tac[]
QED

(* aux for 7.1-c6: the Graphs_TG half *)
Theorem fagt_7_1_c6_aux_tg:
  !(TG : ('v,'e) graph) A B f.
     A IN (GraphsTG TG).obj /\ B IN (GraphsTG TG).obj /\
     f IN (GraphsTG TG).hom A B ==>
     (?D e m. tg_si_fact TG A B D e m f) /\
     (!D D' e m e' m'.
        tg_si_fact TG A B D e m f /\ tg_si_fact TG A B D' e' m' f ==>
        ?i. iso (GraphsTG TG) D D' i /\
            (GraphsTG TG).comp A D D' i e = e' /\
            (GraphsTG TG).comp D D' B m' i = m)
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (fs[GraphsTG_def, fagt_2_6_mor_def] >>
      qabbrev_tac `I0 = img_graph (FST B) (FST A) f` >>
      `wf_graph I0 /\ gmor_surj (FST A) I0 f /\
       gmor_inj I0 (FST B) (gmor_id I0) /\
       gmor_comp (FST A) (gmor_id I0) f = f`
        by (qunabbrev_tac `I0` >> irule fagt_7_1_c6_aux_img >> simp[]) >>
      `is_gmor (FST A) I0 f` by fs[fagt_2_4_surj_def] >>
      `is_gmor I0 (FST B) (gmor_id I0)` by fs[fagt_2_4_inj_def] >>
      `is_gmor I0 TG (gmor_comp I0 (SND B) (gmor_id I0))`
        by (qunabbrev_tac `I0` >>
            fs[fagt_2_6_def, fagt_2_4_def, gmor_comp_def, gmor_id_def,
               restrict_def, img_graph_def] >>
            rw[] >> fs[] >> metis_tac[]) >>
      qexistsl_tac [`(I0, gmor_comp I0 (SND B) (gmor_id I0))`, `f`,
                    `gmor_id I0`] >>
      simp[tg_si_fact_def] >>
      `(I0, gmor_comp I0 (SND B) (gmor_id I0)) IN (GraphsTG TG).obj /\
       f IN (GraphsTG TG).hom A (I0, gmor_comp I0 (SND B) (gmor_id I0))`
        by (simp[GraphsTG_def, fagt_2_6_mor_def, fagt_2_6_def] >>
            fs[fagt_2_6_def] >>
            simp[gmor_comp_def, gmor_id_def, restrict_def] >>
            fs[fagt_2_4_def] >> rw[] >> metis_tac[]) >>
      `epi (GraphsTG TG) A (I0, gmor_comp I0 (SND B) (gmor_id I0)) f`
        by (irule fagt_7_1_c6_aux_tepi >> fs[GraphsTG_def, fagt_2_6_def]) >>
      fs[GraphsTG_def, fagt_2_6_mor_def, fagt_2_6_def] >>
      simp[gmor_comp_def, gmor_id_def, restrict_def] >>
      fs[fagt_2_4_def] >> rw[] >> metis_tac[]) >>
  rpt gen_tac >> simp[tg_si_fact_def] >> strip_tac >>
  fs[GraphsTG_def, fagt_2_6_mor_def] >>
  `gmor_comp (FST A) m e = gmor_comp (FST A) m' e'` by simp[] >>
  drule_all fagt_7_1_c6_aux_uniq >> strip_tac >>
  qabbrev_tac `i = fct_iso (FST D) (FST D') m m'` >>
  qabbrev_tac `j = fct_iso (FST D') (FST D) m' m` >>
  simp[fagt_A_9_def] >>
  `!v. v IN (FST D).V ==> m'.fV (i.fV v) = m.fV v`
    by (rpt strip_tac >>
        qpat_x_assum `gmor_comp (FST D) m' i = m`
          (fn th => REWRITE_TAC [GSYM th]) >>
        simp[gmor_comp_def, restrict_def]) >>
  `!x. x IN (FST D).E ==> m'.fE (i.fE x) = m.fE x`
    by (rpt strip_tac >>
        qpat_x_assum `gmor_comp (FST D) m' i = m`
          (fn th => REWRITE_TAC [GSYM th]) >>
        simp[gmor_comp_def, restrict_def]) >>
  `!v. v IN (FST D').V ==> m.fV (j.fV v) = m'.fV v`
    by (rpt strip_tac >> `j.fV v IN (FST D).V` by fs[fagt_2_4_def] >>
        `i.fV (j.fV v) = v`
          by (qpat_x_assum `gmor_comp (FST D') i j = _` mp_tac >>
              simp[gmor_comp_def, gmor_id_def, restrict_def,
                   gmor_component_equality, FUN_EQ_THM] >> metis_tac[]) >>
        metis_tac[]) >>
  `!x. x IN (FST D').E ==> m.fE (j.fE x) = m'.fE x`
    by (rpt strip_tac >> `j.fE x IN (FST D).E` by fs[fagt_2_4_def] >>
        `i.fE (j.fE x) = x`
          by (qpat_x_assum `gmor_comp (FST D') i j = _` mp_tac >>
              simp[gmor_comp_def, gmor_id_def, restrict_def,
                   gmor_component_equality, FUN_EQ_THM] >> metis_tac[]) >>
        metis_tac[]) >>
  qexists_tac `i` >> simp[] >> rpt conj_tac >>
  TRY (qexists_tac `j` >> simp[]) >>
  fs[fagt_2_4_def] >> metis_tac[]
QED

(* Claim 7.1-c6 p152 l20 | deps: Def A.15, Fact A.14 | proof: own *)
Theorem fagt_7_1_c6:
  (!(A : ('v,'e) graph) B f.
     A IN Graphs.obj /\ B IN Graphs.obj /\ f IN Graphs.hom A B ==>
     (?D e m. g_si_fact A B D e m f) /\
     (!D D' e m e' m'.
        g_si_fact A B D e m f /\ g_si_fact A B D' e' m' f ==>
        ?i. iso Graphs D D' i /\
            Graphs.comp A D D' i e = e' /\ Graphs.comp D D' B m' i = m)) /\
  (!(TG : ('v,'e) graph) A B f.
     A IN (GraphsTG TG).obj /\ B IN (GraphsTG TG).obj /\
     f IN (GraphsTG TG).hom A B ==>
     (?D e m. tg_si_fact TG A B D e m f) /\
     (!D D' e m e' m'.
        tg_si_fact TG A B D e m f /\ tg_si_fact TG A B D' e' m' f ==>
        ?i. iso (GraphsTG TG) D D' i /\
            (GraphsTG TG).comp A D D' i e = e' /\
            (GraphsTG TG).comp D D' B m' i = m))
Proof
  metis_tac[fagt_7_1_c6_aux_g, fagt_7_1_c6_aux_tg]
QED
