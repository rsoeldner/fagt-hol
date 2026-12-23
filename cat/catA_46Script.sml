Theory catA_46

Ancestors catA_4 catA_1 graph2_2 graph2_1 pred_set

Datatype:
  sch_obj = SchE | SchV
End

Datatype:
  sch_mor = SchId sch_obj | SchS | SchT
End

(* aux for A.46: the schema category E => V with arrows s, t *)
Definition sch_cat_def:
  sch_cat =
    <| obj := UNIV ;
       hom := \A B. if A = B then {SchId A}
                    else if A = SchE /\ B = SchV then {SchS; SchT} else {} ;
       id := \A. SchId A ;
       comp := \A B Cc g f. if g = SchId B then f else g |>
End

(* aux for A.46: graphs whose source and target are ARB off the edges *)
Definition ext_graph_def:
  ext_graph (G : ('v,'e) graph) <=>
    wf_graph G /\
    (!e. e NOTIN G.E ==> G.s e = ARB) /\
    (!e. e NOTIN G.E ==> G.t e = ARB)
End

(* aux for A.46: the full subcategory of Graphs on the extensional graphs *)
Definition GraphsExt_def:
  GraphsExt =
    <| obj := {G | ext_graph G} ;
       hom := Graphs.hom ;
       id := Graphs.id ;
       comp := Graphs.comp |>
End

(* aux for A.46: extensional normalisation of a graph *)
Definition gnorm_def:
  gnorm (G : ('v,'e) graph) =
    <| V := G.V ; E := G.E ;
       s := restrict G.E G.s ; t := restrict G.E G.t |>
End

(* aux for A.46: F on objects *)
Definition a46_fobj_def:
  a46_fobj (G : ('a,'a) graph) =
    <| fobj := \X. if X = SchE then G.E else G.V ;
       fmor := \X Y m.
         if Y = X /\ m = SchId X then
           restrict (if X = SchE then G.E else G.V) (\x. x)
         else if X = SchE /\ Y = SchV /\ m = SchS then restrict G.E G.s
         else if X = SchE /\ Y = SchV /\ m = SchT then restrict G.E G.t
         else ARB |>
End

(* aux for A.46: F on morphisms *)
Definition a46_fmor_def:
  a46_fmor (f : ('a,'a,'a,'a) gmor) = \X. if X = SchE then f.fE else f.fV
End

(* aux for A.46: F^-1 on objects *)
Definition a46_gobj_def:
  a46_gobj (D : (sch_mor, 'a -> 'a, sch_obj, 'a set) functor) =
    <| V := D.fobj SchV ; E := D.fobj SchE ;
       s := D.fmor SchE SchV SchS ; t := D.fmor SchE SchV SchT |>
End

(* aux for A.46: F^-1 on morphisms *)
Definition a46_gmor_def:
  a46_gmor (eta : sch_obj -> 'a -> 'a) = <| fV := eta SchV ; fE := eta SchE |>
End

(* aux for A.46: the functor F on extensional graphs *)
Definition a46_F_def:
  a46_F =
    <| fobj := \G. if ext_graph G then a46_fobj G else ARB ;
       fmor := \G H f. if ext_graph G /\ ext_graph H /\ is_gmor G H f
                       then a46_fmor f else ARB |>
End

(* aux for A.46: the functor F^-1 *)
Definition a46_G_def:
  a46_G =
    <| fobj := \D. if is_functor sch_cat Sets D then a46_gobj D else ARB ;
       fmor := \D1 D2 eta.
         if is_functor sch_cat Sets D1 /\ is_functor sch_cat Sets D2 /\
            is_nat_trans sch_cat Sets D1 D2 eta
         then a46_gmor eta else ARB |>
End

(* aux for A.46: F on all graphs, through the normalisation *)
Definition a46_Fw_def:
  a46_Fw =
    <| fobj := \G. if wf_graph G then a46_fobj G else ARB ;
       fmor := \G H f. if wf_graph G /\ wf_graph H /\ is_gmor G H f
                       then a46_fmor f else ARB |>
End

fun sch_cases_tac (asl,w) =
  MAP_EVERY (fn v => Cases_on [ANTIQUOTE v])
    (filter (fn v => type_of v = ``:sch_obj``) (free_varsl (w::asl))) (asl,w);

(* aux for A.46: the schema is a category *)
Theorem fagt_A_46_aux_sch:
  is_category sch_cat
Proof
  rewrite_tac[fagt_2_10_def] >> rpt conj_tac >> rpt gen_tac >>
  sch_cases_tac >>
  simp[sch_cat_def] >> rw[] >> gvs[]
QED

(* aux for A.46: every functor S -> Sets has extensional source and target *)
Theorem fagt_A_46_aux_ext:
  !(D : (sch_mor, 'a -> 'a, sch_obj, 'a set) functor).
    is_functor sch_cat Sets D ==>
    !x. x NOTIN D.fobj SchE ==> D.fmor SchE SchV SchS x = ARB
Proof
  rw[fagt_A_33_def] >>
  qpat_x_assum `!A B f. _ ==> D.fmor A B f IN Sets.hom _ _`
    (qspecl_then [`SchE`,`SchV`,`SchS`] mp_tac) >>
  simp[sch_cat_def, Sets_def]
QED

(* aux for A.46: Graphs has graphs whose source map is not extensional *)
Theorem fagt_A_46_aux_nonext:
  ?G : (bool,bool) graph.
    G IN Graphs.obj /\ G.E = {} /\ G.s T <> ARB
Proof
  Cases_on `(ARB : bool)`
  >- (qexists_tac `<| V := {}; E := {}; s := (\e. F); t := (\e. F) |>` >>
      simp[Graphs_def, fagt_2_1_def])
  >- (qexists_tac `<| V := {}; E := {}; s := (\e. T); t := (\e. T) |>` >>
      simp[Graphs_def, fagt_2_1_def])
QED

val a46_defs = [a46_fobj_def, a46_fmor_def, a46_gobj_def, a46_gmor_def,
                ext_graph_def, sch_cat_def, Sets_def, restrict_def,
                fagt_2_1_def];

(* aux for A.46 *)
Theorem fagt_A_46_aux_1:
  !(G : ('a,'a) graph). wf_graph G ==> is_functor sch_cat Sets (a46_fobj G)
Proof
  rw[fagt_A_33_def] >> sch_cases_tac >>
  gvs[a46_fobj_def, sch_cat_def, Sets_def, restrict_def, fagt_2_1_def] >>
  rw[] >> gvs[FUN_EQ_THM] >> rw[] >> gvs[]
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_2:
  !(G : ('a,'a) graph) H f.
    is_gmor G H f ==>
    is_nat_trans sch_cat Sets (a46_fobj G) (a46_fobj H) (a46_fmor f)
Proof
  rw[fagt_A_35_def] >> sch_cases_tac >>
  gvs[a46_fobj_def, a46_fmor_def, sch_cat_def, Sets_def, restrict_def,
      fagt_2_4_def] >>
  rw[] >> gvs[FUN_EQ_THM] >> rw[] >> gvs[]
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_3:
  !(D : (sch_mor, 'a -> 'a, sch_obj, 'a set) functor).
    is_functor sch_cat Sets D ==> ext_graph (a46_gobj D)
Proof
  rw[fagt_A_33_def] >>
  qpat_x_assum `!A B f. _ ==> D.fmor A B f IN Sets.hom _ _`
    (fn th => qspecl_then [`SchE`,`SchV`,`SchS`] mp_tac th >>
              qspecl_then [`SchE`,`SchV`,`SchT`] mp_tac th) >>
  simp a46_defs
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_4:
  !(D1 : (sch_mor, 'a -> 'a, sch_obj, 'a set) functor) D2 eta.
    is_nat_trans sch_cat Sets D1 D2 eta ==>
    is_gmor (a46_gobj D1) (a46_gobj D2) (a46_gmor eta)
Proof
  rw[fagt_A_35_def] >>
  qpat_x_assum `!A B f. _ ==> _ = _`
    (fn th => qspecl_then [`SchE`,`SchV`,`SchS`] assume_tac th >>
              qspecl_then [`SchE`,`SchV`,`SchT`] assume_tac th) >>
  first_assum (qspec_then `SchE` assume_tac) >>
  first_x_assum (qspec_then `SchV` assume_tac) >>
  gvs[fagt_2_4_def, a46_gobj_def, a46_gmor_def, sch_cat_def, Sets_def,
      FUN_EQ_THM] >>
  rpt strip_tac >> rpt (first_x_assum (qspec_then `e` mp_tac)) >> simp[]
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_5:
  !(G : ('a,'a) graph). ext_graph G ==> a46_gobj (a46_fobj G) = G
Proof
  rw[ext_graph_def, a46_gobj_def, a46_fobj_def, restrict_def,
     graph_component_equality, FUN_EQ_THM] >> rw[]
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_6:
  !(D : (sch_mor, 'a -> 'a, sch_obj, 'a set) functor).
    is_functor sch_cat Sets D ==> a46_fobj (a46_gobj D) = D
Proof
  rw[fagt_A_33_def] >>
  simp[a46_fobj_def, a46_gobj_def, functor_component_equality] >>
  conj_tac >- (simp[FUN_EQ_THM] >> Cases >> simp[]) >>
  simp[Once FUN_EQ_THM] >> Cases >>
  simp[Once FUN_EQ_THM] >> Cases >>
  simp[Once FUN_EQ_THM] >> Cases >>
  gvs[sch_cat_def, Sets_def, restrict_def] >>
  TRY (rename1 `SchId X` >> Cases_on `X` >> gvs[]) >>
  rw[FUN_EQ_THM] >> rw[] >>
  qpat_x_assum `!A B f. D.fmor A B f IN _`
    (fn th => qspecl_then [`SchE`,`SchV`,`SchS`] mp_tac th >>
              qspecl_then [`SchE`,`SchV`,`SchT`] mp_tac th) >>
  simp[]
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_7:
  (!(f : ('a,'a,'a,'a) gmor). a46_gmor (a46_fmor f) = f) /\
  (!(eta : sch_obj -> 'a -> 'a). a46_fmor (a46_gmor eta) = eta)
Proof
  rw[a46_gmor_def, a46_fmor_def, gmor_component_equality, FUN_EQ_THM] >>
  rw[] >> Cases_on `x` >> gvs[]
QED

(* aux for A.46: the extensional graphs form a category *)
Theorem fagt_A_46_aux_8:
  is_category (GraphsExt : (('a,'a,'a,'a) gmor, ('a,'a) graph) cat)
Proof
  assume_tac (INST_TYPE [beta |-> alpha] fagt_2_12_c2) >>
  fs[fagt_2_10_def, GraphsExt_def, Graphs_def, ext_graph_def] >>
  rpt strip_tac >> res_tac >> fs[]
QED

(* aux for A.46: every graph is isomorphic in Graphs to its normalisation *)
Theorem fagt_A_46_aux_9:
  !(G : ('v,'e) graph).
    wf_graph G ==>
    ext_graph (gnorm G) /\ iso Graphs (gnorm G) G (gmor_id G) /\
    (ext_graph G ==> gnorm G = G)
Proof
  rw[fagt_A_9_def, ext_graph_def, gnorm_def, Graphs_def, fagt_2_1_def,
     fagt_2_4_def, gmor_id_def, restrict_def, graph_component_equality,
     FUN_EQ_THM]
  >- (qexists_tac `gmor_id G` >>
      rw[gmor_id_def, gmor_comp_def, restrict_def, gmor_component_equality,
         FUN_EQ_THM]) >>
  rw[]
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_fc:
  (functor_cat C D).obj = {X | is_functor C D X} /\
  (functor_cat C D).hom X Y = {eta | is_nat_trans C D X Y eta} /\
  (functor_cat C D).id X = (\A. if A IN C.obj then D.id (X.fobj A) else ARB) /\
  (functor_cat C D).comp X Y Z b a =
    (\A. if A IN C.obj then D.comp (X.fobj A) (Y.fobj A) (Z.fobj A) (b A) (a A)
         else ARB)
Proof
  simp[fagt_A_36_def, EXTENSION, IN_DEF]
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_gc:
  (!A : ('a,'a) graph. wf_graph A ==> is_gmor A A (gmor_id A)) /\
  (!(A : ('a,'a) graph) (B : ('a,'a) graph) (Cc : ('a,'a) graph) g f.
     wf_graph A /\ wf_graph B /\ wf_graph Cc /\ is_gmor B Cc g /\
     is_gmor A B f ==> is_gmor A Cc (gmor_comp A g f))
Proof
  assume_tac (INST_TYPE [beta |-> alpha] fagt_2_12_c2) >>
  fs[fagt_2_10_def, Graphs_def] >> rpt strip_tac >> res_tac >> fs[]
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_10:
  is_functor GraphsExt (functor_cat sch_cat Sets)
    (a46_F : (('a,'a,'a,'a) gmor, sch_obj -> 'a -> 'a, ('a,'a) graph,
              (sch_mor, 'a -> 'a, sch_obj, 'a set) functor) functor)
Proof
  simp[Once fagt_A_33_def, GraphsExt_def, Graphs_def, fagt_A_46_aux_fc,
       a46_F_def] >>
  rpt conj_tac
  >- simp[fagt_A_46_aux_1, ext_graph_def]
  >- simp[fagt_A_46_aux_2]
  >- (rw[] >> gvs[])
  >- (rpt strip_tac >>
      `is_gmor A Cc (gmor_comp A g f)` by
        (irule (cj 2 fagt_A_46_aux_gc) >> fs[ext_graph_def] >>
         qexists_tac `B` >> simp[]) >>
      simp[] >>
      fs[a46_fmor_def, a46_fobj_def, gmor_comp_def, restrict_def, Sets_def,
         sch_cat_def, FUN_EQ_THM, fagt_2_4_def] >>
      Cases >> simp[] >> rw[] >> gvs[])
  >- (rpt strip_tac >>
      `is_gmor A A (gmor_id A)` by
        (irule (cj 1 fagt_A_46_aux_gc) >> fs[ext_graph_def]) >>
      simp[] >>
      simp[a46_fmor_def, a46_fobj_def, gmor_id_def, restrict_def, Sets_def,
           sch_cat_def, FUN_EQ_THM] >>
      Cases >> simp[])
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_11:
  is_functor (functor_cat sch_cat Sets) GraphsExt
    (a46_G : (sch_obj -> 'a -> 'a, ('a,'a,'a,'a) gmor,
              (sch_mor, 'a -> 'a, sch_obj, 'a set) functor,
              ('a,'a) graph) functor)
Proof
  simp[Once fagt_A_33_def, GraphsExt_def, Graphs_def, fagt_A_46_aux_fc,
       a46_G_def] >>
  rpt conj_tac
  >- simp[fagt_A_46_aux_3]
  >- simp[fagt_A_46_aux_4]
  >- (rw[] >> gvs[])
  >- (rpt strip_tac >>
      qabbrev_tac `h = gmor_comp (a46_gobj A) (a46_gmor g) (a46_gmor f)` >>
      `is_gmor (a46_gobj A) (a46_gobj Cc) h` by
        (qunabbrev_tac `h` >> irule (cj 2 fagt_A_46_aux_gc) >>
         imp_res_tac fagt_A_46_aux_3 >> fs[ext_graph_def] >>
         qexists_tac `a46_gobj B` >> simp[fagt_A_46_aux_4]) >>
      `(\X. if X IN sch_cat.obj then
              Sets.comp (A.fobj X) (B.fobj X) (Cc.fobj X) (g X) (f X)
            else ARB) = a46_fmor h` by
        (qunabbrev_tac `h` >>
         simp[a46_fmor_def, a46_gmor_def, a46_gobj_def, gmor_comp_def,
              restrict_def, Sets_def, sch_cat_def, FUN_EQ_THM] >>
         Cases >> simp[]) >>
      `is_nat_trans sch_cat Sets A Cc (a46_fmor h)` by
        metis_tac[fagt_A_46_aux_2, fagt_A_46_aux_6] >>
      simp[fagt_A_46_aux_7])
  >- (rpt strip_tac >>
      qabbrev_tac `h = gmor_id (a46_gobj A)` >>
      `is_gmor (a46_gobj A) (a46_gobj A) h` by
        (qunabbrev_tac `h` >> irule (cj 1 fagt_A_46_aux_gc) >>
         imp_res_tac fagt_A_46_aux_3 >> fs[ext_graph_def]) >>
      `(\X. if X IN sch_cat.obj then Sets.id (A.fobj X) else ARB) =
       a46_fmor h` by
        (qunabbrev_tac `h` >>
         simp[a46_fmor_def, a46_gobj_def, gmor_id_def,
              restrict_def, Sets_def, sch_cat_def, FUN_EQ_THM] >>
         Cases >> simp[]) >>
      `is_nat_trans sch_cat Sets A A (a46_fmor h)` by
        metis_tac[fagt_A_46_aux_2, fagt_A_46_aux_6] >>
      simp[fagt_A_46_aux_7])
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_12:
  is_functor Graphs (functor_cat sch_cat Sets)
    (a46_Fw : (('a,'a,'a,'a) gmor, sch_obj -> 'a -> 'a, ('a,'a) graph,
               (sch_mor, 'a -> 'a, sch_obj, 'a set) functor) functor)
Proof
  simp[Once fagt_A_33_def, Graphs_def, fagt_A_46_aux_fc, a46_Fw_def] >>
  rpt conj_tac
  >- simp[fagt_A_46_aux_1]
  >- simp[fagt_A_46_aux_2]
  >- (rw[] >> gvs[])
  >- (rpt strip_tac >>
      `is_gmor A Cc (gmor_comp A g f)` by
        (irule (cj 2 fagt_A_46_aux_gc) >> simp[] >>
         qexists_tac `B` >> simp[]) >>
      simp[] >>
      fs[a46_fmor_def, a46_fobj_def, gmor_comp_def, restrict_def, Sets_def,
         sch_cat_def, FUN_EQ_THM, fagt_2_4_def] >>
      Cases >> simp[] >> rw[] >> gvs[])
  >- (rpt strip_tac >>
      `is_gmor A A (gmor_id A)` by
        (irule (cj 1 fagt_A_46_aux_gc) >> simp[]) >>
      simp[] >>
      simp[a46_fmor_def, a46_fobj_def, gmor_id_def, restrict_def, Sets_def,
           sch_cat_def, FUN_EQ_THM] >>
      Cases >> simp[])
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_13:
  !(G : ('a,'a) graph). a46_gobj (a46_fobj G) = gnorm G
Proof
  rw[a46_gobj_def, a46_fobj_def, gnorm_def]
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_15:
  is_functor (functor_cat sch_cat Sets) Graphs
    (a46_G : (sch_obj -> 'a -> 'a, ('a,'a,'a,'a) gmor,
              (sch_mor, 'a -> 'a, sch_obj, 'a set) functor,
              ('a,'a) graph) functor)
Proof
  mp_tac fagt_A_46_aux_11 >>
  simp[fagt_A_33_def, GraphsExt_def, Graphs_def, ext_graph_def] >>
  strip_tac >> rpt conj_tac >> rpt gen_tac >> strip_tac >> res_tac >> fs[]
QED

(* aux for A.46 *)
Theorem fagt_A_46_aux_16:
  (!(D : (sch_mor, 'a -> 'a, sch_obj, 'a set) functor).
     is_functor sch_cat Sets D ==>
     is_nat_trans sch_cat Sets D D ((functor_cat sch_cat Sets).id D) /\
     (functor_cat sch_cat Sets).comp D D D
       ((functor_cat sch_cat Sets).id D)
       ((functor_cat sch_cat Sets).id D) = (functor_cat sch_cat Sets).id D) /\
  (!(D1 : (sch_mor, 'a -> 'a, sch_obj, 'a set) functor) D2 eta.
     is_functor sch_cat Sets D1 /\ is_functor sch_cat Sets D2 /\
     is_nat_trans sch_cat Sets D1 D2 eta ==>
     (functor_cat sch_cat Sets).comp D1 D1 D2 eta
       ((functor_cat sch_cat Sets).id D1) = eta /\
     (functor_cat sch_cat Sets).comp D1 D2 D2
       ((functor_cat sch_cat Sets).id D2) eta = eta)
Proof
  conj_tac >> rpt gen_tac >> strip_tac >>
  simp[fagt_A_46_aux_fc] >>
  fs[fagt_A_35_def, fagt_A_33_def, sch_cat_def, Sets_def, FUN_EQ_THM] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for A.46: Graphs is equivalent to the functor category *)
Theorem fagt_A_46_aux_14:
  fagt_A_47 (Graphs : (('a,'a,'a,'a) gmor, ('a,'a) graph) cat)
            (functor_cat sch_cat (Sets : ('a -> 'a, 'a set) cat))
Proof
  simp[fagt_A_47_def] >>
  qexistsl_tac [`a46_Fw`, `a46_G`,
                `\G. if wf_graph G then gmor_id G else ARB`,
                `\D. if is_functor sch_cat Sets D
                     then (functor_cat sch_cat Sets).id D else ARB`] >>
  simp[fagt_A_46_aux_12, fagt_A_46_aux_15] >>
  `!G : ('a,'a) graph. wf_graph G ==>
       a46_G.fobj (a46_Fw.fobj G) = gnorm G` by
    simp[a46_G_def, a46_Fw_def, fagt_A_46_aux_1, fagt_A_46_aux_13] >>
  `!(G : ('a,'a) graph) H f. wf_graph G /\ wf_graph H /\ is_gmor G H f ==>
       a46_G.fmor (a46_Fw.fobj G) (a46_Fw.fobj H) (a46_Fw.fmor G H f) = f` by
    simp[a46_G_def, a46_Fw_def, fagt_A_46_aux_1, fagt_A_46_aux_2,
         fagt_A_46_aux_7] >>
  `!D : (sch_mor, 'a -> 'a, sch_obj, 'a set) functor.
       is_functor sch_cat Sets D ==>
       wf_graph (a46_gobj D) /\ a46_Fw.fobj (a46_G.fobj D) = D` by
    (rpt strip_tac >> imp_res_tac fagt_A_46_aux_3 >>
     fs[a46_G_def, a46_Fw_def, ext_graph_def, fagt_A_46_aux_6]) >>
  `!(D1 : (sch_mor, 'a -> 'a, sch_obj, 'a set) functor) D2 eta.
       is_functor sch_cat Sets D1 /\ is_functor sch_cat Sets D2 /\
       is_nat_trans sch_cat Sets D1 D2 eta ==>
       a46_Fw.fmor (a46_G.fobj D1) (a46_G.fobj D2) (a46_G.fmor D1 D2 eta) =
       eta` by
    (rpt strip_tac >> res_tac >>
     simp[a46_G_def, a46_Fw_def, fagt_A_46_aux_4, fagt_A_46_aux_7]) >>
  rpt conj_tac
  >- (simp[fagt_A_35_def, fun_comp_def, id_functor_def] >>
      simp[Graphs_def] >> rpt strip_tac
      >- (drule fagt_A_46_aux_9 >> simp[fagt_A_9_def, Graphs_def])
      >- (fs[fagt_2_4_def, gnorm_def, gmor_comp_def, gmor_id_def,
             restrict_def, gmor_component_equality, FUN_EQ_THM] >>
          rw[] >> gvs[]))
  >- (simp[fagt_A_35_def, fun_comp_def, id_functor_def] >>
      simp[fagt_A_46_aux_fc] >> rpt strip_tac
      >- fs[fagt_A_46_aux_16, GSYM fagt_A_46_aux_fc]
      >- (mp_tac (cj 2 fagt_A_46_aux_16) >>
          simp[fagt_A_46_aux_fc] >> metis_tac[]))
  >- (simp[Graphs_def] >> rpt strip_tac >>
      drule fagt_A_46_aux_9 >> simp[Graphs_def])
  >- (rpt strip_tac >>
      `is_functor sch_cat Sets B` by fs[fagt_A_46_aux_fc] >>
      drule (cj 1 fagt_A_46_aux_16) >> strip_tac >>
      simp[fagt_A_9_def] >>
      simp[cj 1 fagt_A_46_aux_fc, cj 2 fagt_A_46_aux_fc] >>
      qexists_tac `(functor_cat sch_cat Sets).id B` >> simp[])
QED

(* Fact A.46 p351 l15 | deps: Def A.44, Def A.36, Def A.33, Def A.35, Def 2.1, Def 2.4, Fact 2.5 | ENCODING.md difference 6: (a),(b),(c) below | proof: own *)
Theorem fagt_A_46:
  is_category (GraphsExt : (('a,'a,'a,'a) gmor, ('a,'a) graph) cat) /\
  fagt_A_44 (GraphsExt : (('a,'a,'a,'a) gmor, ('a,'a) graph) cat)
            (functor_cat sch_cat (Sets : ('a -> 'a, 'a set) cat)) /\
  fagt_A_47 (Graphs : (('a,'a,'a,'a) gmor, ('a,'a) graph) cat)
            (functor_cat sch_cat (Sets : ('a -> 'a, 'a set) cat)) /\
  GraphsExt.obj SUBSET (Graphs : (('a,'a,'a,'a) gmor, ('a,'a) graph) cat).obj /\
  (!(G : ('a,'a) graph) H. GraphsExt.hom G H = Graphs.hom G H) /\
  (!(G : ('a,'a) graph). GraphsExt.id G = Graphs.id G) /\
  (!(G : ('a,'a) graph) H K g f.
     GraphsExt.comp G H K g f = Graphs.comp G H K g f) /\
  (!(G : ('a,'a) graph).
     G IN Graphs.obj ==>
     gnorm G IN GraphsExt.obj /\ iso Graphs (gnorm G) G (gmor_id G) /\
     (G IN GraphsExt.obj ==> gnorm G = G))
Proof
  rpt conj_tac
  >- simp[fagt_A_46_aux_8]
  >- (simp[fagt_A_44_def] >>
      qexistsl_tac [`a46_F`, `a46_G`] >>
      simp[fagt_A_46_aux_10, fagt_A_46_aux_11] >>
      simp[fun_comp_def, id_functor_def, functor_component_equality,
           a46_F_def, a46_G_def, GraphsExt_def, Graphs_def,
           fagt_A_46_aux_fc, FUN_EQ_THM] >>
      rpt strip_tac >> rw[] >>
      gvs[fagt_A_46_aux_5, fagt_A_46_aux_6, fagt_A_46_aux_7] >>
      metis_tac[fagt_A_46_aux_1, fagt_A_46_aux_2, fagt_A_46_aux_3,
                fagt_A_46_aux_4, ext_graph_def])
  >- simp[fagt_A_46_aux_14]
  >- simp[GraphsExt_def, Graphs_def, SUBSET_DEF, ext_graph_def]
  >- simp[GraphsExt_def]
  >- simp[GraphsExt_def]
  >- simp[GraphsExt_def]
  >- (gen_tac >> strip_tac >>
      `wf_graph G` by fs[Graphs_def] >>
      drule fagt_A_46_aux_9 >> simp[GraphsExt_def])
QED
