Theory hlr4_17a

Ancestors hlr4_6 hlr4_6t hlr4_27 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_38 catA_1b catA_1 graph2_3 graph2_2b graph2_2 pred_set list

(* aux for 4.17: the category HyperGraphs of hypergraphs and hypergraph morphisms *)
Definition HyperGraphs_def:
  HyperGraphs =
    <| obj := {G | wf_hgraph G} ;
       hom := \G1 G2. {f | is_hmor G1 G2 f} ;
       id := \G. <| fV := (\v. if v IN G.V then v else ARB) ;
                    fE := (\e. if e IN G.E then e else ARB) |> ;
       comp := \G1 G2 G3 g f.
                 <| fV := (\v. if v IN G1.V then g.fV (f.fV v) else ARB) ;
                    fE := (\e. if e IN G1.E then g.fE (f.fE e) else ARB) |> |>
End

(* aux for 4.17: objects and morphisms of HyperGraphs *)
Theorem fagt_4_17_aux_1:
  (!G. G IN HyperGraphs.obj <=> wf_hgraph G) /\
  (!A B f. f IN HyperGraphs.hom A B <=> is_hmor A B f)
Proof
  simp[HyperGraphs_def]
QED

(* aux for 4.17: equal composites in Sets, elementwise *)
Theorem fagt_4_17_aux_2:
  (!A B C B' C' g f g' f'.
     Sets.comp A B C g f = Sets.comp A B' C' g' f' <=>
     !x. x IN A ==> g (f x) = g' (f' x)) /\
  (!A B C g f h.
     (!x. x NOTIN A ==> h x = ARB) ==>
     (Sets.comp A B C g f = h <=> !x. x IN A ==> g (f x) = h x)) /\
  (!A B f. f IN Sets.hom A B <=>
           (!x. x IN A ==> f x IN B) /\ (!x. x NOTIN A ==> f x = ARB))
Proof
  rw[Sets_def, FUN_EQ_THM] >> eq_tac >> rw[] >>
  TRY (first_x_assum (qspec_then `x` mp_tac) >> rw[] >> NO_TAC) >>
  rw[] >> metis_tac[]
QED

(* aux for 4.17: equal composites in HyperGraphs, elementwise *)
Theorem fagt_4_17_aux_3:
  (!X Y Z Y' Z' q p q' p'.
     HyperGraphs.comp X Y Z q p = HyperGraphs.comp X Y' Z' q' p' <=>
     (!v. v IN X.V ==> q.fV (p.fV v) = q'.fV (p'.fV v)) /\
     (!e. e IN X.E ==> q.fE (p.fE e) = q'.fE (p'.fE e))) /\
  (!X W r.
     is_hmor X W r ==>
     !Y Z q p.
     (HyperGraphs.comp X Y Z q p = r <=>
      (!v. v IN X.V ==> q.fV (p.fV v) = r.fV v) /\
      (!e. e IN X.E ==> q.fE (p.fE e) = r.fE e)))
Proof
  rw[HyperGraphs_def, hlr4_6Theory.hmor_component_equality, FUN_EQ_THM,
     fagt_4_17_u1_hmor_def] >> eq_tac >> rw[] >>
  TRY (first_x_assum (qspec_then `v` mp_tac) >> rw[] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `e` mp_tac) >> rw[] >> NO_TAC) >>
  rw[] >> metis_tac[]
QED

(* aux for 4.17: components of composites and identities *)
Theorem fagt_4_17_aux_4:
  (!X Y Z q p. (HyperGraphs.comp X Y Z q p).fV = Sets.comp X.V Y.V Z.V q.fV p.fV) /\
  (!X Y Z q p. (HyperGraphs.comp X Y Z q p).fE = Sets.comp X.E Y.E Z.E q.fE p.fE) /\
  (!G. (HyperGraphs.id G).fV = Sets.id G.V) /\
  (!G. (HyperGraphs.id G).fE = Sets.id G.E)
Proof
  simp[HyperGraphs_def, Sets_def]
QED

(* aux for 4.17: the components of a hypergraph morphism are functions *)
Theorem fagt_4_17_aux_5:
  !G H f. is_hmor G H f ==>
          f.fV IN Sets.hom G.V H.V /\ f.fE IN Sets.hom G.E H.E
Proof
  simp[fagt_4_17_u1_hmor_def, Sets_def]
QED

(* aux for 4.17: composites of components *)
Theorem fagt_4_17_aux_6:
  !X Y Z Y' Z' q p q' p'.
    HyperGraphs.comp X Y Z q p = HyperGraphs.comp X Y' Z' q' p' ==>
    Sets.comp X.V Y.V Z.V q.fV p.fV = Sets.comp X.V Y'.V Z'.V q'.fV p'.fV /\
    Sets.comp X.E Y.E Z.E q.fE p.fE = Sets.comp X.E Y'.E Z'.E q'.fE p'.fE
Proof
  simp[fagt_4_17_aux_3, fagt_4_17_aux_2]
QED

(* aux for 4.17: mapping a list inside a set *)
Theorem fagt_4_17_aux_7:
  (!l S (g : 'b -> 'c) (f : 'a -> 'b).
     set l SUBSET S ==>
     MAP (\v. if v IN S then g (f v) else ARB) l = MAP g (MAP f l)) /\
  (!l (S : 'a set).
     set l SUBSET S ==> MAP (\v. if v IN S then v else ARB) l = l) /\
  (!l S (g : 'b -> 'c) (f : 'a -> 'b) h.
     set l SUBSET S /\ (!v. v IN S ==> g (f v) = h v) ==>
     MAP g (MAP f l) = MAP h l)
Proof
  rpt conj_tac >> Induct >> rw[] >> metis_tac[]
QED

(* aux for 4.17: lists with equal images under two jointly injective maps *)
Theorem fagt_4_17_aux_8:
  !l1 l2 (S : 'a set) (p : 'a -> 'b) (q : 'a -> 'c).
    (!a1 a2. a1 IN S /\ a2 IN S /\ p a1 = p a2 /\ q a1 = q a2 ==> a1 = a2) /\
    set l1 SUBSET S /\ set l2 SUBSET S /\
    MAP p l1 = MAP p l2 /\ MAP q l1 = MAP q l2 ==> l1 = l2
Proof
  Induct >> rpt gen_tac >> Cases_on `l2` >> simp[] >>
  strip_tac >> first_x_assum irule >> metis_tac[]
QED

(* aux for 4.17: HyperGraphs is a category *)
Theorem fagt_4_17_aux_9:
  is_category HyperGraphs
Proof
  simp[fagt_2_10_def, fagt_4_17_aux_1] >> rpt conj_tac
  >- (simp[HyperGraphs_def, fagt_4_17_u1_hmor_def, fagt_4_17_u1_def,
           fagt_4_17_aux_7])
  >- (simp[HyperGraphs_def, fagt_4_17_u1_hmor_def, fagt_4_17_u1_def] >>
      rpt strip_tac >> simp[fagt_4_17_aux_7] >>
      TRY (CONV_TAC (DEPTH_CONV ETA_CONV)) >> simp[])
  >- (rw[HyperGraphs_def, FUN_EQ_THM] >> rw[] >>
      gvs[fagt_4_17_u1_hmor_def])
  >> rw[HyperGraphs_def, hlr4_6Theory.hmor_component_equality, FUN_EQ_THM] >>
  rw[] >> gvs[fagt_4_17_u1_hmor_def]
QED

(* aux for 4.17: every set is an object of Sets *)
Theorem fagt_4_17_aux_10:
  !A. A IN Sets.obj
Proof
  simp[Sets_def]
QED

(* aux for 4.17: a pullback of sets, elementwise *)
Theorem fagt_4_17_aux_11:
  !(A : 'a set) B C D (f : 'a -> 'a) g f' g'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') ==>
    (!a. a IN A ==> f' a IN B /\ g' a IN C /\ g (f' a) = f (g' a)) /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2) /\
    (!b c. b IN B /\ c IN C /\ g b = f c ==> ?a. a IN A /\ f' a = b /\ g' a = c)
Proof
  rpt gen_tac >> strip_tac >> drule fagt_4_2_aux_pb >>
  rewrite_tac[cj 3 fagt_4_17_aux_2] >> strip_tac >> rpt conj_tac
  >- metis_tac[]
  >- (rpt strip_tac >>
      first_x_assum (qspecl_then [`f' a1`,`g' a1`] mp_tac) >>
      simp_tac bool_ss [EXISTS_UNIQUE_THM] >> metis_tac[])
  >> rpt strip_tac >> first_x_assum (qspecl_then [`b`,`c`] mp_tac) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 4.17: a function chosen pointwise *)
Theorem fagt_4_17_aux_12:
  !(X : 'x set) (P : 'x -> 'a -> bool).
    (!v. v IN X ==> ?a. P v a) ==>
    ?x. (!v. v IN X ==> P v (x v)) /\ (!v. v NOTIN X ==> x v = ARB)
Proof
  rpt strip_tac >> qexists_tac `\v. if v IN X then @a. P v a else ARB` >>
  rw[] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for 4.17: the image of a list under a mediating map into a pullback *)
Theorem fagt_4_17_aux_13:
  !l (X : 'x set) (A : 'a set) xV (p : 'a -> 'b) (q : 'a -> 'c) h k L.
    set l SUBSET X /\
    (!v. v IN X ==> xV v IN A /\ p (xV v) = h v /\ q (xV v) = k v) /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ p a1 = p a2 /\ q a1 = q a2 ==> a1 = a2) /\
    set L SUBSET A /\ MAP p L = MAP h l /\ MAP q L = MAP k l ==>
    MAP xV l = L
Proof
  rpt strip_tac >>
  `MAP p (MAP xV l) = MAP h l /\ MAP q (MAP xV l) = MAP k l /\
   set (MAP xV l) SUBSET A` by
    (simp[MAP_MAP_o, MAP_EQ_f, SUBSET_DEF, MEM_MAP] >> fs[SUBSET_DEF] >>
     metis_tac[]) >>
  irule fagt_4_17_aux_8 >> metis_tac[]
QED

(* aux for 4.17: a square of hypergraphs that is a pullback on nodes and on edges *)
Theorem fagt_4_17_aux_14:
  !(A : ('e,'v) hgraph) B C D f g f' g'.
    wf_hgraph A /\ wf_hgraph B /\ wf_hgraph C /\ wf_hgraph D /\
    is_hmor C D f /\ is_hmor B D g /\ is_hmor A B f' /\ is_hmor A C g' /\
    HyperGraphs.comp A B D g f' = HyperGraphs.comp A C D f g' /\
    is_pullback Sets (A.V,B.V,C.V,D.V) (f.fV,g.fV) (f'.fV,g'.fV) /\
    is_pullback Sets (A.E,B.E,C.E,D.E) (f.fE,g.fE) (f'.fE,g'.fE) ==>
    is_pullback HyperGraphs (A,B,C,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pullback Sets (A.V,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  qpat_x_assum `is_pullback Sets (A.E,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  asm_simp_tac bool_ss [fagt_2_22_def, fagt_4_17_aux_1] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `HyperGraphs.comp X _ _ _ _ = _`
    (strip_assume_tac o REWRITE_RULE [cj 1 fagt_4_17_aux_3]) >>
  qpat_x_assum `HyperGraphs.comp A _ _ _ _ = _` kall_tac >>
  `(!v. v IN X.V ==> h.fV v IN B.V /\ k.fV v IN C.V) /\
   (!e. e IN X.E ==> h.fE e IN B.E /\ k.fE e IN C.E)` by
    metis_tac[fagt_4_17_u1_hmor_def] >>
  `?xV. (!v. v IN X.V ==> xV v IN A.V /\ f'.fV (xV v) = h.fV v /\
                          g'.fV (xV v) = k.fV v) /\
        (!v. v NOTIN X.V ==> xV v = ARB)` by
    (qspecl_then [`X.V`,`\v a. a IN A.V /\ f'.fV a = h.fV v /\ g'.fV a = k.fV v`]
       mp_tac fagt_4_17_aux_12 >> simp_tac bool_ss [] >> disch_then irule >>
     metis_tac[]) >>
  `?xE. (!e. e IN X.E ==> xE e IN A.E /\ f'.fE (xE e) = h.fE e /\
                          g'.fE (xE e) = k.fE e) /\
        (!e. e NOTIN X.E ==> xE e = ARB)` by
    (qspecl_then [`X.E`,`\v a. a IN A.E /\ f'.fE a = h.fE v /\ g'.fE a = k.fE v`]
       mp_tac fagt_4_17_aux_12 >> simp_tac bool_ss [] >> disch_then irule >>
     metis_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fV := xV ; fE := xE |>` >>
      `is_hmor X A <| fV := xV ; fE := xE |>` by
        (simp[fagt_4_17_u1_hmor_def] >> conj_tac >> rpt strip_tac
         >- (qspecl_then [`X.s e`,`X.V`,`A.V`,`xV`,`f'.fV`,`g'.fV`,`h.fV`,`k.fV`,
                          `A.s (xE e)`] mp_tac fagt_4_17_aux_13 >>
             disch_then irule >> asm_simp_tac bool_ss [] >>
             metis_tac[fagt_4_17_u1_hmor_def, fagt_4_17_u1_def])
         >> qspecl_then [`X.t e`,`X.V`,`A.V`,`xV`,`f'.fV`,`g'.fV`,`h.fV`,`k.fV`,
                         `A.t (xE e)`] mp_tac fagt_4_17_aux_13 >>
         disch_then irule >> asm_simp_tac bool_ss [] >>
         metis_tac[fagt_4_17_u1_hmor_def, fagt_4_17_u1_def]) >>
      qpat_x_assum `is_hmor X B h` (assume_tac o MATCH_MP (cj 2 fagt_4_17_aux_3)) >>
      qpat_x_assum `is_hmor X C k` (assume_tac o MATCH_MP (cj 2 fagt_4_17_aux_3)) >>
      asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> asm_simp_tac bool_ss [])
  >> rpt gen_tac >> strip_tac >>
  ntac 4 (qpat_x_assum `HyperGraphs.comp X _ _ _ _ = _` mp_tac) >>
  qpat_assum `is_hmor X B h` (assume_tac o MATCH_MP (cj 2 fagt_4_17_aux_3)) >>
  qpat_assum `is_hmor X C k` (assume_tac o MATCH_MP (cj 2 fagt_4_17_aux_3)) >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >>
  `(!v. v IN X.V ==> x.fV v IN A.V /\ x'.fV v IN A.V) /\
   (!e. e IN X.E ==> x.fE e IN A.E /\ x'.fE e IN A.E) /\
   (!v. v NOTIN X.V ==> x.fV v = ARB /\ x'.fV v = ARB) /\
   (!e. e NOTIN X.E ==> x.fE e = ARB /\ x'.fE e = ARB)` by
    (rpt (qpat_x_assum `is_hmor X A _`
            (strip_assume_tac o REWRITE_RULE [fagt_4_17_u1_hmor_def])) >>
     asm_simp_tac bool_ss []) >>
  rpt (qpat_x_assum `!Y Z q p. _` kall_tac) >>
  simp[hlr4_6Theory.hmor_component_equality, FUN_EQ_THM] >>
  conj_tac >> gen_tac
  >- (Cases_on `x'' IN X.V` >- (first_x_assum irule >> asm_simp_tac bool_ss []) >>
      asm_simp_tac bool_ss [])
  >> Cases_on `x'' IN X.E` >- (first_x_assum irule >> asm_simp_tac bool_ss []) >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.17: lifting a pair of lists into a pullback *)
Theorem fagt_4_17_aux_15:
  !b c (A : 'a set) B C f g f' g'.
    (!x y. x IN B /\ y IN C /\ g x = f y ==>
           ?a. a IN A /\ f' a = x /\ g' a = y) /\
    set b SUBSET B /\ set c SUBSET C /\ MAP g b = MAP f c ==>
    ?l. set l SUBSET A /\ MAP f' l = b /\ MAP g' l = c
Proof
  rpt strip_tac >>
  qspecl_then [`b`,`c`,`A`,`B`,`C`,`f`,`g`,`f'`,`g'`] mp_tac fagt_A_38_aux_2 >>
  fs[EVERY_MEM, SUBSET_DEF]
QED

(* aux for 4.17: HyperGraphs has pullbacks, built on nodes and on edges *)
Theorem fagt_4_17_aux_16:
  !(B : ('e,'v) hgraph) Cc D f g.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    wf_hgraph B /\ wf_hgraph Cc /\ wf_hgraph D /\
    is_hmor Cc D f /\ is_hmor B D g ==>
    ?A f' g'.
      is_pullback HyperGraphs (A,B,Cc,D) (f,g) (f',g') /\
      is_pullback Sets (A.V,B.V,Cc.V,D.V) (f.fV,g.fV) (f'.fV,g'.fV) /\
      is_pullback Sets (A.E,B.E,Cc.E,D.E) (f.fE,g.fE) (f'.fE,g'.fE)
Proof
  rpt strip_tac >>
  `?pv : 'v # 'v -> 'v. pb_inj pv` by metis_tac[pb_exists_p] >>
  `?pe : 'e # 'e -> 'e. pb_inj pe` by metis_tac[pb_exists_p] >>
  imp_res_tac fagt_4_17_aux_5 >>
  qabbrev_tac `PV = pb_set pv Cc.V B.V f.fV g.fV` >>
  qabbrev_tac `PE = pb_set pe Cc.E B.E f.fE g.fE` >>
  qabbrev_tac `bV = pb_pr2 pv PV` >> qabbrev_tac `cV = pb_pr1 pv PV` >>
  qabbrev_tac `bE = pb_pr2 pe PE` >> qabbrev_tac `cE = pb_pr1 pe PE` >>
  `is_pullback Sets (PV,B.V,Cc.V,D.V) (f.fV,g.fV) (bV,cV) /\
   is_pullback Sets (PE,B.E,Cc.E,D.E) (f.fE,g.fE) (bE,cE)` by
    (unabbrev_all_tac >> conj_tac >> irule pb_sets_pb >> asm_rewrite_tac[]) >>
  qpat_assum `is_pullback Sets (PV,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  qpat_assum `is_pullback Sets (PE,_,_,_) _ _`
    (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
  `bV IN Sets.hom PV B.V /\ cV IN Sets.hom PV Cc.V /\
   bE IN Sets.hom PE B.E /\ cE IN Sets.hom PE Cc.E` by fs[fagt_2_22_def] >>
  `?sA. !e. e IN PE ==> set (sA e) SUBSET PV /\
            MAP bV (sA e) = B.s (bE e) /\ MAP cV (sA e) = Cc.s (cE e)` by
    (simp[GSYM SKOLEM_THM, RIGHT_EXISTS_IMP_THM] >> rpt strip_tac >>
     qspecl_then [`B.s (bE e)`,`Cc.s (cE e)`,`PV`,`B.V`,`Cc.V`,`f.fV`,`g.fV`,
                  `bV`,`cV`] mp_tac fagt_4_17_aux_15 >>
     disch_then irule >>
     `bE e IN B.E /\ cE e IN Cc.E /\ g.fE (bE e) = f.fE (cE e)` by metis_tac[] >>
     asm_simp_tac bool_ss [] >>
     metis_tac[fagt_4_17_u1_hmor_def, fagt_4_17_u1_def]) >>
  `?tA. !e. e IN PE ==> set (tA e) SUBSET PV /\
            MAP bV (tA e) = B.t (bE e) /\ MAP cV (tA e) = Cc.t (cE e)` by
    (simp[GSYM SKOLEM_THM, RIGHT_EXISTS_IMP_THM] >> rpt strip_tac >>
     qspecl_then [`B.t (bE e)`,`Cc.t (cE e)`,`PV`,`B.V`,`Cc.V`,`f.fV`,`g.fV`,
                  `bV`,`cV`] mp_tac fagt_4_17_aux_15 >>
     disch_then irule >>
     `bE e IN B.E /\ cE e IN Cc.E /\ g.fE (bE e) = f.fE (cE e)` by metis_tac[] >>
     asm_simp_tac bool_ss [] >>
     metis_tac[fagt_4_17_u1_hmor_def, fagt_4_17_u1_def]) >>
  qexistsl_tac [`<| V := PV ; E := PE ; s := sA ; t := tA |>`,
                `<| fV := bV ; fE := bE |>`, `<| fV := cV ; fE := cE |>`] >>
  simp[] >> irule fagt_4_17_aux_14 >> simp[] >>
  rpt (qpat_x_assum `_ IN Sets.hom _ _`
         (strip_assume_tac o REWRITE_RULE [cj 3 fagt_4_17_aux_2])) >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  rpt (qpat_x_assum `is_pullback _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `is_hmor _ _ _` kall_tac) >>
  rpt (qpat_x_assum `wf_hgraph _` kall_tac) >>
  simp_tac (srw_ss()) [fagt_4_17_u1_hmor_def, fagt_4_17_u1_def,
                       cj 1 fagt_4_17_aux_3] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
  res_tac >> asm_rewrite_tac[]
QED

(* aux for 4.17: the components of an isomorphism of hypergraphs *)
Theorem fagt_4_17_aux_17:
  !(A : ('e,'v) hgraph) P d.
    iso HyperGraphs A P d ==>
    iso Sets A.V P.V d.fV /\ iso Sets A.E P.E d.fE
Proof
  rw[fagt_A_9_def, fagt_4_17_aux_1, fagt_4_17_aux_10] >>
  imp_res_tac fagt_4_17_aux_5 >> asm_rewrite_tac[]
  >- (qexists_tac `j.fV` >> metis_tac[fagt_4_17_aux_4])
  >> qexists_tac `j.fE` >> metis_tac[fagt_4_17_aux_4]
QED

(* aux for 4.17: a pullback in HyperGraphs is one on nodes and on edges *)
Theorem fagt_4_17_aux_18:
  !(A : ('e,'v) hgraph) B C D f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    is_pullback HyperGraphs (A,B,C,D) (f,g) (f',g') ==>
    is_pullback Sets (A.V,B.V,C.V,D.V) (f.fV,g.fV) (f'.fV,g'.fV) /\
    is_pullback Sets (A.E,B.E,C.E,D.E) (f.fE,g.fE) (f'.fE,g'.fE)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_hgraph B /\ wf_hgraph C /\ wf_hgraph D /\ is_hmor C D f /\ is_hmor B D g` by
    fs[fagt_2_22_def, fagt_4_17_aux_1] >>
  `?P p1 p2.
      is_pullback HyperGraphs (P,B,C,D) (f,g) (p1,p2) /\
      is_pullback Sets (P.V,B.V,C.V,D.V) (f.fV,g.fV) (p1.fV,p2.fV) /\
      is_pullback Sets (P.E,B.E,C.E,D.E) (f.fE,g.fE) (p1.fE,p2.fE)` by
    metis_tac[fagt_4_17_aux_16] >>
  qspecl_then [`HyperGraphs`,`P`,`A`,`B`,`C`,`D`,`f`,`g`,`p1`,`p2`,`f'`,`g'`]
    mp_tac (cj 1 fagt_2_27) >>
  asm_rewrite_tac[fagt_4_17_aux_9] >> strip_tac >>
  imp_res_tac fagt_4_17_aux_17 >>
  `f'.fV = Sets.comp A.V P.V B.V p1.fV d.fV /\
   g'.fV = Sets.comp A.V P.V C.V p2.fV d.fV /\
   f'.fE = Sets.comp A.E P.E B.E p1.fE d.fE /\
   g'.fE = Sets.comp A.E P.E C.E p2.fE d.fE` by metis_tac[fagt_4_17_aux_4] >>
  asm_rewrite_tac[] >> conj_tac >> irule fagt_4_15_c4_aux_pbiso >>
  asm_rewrite_tac[fagt_2_12_c1]
QED
