Theory graph2_2b

Ancestors graph2_1 graph2_2 catA_1 pred_set cardinal

(* aux for 2.23: p codes pairs of elements as elements *)
Definition pb_inj_def:
  pb_inj (p : 'a # 'a -> 'a) <=> (!x y. p x = p y ==> x = y)
End

Definition pb_dec_def:
  pb_dec (p : 'a # 'a -> 'a) a = @x. p x = a
End

(* the pullback set {(c,b) | f c = g b}, its elements coded by p *)
Definition pb_set_def:
  pb_set (p : 'a # 'a -> 'a) C B (f : 'a -> 'd) (g : 'a -> 'd) =
    {a | ?c b. c IN C /\ b IN B /\ f c = g b /\ a = p (c,b)}
End

(* the projections g' : A -> C and f' : A -> B *)
Definition pb_pr1_def:
  pb_pr1 (p : 'a # 'a -> 'a) S a = if a IN S then FST (pb_dec p a) else ARB
End

Definition pb_pr2_def:
  pb_pr2 (p : 'a # 'a -> 'a) S a = if a IN S then SND (pb_dec p a) else ARB
End

Theorem pb_dec_p:
  pb_inj p ==> pb_dec p (p x) = x
Proof
  rw[pb_dec_def] >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  metis_tac[pb_inj_def]
QED

Theorem pb_pr_p:
  pb_inj p /\ c IN C /\ b IN B /\ f c = g b ==>
  pb_pr1 p (pb_set p C B f g) (p (c,b)) = c /\
  pb_pr2 p (pb_set p C B f g) (p (c,b)) = b /\
  p (c,b) IN pb_set p C B f g
Proof
  strip_tac >>
  `p (c,b) IN pb_set p C B f g` by (simp[pb_set_def] >> metis_tac[]) >>
  simp[pb_pr1_def, pb_pr2_def, pb_dec_p]
QED

Theorem pb_set_mem:
  pb_inj p /\ a IN pb_set p C B f g ==>
  ?c b. c IN C /\ b IN B /\ f c = g b /\ a = p (c,b) /\
        pb_pr1 p (pb_set p C B f g) a = c /\ pb_pr2 p (pb_set p C B f g) a = b
Proof
  strip_tac >>
  `?c b. c IN C /\ b IN B /\ f c = g b /\ a = p (c,b)` by (fs[pb_set_def] >> metis_tac[]) >>
  qexistsl_tac [`c`,`b`] >> pop_assum SUBST_ALL_TAC >> simp[] >> metis_tac[pb_pr_p]
QED

Theorem pb_exists_p:
  INFINITE univ(:'a) ==> ?p : 'a # 'a -> 'a. pb_inj p
Proof
  strip_tac >>
  `INFINITE (UNIV : 'a set)` by simp[] >>
  drule_then mp_tac SET_SQUARED_CARDEQ_SET >>
  simp[cardeq_def] >> strip_tac >>
  qexists_tac `f` >> fs[pb_inj_def, BIJ_DEF, INJ_DEF]
QED

(* aux for 2.23: the pullback of two sets over one element type *)
Theorem pb_sets_pb:
  pb_inj p /\ f IN Sets.hom C D /\ g IN Sets.hom B D ==>
  is_pullback Sets (pb_set p C B f g, B, C, D) (f,g)
    (pb_pr2 p (pb_set p C B f g), pb_pr1 p (pb_set p C B f g))
Proof
  strip_tac >>
  `!a. a IN pb_set p C B f g ==>
       pb_pr1 p (pb_set p C B f g) a IN C /\ pb_pr2 p (pb_set p C B f g) a IN B /\
       f (pb_pr1 p (pb_set p C B f g) a) = g (pb_pr2 p (pb_set p C B f g) a) /\
       a = p (pb_pr1 p (pb_set p C B f g) a, pb_pr2 p (pb_set p C B f g) a)` by
    (rpt strip_tac >> drule_all pb_set_mem >> strip_tac >> fs[]) >>
  qabbrev_tac `PS = pb_set p C B f g` >>
  `!a. a NOTIN PS ==> pb_pr1 p PS a = ARB /\ pb_pr2 p PS a = ARB` by
    simp[pb_pr1_def, pb_pr2_def] >>
  `!c b. c IN C /\ b IN B /\ f c = g b ==>
         pb_pr1 p PS (p (c,b)) = c /\ pb_pr2 p PS (p (c,b)) = b /\ p (c,b) IN PS` by
    (qunabbrev_tac `PS` >> metis_tac[pb_pr_p]) >>
  fs[Sets_def] >>
  simp[fagt_2_22_def, Sets_def] >> rpt conj_tac >>
  TRY (rpt strip_tac >> res_tac >> NO_TAC)
  >- (rpt strip_tac >> fs[FUN_EQ_THM] >>
      simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `\z. if z IN X then p (k z, h z) else ARB` >>
          `!z. z IN X ==> f (k z) = g (h z)` by
            (rpt strip_tac >> first_x_assum (qspec_then `z` mp_tac) >> simp[]) >>
          rpt conj_tac
          >- (rw[] >> metis_tac[])
          >- (rw[] >> metis_tac[])
          >- (rw[FUN_EQ_THM] >> metis_tac[])
          >- (rw[FUN_EQ_THM] >> metis_tac[]))
      >- (rpt strip_tac >> rw[FUN_EQ_THM] >> Cases_on `z IN X`
          >- (`x z IN PS /\ x' z IN PS` by metis_tac[] >>
              `x z = p (pb_pr1 p PS (x z), pb_pr2 p PS (x z))` by metis_tac[] >>
              `x' z = p (pb_pr1 p PS (x' z), pb_pr2 p PS (x' z))` by metis_tac[] >>
              `pb_pr1 p PS (x z) = pb_pr1 p PS (x' z) /\
               pb_pr2 p PS (x z) = pb_pr2 p PS (x' z)` by
                (first_x_assum (qspec_then `z` mp_tac) >>
                 first_x_assum (qspec_then `z` mp_tac) >>
                 first_x_assum (qspec_then `z` mp_tac) >>
                 first_x_assum (qspec_then `z` mp_tac) >> rw[] >> metis_tac[]) >>
              metis_tac[])
          >- metis_tac[]))
QED

(* aux for 2.23: property 3 *)
Theorem pb_sets_sq:
  f IN Sets.hom C D /\ g IN Sets.hom B D /\
  f' IN Sets.hom A B /\ g' IN Sets.hom A C /\
  (!a. a IN A ==> g (f' a) = f (g' a)) ==>
  (is_pullback Sets (A,B,C,D) (f,g) (f',g') <=>
   !b c. b IN B /\ c IN C /\ g b = f c ==>
         ?!a. a IN A /\ f' a = b /\ g' a = c)
Proof
  strip_tac >> fs[Sets_def] >> simp[fagt_2_22_def, Sets_def] >>
  `(\x. if x IN A then g (f' x) else ARB) = (\x. if x IN A then f (g' x) else ARB)` by
    (rw[FUN_EQ_THM] >> metis_tac[]) >>
  simp[] >> eq_tac
  >- (strip_tac >> rpt strip_tac >>
      first_x_assum (qspecl_then [`{ARB}`, `\z. if z IN {ARB} then b else ARB`,
                                  `\z. if z IN {ARB} then c else ARB`] mp_tac) >>
      impl_tac >- (simp[FUN_EQ_THM] >> rw[]) >>
      simp[EXISTS_UNIQUE_THM, FUN_EQ_THM] >> strip_tac >>
      simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `x ARB` >> simp[] >>
          qpat_x_assum `!z. (if z = ARB then f' _ else ARB) = _` (qspec_then `ARB` mp_tac) >>
          qpat_x_assum `!z. (if z = ARB then g' _ else ARB) = _` (qspec_then `ARB` mp_tac) >>
          REWRITE_TAC[] >> rpt strip_tac >> simp[])
      >- (rpt strip_tac >>
          qpat_x_assum `!x x'. _ ==> !x''. x x'' = x' x''`
            (qspecl_then [`\z. if z = ARB then a else ARB`, `\z. if z = ARB then a' else ARB`] mp_tac) >>
          impl_tac >- simp[] >>
          disch_then (qspec_then `ARB` mp_tac) >> simp[]))
  >- (strip_tac >> rpt strip_tac >> fs[FUN_EQ_THM] >>
      `!z. z IN X ==> g (h z) = f (k z)` by
        (rpt strip_tac >>
         qpat_x_assum `!x. (if x IN X then f (k x) else ARB) = _` (qspec_then `z` mp_tac) >> simp[]) >>
      `!z. z IN X ==> ?!a. a IN A /\ f' a = h z /\ g' a = k z` by
        (rpt strip_tac >>
         first_x_assum (qspecl_then [`h z`,`k z`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> metis_tac[]) >> simp[]) >>
      simp[EXISTS_UNIQUE_THM, FUN_EQ_THM] >> conj_tac
      >- (qexists_tac `\z. if z IN X then @a. a IN A /\ f' a = h z /\ g' a = k z else ARB` >>
          `!z. z IN X ==> ?a. a IN A /\ f' a = h z /\ g' a = k z` by
            metis_tac[EXISTS_UNIQUE_THM] >>
          rpt conj_tac >> rpt strip_tac >> rw[]
          >- (SELECT_ELIM_TAC >> metis_tac[])
          >- (SELECT_ELIM_TAC >> metis_tac[])
          >- (SELECT_ELIM_TAC >> metis_tac[]))
      >- (rpt strip_tac >> Cases_on `x'' IN X`
          >- (`x x'' IN A /\ x' x'' IN A` by metis_tac[] >>
              `f' (x x'') = h x'' /\ g' (x x'') = k x'' /\
               f' (x' x'') = h x'' /\ g' (x' x'') = k x''` by
                (rpt conj_tac >>
                 qpat_x_assum `!x'. (if x' IN X then f' (x x') else ARB) = h x'` (qspec_then `x''` mp_tac) >>
                 qpat_x_assum `!x'. (if x' IN X then g' (x x') else ARB) = k x'` (qspec_then `x''` mp_tac) >>
                 qpat_x_assum `!x''. (if x'' IN X then f' (x' x'') else ARB) = h x''` (qspec_then `x''` mp_tac) >>
                 qpat_x_assum `!x''. (if x'' IN X then g' (x' x'') else ARB) = k x''` (qspec_then `x''` mp_tac) >>
                 simp[]) >>
              metis_tac[EXISTS_UNIQUE_THM])
          >- metis_tac[]))
QED

(* aux for 2.23: properties 1 and 2 *)
Definition pb_props_def:
  pb_props A B C D (f : 'a -> 'a) (g : 'a -> 'a) (f' : 'a -> 'a) (g' : 'a -> 'a) <=>
    (INJ f C D ==> INJ f' A B) /\ (SURJ f C D ==> SURJ f' A B) /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2)
End

Theorem pb_uniq_aux:
  (?!a. a IN A /\ f' a = b /\ g' a = c) /\ x IN A /\ y IN A /\
  f' x = b /\ f' y = b /\ g' x = c /\ g' y = c ==> x = y
Proof
  rw[EXISTS_UNIQUE_THM] >> metis_tac[]
QED

Theorem pb_sets_props:
  f IN Sets.hom C D /\ g IN Sets.hom B D /\
  is_pullback Sets (A,B,C,D) (f,g) (f',g') ==>
  pb_props A B C D f g f' g'
Proof
  strip_tac >>
  `f' IN Sets.hom A B /\ g' IN Sets.hom A C` by fs[fagt_2_22_def] >>
  `!a. a IN A ==> g (f' a) = f (g' a)` by
    (rpt strip_tac >> fs[fagt_2_22_def, Sets_def, FUN_EQ_THM] >>
     qpat_x_assum `!x. (if x IN A then g (f' x) else ARB) = _` (qspec_then `a` mp_tac) >> simp[]) >>
  `!b c. b IN B /\ c IN C /\ g b = f c ==> ?!a. a IN A /\ f' a = b /\ g' a = c` by
    (mp_tac (SPEC_ALL pb_sets_sq) >> impl_tac >- simp[] >>
     disch_then (fn th => mp_tac (CONJUNCT1 (REWRITE_RULE [EQ_IMP_THM] th))) >>
     simp[]) >>
  `!a. a IN A ==> f' a IN B /\ g' a IN C` by fs[Sets_def] >>
  `!b. b IN B ==> g b IN D` by fs[Sets_def] >>
  `!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2` by
    (rpt strip_tac >>
     `?!a. a IN A /\ f' a = f' a1 /\ g' a = g' a1` by metis_tac[] >>
     metis_tac[pb_uniq_aux]) >>
  `INJ f C D ==> INJ f' A B` by
    (strip_tac >> simp[INJ_DEF] >> rpt strip_tac >>
     `f (g' x) = f (g' y)` by metis_tac[] >>
     `g' x = g' y` by (fs[INJ_DEF] >> metis_tac[]) >>
     metis_tac[]) >>
  `SURJ f C D ==> SURJ f' A B` by
    (strip_tac >> simp[SURJ_DEF] >> rpt strip_tac >>
     `g x IN D` by metis_tac[] >>
     `?c. c IN C /\ f c = g x` by fs[SURJ_DEF] >>
     `?!a. a IN A /\ f' a = x /\ g' a = c` by metis_tac[] >>
     `?a. a IN A /\ f' a = x /\ g' a = c` by metis_tac[EXISTS_UNIQUE_THM] >>
     metis_tac[]) >>
  simp[pb_props_def]
QED

(* aux for 2.23: the pullback graph, componentwise, with induced s and t *)
Definition pgraph_def:
  pgraph pv pe C B f g =
    <| V := pb_set pv C.V B.V f.fV g.fV ;
       E := pb_set pe C.E B.E f.fE g.fE ;
       s := (\e. pv (C.s (pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) e),
                     B.s (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e))) ;
       t := (\e. pv (C.t (pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) e),
                     B.t (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e))) |>
End

Definition pgpr1_def:
  pgpr1 pv pe C B f g =
    <| fV := pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) ;
       fE := pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) |>
End

Definition pgpr2_def:
  pgpr2 pv pe C B f g =
    <| fV := pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) ;
       fE := pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) |>
End

Theorem pg_mor_eq:
  is_gmor C D f /\ is_gmor B D g /\ c IN C.E /\ b IN B.E /\ f.fE c = g.fE b ==>
  f.fV (C.s c) = g.fV (B.s b) /\ f.fV (C.t c) = g.fV (B.t b)
Proof
  rw[fagt_2_4_def] >> metis_tac[]
QED

Theorem pb_pr_in:
  pb_inj p /\ a IN pb_set p C B f g ==>
  pb_pr1 p (pb_set p C B f g) a IN C /\ pb_pr2 p (pb_set p C B f g) a IN B
Proof
  strip_tac >> drule_all pb_set_mem >> strip_tac >> fs[]
QED

Theorem pb_pr_out:
  a NOTIN pb_set p C B f g ==>
  pb_pr1 p (pb_set p C B f g) a = ARB /\ pb_pr2 p (pb_set p C B f g) a = ARB
Proof
  simp[pb_pr1_def, pb_pr2_def]
QED

Theorem pg_graph:
  pb_inj pv /\ pb_inj pe /\ wf_graph (B : ('a,'b) graph) /\ wf_graph (C : ('a,'b) graph) /\
  is_gmor C (D : ('a,'b) graph) f /\ is_gmor B D g ==>
  wf_graph (pgraph pv pe C B f g) /\
  is_gmor (pgraph pv pe C B f g) C (pgpr1 pv pe C B f g) /\
  is_gmor (pgraph pv pe C B f g) B (pgpr2 pv pe C B f g)
Proof
  strip_tac >>
  `!e. e IN pb_set pe C.E B.E f.fE g.fE ==>
       ?c b. c IN C.E /\ b IN B.E /\ f.fE c = g.fE b /\ e = pe (c,b) /\
             pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) e = c /\
             pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e = b` by
    (rpt strip_tac >> metis_tac[pb_set_mem]) >>
  `!c b. c IN C.E /\ b IN B.E /\ f.fE c = g.fE b ==>
         f.fV (C.s c) = g.fV (B.s b) /\ f.fV (C.t c) = g.fV (B.t b)` by
    metis_tac[pg_mor_eq] >>
  `!c. c IN C.E ==> C.s c IN C.V /\ C.t c IN C.V` by fs[fagt_2_1_def] >>
  `!b. b IN B.E ==> B.s b IN B.V /\ B.t b IN B.V` by fs[fagt_2_1_def] >>
  simp[fagt_2_1_def, fagt_2_4_def, pgraph_def, pgpr1_def, pgpr2_def] >>
  rpt conj_tac >> rpt strip_tac >>
  `!c b. c IN C.E /\ b IN B.E /\ f.fE c = g.fE b ==>
     pv (C.s c, B.s b) IN pb_set pv C.V B.V f.fV g.fV /\
     pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) (pv (C.s c, B.s b)) = C.s c /\
     pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (pv (C.s c, B.s b)) = B.s b /\
     pv (C.t c, B.t b) IN pb_set pv C.V B.V f.fV g.fV /\
     pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) (pv (C.t c, B.t b)) = C.t c /\
     pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (pv (C.t c, B.t b)) = B.t b` by
    (rpt strip_tac >> res_tac >> metis_tac[pb_pr_p]) >>
  fs[pgraph_def, pgpr1_def, pgpr2_def] >> res_tac >>
  metis_tac[pb_pr_in, pb_pr_out]
QED

Theorem pb_pr_eq:
  pb_inj p /\ a IN pb_set p C B f g ==>
  f (pb_pr1 p (pb_set p C B f g) a) = g (pb_pr2 p (pb_set p C B f g) a)
Proof
  strip_tac >> drule_all pb_set_mem >> strip_tac >> fs[]
QED

Theorem pb_pr_inv:
  pb_inj p /\ a IN pb_set p C B f g ==>
  a = p (pb_pr1 p (pb_set p C B f g) a, pb_pr2 p (pb_set p C B f g) a)
Proof
  strip_tac >> drule_all pb_set_mem >> strip_tac >> fs[]
QED

Definition pmed_def:
  pmed pv pe X k h =
    <| fV := restrict X.V (\v. pv (k.fV v, h.fV v)) ;
       fE := restrict X.E (\e. pe (k.fE e, h.fE e)) |>
End

Theorem pg_uniq_aux:
  gmor_comp X (pgpr2 pv pe C B f g) y = h /\ gmor_comp X (pgpr1 pv pe C B f g) y = k ==>
  (!v. v IN X.V ==> pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) (y.fV v) = k.fV v /\
                    pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (y.fV v) = h.fV v) /\
  (!e. e IN X.E ==> pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) (y.fE e) = k.fE e /\
                    pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) (y.fE e) = h.fE e)
Proof
  strip_tac >>
  qpat_x_assum `gmor_comp _ _ _ = h` (assume_tac o SYM) >>
  qpat_x_assum `gmor_comp _ _ _ = k` (assume_tac o SYM) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  simp[gmor_comp_def, restrict_def, pgpr1_def, pgpr2_def]
QED

(* aux for 2.23: the pullback graph is a pullback in Graphs *)
Theorem pg_pullback:
  pb_inj pv /\ pb_inj pe /\ wf_graph (B : ('a,'b) graph) /\ wf_graph (C : ('a,'b) graph) /\
  wf_graph (D : ('a,'b) graph) /\ is_gmor C D f /\ is_gmor B D g ==>
  is_pullback Graphs (pgraph pv pe C B f g, B, C, D) (f,g)
    (pgpr2 pv pe C B f g, pgpr1 pv pe C B f g)
Proof
  strip_tac >>
  mp_tac (SPEC_ALL pg_graph) >> impl_tac >- simp[] >> strip_tac >>
  `!x. x IN pb_set pv C.V B.V f.fV g.fV ==>
     g.fV (pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) x) =
     f.fV (pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) x)` by metis_tac[pb_pr_eq] >>
  `!x. x IN pb_set pe C.E B.E f.fE g.fE ==>
     g.fE (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) x) =
     f.fE (pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) x)` by metis_tac[pb_pr_eq] >>
  simp[fagt_2_22_def, Graphs_def] >>
  conj_tac
  >- (simp[gmor_comp_def, gmor_component_equality, restrict_def, FUN_EQ_THM] >>
      rpt strip_tac >> rw[pgpr1_def, pgpr2_def] >> fs[pgraph_def] >>
      metis_tac[pb_pr_eq])
  >- (rpt strip_tac >>
      `(!v. v IN X.V ==> f.fV (k.fV v) = g.fV (h.fV v)) /\
       (!e. e IN X.E ==> f.fE (k.fE e) = g.fE (h.fE e))` by
        (fs[gmor_comp_def, gmor_component_equality, restrict_def, FUN_EQ_THM] >>
         rpt strip_tac >> metis_tac[]) >>
      `!v. v IN X.V ==> pv (k.fV v, h.fV v) IN pb_set pv C.V B.V f.fV g.fV` by
        (rpt strip_tac >> simp[pb_set_def] >> fs[fagt_2_4_def] >> metis_tac[]) >>
      `!e. e IN X.E ==> pe (k.fE e, h.fE e) IN pb_set pe C.E B.E f.fE g.fE` by
        (rpt strip_tac >> simp[pb_set_def] >> fs[fagt_2_4_def] >> metis_tac[]) >>
      `!v. v IN X.V ==> pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) (pv (k.fV v, h.fV v)) = k.fV v /\
                        pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (pv (k.fV v, h.fV v)) = h.fV v` by
        (rpt strip_tac >> `k.fV v IN C.V /\ h.fV v IN B.V` by fs[fagt_2_4_def] >>
         metis_tac[pb_pr_p]) >>
      `!e. e IN X.E ==> pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) (pe (k.fE e, h.fE e)) = k.fE e /\
                        pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) (pe (k.fE e, h.fE e)) = h.fE e` by
        (rpt strip_tac >> `k.fE e IN C.E /\ h.fE e IN B.E` by fs[fagt_2_4_def] >>
         metis_tac[pb_pr_p]) >>
      simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `pmed pv pe X k h` >>
          `!e. e IN X.E ==> pv (k.fV (X.s e), h.fV (X.s e)) = pv (C.s (k.fE e), B.s (h.fE e)) /\
                            pv (k.fV (X.t e), h.fV (X.t e)) = pv (C.t (k.fE e), B.t (h.fE e))` by
            (rpt strip_tac >> fs[fagt_2_4_def]) >>
          rpt conj_tac
          >- (simp[fagt_2_4_def, pmed_def, restrict_def, pgraph_def] >>
              rpt conj_tac >> rpt strip_tac >> rw[] >> res_tac >> simp[] >>
              fs[fagt_2_1_def] >> metis_tac[])
          >- (simp[gmor_comp_def, gmor_component_equality, restrict_def, FUN_EQ_THM,
                   pmed_def, pgpr2_def] >> rpt strip_tac >> rw[] >>
              fs[fagt_2_4_def])
          >- (simp[gmor_comp_def, gmor_component_equality, restrict_def, FUN_EQ_THM,
                   pmed_def, pgpr1_def] >> rpt strip_tac >> rw[] >>
              fs[fagt_2_4_def]))
      >- (rpt strip_tac >>
          `!v. v IN X.V ==> x.fV v IN pb_set pv C.V B.V f.fV g.fV` by
            (rpt strip_tac >> fs[fagt_2_4_def, pgraph_def]) >>
          `!e. e IN X.E ==> x.fE e IN pb_set pe C.E B.E f.fE g.fE` by
            (rpt strip_tac >> fs[fagt_2_4_def, pgraph_def]) >>
          `!v. v IN X.V ==> x'.fV v IN pb_set pv C.V B.V f.fV g.fV` by
            (rpt strip_tac >> fs[fagt_2_4_def, pgraph_def]) >>
          `!e. e IN X.E ==> x'.fE e IN pb_set pe C.E B.E f.fE g.fE` by
            (rpt strip_tac >> fs[fagt_2_4_def, pgraph_def]) >>
          imp_res_tac pg_uniq_aux >>
          simp[gmor_component_equality, FUN_EQ_THM] >> conj_tac >> rpt strip_tac
          >- (Cases_on `x'' IN X.V` >> fs[fagt_2_4_def, pgraph_def] >>
              metis_tac[pb_pr_inv])
          >- (Cases_on `x'' IN X.E` >> fs[fagt_2_4_def, pgraph_def] >>
              metis_tac[pb_pr_inv])))
QED


(* aux for 2.23: the pullback graph with the typing tB o f' is a pullback in GraphsTG *)
Theorem pg_tg_pullback:
  pb_inj pv /\ pb_inj pe /\ wf_graph (B : ('a,'b) graph) /\ wf_graph (C : ('a,'b) graph) /\
  wf_graph (D : ('a,'b) graph) /\ wf_graph (TG : ('a,'b) graph) /\
  is_typed_gmor TG C tC D tD f /\ is_typed_gmor TG B tB D tD g ==>
  is_pullback (GraphsTG TG)
    ((pgraph pv pe C B f g, gmor_comp (pgraph pv pe C B f g) tB (pgpr2 pv pe C B f g)),
     (B,tB), (C,tC), (D,tD)) (f,g) (pgpr2 pv pe C B f g, pgpr1 pv pe C B f g)
Proof
  strip_tac >>
  `is_gmor C D f /\ is_gmor B D g /\ is_gmor B TG tB /\ is_gmor C TG tC /\ is_gmor D TG tD /\
   (!v. v IN C.V ==> tD.fV (f.fV v) = tC.fV v) /\ (!e. e IN C.E ==> tD.fE (f.fE e) = tC.fE e) /\
   (!v. v IN B.V ==> tD.fV (g.fV v) = tB.fV v) /\ (!e. e IN B.E ==> tD.fE (g.fE e) = tB.fE e)` by
    fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  mp_tac (SPEC_ALL pg_pullback) >> impl_tac >- fs[fagt_2_6_mor_def, fagt_2_6_def] >> strip_tac >>
  mp_tac (SPEC_ALL pg_graph) >> impl_tac >- simp[] >> strip_tac >>
  qabbrev_tac `PG = pgraph pv pe C B f g` >>
  qabbrev_tac `tA = gmor_comp PG tB (pgpr2 pv pe C B f g)` >>
  `is_gmor PG TG tA` by
    (qunabbrev_tac `tA` >>
     simp[gmor_comp_def] >> metis_tac[fagt_2_5]) >>
  `(!v. v IN PG.V ==> tA.fV v = tB.fV (pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) v)) /\
   (!e. e IN PG.E ==> tA.fE e = tB.fE (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e))` by
    simp[Abbr `tA`, gmor_comp_def, restrict_def, pgpr2_def] >>
  `is_typed_gmor TG PG tA B tB (pgpr2 pv pe C B f g)` by
    (simp[fagt_2_6_mor_def, fagt_2_6_def, pgpr2_def] >> metis_tac[]) >>
  `PG.V = pb_set pv C.V B.V f.fV g.fV /\ PG.E = pb_set pe C.E B.E f.fE g.fE` by
    simp[Abbr `PG`, pgraph_def] >>
  `!v. v IN PG.V ==> tC.fV (pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) v) =
                     tB.fV (pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) v)` by
    (rpt strip_tac >>
     `pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) v IN C.V /\
      pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) v IN B.V` by metis_tac[pb_pr_in] >>
     `f.fV (pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) v) =
      g.fV (pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) v)` by metis_tac[pb_pr_eq] >>
     metis_tac[]) >>
  `!e. e IN PG.E ==> tC.fE (pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) e) =
                     tB.fE (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e)` by
    (rpt strip_tac >>
     `pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) e IN C.E /\
      pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e IN B.E` by metis_tac[pb_pr_in] >>
     `f.fE (pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) e) =
      g.fE (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) e)` by metis_tac[pb_pr_eq] >>
     metis_tac[]) >>
  `is_typed_gmor TG PG tA C tC (pgpr1 pv pe C B f g)` by
    (simp[fagt_2_6_mor_def, fagt_2_6_def, pgpr1_def] >> metis_tac[]) >>
  qpat_x_assum `is_pullback Graphs _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  fs[Graphs_def] >>
  simp[fagt_2_22_def, GraphsTG_def] >>
  `is_typed_graph TG PG tA /\ is_typed_graph TG B tB /\ is_typed_graph TG C tC /\
   is_typed_graph TG D tD` by fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `X` >> fs[] >> rename1 `is_typed_gmor TG Xg tX B tB h` >>
  qpat_x_assum `!X h k. _` (qspecl_then [`Xg`,`h`,`k`] mp_tac) >>
  impl_tac >- fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  strip_tac >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC EXISTS_UNIQUE_CONV >> conj_tac
  >- (qexists_tac `x` >>
      `is_gmor Xg PG x` by first_assum ACCEPT_TAC >>
      `(!v. v IN Xg.V ==> pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (x.fV v) = h.fV v) /\
       (!e. e IN Xg.E ==> pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) (x.fE e) = h.fE e)` by
        (imp_res_tac pg_uniq_aux >> metis_tac[]) >>
      `(!v. v IN Xg.V ==> pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) (x.fV v) = k.fV v) /\
       (!e. e IN Xg.E ==> pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) (x.fE e) = k.fE e)` by
        (imp_res_tac pg_uniq_aux >> metis_tac[]) >>
      `(!v. v IN Xg.V ==> tB.fV (h.fV v) = tX.fV v) /\ (!e. e IN Xg.E ==> tB.fE (h.fE e) = tX.fE e)` by
        (qpat_x_assum `is_typed_gmor TG Xg tX B tB h` (strip_assume_tac o REWRITE_RULE [fagt_2_6_mor_def]) >>
         conj_tac >> rpt strip_tac >> res_tac) >>
      `(!v. v IN Xg.V ==> x.fV v IN PG.V) /\ (!e. e IN Xg.E ==> x.fE e IN PG.E)` by
        (conj_tac >> rpt strip_tac >> qpat_x_assum `is_gmor Xg PG x` (strip_assume_tac o REWRITE_RULE [fagt_2_4_def]) >> res_tac >> fs[]) >>
      `is_typed_gmor TG Xg tX PG tA x` by
        (simp[fagt_2_6_mor_def] >> rpt conj_tac >>
         TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
         rpt strip_tac
         >- (`x.fV v IN PG.V` by res_tac >>
             `x.fV v IN pb_set pv C.V B.V f.fV g.fV` by metis_tac[] >>
             `tA.fV (x.fV v) = tB.fV (pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (x.fV v))` by res_tac >>
             `pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (x.fV v) = h.fV v` by res_tac >>
             `tB.fV (h.fV v) = tX.fV v` by res_tac >>
             simp[])
         >- (`x.fE e IN PG.E` by res_tac >>
             `x.fE e IN pb_set pe C.E B.E f.fE g.fE` by metis_tac[] >>
             `tA.fE (x.fE e) = tB.fE (pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) (x.fE e))` by res_tac >>
             `pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) (x.fE e) = h.fE e` by res_tac >>
             `tB.fE (h.fE e) = tX.fE e` by res_tac >>
             simp[])) >>
      metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!x x'. (is_gmor _ _ x /\ _) /\ _ ==> x = x'` irule >>
      rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
      metis_tac[fagt_2_6_mor_def])

QED


(* Fact 2.23 p34 l3 | deps: Def 2.22, Def 2.1, Def 2.4, Def 2.6 | proof: own *)
Theorem fagt_2_23:
  (* Sets: construction, properties 1-2, and property 3 *)
  ((INFINITE univ(:'a) ==> ?p : 'a # 'a -> 'a. pb_inj p) /\
   (!(p : 'a # 'a -> 'a) C B D f g.
      pb_inj p /\ f IN Sets.hom C D /\ g IN Sets.hom B D ==>
      is_pullback Sets (pb_set p C B f g, B, C, D) (f,g)
        (pb_pr2 p (pb_set p C B f g), pb_pr1 p (pb_set p C B f g)) /\
      pb_props (pb_set p C B f g) B C D f g
        (pb_pr2 p (pb_set p C B f g)) (pb_pr1 p (pb_set p C B f g))) /\
   (!(A : 'a set) B C D f g f' g'.
      f IN Sets.hom C D /\ g IN Sets.hom B D /\
      f' IN Sets.hom A B /\ g' IN Sets.hom A C /\
      (!a. a IN A ==> g (f' a) = f (g' a)) ==>
      (is_pullback Sets (A,B,C,D) (f,g) (f',g') <=>
       !b c. b IN B /\ c IN C /\ g b = f c ==>
             ?!a. a IN A /\ f' a = b /\ g' a = c))) /\
  (* Graphs: componentwise *)
  (!(pv : 'v # 'v -> 'v) (pe : 'e # 'e -> 'e) (B : ('e,'v) graph) (C : ('e,'v) graph) (D : ('e,'v) graph) f g.
     pb_inj pv /\ pb_inj pe /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
     is_gmor C D f /\ is_gmor B D g ==>
     is_pullback Graphs (pgraph pv pe C B f g, B, C, D) (f,g)
       (pgpr2 pv pe C B f g, pgpr1 pv pe C B f g)) /\
  (* Graphs_TG: pullback graph typed by tB o f' *)
  (!(pv : 'v # 'v -> 'v) (pe : 'e # 'e -> 'e) (B : ('e,'v) graph) (C : ('e,'v) graph) (D : ('e,'v) graph) (TG : ('e,'v) graph) f g tB tC tD.
     pb_inj pv /\ pb_inj pe /\ wf_graph B /\ wf_graph C /\ wf_graph D /\ wf_graph TG /\
     is_typed_gmor TG C tC D tD f /\ is_typed_gmor TG B tB D tD g ==>
     is_pullback (GraphsTG TG)
       ((pgraph pv pe C B f g, gmor_comp (pgraph pv pe C B f g) tB (pgpr2 pv pe C B f g)),
        (B,tB), (C,tC), (D,tD)) (f,g) (pgpr2 pv pe C B f g, pgpr1 pv pe C B f g))
Proof
  rpt conj_tac
  >- (strip_tac >> irule pb_exists_p >> simp[])
  >- (rpt strip_tac
      >- (irule pb_sets_pb >> simp[])
      >- (irule pb_sets_props >> simp[] >> metis_tac[pb_sets_pb]))
  >- (rpt strip_tac >> irule pb_sets_sq >> simp[])
  >- (rpt strip_tac >> irule pg_pullback >> simp[])
  >- (rpt strip_tac >> irule pg_tg_pullback >> simp[])
QED

(* aux for 2.27: the opposite category *)
Definition op_cat_def:
  op_cat (C : ('o, 'm) cat) =
    <| obj := C.obj ; hom := (\A B. C.hom B A) ; id := C.id ;
       comp := (\A B Cc g f. C.comp Cc B A f g) |>
End

(* aux for 2.27 *)
Theorem fagt_2_27_aux_1:
  is_category C ==> is_category (op_cat C)
Proof
  rw[fagt_2_10_def, op_cat_def] >> metis_tac[]
QED

(* aux for 2.27 *)
Theorem fagt_2_27_aux_2:
  is_pullback C (A,B,Cc,D) (f,g) (f',g') <=>
  is_pushout (op_cat C) (D,B,Cc,A) (g,f) (g',f')
Proof
  rw[fagt_2_22_def, fagt_2_16_def, op_cat_def] >> metis_tac[]
QED

(* aux for 2.27 *)
Theorem fagt_2_27_aux_3:
  iso (op_cat C) A B i <=> iso C B A i
Proof
  rw[fagt_2_13_def, op_cat_def] >> metis_tac[]
QED

(* aux for 2.27 *)
Theorem fagt_2_27_aux_4:
  (op_cat C).comp A B Cc g f = C.comp Cc B A f g /\
  (op_cat C).hom A B = C.hom B A
Proof
  rw[op_cat_def]
QED

(* aux for 2.27 *)
Theorem fagt_2_27_aux_5:
  is_pullback C (A,B,Cc,D) (f,g) (f',g') <=>
  is_pullback C (A,Cc,B,D) (g,f) (g',f')
Proof
  rw[fagt_2_22_def] >> eq_tac >> rpt strip_tac >> fs[] >>
  first_x_assum (qspecl_then [`X`,`k`,`h`] mp_tac) >> simp[] >>
  metis_tac[]
QED

(* aux for 2.27 *)
Theorem fagt_2_27_aux_6:
  is_pushout C (A,B,Cc,D) (f,g) (f',g') <=>
  is_pushout C (A,Cc,B,D) (g,f) (g',f')
Proof
  rw[fagt_2_16_def] >> eq_tac >> rpt strip_tac >> fs[] >>
  first_x_assum (qspecl_then [`X`,`k`,`h`] mp_tac) >> simp[] >>
  metis_tac[]
QED

(* Fact 2.27 p35 l28 | deps: Fact 2.20, Def 2.22, Def 2.16, Def 2.10, Def 2.13 | proof: elsewhere *)
Theorem fagt_2_27:
  (!(C : ('o, 'm) cat) A A'' B Cc D f g f' g' f'' g''.
    is_category C /\
    is_pullback C (A, B, Cc, D) (f, g) (f', g') /\
    is_pullback C (A'', B, Cc, D) (f, g) (f'', g'') ==>
    (?d. iso C A'' A d /\
         C.comp A'' A B f' d = f'' /\
         C.comp A'' A Cc g' d = g'')) /\
  (!(C : ('o, 'm) cat) A B Cc D E F f g f' g' h k e.
    is_category C /\
    is_pullback C (A, B, Cc, D) (f, g) (f', g') /\
    is_pullback C (B, E, D, F) (h, k) (e, g) ==>
    is_pullback C (A, E, Cc, F)
      (C.comp Cc D F h f, k)
      (C.comp A B E e f', g')) /\
  (!(C : ('o, 'm) cat) A B Cc D E F f g f' g' h k e.
    is_category C /\
    f IN C.hom Cc D /\ f' IN C.hom A B /\ g' IN C.hom A Cc /\
    C.comp A B D g f' = C.comp A Cc D f g' /\
    is_pullback C (B, E, D, F) (h, k) (e, g) /\
    is_pullback C (A, E, Cc, F)
      (C.comp Cc D F h f, k)
      (C.comp A B E e f', g') ==>
    is_pullback C (A, B, Cc, D) (f, g) (f', g'))
Proof
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (`is_category (op_cat C)` by simp[fagt_2_27_aux_1] >>
      `is_pushout (op_cat C) (D,B,Cc,A) (g,f) (g',f') /\
       is_pushout (op_cat C) (D,B,Cc,A'') (g,f) (g'',f'')` by
        fs[fagt_2_27_aux_2] >>
      mp_tac (CONJUNCT1 fagt_2_20) >>
      disch_then (qspecl_then [`op_cat C`,`D`,`B`,`Cc`,`A`,`A''`,`g`,`f`,`g'`,`f'`,`g''`,`f''`] mp_tac) >>
      simp[] >> strip_tac >>
      qexists_tac `d` >> fs[fagt_2_27_aux_3, op_cat_def])
  >- (`is_category (op_cat C)` by simp[fagt_2_27_aux_1] >>
      `is_pushout (op_cat C) (F',D,E,B) (h,k) (e,g)` by
        metis_tac[fagt_2_27_aux_2, fagt_2_27_aux_6] >>
      `is_pushout (op_cat C) (D,Cc,B,A) (f,g) (f',g')` by
        metis_tac[fagt_2_27_aux_2, fagt_2_27_aux_6] >>
      mp_tac (el 2 (CONJUNCTS fagt_2_20)) >>
      disch_then (qspecl_then [`op_cat C`,`F'`,`D`,`E`,`B`,`Cc`,`A`,`h`,`k`,`e`,`g`,`f`,`f'`,`g'`] mp_tac) >>
      simp[] >> strip_tac >>
      `is_pushout (op_cat C) (F',Cc,E,A) (C.comp Cc D F' h f,k) (C.comp A B E e f',g')` by
        fs[op_cat_def] >>
      metis_tac[fagt_2_27_aux_2, fagt_2_27_aux_6])
  >- (`is_category (op_cat C)` by simp[fagt_2_27_aux_1] >>
      `is_pushout (op_cat C) (F',D,E,B) (h,k) (e,g)` by
        metis_tac[fagt_2_27_aux_2, fagt_2_27_aux_6] >>
      `is_pushout (op_cat C) (F',Cc,E,A) (C.comp Cc D F' h f,k) (C.comp A B E e f',g')` by
        metis_tac[fagt_2_27_aux_2, fagt_2_27_aux_6] >>
      mp_tac (el 3 (CONJUNCTS fagt_2_20)) >>
      disch_then (qspecl_then [`op_cat C`,`F'`,`D`,`E`,`B`,`Cc`,`A`,`h`,`k`,`e`,`g`,`f`,`f'`,`g'`] mp_tac) >>
      impl_tac >- fs[op_cat_def] >>
      strip_tac >>
      `is_pushout (op_cat C) (D,Cc,B,A) (f,g) (f',g')` by
        (first_x_assum irule >> fs[op_cat_def]) >>
      metis_tac[fagt_2_27_aux_2, fagt_2_27_aux_6])
QED
