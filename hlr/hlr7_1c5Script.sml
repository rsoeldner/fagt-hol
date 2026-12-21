Theory hlr7_1c5

Ancestors hlr6_29u1 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 7.1-c5: copy-case function along an injection of a sum *)
Definition c71_usum_def:
  c71_usum (iv : 'a + 'a -> 'a) P Q ff gg v =
    case @x. iv x = v of
      INL a => if P a /\ iv (INL a) = v then ff a else ARB
    | INR b => if Q b /\ iv (INR b) = v then gg b else ARB
End

(* aux for 7.1-c5 *)
Theorem fagt_7_1_c5_aux_1a:
  (!x y. (iv : 'a + 'a -> 'a) x = iv y ==> x = y) ==>
  !P Q ff gg a. P a ==> c71_usum iv P Q ff gg (iv (INL a)) = ff a
Proof
  rpt strip_tac >> simp[c71_usum_def] >>
  `(@x. iv x = iv (INL a)) = INL a` by (SELECT_ELIM_TAC >> metis_tac[]) >>
  simp[]
QED

(* aux for 7.1-c5 *)
Theorem fagt_7_1_c5_aux_1b:
  (!x y. (iv : 'a + 'a -> 'a) x = iv y ==> x = y) ==>
  !P Q ff gg b. Q b ==> c71_usum iv P Q ff gg (iv (INR b)) = gg b
Proof
  rpt strip_tac >> simp[c71_usum_def] >>
  `(@x. iv x = iv (INR b)) = INR b` by (SELECT_ELIM_TAC >> metis_tac[]) >>
  simp[]
QED

(* aux for 7.1-c5 *)
Theorem fagt_7_1_c5_aux_1c:
  !(iv : 'a + 'a -> 'a) P Q ff gg v.
    (!a. P a ==> iv (INL a) <> v) /\ (!b. Q b ==> iv (INR b) <> v) ==>
    c71_usum iv P Q ff gg v = ARB
Proof
  rpt strip_tac >> simp[c71_usum_def] >>
  Cases_on `@x. iv x = v` >> simp[] >> metis_tac[]
QED

(* aux for 7.1-c5: disjoint union of two graphs along fresh copies *)
Definition c71_gsum_def:
  c71_gsum iv ie (A : ('v,'e) graph) (B : ('v,'e) graph) =
    <| V := IMAGE (\a. iv (INL a)) A.V UNION IMAGE (\b. iv (INR b)) B.V ;
       E := IMAGE (\a. ie (INL a)) A.E UNION IMAGE (\b. ie (INR b)) B.E ;
       s := c71_usum ie (\a. a IN A.E) (\b. b IN B.E)
              (\a. iv (INL (A.s a))) (\b. iv (INR (B.s b))) ;
       t := c71_usum ie (\a. a IN A.E) (\b. b IN B.E)
              (\a. iv (INL (A.t a))) (\b. iv (INR (B.t b))) |>
End

Definition c71_inj_def:
  c71_inj iv ie (A : ('v,'e) graph) =
    <| fV := restrict A.V (\a. iv (INL a)) ; fE := restrict A.E (\a. ie (INL a)) |>
End

Definition c71_inj2_def:
  c71_inj2 iv ie (B : ('v,'e) graph) =
    <| fV := restrict B.V (\b. iv (INR b)) ; fE := restrict B.E (\b. ie (INR b)) |>
End

Definition c71_med_def:
  c71_med iv ie (A : ('v,'e) graph) (B : ('v,'e) graph) f g =
    <| fV := c71_usum iv (\a. a IN A.V) (\b. b IN B.V) f.fV g.fV ;
       fE := c71_usum ie (\a. a IN A.E) (\b. b IN B.E) f.fE g.fE |>
End

(* aux for 7.1-c5 *)
Theorem fagt_7_1_c5_aux_3:
  !iv ie A B.
  (!x y. ie x = ie y ==> x = y) ==>
  (!a. a IN A.E ==>
     (c71_gsum iv ie A B).s (ie (INL a)) = iv (INL (A.s a)) /\
     (c71_gsum iv ie A B).t (ie (INL a)) = iv (INL (A.t a))) /\
  (!b. b IN B.E ==>
     (c71_gsum iv ie A B).s (ie (INR b)) = iv (INR (B.s b)) /\
     (c71_gsum iv ie A B).t (ie (INR b)) = iv (INR (B.t b)))
Proof
  strip_tac >> simp[c71_gsum_def] >> rpt conj_tac >> rpt strip_tac
  >- (drule_then (qspecl_then [`\a. a IN A.E`,`\b. b IN B.E`,`\a. iv (INL (A.s a))`,`\b. iv (INR (B.s b))`,`a`] mp_tac) fagt_7_1_c5_aux_1a >> simp[])
  >- (drule_then (qspecl_then [`\a. a IN A.E`,`\b. b IN B.E`,`\a. iv (INL (A.t a))`,`\b. iv (INR (B.t b))`,`a`] mp_tac) fagt_7_1_c5_aux_1a >> simp[])
  >- (drule_then (qspecl_then [`\a. a IN A.E`,`\b. b IN B.E`,`\a. iv (INL (A.s a))`,`\b. iv (INR (B.s b))`,`b`] mp_tac) fagt_7_1_c5_aux_1b >> simp[])
  >- (drule_then (qspecl_then [`\a. a IN A.E`,`\b. b IN B.E`,`\a. iv (INL (A.t a))`,`\b. iv (INR (B.t b))`,`b`] mp_tac) fagt_7_1_c5_aux_1b >> simp[])
QED

(* aux for 7.1-c5 *)
Theorem fagt_7_1_c5_aux_4:
  (e IN (c71_gsum iv ie A B).E <=>
     (?a. a IN A.E /\ e = ie (INL a)) \/ (?b. b IN B.E /\ e = ie (INR b))) /\
  (v IN (c71_gsum iv ie A B).V <=>
     (?a. a IN A.V /\ v = iv (INL a)) \/ (?b. b IN B.V /\ v = iv (INR b)))
Proof
  simp[c71_gsum_def, pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE] >> metis_tac[]
QED

(* aux for 7.1-c5 *)
Theorem fagt_7_1_c5_aux_5:
  !iv FF P Q. (!x y. iv x = iv y ==> x = y) ==>
      (!a. P a ==> c71_usum iv P Q (\v. if P v then FF (iv (INL v)) else ARB)
                 (\v. if Q v then FF (iv (INR v)) else ARB) (iv (INL a)) = FF (iv (INL a))) /\
      (!b. Q b ==> c71_usum iv P Q (\v. if P v then FF (iv (INL v)) else ARB)
                 (\v. if Q v then FF (iv (INR v)) else ARB) (iv (INR b)) = FF (iv (INR b)))
Proof
  rpt strip_tac >> imp_res_tac fagt_7_1_c5_aux_1a >> imp_res_tac fagt_7_1_c5_aux_1b >>
  fs[]
QED

(* aux for 7.1-c5 *)
Theorem fagt_7_1_c5_aux_2:
  !iv ie A B.
  (!x y. iv x = iv y ==> x = y) /\ (!x y. ie x = ie y ==> x = y) /\
  wf_graph A /\ wf_graph B ==>
  wf_graph (c71_gsum iv ie A B) /\
  is_gmor A (c71_gsum iv ie A B) (c71_inj iv ie A) /\
  is_gmor B (c71_gsum iv ie A B) (c71_inj2 iv ie B) /\
  (!(X : ('e,'v) graph) f g. is_gmor A X f /\ is_gmor B X g ==>
     is_gmor (c71_gsum iv ie A B) X (c71_med iv ie A B f g) /\
     gmor_comp A (c71_med iv ie A B f g) (c71_inj iv ie A) = f /\
     gmor_comp B (c71_med iv ie A B f g) (c71_inj2 iv ie B) = g) /\
  (!(X : ('e,'v) graph) f g h. is_gmor A X f /\ is_gmor B X g /\
     is_gmor (c71_gsum iv ie A B) X h /\
     gmor_comp A h (c71_inj iv ie A) = f /\
     gmor_comp B h (c71_inj2 iv ie B) = g ==>
     h = c71_med iv ie A B f g)
Proof
  rpt gen_tac >> strip_tac >>
  `(c71_gsum iv ie A B).V = IMAGE (\a. iv (INL a)) A.V UNION IMAGE (\b. iv (INR b)) B.V` by simp[c71_gsum_def] >>
  `(c71_gsum iv ie A B).E = IMAGE (\a. ie (INL a)) A.E UNION IMAGE (\b. ie (INR b)) B.E` by simp[c71_gsum_def] >>
  qspecl_then [`iv`,`ie`,`A`,`B`] mp_tac fagt_7_1_c5_aux_3 >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  conj_asm1_tac >-
    (simp[fagt_2_1_def] >> rpt conj_tac >> rpt strip_tac >>
     fs[fagt_7_1_c5_aux_4] >> rw[] >> res_tac >> fs[fagt_2_1_def] >>
     rw[fagt_7_1_c5_aux_4] >>
     FIRST (map (fn (d,q) => d >> qexists_tac q >> FIRST [fs[] >> NO_TAC, (fs[] >> res_tac >> NO_TAC), (fs[] >> res_tac >> fs[] >> NO_TAC), (conj_tac >- first_assum ACCEPT_TAC >- res_tac)] >> NO_TAC)
       [(disj1_tac, `A.s a`), (disj1_tac, `A.t a`),
        (disj2_tac, `B.s b`), (disj2_tac, `B.t b`)])) >>
  qpat_x_assum `(c71_gsum _ _ _ _).E = _` kall_tac >>
  qpat_x_assum `(c71_gsum _ _ _ _).V = _` kall_tac >>
  rpt conj_tac
  >- (simp[fagt_2_4_def, c71_inj_def, restrict_def] >> rpt conj_tac >> rpt strip_tac >> rw[] >>
      fs[fagt_7_1_c5_aux_4, fagt_2_1_def] >>
      TRY (FIRST [conj_tac >> first_assum ACCEPT_TAC, (rpt conj_tac >> rpt strip_tac >> first_x_assum drule >> simp[]), (rpt conj_tac >> rpt strip_tac >> res_tac >> fs[])] >> NO_TAC) >> metis_tac[])
  >- (simp[fagt_2_4_def, c71_inj2_def, restrict_def] >> rpt conj_tac >> rpt strip_tac >> rw[] >>
      fs[fagt_7_1_c5_aux_4, fagt_2_1_def] >>
      TRY (FIRST [conj_tac >> first_assum ACCEPT_TAC, (rpt conj_tac >> rpt strip_tac >> first_x_assum drule >> simp[]), (rpt conj_tac >> rpt strip_tac >> res_tac >> fs[])] >> NO_TAC) >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!x y. iv x = iv y ==> x = y` (assume_tac o MATCH_MP fagt_7_1_c5_aux_1a) >>
      qpat_assum `!x y. iv x = iv y ==> x = y` (assume_tac o MATCH_MP fagt_7_1_c5_aux_1b) >>
      qpat_assum `!x y. ie x = ie y ==> x = y` (assume_tac o MATCH_MP fagt_7_1_c5_aux_1a) >>
      qpat_assum `!x y. ie x = ie y ==> x = y` (assume_tac o MATCH_MP fagt_7_1_c5_aux_1b) >>
      `!a. a IN A.V ==> c71_usum iv (\a. a IN A.V) (\b. b IN B.V) f.fV g.fV (iv (INL a)) = f.fV a` by
        (rpt strip_tac >> irule fagt_7_1_c5_aux_1a >> simp[]) >>
      `!b. b IN B.V ==> c71_usum iv (\a. a IN A.V) (\b. b IN B.V) f.fV g.fV (iv (INR b)) = g.fV b` by
        (rpt strip_tac >> irule fagt_7_1_c5_aux_1b >> simp[]) >>
      `!a. a IN A.E ==> c71_usum ie (\a. a IN A.E) (\b. b IN B.E) f.fE g.fE (ie (INL a)) = f.fE a` by
        (rpt strip_tac >> irule fagt_7_1_c5_aux_1a >> simp[]) >>
      `!b. b IN B.E ==> c71_usum ie (\a. a IN A.E) (\b. b IN B.E) f.fE g.fE (ie (INR b)) = g.fE b` by
        (rpt strip_tac >> irule fagt_7_1_c5_aux_1b >> simp[]) >>
      `!a. a IN A.E ==> A.s a IN A.V /\ A.t a IN A.V` by (rpt strip_tac >> fs[fagt_2_1_def]) >>
      `!b. b IN B.E ==> B.s b IN B.V /\ B.t b IN B.V` by (rpt strip_tac >> fs[fagt_2_1_def]) >>
      rpt conj_tac
      >- (simp[fagt_2_4_def, c71_med_def] >> rpt conj_tac >> rpt strip_tac
          >- (fs[fagt_7_1_c5_aux_4] >> rpt BasicProvers.VAR_EQ_TAC >> simp[] >> fs[fagt_2_4_def])
          >- (fs[fagt_7_1_c5_aux_4] >> rpt BasicProvers.VAR_EQ_TAC >> simp[] >> fs[fagt_2_4_def])
          >- (irule fagt_7_1_c5_aux_1c >> conj_tac >> rpt strip_tac >>
              fs[fagt_7_1_c5_aux_4] >> metis_tac[])
          >- (irule fagt_7_1_c5_aux_1c >> conj_tac >> rpt strip_tac >>
              fs[fagt_7_1_c5_aux_4] >> metis_tac[])
          >- (fs[fagt_7_1_c5_aux_4] >> rpt BasicProvers.VAR_EQ_TAC >> simp[] >> fs[fagt_2_4_def] >> res_tac >> fs[])
          >- (fs[fagt_7_1_c5_aux_4] >> rpt BasicProvers.VAR_EQ_TAC >> simp[] >> fs[fagt_2_4_def] >> res_tac >> fs[]))
      >- (simp[gmor_comp_def, c71_inj_def, restrict_def, c71_med_def, gmor_component_equality, FUN_EQ_THM] >>
          conj_tac >> rpt strip_tac >> rw[] >> gvs[fagt_2_4_def])
      >- (simp[gmor_comp_def, c71_inj2_def, restrict_def, c71_med_def, gmor_component_equality, FUN_EQ_THM] >>
          conj_tac >> rpt strip_tac >> rw[] >> gvs[fagt_2_4_def]))
  >- (rpt gen_tac >> strip_tac >> BasicProvers.VAR_EQ_TAC >> BasicProvers.VAR_EQ_TAC >>
      qpat_assum `!x y. iv x = iv y ==> x = y` (assume_tac o MATCH_MP fagt_7_1_c5_aux_1a) >>
      qpat_assum `!x y. iv x = iv y ==> x = y` (assume_tac o MATCH_MP fagt_7_1_c5_aux_1b) >>
      qpat_assum `!x y. ie x = ie y ==> x = y` (assume_tac o MATCH_MP fagt_7_1_c5_aux_1a) >>
      qpat_assum `!x y. ie x = ie y ==> x = y` (assume_tac o MATCH_MP fagt_7_1_c5_aux_1b) >>
      simp[c71_med_def, gmor_comp_def, c71_inj_def, c71_inj2_def, restrict_def,
           gmor_component_equality] >>
      conj_tac >> simp[FUN_EQ_THM] >> gen_tac
      >- (Cases_on `x IN (c71_gsum iv ie A B).V` >>
         fs[fagt_7_1_c5_aux_4, fagt_2_4_def] >> rpt BasicProvers.VAR_EQ_TAC >>
         TRY (FIRST (map (fn (i,F,P,Q) =>
                 mp_tac (Q.SPECL [i,F,P,Q] fagt_7_1_c5_aux_5) >>
                 impl_tac >- first_assum ACCEPT_TAC >>
                 strip_tac >> fs[] >> NO_TAC)
              [(`iv`,`h.fV`,`\a. a IN A.V`,`\b. b IN B.V`),
               (`ie`,`h.fE`,`\a. a IN A.E`,`\b. b IN B.E`)]) >> NO_TAC) >>
         fs[fagt_7_1_c5_aux_1a, fagt_7_1_c5_aux_1b] >>
         TRY (irule fagt_7_1_c5_aux_1c >> conj_tac >> rpt strip_tac >>
              fs[fagt_7_1_c5_aux_4] >> metis_tac[]))
      >- (Cases_on `x IN (c71_gsum iv ie A B).E` >>
         fs[fagt_7_1_c5_aux_4, fagt_2_4_def] >> rpt BasicProvers.VAR_EQ_TAC >>
         TRY (FIRST (map (fn (i,F,P,Q) =>
                 mp_tac (Q.SPECL [i,F,P,Q] fagt_7_1_c5_aux_5) >>
                 impl_tac >- first_assum ACCEPT_TAC >>
                 strip_tac >> fs[] >> NO_TAC)
              [(`iv`,`h.fV`,`\a. a IN A.V`,`\b. b IN B.V`),
               (`ie`,`h.fE`,`\a. a IN A.E`,`\b. b IN B.E`)]) >> NO_TAC) >>
         fs[fagt_7_1_c5_aux_1a, fagt_7_1_c5_aux_1b] >>
         TRY (irule fagt_7_1_c5_aux_1c >> conj_tac >> rpt strip_tac >>
              fs[fagt_7_1_c5_aux_4] >> metis_tac[])))
QED

(* aux for 7.1-c5: Graphs has binary coproducts *)
Theorem fagt_7_1_c5_aux_6:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  has_binary_coproducts (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)
Proof
  strip_tac >>
  `?iv : 'v + 'v -> 'v. !x y. iv x = iv y ==> x = y` by metis_tac[fagt_2_17_aux_sum] >>
  `?ie : 'e + 'e -> 'e. !x y. ie x = ie y ==> x = y` by metis_tac[fagt_2_17_aux_sum] >>
  simp[fagt_6_29_u1_def] >> rpt strip_tac >>
  qexists_tac `c71_gsum iv ie A B` >>
  qexists_tac `c71_inj iv ie A` >> qexists_tac `c71_inj2 iv ie B` >>
  `wf_graph A /\ wf_graph B` by fs[Graphs_def] >>
  qspecl_then [`iv`,`ie`,`A`,`B`] mp_tac fagt_7_1_c5_aux_2 >>
  impl_tac >- simp[] >>
  strip_tac >>
  rw[fagt_A_26_def, Graphs_def] >> fs[] >>
  simp[EXISTS_UNIQUE_THM] >> rpt strip_tac
  >- (qexists_tac `c71_med iv ie A B f g` >> res_tac >> fs[])
  >- (res_tac >> gvs[] >> metis_tac[])
QED

(* aux for 7.1-c5: typing of the coproduct injections and mediator *)
Theorem fagt_7_1_c5_aux_7:
  !iv ie (A : ('e,'v) graph) B (tA : ('e,'x,'v,'y) gmor) (tB : ('e,'x,'v,'y) gmor).
    (!x y. iv x = iv y ==> x = y) /\ (!x y. ie x = ie y ==> x = y) ==>
    (!a. a IN A.V ==> (c71_med iv ie A B tA tB).fV (iv (INL a)) = tA.fV a) /\
    (!b. b IN B.V ==> (c71_med iv ie A B tA tB).fV (iv (INR b)) = tB.fV b) /\
    (!a. a IN A.E ==> (c71_med iv ie A B tA tB).fE (ie (INL a)) = tA.fE a) /\
    (!b. b IN B.E ==> (c71_med iv ie A B tA tB).fE (ie (INR b)) = tB.fE b)
Proof
  rpt strip_tac >> simp[c71_med_def] >>
  TRY (drule_then (qspecl_then [`\a. a IN A.V`,`\b. b IN B.V`,`tA.fV`,`tB.fV`,`a`] mp_tac) fagt_7_1_c5_aux_1a >> fs[] >> NO_TAC) >>
  TRY (drule_then (qspecl_then [`\a. a IN A.V`,`\b. b IN B.V`,`tA.fV`,`tB.fV`,`b`] mp_tac) fagt_7_1_c5_aux_1b >> fs[] >> NO_TAC) >>
  TRY (qpat_x_assum `!x y. ie x = ie y ==> x = y` (fn th =>
         irule (MATCH_MP fagt_7_1_c5_aux_1a th) >> fs[] >> NO_TAC)) >>
  TRY (qpat_x_assum `!x y. ie x = ie y ==> x = y` (fn th =>
         irule (MATCH_MP fagt_7_1_c5_aux_1b th) >> fs[] >> NO_TAC))
QED

(* aux for 7.1-c5: GraphsTG coproduct from the untyped one *)
Theorem fagt_7_1_c5_aux_8:
  !iv ie (TG : ('e,'v) graph) (A : ('e,'v) graph) tA (B : ('e,'v) graph) tB.
    (!x y. iv x = iv y ==> x = y) /\ (!x y. ie x = ie y ==> x = y) /\
    wf_graph A /\ wf_graph B /\ is_gmor A TG tA /\ is_gmor B TG tB ==>
    is_coproduct (GraphsTG TG)
      ((A,tA),(B,tB),(c71_gsum iv ie A B, c71_med iv ie A B tA tB))
      (c71_inj iv ie A, c71_inj2 iv ie B)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`iv`,`ie`,`A`,`B`] mp_tac fagt_7_1_c5_aux_2 >>
  impl_tac >- simp[] >> strip_tac >>
  qspecl_then [`iv`,`ie`,`A`,`B`,`tA`,`tB`] mp_tac fagt_7_1_c5_aux_7 >>
  impl_tac >- simp[] >> strip_tac >>
  `is_gmor (c71_gsum iv ie A B) TG (c71_med iv ie A B tA tB)` by res_tac >>
  rw[fagt_A_26_def, GraphsTG_def] >> fs[fagt_2_6_def]
  >- (rw[fagt_2_6_mor_def, fagt_2_6_def] >> simp[c71_inj_def, restrict_def] >> rw[] >> fs[])
  >- (rw[fagt_2_6_mor_def, fagt_2_6_def] >> simp[c71_inj2_def, restrict_def] >> rw[] >> fs[])
  >- (qspecl_then [`iv`,`ie`,`A`,`B`,`f:('e,'e,'v,'v) gmor`,`g:('e,'e,'v,'v) gmor`] mp_tac fagt_7_1_c5_aux_7 >>
      impl_tac >- simp[] >> strip_tac >>
      `is_gmor A (FST X) (f:('e,'e,'v,'v) gmor) /\ is_gmor B (FST X) (g:('e,'e,'v,'v) gmor)` by fs[fagt_2_6_mor_def] >>
      `is_gmor (c71_gsum iv ie A B) (FST X) (c71_med iv ie A B f g) /\
       gmor_comp A (c71_med iv ie A B f g) (c71_inj iv ie A) = f /\
       gmor_comp B (c71_med iv ie A B f g) (c71_inj2 iv ie B) = g` by
        (qpat_assum `is_gmor A (FST X) f` (fn a => qpat_assum `is_gmor B (FST X) g` (fn b =>
          first_assum (fn th => mp_tac (MATCH_MP th (CONJ a b)) >> simp[] >> NO_TAC)))) >>
      simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `c71_med iv ie A B f g` >> simp[] >>
          fs[fagt_2_6_mor_def, fagt_2_6_def] >>
          conj_tac >> rpt strip_tac >>
          fs[c71_gsum_def] >> rpt BasicProvers.VAR_EQ_TAC >> fs[] >> metis_tac[])
      >- (rpt strip_tac >>
          `is_gmor (c71_gsum iv ie A B) (FST X) h /\ is_gmor (c71_gsum iv ie A B) (FST X) h'`
            by fs[fagt_2_6_mor_def] >>
          `h = c71_med iv ie A B f g` by metis_tac[] >>
          `h' = c71_med iv ie A B f g` by metis_tac[] >>
          simp[]))
QED

(* Claim 7.1-c5 p152 l20 | deps: Def 5.27, Def A.26 | proof: own *)
Theorem fagt_7_1_c5:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  has_binary_coproducts (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) /\
  !TG : ('e,'v) graph.
    has_binary_coproducts
      (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)
Proof
  strip_tac >> conj_tac >- (irule fagt_7_1_c5_aux_6 >> simp[]) >>
  gen_tac >>
  `?iv : 'v + 'v -> 'v. !x y. iv x = iv y ==> x = y` by metis_tac[fagt_2_17_aux_sum] >>
  `?ie : 'e + 'e -> 'e. !x y. ie x = ie y ==> x = y` by metis_tac[fagt_2_17_aux_sum] >>
  simp[fagt_6_29_u1_def, GraphsTG_def, pairTheory.FORALL_PROD, fagt_2_6_def] >>
  rpt strip_tac >>
  qexists_tac `(c71_gsum iv ie p_1 p_1', c71_med iv ie p_1 p_1' p_2 p_2')` >>
  qexists_tac `c71_inj iv ie p_1` >> qexists_tac `c71_inj2 iv ie p_1'` >>
  qspecl_then [`iv`,`ie`,`TG`,`p_1`,`p_2`,`p_1'`,`p_2'`] mp_tac fagt_7_1_c5_aux_8 >>
  impl_tac >- (rw[] >> fs[]) >>
  simp[GraphsTG_def, fagt_2_6_def]
QED
