Theory catA_28c2

Ancestors catA_1 graph2_1 graph2_2 pred_set

(* aux for A.28-c2 *)
Definition g28_lift1_def:
  g28_lift1 (G1 : ('a,'b) graph) (G2 : ('c,'d) graph) =
    (<| V := IMAGE INL G1.V ; E := IMAGE INL G1.E ;
        s := (\x. sum_CASE x (\e. INL (G1.s e)) (\e. ARB)) ;
        t := (\x. sum_CASE x (\e. INL (G1.t e)) (\e. ARB)) |>
     : ('a + 'c, 'b + 'd) graph)
End

(* aux for A.28-c2 *)
Definition g28_lift2_def:
  g28_lift2 (G1 : ('a,'b) graph) (G2 : ('c,'d) graph) =
    (<| V := IMAGE INR G2.V ; E := IMAGE INR G2.E ;
        s := (\x. sum_CASE x (\e. ARB) (\e. INR (G2.s e))) ;
        t := (\x. sum_CASE x (\e. ARB) (\e. INR (G2.t e))) |>
     : ('a + 'c, 'b + 'd) graph)
End

(* aux for A.28-c2 *)
Definition g28_coprod_def:
  g28_coprod (G1 : ('a,'b) graph) (G2 : ('c,'d) graph) =
    (<| V := IMAGE INL G1.V UNION IMAGE INR G2.V ;
        E := IMAGE INL G1.E UNION IMAGE INR G2.E ;
        s := (\x. sum_CASE x (\e. INL (G1.s e)) (\e. INR (G2.s e))) ;
        t := (\x. sum_CASE x (\e. INL (G1.t e)) (\e. INR (G2.t e))) |>
     : ('a + 'c, 'b + 'd) graph)
End

(* aux for A.28-c2 *)
Definition g28_i1_def:
  g28_i1 (G1 : ('a,'b) graph) (G2 : ('c,'d) graph) =
    (<| fV := (\v. if v IN IMAGE INL G1.V then v else ARB) ;
        fE := (\e. if e IN IMAGE INL G1.E then e else ARB) |>
     : ('a + 'c, 'a + 'c, 'b + 'd, 'b + 'd) gmor)
End

(* aux for A.28-c2 *)
Definition g28_i2_def:
  g28_i2 (G1 : ('a,'b) graph) (G2 : ('c,'d) graph) =
    (<| fV := (\v. if v IN IMAGE INR G2.V then v else ARB) ;
        fE := (\e. if e IN IMAGE INR G2.E then e else ARB) |>
     : ('a + 'c, 'a + 'c, 'b + 'd, 'b + 'd) gmor)
End

(* aux for A.28-c2 *)
Definition g28_copair_def:
  g28_copair (f : ('a + 'c, 'x, 'b + 'd, 'y) gmor)
             (g : ('a + 'c, 'x, 'b + 'd, 'y) gmor) =
    <| fV := (\v. sum_CASE v (\a. f.fV v) (\c. g.fV v)) ;
       fE := (\e. sum_CASE e (\a. f.fE e) (\c. g.fE e)) |>
End

(* aux for A.28-c2 *)
Definition g28_type1_def:
  g28_type1 (type1 : ('a,'vt,'b,'et) gmor) (G2 : ('c,'d) graph) =
    (<| fV := (\x. sum_CASE x (\v. type1.fV v) (\v. ARB)) ;
        fE := (\x. sum_CASE x (\e. type1.fE e) (\e. ARB)) |>
     : ('a + 'c, 'vt, 'b + 'd, 'et) gmor)
End

(* aux for A.28-c2 *)
Definition g28_type2_def:
  g28_type2 (G1 : ('a,'b) graph) (type2 : ('c,'vt,'d,'et) gmor) =
    (<| fV := (\x. sum_CASE x (\v. ARB) (\v. type2.fV v)) ;
        fE := (\x. sum_CASE x (\e. ARB) (\e. type2.fE e)) |>
     : ('a + 'c, 'vt, 'b + 'd, 'et) gmor)
End

(* aux for A.28-c2 *)
Definition g28_type_cop_def:
  g28_type_cop (type1 : ('a,'vt,'b,'et) gmor) (type2 : ('c,'vt,'d,'et) gmor) =
    (<| fV := (\x. sum_CASE x (\v. type1.fV v) (\v. type2.fV v)) ;
        fE := (\x. sum_CASE x (\e. type1.fE e) (\e. type2.fE e)) |>
     : ('a + 'c, 'vt, 'b + 'd, 'et) gmor)
End

(* aux for A.28-c2 *)
Theorem fagt_A_28_c2_aux_1:
  !(G1 : ('a,'b) graph) (G2 : ('c,'d) graph).
    wf_graph G1 /\ wf_graph G2 ==>
    wf_graph (g28_lift1 G1 G2) /\ wf_graph (g28_lift2 G1 G2) /\
    wf_graph (g28_coprod G1 G2)
Proof
  rw[fagt_2_1_def, g28_lift1_def, g28_lift2_def, g28_coprod_def] >>
  rw[] >> metis_tac[]
QED

(* aux for A.28-c2 *)
Theorem fagt_A_28_c2_aux_2:
  !(G1 : ('a,'b) graph) (G2 : ('c,'d) graph).
    wf_graph G1 /\ wf_graph G2 ==>
    is_gmor (g28_lift1 G1 G2) (g28_coprod G1 G2) (g28_i1 G1 G2) /\
    is_gmor (g28_lift2 G1 G2) (g28_coprod G1 G2) (g28_i2 G1 G2)
Proof
  rw[fagt_2_4_def, fagt_2_1_def, g28_lift1_def, g28_lift2_def,
     g28_coprod_def, g28_i1_def, g28_i2_def] >>
  rw[] >> fs[] >> rw[] >> metis_tac[]
QED

(* aux for A.28-c2 *)
Theorem fagt_A_28_c2_aux_3:
  !(G1 : ('a,'b) graph) (G2 : ('c,'d) graph) (X : ('x,'y) graph) f g.
    wf_graph G1 /\ wf_graph G2 /\
    is_gmor (g28_lift1 G1 G2) X f /\ is_gmor (g28_lift2 G1 G2) X g ==>
    is_gmor (g28_coprod G1 G2) X (g28_copair f g) /\
    gmor_comp (g28_lift1 G1 G2) (g28_copair f g) (g28_i1 G1 G2) = f /\
    gmor_comp (g28_lift2 G1 G2) (g28_copair f g) (g28_i2 G1 G2) = g
Proof
  rpt strip_tac
  >- (fs[fagt_2_4_def, g28_lift1_def, g28_lift2_def, g28_coprod_def,
         g28_copair_def] >>
      rpt conj_tac >> rpt gen_tac >> strip_tac >>
      TRY (Cases_on `v` >> fs[] >> NO_TAC) >>
      Cases_on `e` >> fs[] >>
      (TRY (rpt (first_x_assum (qspec_then `INL x` mp_tac)) >> simp[] >> NO_TAC)) >>
      rpt (first_x_assum (qspec_then `INR x` mp_tac)) >> simp[])
  >- (fs[fagt_2_4_def, g28_lift1_def, g28_i1_def, g28_copair_def,
         gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
      rw[] >> fs[] >> rw[] >> metis_tac[])
  >- (fs[fagt_2_4_def, g28_lift2_def, g28_i2_def, g28_copair_def,
         gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
      rw[] >> fs[] >> rw[] >> metis_tac[])
QED

(* aux for A.28-c2 *)
Theorem fagt_A_28_c2_aux_4:
  !(G1 : ('a,'b) graph) (G2 : ('c,'d) graph) (X : ('x,'y) graph) h.
    wf_graph G1 /\ wf_graph G2 /\ is_gmor (g28_coprod G1 G2) X h ==>
    h = g28_copair
          (gmor_comp (g28_lift1 G1 G2) h (g28_i1 G1 G2))
          (gmor_comp (g28_lift2 G1 G2) h (g28_i2 G1 G2))
Proof
  rw[fagt_2_4_def, g28_coprod_def, g28_copair_def, gmor_comp_def,
     g28_i1_def, g28_i2_def, g28_lift1_def, g28_lift2_def, restrict_def,
     gmor_component_equality, FUN_EQ_THM] >>
  rw[] >> fs[] >> rw[] >> fs[] >>
  TRY (Cases_on `x` >> simp[] >> NO_TAC) >> metis_tac[sumTheory.sum_CASES]
QED

(* aux for A.28-c2 *)
Theorem fagt_A_28_c2_aux_5:
  !(G1 : ('a,'b) graph) (G2 : ('c,'d) graph).
    wf_graph G1 /\ wf_graph G2 ==>
    is_coproduct Graphs
      (g28_lift1 G1 G2, g28_lift2 G1 G2, g28_coprod G1 G2)
      (g28_i1 G1 G2, g28_i2 G1 G2)
Proof
  rpt strip_tac >>
  rw[fagt_A_26_def, Graphs_def] >>
  TRY (metis_tac[fagt_A_28_c2_aux_1, fagt_A_28_c2_aux_2] >> NO_TAC) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `g28_copair f g` >>
      metis_tac[fagt_A_28_c2_aux_3])
  >- (rpt strip_tac >>
      `h = g28_copair (gmor_comp (g28_lift1 G1 G2) h (g28_i1 G1 G2))
             (gmor_comp (g28_lift2 G1 G2) h (g28_i2 G1 G2))`
        by metis_tac[fagt_A_28_c2_aux_4] >>
      `h' = g28_copair (gmor_comp (g28_lift1 G1 G2) h' (g28_i1 G1 G2))
             (gmor_comp (g28_lift2 G1 G2) h' (g28_i2 G1 G2))`
        by metis_tac[fagt_A_28_c2_aux_4] >>
      metis_tac[])
QED

(* aux for A.28-c2 *)
Theorem fagt_A_28_c2_aux_6:
  !(TG : ('vt,'et) graph) (G1 : ('a,'b) graph) (G2 : ('c,'d) graph)
    type1 type2.
    wf_graph G1 /\ wf_graph G2 /\
    is_gmor G1 TG type1 /\ is_gmor G2 TG type2 ==>
    is_typed_graph TG (g28_lift1 G1 G2) (g28_type1 type1 G2) /\
    is_typed_graph TG (g28_lift2 G1 G2) (g28_type2 G1 type2) /\
    is_typed_graph TG (g28_coprod G1 G2) (g28_type_cop type1 type2)
Proof
  rw[fagt_2_6_def, fagt_2_4_def, g28_lift1_def, g28_lift2_def,
     g28_coprod_def, g28_type1_def, g28_type2_def, g28_type_cop_def] >>
  TRY (Cases_on `v` >> fs[] >> NO_TAC) >>
  TRY (Cases_on `e` >> fs[] >> NO_TAC) >>
  fs[] >> rw[] >> fs[]
QED

(* aux for A.28-c2 *)
Theorem fagt_A_28_c2_aux_7:
  !(TG : ('vt,'et) graph) (G1 : ('a,'b) graph) (G2 : ('c,'d) graph)
    type1 type2.
    wf_graph G1 /\ wf_graph G2 /\
    is_gmor G1 TG type1 /\ is_gmor G2 TG type2 ==>
    is_typed_gmor TG (g28_lift1 G1 G2) (g28_type1 type1 G2)
      (g28_coprod G1 G2) (g28_type_cop type1 type2) (g28_i1 G1 G2) /\
    is_typed_gmor TG (g28_lift2 G1 G2) (g28_type2 G1 type2)
      (g28_coprod G1 G2) (g28_type_cop type1 type2) (g28_i2 G1 G2)
Proof
  rpt strip_tac >>
  `is_typed_graph TG (g28_lift1 G1 G2) (g28_type1 type1 G2) /\
   is_typed_graph TG (g28_lift2 G1 G2) (g28_type2 G1 type2) /\
   is_typed_graph TG (g28_coprod G1 G2) (g28_type_cop type1 type2)`
    by metis_tac[fagt_A_28_c2_aux_6] >>
  `is_gmor (g28_lift1 G1 G2) (g28_coprod G1 G2) (g28_i1 G1 G2) /\
   is_gmor (g28_lift2 G1 G2) (g28_coprod G1 G2) (g28_i2 G1 G2)`
    by metis_tac[fagt_A_28_c2_aux_2] >>
  rw[fagt_2_6_mor_def] >>
  fs[g28_lift1_def, g28_lift2_def, g28_coprod_def, g28_type1_def,
     g28_type2_def, g28_type_cop_def, g28_i1_def, g28_i2_def] >>
  rw[] >> fs[]
QED

(* aux for A.28-c2 *)
Theorem fagt_A_28_c2_aux_8:
  !(TG : ('vt,'et) graph) (G1 : ('a,'b) graph) (G2 : ('c,'d) graph)
    (X : ('x,'y) graph) tX type1 type2 f g.
    wf_graph G1 /\ wf_graph G2 /\
    is_gmor G1 TG type1 /\ is_gmor G2 TG type2 /\
    is_typed_gmor TG (g28_lift1 G1 G2) (g28_type1 type1 G2) X tX f /\
    is_typed_gmor TG (g28_lift2 G1 G2) (g28_type2 G1 type2) X tX g ==>
    is_typed_gmor TG (g28_coprod G1 G2) (g28_type_cop type1 type2) X tX
      (g28_copair f g)
Proof
  rpt strip_tac >>
  `is_typed_graph TG (g28_coprod G1 G2) (g28_type_cop type1 type2)`
    by metis_tac[fagt_A_28_c2_aux_6] >>
  `is_gmor (g28_coprod G1 G2) X (g28_copair f g)`
    by metis_tac[fagt_A_28_c2_aux_3, fagt_2_6_mor_def] >>
  fs[fagt_2_6_mor_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  fs[g28_coprod_def, g28_copair_def, g28_type_cop_def, g28_lift1_def,
     g28_lift2_def, g28_type1_def, g28_type2_def] >>
  rfs[] >> metis_tac[]
QED

(* Claim A.28-c2 p341 l31 | deps: Def A.26, Ex A.3, Def 2.1, Def 2.4, Def 2.6 | proof: own *)
Theorem fagt_A_28_c2:
  (!(G1 : ('a,'b) graph) (G2 : ('c,'d) graph).
     wf_graph G1 /\ wf_graph G2 ==>
     is_coproduct Graphs
       (g28_lift1 G1 G2, g28_lift2 G1 G2, g28_coprod G1 G2)
       (g28_i1 G1 G2, g28_i2 G1 G2)) /\
  (!(TG : ('vt,'et) graph) (G1 : ('a,'b) graph) (G2 : ('c,'d) graph)
     type1 type2.
     wf_graph G1 /\ wf_graph G2 /\
     is_gmor G1 TG type1 /\ is_gmor G2 TG type2 ==>
     is_coproduct (GraphsTG TG)
       ((g28_lift1 G1 G2, g28_type1 type1 G2),
        (g28_lift2 G1 G2, g28_type2 G1 type2),
        (g28_coprod G1 G2, g28_type_cop type1 type2))
       (g28_i1 G1 G2, g28_i2 G1 G2))
Proof
  conj_tac
  >- metis_tac[fagt_A_28_c2_aux_5]
  >- (rpt strip_tac >>
      `is_typed_graph TG (g28_lift1 G1 G2) (g28_type1 type1 G2) /\
       is_typed_graph TG (g28_lift2 G1 G2) (g28_type2 G1 type2) /\
       is_typed_graph TG (g28_coprod G1 G2) (g28_type_cop type1 type2)`
        by metis_tac[fagt_A_28_c2_aux_6] >>
      `wf_graph (g28_lift1 G1 G2) /\ wf_graph (g28_lift2 G1 G2) /\
       wf_graph (g28_coprod G1 G2)` by metis_tac[fagt_A_28_c2_aux_1] >>
      rw[fagt_A_26_def, GraphsTG_def] >>
      TRY (metis_tac[fagt_A_28_c2_aux_7] >> NO_TAC) >>
      simp[EXISTS_UNIQUE_THM] >> rpt strip_tac
      >- (qexists_tac `g28_copair f g` >>
          `is_gmor (g28_lift1 G1 G2) (FST X) f /\
           is_gmor (g28_lift2 G1 G2) (FST X) g` by fs[fagt_2_6_mor_def] >>
          `is_gmor (g28_coprod G1 G2) (FST X) (g28_copair f g) /\
           gmor_comp (g28_lift1 G1 G2) (g28_copair f g) (g28_i1 G1 G2) = f /\
           gmor_comp (g28_lift2 G1 G2) (g28_copair f g) (g28_i2 G1 G2) = g`
            by metis_tac[fagt_A_28_c2_aux_3] >>
          metis_tac[fagt_A_28_c2_aux_8])
      >- (`is_gmor (g28_coprod G1 G2) (FST X) h /\
           is_gmor (g28_coprod G1 G2) (FST X) h'` by fs[fagt_2_6_mor_def] >>
          `h = g28_copair (gmor_comp (g28_lift1 G1 G2) h (g28_i1 G1 G2))
                 (gmor_comp (g28_lift2 G1 G2) h (g28_i2 G1 G2))`
            by metis_tac[fagt_A_28_c2_aux_4] >>
          `h' = g28_copair (gmor_comp (g28_lift1 G1 G2) h' (g28_i1 G1 G2))
                 (gmor_comp (g28_lift2 G1 G2) h' (g28_i2 G1 G2))`
            by metis_tac[fagt_A_28_c2_aux_4] >>
          metis_tac[]))
QED
