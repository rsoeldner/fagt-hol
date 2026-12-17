Theory graph2_2

Ancestors catA_1 graph2_1 algB_1 list

(* Def 2.11-u1 p25 l48 | deps: Def 2.10 | proof: book *)
Definition fagt_2_11_u1_def:
  is_arrow C A B f <=>
    A IN C.obj /\ B IN C.obj /\ f IN C.hom A B
End

Definition fagt_2_11_u1_dom_def:
  is_dom C A f <=>
    A IN C.obj /\ (?B. B IN C.obj /\ f IN C.hom A B)
End

Definition fagt_2_11_u1_cod_def:
  is_cod C B f <=>
    B IN C.obj /\ (?A. A IN C.obj /\ f IN C.hom A B)
End

(* aux for 2.12-c1 *)
Definition Sets_def:
  Sets =
    <| obj := UNIV ;
       hom := \A B. {f | (!x. x IN A ==> f x IN B) /\
                          (!x. x NOTIN A ==> f x = ARB)} ;
       id := \A. (\x. if x IN A then x else ARB) ;
       comp := \A B Cc g f. (\x. if x IN A then g (f x) else ARB) |>
End

(* Claim 2.12-c1 p26 l3 | deps: Def 2.10 | proof: book *)
Theorem fagt_2_12_c1:
  is_category Sets
Proof
rw[fagt_2_10_def, Sets_def] >> rw[FUN_EQ_THM] >> rw[]
QED

(* aux for 2.12-c2 *)
Definition gmor_id_def:
  gmor_id G =
    <| fV := restrict G.V (\v. v) ; fE := restrict G.E (\e. e) |>
End

Definition gmor_comp_def:
  gmor_comp G1 g f =
    <| fV := restrict G1.V (\v. g.fV (f.fV v)) ;
       fE := restrict G1.E (\e. g.fE (f.fE e)) |>
End

(* aux for 2.12-c2 *)
Definition Graphs_def:
  Graphs =
    <| obj := {G | wf_graph G} ;
       hom := \G1 G2. {f | is_gmor G1 G2 f} ;
       id := \G. gmor_id G ;
       comp := \G1 G2 G3 g f. gmor_comp G1 g f |>
End

(* Claim 2.12-c2 p26 l8 | deps: Def 2.1, Def 2.4, Fact 2.5, Def 2.10 | proof: book *)
Theorem fagt_2_12_c2:
  is_category Graphs
Proof
rw[fagt_2_10_def, Graphs_def, gmor_id_def, gmor_comp_def, fagt_2_4_def, fagt_2_1_def, restrict_def] >> rw[gmor_comp_def, restrict_def, FUN_EQ_THM] >> Cases_on ‘f’ >> rw[FUN_EQ_THM] >> rw[] >> fs[] >> rw[FUN_EQ_THM] >> Cases_on ‘x ∈ A.V’ >> fs[] >> rw[gmor_11, FUN_EQ_THM] >> Cases_on ‘gmor f' f0’ >> Cases_on ‘gmor (λv. if v ∈ A.V then f' v else ARB) (λe. if e ∈ A.E then f0 e else ARB)’ >> fs[gmor_11, FUN_EQ_THM] >> rw[gmor_component_equality, FUN_EQ_THM] >> (TRY (Cases_on ‘x' ∈ A.V’ >> fs[])) >> (TRY (Cases_on ‘x' ∈ A.E’ >> fs[])) >> metis_tac[]
QED

(* aux for 2.12-c3 *)
Definition GraphsTG_def:
  GraphsTG TG =
    <| obj := {P | wf_graph (FST P) /\
                     is_typed_graph TG (FST P) (SND P)} ;
       hom := \P Q.
                {f | is_typed_gmor TG (FST P) (SND P)
                                  (FST Q) (SND Q) f} ;
       id := \P. gmor_id (FST P) ;
       comp := \P Q R g f. gmor_comp (FST P) g f |>
End

(* Claim 2.12-c3 p26 l12 | deps: Def 2.6, Def 2.10, Ex A.6, Claim 2.12-c2 | proof: book *)
Theorem fagt_2_12_c3:
  !TG. is_category (GraphsTG TG)
Proof
rw[fagt_2_10_def, GraphsTG_def, fagt_2_6_mor_def, fagt_2_6_def, gmor_id_def, gmor_comp_def, fagt_2_4_def, fagt_2_1_def, restrict_def] >> Cases_on ‘f’ >> rw[FUN_EQ_THM] >> fs[] >> rw[gmor_component_equality, FUN_EQ_THM] >> (TRY (Cases_on ‘x ∈ (FST A).V’ >> fs[])) >> (TRY (Cases_on ‘x ∈ (FST A).E’ >> fs[]))
QED

Datatype:
  fagt_2_12_c4_alg = <| carrier : 's -> 'a set ;
                        opfun   : 'o -> ('a list -> 'a) |> 
End

Datatype:
  fagt_2_12_c4_hom = <| hfun : 's -> 'a -> 'a |>
End

(* aux for 2.12-c4 *)
Definition fagt_2_12_c4_map_def:
  fagt_2_12_c4_map H w args =
    MAP2 (\s x. H.hfun s x) w args
End

Definition fagt_2_12_c4_wf_alg_def:
  wf_alg_2 SIG A <=>
    (!s. s NOTIN SIG.sorts ==> A.carrier s = EMPTY) /\
    (!w s op args.
       op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
       A.opfun op args IN A.carrier s)
End

Definition fagt_2_12_c4_is_hom_def:
  is_hom_2 SIG A B H <=>
    wf_alg_2 SIG A /\ wf_alg_2 SIG B /\
    (!s x. s IN SIG.sorts /\ x IN A.carrier s ==> H.hfun s x IN B.carrier s) /\
    (!s x. (s NOTIN SIG.sorts \/ x NOTIN A.carrier s) ==> H.hfun s x = ARB) /\
    (!w s op args.
       op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
       H.hfun s (A.opfun op args) =
       B.opfun op (fagt_2_12_c4_map H w args))
End

Definition fagt_2_12_c4_Alg_def:
  fagt_2_12_c4_Alg SIG =
    <| obj := {A | wf_alg_2 SIG A} ;
       hom := \A B. {H | is_hom_2 SIG A B H} ;
       id := \A. <| hfun := \s x. if s IN SIG.sorts /\ x IN A.carrier s then x else ARB |> ;
       comp := \A B Cc g f.
                 <| hfun := \s x. if s IN SIG.sorts /\ x IN A.carrier s
                                  then g.hfun s (f.hfun s x) else ARB |> |>
End

Theorem fagt_2_12_c4_aux_1:
  !SIG w s op.
    wf_sig SIG /\ op IN SIG.ops (w, s) ==>
    set w SUBSET SIG.sorts /\ s IN SIG.sorts
Proof
rw[fagt_B_1_def] >> CCONTR_TAC >> fs[] >> metis_tac[pred_setTheory.NOT_IN_EMPTY]
QED

Theorem fagt_2_12_c4_aux_2:
  !H w args.
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> H.hfun (EL i w) (EL i args) = EL i args) ==>
    fagt_2_12_c4_map H w args = args
Proof
rw[fagt_2_12_c4_map_def, LIST_EQ_REWRITE] >> rw[EL_MAP2]
QED

Theorem fagt_2_12_c4_aux_3:
  !H w args.
    LENGTH args = LENGTH w ==>
    LENGTH (fagt_2_12_c4_map H w args) = LENGTH w /\
    (!i. i < LENGTH w ==>
       EL i (fagt_2_12_c4_map H w args) =
       H.hfun (EL i w) (EL i args))
Proof
rw[fagt_2_12_c4_map_def, LENGTH_MAP2, EL_MAP2]
QED

Theorem fagt_2_12_c4_aux_4:
  !H G F w args.
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==>
       H.hfun (EL i w) (EL i args) =
       G.hfun (EL i w) (F.hfun (EL i w) (EL i args))) ==>
    fagt_2_12_c4_map H w args =
    fagt_2_12_c4_map G w (fagt_2_12_c4_map F w args)
Proof
rw[fagt_2_12_c4_map_def, LIST_EQ_REWRITE, LENGTH_MAP2, EL_MAP2, fagt_2_12_c4_aux_3]
QED

Theorem fagt_2_12_c4_aux_5:
  !H1 H2. H1 = H2 <=> H1.hfun = H2.hfun
Proof
Cases_on ‘H1’ >> Cases_on ‘H2’ >> rw[]
QED

Theorem fagt_2_12_c4_aux_6:
  !SIG w s op i.
    wf_sig SIG /\ op IN SIG.ops (w, s) /\ i < LENGTH w ==>
    EL i w IN SIG.sorts
Proof
rw[fagt_2_12_c4_aux_1, pred_setTheory.SUBSET_DEF, listTheory.EL_MEM, listTheory.LIST_TO_SET_DEF] >> fs[fagt_2_12_c4_aux_1, pred_setTheory.SUBSET_DEF, listTheory.EL_MEM] >> metis_tac[fagt_2_12_c4_aux_1, pred_setTheory.SUBSET_DEF, listTheory.EL_MEM]
QED

Theorem fagt_2_12_c4_aux_7:
  !SIG A w s op args.
    wf_alg_2 SIG A /\ op IN SIG.ops (w, s) /\
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
    A.opfun op args IN A.carrier s
Proof
fs[fagt_2_12_c4_wf_alg_def] >> metis_tac[]
QED

Theorem fagt_2_12_c4_aux_8:
  !SIG A w s op args.
    wf_sig SIG /\ op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
    fagt_2_12_c4_map
      <| hfun := (\t x. if t IN SIG.sorts /\ x IN A.carrier t then x else ARB) |>
      w args = args
Proof
rpt strip_tac >> irule fagt_2_12_c4_aux_2 >> rw[] >> metis_tac[fagt_2_12_c4_aux_6]
QED

Theorem fagt_2_12_c4_aux_9:
  !SIG A B H w s op args.
    wf_sig SIG /\ op IN SIG.ops (w, s) /\
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) /\
    (!t x. t IN SIG.sorts /\ x IN A.carrier t ==> H.hfun t x IN B.carrier t) ==>
    LENGTH (fagt_2_12_c4_map H w args) = LENGTH w /\
    (!i. i < LENGTH w ==> EL i (fagt_2_12_c4_map H w args) IN B.carrier (EL i w))
Proof
rpt strip_tac >> metis_tac[fagt_2_12_c4_aux_3, fagt_2_12_c4_aux_6]
QED

Theorem fagt_2_12_c4_aux_10:
  !SIG A.
    wf_sig SIG /\ wf_alg_2 SIG A ==>
    is_hom_2 SIG A A
      <| hfun := (\t x. if t IN SIG.sorts /\ x IN A.carrier t then x else ARB) |>
Proof
rpt strip_tac >> rw[fagt_2_12_c4_is_hom_def] >> fs[fagt_2_12_c4_aux_1, fagt_2_12_c4_aux_6, fagt_2_12_c4_aux_7, fagt_2_12_c4_aux_8] >> qspecl_then [‘SIG’, ‘A’, ‘w’, ‘s’, ‘op’, ‘args’] mp_tac fagt_2_12_c4_aux_8 >> simp[] >> qspecl_then [‘SIG’, ‘w’, ‘s’, ‘op’] mp_tac fagt_2_12_c4_aux_1 >> qspecl_then [‘SIG’, ‘A’, ‘w’, ‘s’, ‘op’, ‘args’] mp_tac fagt_2_12_c4_aux_7 >> simp[] >> rw[] >> fs[]
QED

Theorem fagt_2_12_c4_aux_11:
  !SIG A B Cc f g.
    wf_sig SIG /\ is_hom_2 SIG A B f /\ is_hom_2 SIG B Cc g ==>
    is_hom_2 SIG A Cc
      <| hfun := (\t x. if t IN SIG.sorts /\ x IN A.carrier t
                         then g.hfun t (f.hfun t x) else ARB) |>
Proof
rpt strip_tac >> rw[fagt_2_12_c4_is_hom_def] >> fs[fagt_2_12_c4_is_hom_def] >> rw[fagt_2_12_c4_aux_1, fagt_2_12_c4_aux_7] >> fs[fagt_2_12_c4_aux_1, fagt_2_12_c4_aux_6, fagt_2_12_c4_aux_7, fagt_2_12_c4_aux_9] >> rw[fagt_2_12_c4_aux_1, fagt_2_12_c4_aux_7] >> TRY (metis_tac[fagt_2_12_c4_aux_1]) >> TRY (metis_tac[fagt_2_12_c4_aux_7]) >> qpat_x_assum ‘∀w s op args. _ ⇒ f.hfun _ _ = _’ (qspecl_then [‘w’, ‘s’, ‘op’, ‘args’] mp_tac) >> rw[] >> qspecl_then [‘SIG’, ‘A’, ‘B’, ‘f’, ‘w’, ‘s’, ‘op’, ‘args’] mp_tac fagt_2_12_c4_aux_9 >> fs[] >> rw[] >> qpat_x_assum ‘∀w s op args. _ ⇒ g.hfun _ _ = _’ (qspecl_then [‘w’, ‘s’, ‘op’, ‘fagt_2_12_c4_map f w args’] mp_tac) >> fs[] >> rw[fagt_2_12_c4_aux_4, fagt_2_12_c4_aux_6] >> qspecl_then [‘<|hfun := (\t x. if t IN SIG.sorts /\ x IN A.carrier t then g.hfun t (f.hfun t x) else ARB)|>’, ‘g’, ‘f’, ‘w’, ‘args’] mp_tac fagt_2_12_c4_aux_4 >> fs[fagt_2_12_c4_aux_6] >> rpt strip_tac >> metis_tac[fagt_2_12_c4_aux_6]
QED

Theorem fagt_2_12_c4_aux_12:
  !SIG A B Cc D f g h.
    wf_sig SIG /\ is_hom_2 SIG A B f /\ is_hom_2 SIG B Cc g /\
    is_hom_2 SIG Cc D h ==>
    (\t x. if t IN SIG.sorts /\ x IN A.carrier t then
             (if f.hfun t x IN B.carrier t then h.hfun t (g.hfun t (f.hfun t x))
              else ARB)
           else ARB) =
    (\t x. if t IN SIG.sorts /\ x IN A.carrier t then
             h.hfun t (g.hfun t (f.hfun t x)) else ARB)
Proof
rpt strip_tac >> rw[FUN_EQ_THM] >> fs[fagt_2_12_c4_is_hom_def]
QED

Theorem fagt_2_12_c4_aux_13:
  !SIG A B f.
    wf_sig SIG /\ is_hom_2 SIG A B f ==>
    <| hfun := (\t x. if t IN SIG.sorts /\ x IN A.carrier t then f.hfun t x else ARB) |>
    = f
Proof
rpt strip_tac >> rw[fagt_2_12_c4_aux_5] >> rw[FUN_EQ_THM, fagt_2_12_c4_is_hom_def] >> fs[fagt_2_12_c4_is_hom_def] >> rw[] >> metis_tac[]
QED

Theorem fagt_2_12_c4_aux_14:
  !SIG A B f.
    wf_sig SIG /\ is_hom_2 SIG A B f ==>
    <| hfun := (\t x. if t IN SIG.sorts /\ x IN A.carrier t then
                       (if f.hfun t x IN B.carrier t then f.hfun t x else ARB)
                     else ARB) |>
    = f
Proof
rpt strip_tac >> rw[fagt_2_12_c4_aux_5] >> rw[FUN_EQ_THM, fagt_2_12_c4_is_hom_def] >> fs[fagt_2_12_c4_is_hom_def] >> rw[] >> metis_tac[]
QED

(* Claim 2.12-c4 p26 l15 | deps: Def 2.10, Def B.1 | proof: book *)
Theorem fagt_2_12_c4:
  !SIG. wf_sig SIG ==> is_category (fagt_2_12_c4_Alg SIG)
Proof
rw[fagt_2_10_def, fagt_2_12_c4_Alg_def, fagt_2_12_c4_aux_10, fagt_2_12_c4_aux_11, fagt_2_12_c4_aux_12, fagt_2_12_c4_aux_13, fagt_2_12_c4_aux_14] >> metis_tac[fagt_2_12_c4_aux_11, fagt_2_12_c4_aux_12, fagt_2_12_c4_aux_13]
QED

(* Def 2.13 p26 l26 | deps: Def 2.10, Def 2.11-u1 | proof: book *)
Theorem fagt_2_13_def:
  (!C B Cc m.
     mono C B Cc m <=>
       B IN C.obj /\ Cc IN C.obj /\ m IN C.hom B Cc /\
       (!A f g. A IN C.obj /\
                f IN C.hom A B /\ g IN C.hom A B /\
                C.comp A B Cc m f = C.comp A B Cc m g ==> f = g)) /\
  (!C A B e.
     epi C A B e <=>
       A IN C.obj /\ B IN C.obj /\ e IN C.hom A B /\
       (!Cc f g. Cc IN C.obj /\
                 f IN C.hom B Cc /\ g IN C.hom B Cc /\
                 C.comp A B Cc f e = C.comp A B Cc g e ==> f = g)) /\
  (!C A B i.
     iso C A B i <=>
       A IN C.obj /\ B IN C.obj /\ i IN C.hom A B /\
       (?j. j IN C.hom B A /\
            C.comp B A B i j = C.id B /\
            C.comp A B A j i = C.id A))
Proof
  rw[fagt_A_12_def, fagt_A_12_epi_def, fagt_A_9_def]
QED

(* aux for 2.14-c1 *)
Theorem fagt_2_14_c1_aux_1:
  (!(C : ('o, 'm) cat) A B Cc f g.
     is_category C /\ mono C A B f /\ mono C B Cc g ==>
     mono C A Cc (C.comp A B Cc g f))
Proof
rpt strip_tac >>
qpat_x_assum ‘is_category C’ (fn th => mp_tac (REWRITE_RULE[fagt_2_10_def] th)) >> rpt strip_tac >>
qpat_x_assum ‘mono C A B f’ (fn th => mp_tac (REWRITE_RULE[fagt_A_12_def] th)) >> rpt strip_tac >>
qpat_x_assum ‘mono C B Cc g’ (fn th => mp_tac (REWRITE_RULE[fagt_A_12_def] th)) >> rpt strip_tac >>
PURE_REWRITE_TAC[fagt_A_12_def] >> rpt strip_tac >>
rw[] >>
qpat_x_assum ‘∀A' f' g. A' ∈ C.obj ∧ f' ∈ C.hom A' A ∧ g ∈ C.hom A' A ∧ C.comp A' A B f f' = C.comp A' A B f g ⇒ f' = g’ (fn mf => qspecl_then [‘A'’, ‘f'’, ‘g'’] irule mf) >>
qexists_tac ‘A'’ >> rw[] >>
qpat_x_assum ‘∀A f g'. A ∈ C.obj ∧ f ∈ C.hom A B ∧ g' ∈ C.hom A B ∧ C.comp A B Cc g f = C.comp A B Cc g g' ⇒ f = g'’ (fn mg => qspecl_then [‘A'’, ‘C.comp A' A B f f'’, ‘C.comp A' A B f g'’] irule mg) >>
rw[] >>
pop_assum mp_tac >> rw[]
QED

(* aux for 2.14-c1 *)
Theorem fagt_2_14_c1_aux_2:
  (!(C : ('o, 'm) cat) A B Cc f g.
     is_category C /\ epi C A B f /\ epi C B Cc g ==>
     epi C A Cc (C.comp A B Cc g f))
Proof
rpt strip_tac >>
qpat_x_assum ‘is_category C’ (fn th => mp_tac (REWRITE_RULE[fagt_2_10_def] th)) >> rpt strip_tac >>
qpat_x_assum ‘epi C A B f’ (fn th => mp_tac (REWRITE_RULE[fagt_A_12_epi_def] th)) >> rpt strip_tac >>
qpat_x_assum ‘epi C B Cc g’ (fn th => mp_tac (REWRITE_RULE[fagt_A_12_epi_def] th)) >> rpt strip_tac >>
PURE_REWRITE_TAC[fagt_A_12_epi_def] >> rpt strip_tac >>
rw[] >>
qpat_x_assum ‘∀Cc' f g'. Cc' ∈ C.obj ∧ f ∈ C.hom Cc Cc' ∧ g' ∈ C.hom Cc Cc' ∧ C.comp B Cc Cc' f g = C.comp B Cc Cc' g' g ⇒ f = g'’ (fn mg => qspecl_then [‘Cc'’, ‘f'’, ‘g'’] irule mg) >>
qexists_tac ‘Cc'’ >> rw[] >>
qpat_x_assum ‘∀Cc f' g. Cc ∈ C.obj ∧ f' ∈ C.hom B Cc ∧ g ∈ C.hom B Cc ∧ C.comp A B Cc f' f = C.comp A B Cc g f ⇒ f' = g’ (fn mf => qspecl_then [‘Cc'’, ‘C.comp B Cc Cc' f' g’, ‘C.comp B Cc Cc' g' g’] irule mf) >>
rw[]
QED

(* aux for 2.14-c1 *)
Theorem fagt_2_14_c1_aux_3:
  (!(C : ('o, 'm) cat) A B Cc f g.
     is_category C /\ iso C A B f /\ iso C B Cc g ==>
     iso C A Cc (C.comp A B Cc g f))
Proof
rpt strip_tac >>
qpat_x_assum ‘is_category C’ (fn th => mp_tac (REWRITE_RULE[fagt_2_10_def] th)) >> rpt strip_tac >>
qpat_x_assum ‘iso C A B f’ (fn th => mp_tac (REWRITE_RULE[fagt_A_9_def] th)) >> rpt strip_tac >>
qpat_x_assum ‘iso C B Cc g’ (fn th => mp_tac (REWRITE_RULE[fagt_A_9_def] th)) >> rpt strip_tac >>
PURE_REWRITE_TAC[fagt_A_9_def] >> rpt strip_tac >>
rw[] >>
qexists_tac ‘C.comp Cc B A j j'’ >> rw[] >>
metis_tac[]
QED

(* Claim 2.14-c1 p26 l43 | deps: Def 2.10, Def 2.13 | proof: book *)
Theorem fagt_2_14_c1:
  (!(C : ('o, 'm) cat) A B Cc f g.
     is_category C /\ mono C A B f /\ mono C B Cc g ==>
     mono C A Cc (C.comp A B Cc g f)) /\
  (!(C : ('o, 'm) cat) A B Cc f g.
     is_category C /\ epi C A B f /\ epi C B Cc g ==>
     epi C A Cc (C.comp A B Cc g f)) /\
  (!(C : ('o, 'm) cat) A B Cc f g.
     is_category C /\ iso C A B f /\ iso C B Cc g ==>
     iso C A Cc (C.comp A B Cc g f))
Proof
  rw[fagt_2_14_c1_aux_1, fagt_2_14_c1_aux_2, fagt_2_14_c1_aux_3]
QED

(* aux for 2.14-c2 *)
Definition fagt_2_14_c2_cat_def:
  fagt_2_14_c2_cat =
    <| obj := UNIV ;
       hom := \A B.
         if A = B then {if A then 1 else 0}
         else if (~A /\ B) then {2}
         else EMPTY ;
       id := \A. if A then 1 else 0 ;
       comp := \A B Cc g f.
         if A = B /\ B = Cc then f
         else if A = B then g
         else if B = Cc then f
         else f |>
End

(* aux for 2.14-c2 *)
Theorem fagt_2_14_c2_aux_1:
  (!(C : ('o, 'm) cat) A B i.
     is_category C /\ iso C A B i ==> mono C A B i)
Proof
rpt strip_tac >>
qpat_x_assum ‘is_category C’ (fn th => mp_tac (REWRITE_RULE[fagt_2_10_def] th)) >> rpt strip_tac >>
qpat_x_assum ‘iso C A B i’ (fn th => mp_tac (REWRITE_RULE[fagt_A_9_def] th)) >> rpt strip_tac >>
PURE_REWRITE_TAC[fagt_A_12_def] >> rpt strip_tac >>
rw[] >>
metis_tac[]
QED

(* aux for 2.14-c2 *)
Theorem fagt_2_14_c2_aux_2:
  (!(C : ('o, 'm) cat) A B i.
     is_category C /\ iso C A B i ==> epi C A B i)
Proof
rpt strip_tac >>
qpat_x_assum ‘is_category C’ (fn th => mp_tac (REWRITE_RULE[fagt_2_10_def] th)) >> rpt strip_tac >>
qpat_x_assum ‘iso C A B i’ (fn th => mp_tac (REWRITE_RULE[fagt_A_9_def] th)) >> rpt strip_tac >>
PURE_REWRITE_TAC[fagt_A_12_epi_def] >> rpt strip_tac >>
rw[] >>
metis_tac[]
QED

(* aux for 2.14-c2 *)
Theorem fagt_2_14_c2_aux_3:
  is_category fagt_2_14_c2_cat
Proof
rw[fagt_2_10_def, fagt_2_14_c2_cat_def] >>
rw[] >>
rw[] >>
TRY (Cases_on ‘A’) >> TRY (Cases_on ‘B’) >> TRY (Cases_on ‘Cc’) >> TRY (Cases_on ‘D’) >> rw[] >>
fs[]
QED

(* aux for 2.14-c2 *)
Theorem fagt_2_14_c2_aux_4:
  mono fagt_2_14_c2_cat F T 2
Proof
rw[fagt_A_12_def, fagt_2_14_c2_cat_def] >>
Cases_on ‘A’ >> rw[] >>
fs[]
QED

(* aux for 2.14-c2 *)
Theorem fagt_2_14_c2_aux_5:
  epi fagt_2_14_c2_cat F T 2
Proof
rw[fagt_A_12_epi_def, fagt_2_14_c2_cat_def] >>
Cases_on ‘Cc’ >> rw[] >> fs[]
QED

(* aux for 2.14-c2 *)
Theorem fagt_2_14_c2_aux_6:
  ~iso fagt_2_14_c2_cat F T 2
Proof
rw[fagt_A_9_def, fagt_2_14_c2_cat_def]
QED

(* Claim 2.14-c2 p26 l46 | deps: Def 2.10, Def 2.13 | proof: book *)
Theorem fagt_2_14_c2:
  (!(C : ('o, 'm) cat) A B i.
     is_category C /\ iso C A B i ==> mono C A B i /\ epi C A B i) /\
  (?(C : (num, bool) cat) (A : bool) (B : bool) (i : num).
     is_category C /\ mono C A B i /\ epi C A B i /\ ~iso C A B i)
Proof
  rw[fagt_2_14_c2_aux_1, fagt_2_14_c2_aux_2] >>
  qexists_tac ‘fagt_2_14_c2_cat’ >>
  qexists_tac ‘F’ >> qexists_tac ‘T’ >> qexists_tac ‘2’ >>
  rw[fagt_2_14_c2_aux_3, fagt_2_14_c2_aux_4, fagt_2_14_c2_aux_5, fagt_2_14_c2_aux_6]
QED

(* Def 2.16 p29 l12 | deps: Def 2.10 | proof: book *)
Definition fagt_2_16_def:
  is_pushout C (A, B, Cc, D) (f, g) (f', g') <=>
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom A Cc /\
    f' IN C.hom Cc D /\ g' IN C.hom B D /\
    C.comp A Cc D f' g = C.comp A B D g' f /\
    (!X h k.
       X IN C.obj /\
       h IN C.hom B X /\ k IN C.hom Cc X /\
       C.comp A Cc X k g = C.comp A B X h f ==>
       ?!x. x IN C.hom D X /\
            C.comp D B X x g' = h /\
            C.comp D Cc X x f' = k)
End

(* Def 2.22 p33 l23 | deps: Def 2.10 | proof: book *)
Definition fagt_2_22_def:
  is_pullback C (A, B, Cc, D) (f, g) (f', g') <=>
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom Cc D /\ g IN C.hom B D /\
    f' IN C.hom A B /\ g' IN C.hom A Cc /\
    C.comp A B D g f' = C.comp A Cc D f g' /\
    (!X h k.
       X IN C.obj /\
       h IN C.hom X B /\ k IN C.hom X Cc /\
       C.comp X Cc D f k = C.comp X B D g h ==>
       ?!x. x IN C.hom X A /\
            C.comp X A B f' x = h /\
            C.comp X A Cc g' x = k)
End
