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

(* aux for 2.15 *)
Theorem fagt_2_15_aux_1:
  (!(A : 'a set) (B : 'a set) (f : 'a -> 'a).
     mono Sets A B f <=> f IN Sets.hom A B /\ INJ f A B)
Proof
  rw[fagt_A_12_def, Sets_def, pred_setTheory.INJ_DEF, EQ_IMP_THM] >> fs[] >>
  TRY (first_x_assum (qspecl_then [`{x}`, `\z. if z = x then x else ARB`,
         `\z. if z = x then y else ARB`] mp_tac) >>
       impl_tac >- (rw[FUN_EQ_THM] >> rw[] >> fs[]) >>
       rw[FUN_EQ_THM] >> pop_assum (qspec_then `x` mp_tac) >> rw[] >> NO_TAC) >>
  rw[FUN_EQ_THM] >> Cases_on `x IN A'` >> fs[] >>
  qpat_x_assum `_ = _` (mp_tac o C AP_THM ``x``) >> rw[] >> metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_2:
  (?x y : 'a. x <> y) ==>
  (!(A : 'a set) (B : 'a set) (f : 'a -> 'a).
     epi Sets A B f <=> f IN Sets.hom A B /\ SURJ f A B)
Proof
  strip_tac >> rpt gen_tac >> eq_tac
  >- (rw[fagt_A_12_epi_def, Sets_def, pred_setTheory.SURJ_DEF] >>
      CCONTR_TAC >> fs[] >>
      first_x_assum (qspecl_then [`{x; y}`,
        `\z. if z IN B then (if z = x' then x else y) else ARB`,
        `\z. if z IN B then y else ARB`] mp_tac) >>
      impl_tac
      >- (rw[FUN_EQ_THM] >> rw[] >> fs[] >> metis_tac[]) >>
      rw[FUN_EQ_THM] >> qexists_tac `x'` >> rw[] >> metis_tac[])
  >- (rw[fagt_A_12_epi_def, Sets_def, pred_setTheory.SURJ_DEF] >> fs[] >>
      `!w. w IN A ==> f' (f w) = g (f w)` by
        (rpt strip_tac >>
         qpat_x_assum `(_ : 'a -> 'a) = _` (fn th => mp_tac (AP_THM th ``w``)) >>
         rw[]) >>
      irule EQ_EXT >> qx_gen_tac `z` >> Cases_on `z IN B`
      >- metis_tac[]
      >- metis_tac[])
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_3:
  (!(A : 'a set) (B : 'a set) (f : 'a -> 'a).
     iso Sets A B f <=> f IN Sets.hom A B /\ BIJ f A B)
Proof
  rpt gen_tac >> eq_tac >>
  rw[fagt_A_9_def, Sets_def, pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF,
     pred_setTheory.SURJ_DEF] >> fs[FUN_EQ_THM]
  >- (first_assum (qspec_then `x` mp_tac) >>
      first_assum (qspec_then `y` mp_tac) >> rw[] >> metis_tac[])
  >- (qexists_tac `j x` >> first_assum (qspec_then `x` mp_tac) >> rw[] >>
      metis_tac[])
  >- (qexists_tac `\b. if b IN B then @a. a IN A /\ f a = b else ARB` >>
      rw[] >> SELECT_ELIM_TAC >> metis_tac[])
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_4:
  !(A : ('v, 'e) graph) (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
   (m : ('v, 'v, 'e, 'e) gmor) f1 f2.
    is_gmor A G1 f1 /\ is_gmor A G1 f2 /\ gmor_inj G1 G2 m /\
    gmor_comp A m f1 = gmor_comp A m f2 ==> f1 = f2
Proof
  rw[gmor_comp_def, restrict_def, fagt_2_4_inj_def, fagt_2_4_def,
     gmor_component_equality, FUN_EQ_THM] >>
  rpt (qpat_x_assum `!x. (if _ then _ else _) = _`
         (fn th => assume_tac (SPEC ``x`` th))) >>
  rpt (COND_CASES_TAC >> fs[]) >> fs[] >> metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_5:
  !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (C : ('v, 'e) graph)
   (e : ('v, 'v, 'e, 'e) gmor) g1 g2.
    gmor_surj G1 G2 e /\ is_gmor G2 C g1 /\ is_gmor G2 C g2 /\
    gmor_comp G1 g1 e = gmor_comp G1 g2 e ==> g1 = g2
Proof
  rw[gmor_comp_def, restrict_def, fagt_2_4_surj_def, fagt_2_4_def,
     gmor_component_equality, FUN_EQ_THM] >|
  [Cases_on `x IN G2.V`, Cases_on `x IN G2.E`] >>
  TRY (metis_tac[] >> NO_TAC) >> res_tac >>
  rpt (qpat_x_assum `!x. (if _ then _ else _) = _`
         (fn th => assume_tac (SPEC ``v1:'v`` th) ORELSE
                   assume_tac (SPEC ``e1:'e`` th))) >> rfs[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_6:
  !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
    wf_graph G1 /\ wf_graph G2 /\ gmor_iso G1 G2 f ==>
    ?j. is_gmor G2 G1 j /\ gmor_comp G2 f j = gmor_id G2 /\
        gmor_comp G1 j f = gmor_id G1
Proof
  rw[fagt_2_4_iso_def, fagt_2_4_inj_def, fagt_2_4_surj_def] >>
  qabbrev_tac `jv = \v. if v IN G2.V then @u. u IN G1.V /\ f.fV u = v else ARB` >>
  qabbrev_tac `je = \d. if d IN G2.E then @a. a IN G1.E /\ f.fE a = d else ARB` >>
  `!v. v IN G2.V ==> jv v IN G1.V /\ f.fV (jv v) = v` by
    (rw[Abbr `jv`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  `!d. d IN G2.E ==> je d IN G1.E /\ f.fE (je d) = d` by
    (rw[Abbr `je`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  `!v. v IN G1.V ==> jv (f.fV v) = v` by
    (rpt strip_tac >> fs[fagt_2_4_def] >> metis_tac[]) >>
  `!d. d IN G1.E ==> je (f.fE d) = d` by
    (rpt strip_tac >> fs[fagt_2_4_def] >> metis_tac[]) >>
  `(!v. v NOTIN G2.V ==> jv v = ARB) /\ (!d. d NOTIN G2.E ==> je d = ARB)` by
    rw[Abbr `jv`, Abbr `je`] >>
  qexists_tac `<| fV := jv; fE := je |>` >>
  rpt conj_tac
  >- (simp[fagt_2_4_def] >> fs[fagt_2_4_def, fagt_2_1_def] >> metis_tac[])
  >- (simp[gmor_comp_def, gmor_id_def, restrict_def, gmor_component_equality,
           FUN_EQ_THM] >> rw[])
  >- (simp[gmor_comp_def, gmor_id_def, restrict_def, gmor_component_equality,
           FUN_EQ_THM] >> rw[])
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_7:
  !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor) j.
    is_gmor G1 G2 f /\ is_gmor G2 G1 j /\
    gmor_comp G2 f j = gmor_id G2 /\ gmor_comp G1 j f = gmor_id G1 ==>
    gmor_iso G1 G2 f
Proof
  rw[fagt_2_4_iso_def, fagt_2_4_inj_def, fagt_2_4_surj_def] >>
  fs[fagt_2_4_def, gmor_comp_def, gmor_id_def, restrict_def,
     gmor_component_equality, FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_8:
  !TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor) j.
    is_typed_gmor TG G1 type1 G2 type2 f /\ is_gmor G2 G1 j /\
    gmor_comp G2 f j = gmor_id G2 ==>
    is_typed_gmor TG G2 type2 G1 type1 j
Proof
  rw[fagt_2_6_mor_def] >>
  fs[fagt_2_4_def, gmor_comp_def, gmor_id_def, restrict_def,
     gmor_component_equality, FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_9:
  INFINITE univ(:'a) ==>
  ?(i : 'a -> 'a) z. (!x y. i x = i y ==> x = y) /\ (!x. i x <> z)
Proof
  rw[pred_setTheory.INFINITE_INJ_NOT_SURJ, pred_setTheory.INJ_DEF,
     pred_setTheory.SURJ_DEF] >> qexists_tac `f` >> fs[] >> metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_22:
  !(G1 : ('v1, 'e1) graph) (f : ('v1, 'v2, 'e1, 'e2) gmor)
   (g1 : ('v2, 'v3, 'e2, 'e3) gmor) g2.
    (!v. v IN G1.V ==> g1.fV (f.fV v) = g2.fV (f.fV v)) /\
    (!e. e IN G1.E ==> g1.fE (f.fE e) = g2.fE (f.fE e)) ==>
    gmor_comp G1 g1 f = gmor_comp G1 g2 f
Proof
  rw[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
  rw[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_10:
  !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
    wf_graph G1 /\ wf_graph G2 /\ mono Graphs G1 G2 f ==>
    gmor_inj G1 G2 f
Proof
  rw[fagt_A_12_def, Graphs_def] >> simp[fagt_2_4_inj_def] >>
  (* 7 *)
  `!v1 v2. v1 IN G1.V /\ v2 IN G1.V /\ f.fV v1 = f.fV v2 ==> v1 = v2` by
   (rpt strip_tac >>
    first_x_assum (qspecl_then [`<| V := {v1}; E := {}; s := G1.s; t := G1.t |>`,
       `<| fV := restrict {v1} (\x. v1); fE := \x. ARB |>`,
       `<| fV := restrict {v1} (\x. v2); fE := \x. ARB |>`] mp_tac) >>
    fs[fagt_2_1_def, fagt_2_4_def, gmor_comp_def, restrict_def, FUN_EQ_THM] >>
    rw[] >> fs[] >> metis_tac[]) >>
  (* 8 *)
  simp[] >> rpt strip_tac >>
  `G1.s e1 = G1.s e2 /\ G1.t e1 = G1.t e2` by
     (fs[fagt_2_4_def, fagt_2_1_def] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`<| V := G1.V; E := {e1}; s := G1.s; t := G1.t |>`,
       `<| fV := restrict G1.V (\x. x); fE := restrict {e1} (\x. e1) |>`,
       `<| fV := restrict G1.V (\x. x); fE := restrict {e1} (\x. e2) |>`] mp_tac) >>
  fs[fagt_2_1_def, fagt_2_4_def, gmor_comp_def, restrict_def, FUN_EQ_THM] >>
  rw[] >> fs[] >> metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_11:
  !TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\
     wf_graph G2 /\ is_typed_graph TG G2 type2 /\
     mono (GraphsTG TG) (G1, type1) (G2, type2) f ==>
     gmor_inj G1 G2 f
Proof
  rw[fagt_A_12_def, GraphsTG_def] >> simp[fagt_2_4_inj_def] >>
  fs[fagt_2_6_mor_def] >>
  (* 7 *)
  `!v1 v2. v1 IN G1.V /\ v2 IN G1.V /\ f.fV v1 = f.fV v2 ==> v1 = v2` by
   (rpt strip_tac >>
    first_x_assum (qspecl_then [`(<| V := {v1}; E := {}; s := G1.s; t := G1.t |>,
         <| fV := restrict {v1} type1.fV; fE := \x. ARB |>)`,
       `<| fV := restrict {v1} (\x. v1); fE := \x. ARB |>`,
       `<| fV := restrict {v1} (\x. v2); fE := \x. ARB |>`] mp_tac) >>
    fs[fagt_2_6_def, fagt_2_1_def, fagt_2_4_def, gmor_comp_def, restrict_def,
       FUN_EQ_THM] >>
    rw[] >> fs[] >> metis_tac[]) >>
  (* 8 *)
  simp[] >> rpt strip_tac >>
  `G1.s e1 = G1.s e2 /\ G1.t e1 = G1.t e2` by
     (fs[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`(<| V := G1.V; E := {e1}; s := G1.s; t := G1.t |>,
         <| fV := type1.fV; fE := restrict {e1} type1.fE |>)`,
       `<| fV := restrict G1.V (\x. x); fE := restrict {e1} (\x. e1) |>`,
       `<| fV := restrict G1.V (\x. x); fE := restrict {e1} (\x. e2) |>`] mp_tac) >>
  fs[fagt_2_6_def, fagt_2_1_def, fagt_2_4_def, gmor_comp_def, restrict_def,
     FUN_EQ_THM] >>
  rw[] >> fs[] >> metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_12:
  INFINITE univ(:'v) ==>
  !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
    wf_graph G1 /\ wf_graph G2 /\ epi Graphs G1 G2 f ==>
    !e2. e2 IN G2.E ==> ?e1. e1 IN G1.E /\ f.fE e1 = e2
Proof
  strip_tac >> drule fagt_2_15_aux_9 >> strip_tac >>
  rw[fagt_A_12_epi_def, Graphs_def] >> CCONTR_TAC >> fs[] >>
  (* 10 *)
  qabbrev_tac `jinv = \x. @y. y IN G2.E /\ i y = x` >>
  `!y. y IN G2.E ==> jinv (i y) = y` by
    (rw[Abbr `jinv`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  qabbrev_tac `C = G2 with <| E := z INSERT IMAGE i G2.E;
         s := (\x. if x = z then G2.s e2 else G2.s (jinv x));
         t := (\x. if x = z then G2.t e2 else G2.t (jinv x)) |>` >>
  qabbrev_tac `g1 = <| fV := restrict G2.V (\x. x); fE := restrict G2.E i |>` >>
  qabbrev_tac `g2 = <| fV := restrict G2.V (\x. x);
                       fE := restrict G2.E (\x. if x = e2 then z else i x) |>` >>
  `wf_graph C` by (fs[Abbr `C`, fagt_2_1_def] >> rw[] >> fs[] >> metis_tac[]) >>
  `is_gmor G2 C g1` by
    (fs[Abbr `C`, Abbr `g1`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `is_gmor G2 C g2` by
    (fs[Abbr `C`, Abbr `g2`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `!a. a IN G1.E ==> f.fE a IN G2.E /\ f.fE a <> e2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `gmor_comp G1 g1 f = gmor_comp G1 g2 f` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `g1 = g2` by metis_tac[] >>
  `g1.fE e2 = g2.fE e2` by simp[] >>
  pop_assum mp_tac >> simp[Abbr `g1`, Abbr `g2`, restrict_def]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_13:
  INFINITE univ(:'v) ==>
  !TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\
     wf_graph G2 /\ is_typed_graph TG G2 type2 /\
     epi (GraphsTG TG) (G1, type1) (G2, type2) f ==>
     !e2. e2 IN G2.E ==> ?e1. e1 IN G1.E /\ f.fE e1 = e2
Proof
  strip_tac >> drule fagt_2_15_aux_9 >> strip_tac >>
  rw[fagt_A_12_epi_def, GraphsTG_def] >> CCONTR_TAC >> fs[fagt_2_6_mor_def] >>
  (* 10 *)
  qabbrev_tac `jinv = \x. @y. y IN G2.E /\ i y = x` >>
  `!y. y IN G2.E ==> jinv (i y) = y` by
    (rw[Abbr `jinv`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  qabbrev_tac `C = G2 with <| E := z INSERT IMAGE i G2.E;
         s := (\x. if x = z then G2.s e2 else G2.s (jinv x));
         t := (\x. if x = z then G2.t e2 else G2.t (jinv x)) |>` >>
  qabbrev_tac `tC = <| fV := type2.fV;
         fE := restrict (z INSERT IMAGE i G2.E)
                 (\x. if x = z then type2.fE e2 else type2.fE (jinv x)) |>` >>
  qabbrev_tac `g1 = <| fV := restrict G2.V (\x. x); fE := restrict G2.E i |>` >>
  qabbrev_tac `g2 = <| fV := restrict G2.V (\x. x);
                       fE := restrict G2.E (\x. if x = e2 then z else i x) |>` >>
  `wf_graph C` by (fs[Abbr `C`, fagt_2_1_def] >> rw[] >> fs[] >> metis_tac[]) >>
  `is_typed_graph TG C tC` by
    (fs[Abbr `C`, Abbr `tC`, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
        restrict_def] >> rw[] >> fs[] >> metis_tac[]) >>
  `is_gmor G2 C g1` by
    (fs[Abbr `C`, Abbr `g1`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `is_gmor G2 C g2` by
    (fs[Abbr `C`, Abbr `g2`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `(!v. v IN G2.V ==> tC.fV (g1.fV v) = type2.fV v) /\
   (!d. d IN G2.E ==> tC.fE (g1.fE d) = type2.fE d) /\
   (!v. v IN G2.V ==> tC.fV (g2.fV v) = type2.fV v) /\
   (!d. d IN G2.E ==> tC.fE (g2.fE d) = type2.fE d)` by
     (fs[Abbr `tC`, Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `!a. a IN G1.E ==> f.fE a IN G2.E /\ f.fE a <> e2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `gmor_comp G1 g1 f = gmor_comp G1 g2 f` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `g1 = g2` by
    (first_x_assum (qspecl_then [`(C, tC)`, `g1`, `g2`] mp_tac) >> simp[]) >>
  `g1.fE e2 = g2.fE e2` by simp[] >>
  fs[Abbr `g1`, Abbr `g2`, restrict_def] >> rfs[] >> metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_14:
  INFINITE univ(:'e) ==>
  !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
    wf_graph G1 /\ wf_graph G2 /\ epi Graphs G1 G2 f /\
    (!e2. e2 IN G2.E ==> ?e1. e1 IN G1.E /\ f.fE e1 = e2) ==>
    !v2. v2 IN G2.V ==> ?v1. v1 IN G1.V /\ f.fV v1 = v2
Proof
  strip_tac >> drule fagt_2_15_aux_9 >> strip_tac >>
  rw[fagt_A_12_epi_def, Graphs_def] >> CCONTR_TAC >> fs[] >>
  (* 9 *)
  `!d. d IN G2.E ==> G2.s d <> v2 /\ G2.t d <> v2` by
    (rpt gen_tac >> strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
     fs[fagt_2_4_def, fagt_2_1_def] >> metis_tac[]) >>
  qabbrev_tac `C = G2 with <| V := z INSERT IMAGE i G2.V;
         s := (\x. i (G2.s x)); t := (\x. i (G2.t x)) |>` >>
  qabbrev_tac `g1 = <| fV := restrict G2.V i; fE := restrict G2.E (\x. x) |>` >>
  qabbrev_tac `g2 = <| fV := restrict G2.V (\x. if x = v2 then z else i x);
                       fE := restrict G2.E (\x. x) |>` >>
  `wf_graph C` by (fs[Abbr `C`, fagt_2_1_def] >> rw[] >> metis_tac[]) >>
  `is_gmor G2 C g1` by
    (fs[Abbr `C`, Abbr `g1`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `is_gmor G2 C g2` by
    (fs[Abbr `C`, Abbr `g2`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `!a. a IN G1.V ==> f.fV a IN G2.V /\ f.fV a <> v2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `!a. a IN G1.E ==> f.fE a IN G2.E` by (fs[fagt_2_4_def]) >>
  `gmor_comp G1 g1 f = gmor_comp G1 g2 f` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `g1 = g2` by metis_tac[] >>
  `g1.fV v2 = g2.fV v2` by simp[] >>
  fs[Abbr `g1`, Abbr `g2`, restrict_def] >> rfs[] >> metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_15:
  INFINITE univ(:'e) ==>
  !TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\
     wf_graph G2 /\ is_typed_graph TG G2 type2 /\
     epi (GraphsTG TG) (G1, type1) (G2, type2) f /\
     (!e2. e2 IN G2.E ==> ?e1. e1 IN G1.E /\ f.fE e1 = e2) ==>
     !v2. v2 IN G2.V ==> ?v1. v1 IN G1.V /\ f.fV v1 = v2
Proof
  strip_tac >> drule fagt_2_15_aux_9 >> strip_tac >>
  rw[fagt_A_12_epi_def, GraphsTG_def] >> CCONTR_TAC >> fs[fagt_2_6_mor_def] >>
  (* 9 *)
  `!d. d IN G2.E ==> G2.s d <> v2 /\ G2.t d <> v2` by
    (rpt gen_tac >> strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
     fs[fagt_2_4_def, fagt_2_1_def] >> metis_tac[]) >>
  qabbrev_tac `jinv = \x. @y. y IN G2.V /\ i y = x` >>
  `!y. y IN G2.V ==> jinv (i y) = y` by
    (rw[Abbr `jinv`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  qabbrev_tac `C = G2 with <| V := z INSERT IMAGE i G2.V;
         s := (\x. i (G2.s x)); t := (\x. i (G2.t x)) |>` >>
  qabbrev_tac `tC = <| fV := restrict (z INSERT IMAGE i G2.V)
                 (\x. if x = z then type2.fV v2 else type2.fV (jinv x));
         fE := type2.fE |>` >>
  qabbrev_tac `g1 = <| fV := restrict G2.V i; fE := restrict G2.E (\x. x) |>` >>
  qabbrev_tac `g2 = <| fV := restrict G2.V (\x. if x = v2 then z else i x);
                       fE := restrict G2.E (\x. x) |>` >>
  `wf_graph C` by (fs[Abbr `C`, fagt_2_1_def] >> rw[] >> metis_tac[]) >>
  `is_typed_graph TG C tC` by
    (fs[Abbr `C`, Abbr `tC`, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
        restrict_def] >> rw[] >> fs[] >> metis_tac[]) >>
  `is_gmor G2 C g1` by
    (fs[Abbr `C`, Abbr `g1`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `is_gmor G2 C g2` by
    (fs[Abbr `C`, Abbr `g2`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `(!v. v IN G2.V ==> tC.fV (g1.fV v) = type2.fV v) /\
   (!d. d IN G2.E ==> tC.fE (g1.fE d) = type2.fE d) /\
   (!v. v IN G2.V ==> tC.fV (g2.fV v) = type2.fV v) /\
   (!d. d IN G2.E ==> tC.fE (g2.fE d) = type2.fE d)` by
     (fs[Abbr `tC`, Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `!a. a IN G1.V ==> f.fV a IN G2.V /\ f.fV a <> v2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `!a. a IN G1.E ==> f.fE a IN G2.E` by (fs[fagt_2_4_def]) >>
  `gmor_comp G1 g1 f = gmor_comp G1 g2 f` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `g1 = g2` by
    (first_x_assum (qspecl_then [`(C, tC)`, `g1`, `g2`] mp_tac) >> simp[]) >>
  `g1.fV v2 = g2.fV v2` by simp[] >>
  fs[Abbr `g1`, Abbr `g2`, restrict_def] >> rfs[] >> metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_16:
  !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
    wf_graph G1 /\ wf_graph G2 ==>
    (mono Graphs G1 G2 f <=> gmor_inj G1 G2 f)
Proof
  rpt strip_tac >> eq_tac >- metis_tac[fagt_2_15_aux_10] >>
  rw[fagt_A_12_def, Graphs_def] >- fs[fagt_2_4_inj_def] >>
  irule fagt_2_15_aux_4 >> metis_tac[]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_17:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
    wf_graph G1 /\ wf_graph G2 ==>
    (epi Graphs G1 G2 f <=> gmor_surj G1 G2 f)
Proof
  rpt strip_tac >> eq_tac >> strip_tac >>
  qspecl_then [`G1`, `G2`, `f`] mp_tac (UNDISCH fagt_2_15_aux_12) >>
  asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`G1`, `G2`, `f`] mp_tac (UNDISCH fagt_2_15_aux_14) >>
  asm_rewrite_tac[] >> strip_tac >>
  fs[fagt_A_12_epi_def, Graphs_def, fagt_2_4_surj_def] >>
  rpt strip_tac >>
  qspecl_then [`G1`, `G2`, `Cc`, `f`, `f'`, `g`] mp_tac fagt_2_15_aux_5 >>
  disch_then irule >> asm_rewrite_tac[fagt_2_4_surj_def]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_18:
  !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
    wf_graph G1 /\ wf_graph G2 ==>
    (iso Graphs G1 G2 f <=> gmor_iso G1 G2 f)
Proof
  rpt strip_tac >> eq_tac >> strip_tac >| [
    fs[fagt_A_9_def, Graphs_def] >>
    qspecl_then [`G1`, `G2`, `f`, `j`] mp_tac fagt_2_15_aux_7 >> asm_rewrite_tac[],
    qspecl_then [`G1`, `G2`, `f`] mp_tac fagt_2_15_aux_6 >> asm_rewrite_tac[] >>
    strip_tac >>
    `is_gmor G1 G2 f` by fs[fagt_2_4_iso_def, fagt_2_4_inj_def] >>
    asm_rewrite_tac[fagt_A_9_def] >> simp[Graphs_def] >>
    qexists_tac `j` >> asm_rewrite_tac[]]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_19:
  !TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\
     wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
     (mono (GraphsTG TG) (G1, type1) (G2, type2) f <=>
        is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_inj G1 G2 f)
Proof
  rpt strip_tac >> eq_tac >> strip_tac >| [
    `is_typed_gmor TG G1 type1 G2 type2 f` by fs[fagt_A_12_def, GraphsTG_def] >>
    asm_rewrite_tac[] >> irule fagt_2_15_aux_11 >> metis_tac[],
    simp[fagt_A_12_def, GraphsTG_def] >> rpt strip_tac >>
    irule fagt_2_15_aux_4 >> fs[fagt_2_6_mor_def] >> metis_tac[]]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_20:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\
     wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
     (epi (GraphsTG TG) (G1, type1) (G2, type2) f <=>
        is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_surj G1 G2 f)
Proof
  rpt strip_tac >> eq_tac >> strip_tac >| [
    qspecl_then [`TG`, `G1`, `G2`, `type1`, `type2`, `f`] mp_tac (UNDISCH fagt_2_15_aux_13) >>
    asm_rewrite_tac[] >> strip_tac >>
    qspecl_then [`TG`, `G1`, `G2`, `type1`, `type2`, `f`] mp_tac (UNDISCH fagt_2_15_aux_15) >>
    asm_rewrite_tac[] >> strip_tac >>
    fs[fagt_A_12_epi_def, GraphsTG_def, fagt_2_4_surj_def, fagt_2_6_mor_def],
    simp[fagt_A_12_epi_def, GraphsTG_def] >> rpt strip_tac >>
    qspecl_then [`G1`, `G2`, `FST Cc`, `f`, `f'`, `g`] mp_tac fagt_2_15_aux_5 >>
    disch_then irule >> fs[fagt_2_6_mor_def]]
QED

(* aux for 2.15 *)
Theorem fagt_2_15_aux_21:
  !TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\
     wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
     (iso (GraphsTG TG) (G1, type1) (G2, type2) f <=>
        is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_iso G1 G2 f)
Proof
  rpt strip_tac >> eq_tac >> strip_tac >| [
    fs[fagt_A_9_def, GraphsTG_def] >>
    `is_gmor G1 G2 f /\ is_gmor G2 G1 j` by fs[fagt_2_6_mor_def] >>
    qspecl_then [`G1`, `G2`, `f`, `j`] mp_tac fagt_2_15_aux_7 >> asm_rewrite_tac[],
    qspecl_then [`G1`, `G2`, `f`] mp_tac fagt_2_15_aux_6 >>
    `is_gmor G1 G2 f` by fs[fagt_2_6_mor_def] >>
    asm_rewrite_tac[] >> strip_tac >>
    qspecl_then [`TG`, `G1`, `G2`, `type1`, `type2`, `f`, `j`] mp_tac fagt_2_15_aux_8 >>
    asm_rewrite_tac[] >> strip_tac >>
    asm_rewrite_tac[fagt_A_9_def] >> simp[GraphsTG_def] >>
    qexists_tac `j` >> asm_rewrite_tac[]]
QED

(* Fact 2.15 p27 l3 | deps: Def 2.1, Def 2.4, Def 2.6, Def 2.10, Ex 2.12, Def 2.13, Rem 2.14, Fact 2.5 | proof: book *)
Theorem fagt_2_15:
  (!(A : 'a set) (B : 'a set) (f : 'a -> 'a).
     (mono Sets A B f <=> f IN Sets.hom A B /\ INJ f A B) /\
     (iso Sets A B f <=> f IN Sets.hom A B /\ BIJ f A B)) /\
  ((?x y : 'a. x <> y) ==>
   !(A : 'a set) (B : 'a set) (f : 'a -> 'a).
     epi Sets A B f <=> f IN Sets.hom A B /\ SURJ f A B) /\
  (!(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ wf_graph G2 ==>
     ((mono Graphs G1 G2 f <=> gmor_inj G1 G2 f) /\
      (iso Graphs G1 G2 f <=> gmor_iso G1 G2 f))) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph) (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ wf_graph G2 ==>
     (epi Graphs G1 G2 f <=> gmor_surj G1 G2 f)) /\
  (!TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\
     wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
     ((mono (GraphsTG TG) (G1, type1) (G2, type2) f <=>
         is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_inj G1 G2 f) /\
      (iso (GraphsTG TG) (G1, type1) (G2, type2) f <=>
         is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_iso G1 G2 f))) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !TG (G1 : ('v, 'e) graph) (G2 : ('v, 'e) graph)
     (type1 : ('v, 'vt, 'e, 'et) gmor) (type2 : ('v, 'vt, 'e, 'et) gmor)
     (f : ('v, 'v, 'e, 'e) gmor).
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\
     wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
     (epi (GraphsTG TG) (G1, type1) (G2, type2) f <=>
        is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_surj G1 G2 f))
Proof
  rpt conj_tac >> rpt strip_tac >>
  metis_tac[fagt_2_15_aux_1, fagt_2_15_aux_2, fagt_2_15_aux_3,
            fagt_2_15_aux_16, fagt_2_15_aux_17, fagt_2_15_aux_18,
            fagt_2_15_aux_19, fagt_2_15_aux_20, fagt_2_15_aux_21]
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
            C.comp B D X x g' = h /\
            C.comp Cc D X x f' = k)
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

(* aux for 2.20 *)
Theorem fagt_2_20_aux_1:
  !(C : ('o, 'm) cat) A B Cc D f g f' g' X x y.
    is_category C /\
    is_pushout C (A, B, Cc, D) (f, g) (f', g') /\
    X IN C.obj /\ x IN C.hom D X /\ y IN C.hom D X /\
    C.comp B D X x g' = C.comp B D X y g' /\
    C.comp Cc D X x f' = C.comp Cc D X y f' ==>
    x = y
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.comp A Cc X (C.comp Cc D X x f') g = C.comp A B X (C.comp B D X x g') f` by
    (`C.comp A Cc X (C.comp Cc D X x f') g = C.comp A D X x (C.comp A Cc D f' g)` by
       (first_x_assum (qspecl_then [`A`, `Cc`, `D`, `X`, `g`, `f'`, `x`] mp_tac) >> simp[]) >>
     `C.comp A B X (C.comp B D X x g') f = C.comp A D X x (C.comp A B D g' f)` by
       (first_x_assum (qspecl_then [`A`, `B`, `D`, `X`, `f`, `g'`, `x`] mp_tac) >> simp[]) >>
     asm_rewrite_tac[]) >>
  `C.comp B D X x g' IN C.hom B X /\ C.comp Cc D X x f' IN C.hom Cc X` by metis_tac[] >>
  qpat_x_assum `!X h k. _ ==> ?!x. _`
    (qspecl_then [`X`, `C.comp B D X x g'`, `C.comp Cc D X x f'`] mp_tac) >>
  asm_rewrite_tac[EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 2.20 *)
Theorem fagt_2_20_aux_2:
  !(C : ('o, 'm) cat) A B Cc D f g f' g' X h k.
    is_pushout C (A, B, Cc, D) (f, g) (f', g') /\
    X IN C.obj /\ h IN C.hom B X /\ k IN C.hom Cc X /\
    C.comp A Cc X k g = C.comp A B X h f ==>
    ?x. x IN C.hom D X /\ C.comp B D X x g' = h /\ C.comp Cc D X x f' = k
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_x_assum (qspecl_then [`X`, `h`, `k`] mp_tac) >>
  asm_rewrite_tac[EXISTS_UNIQUE_THM] >> strip_tac >> asm_rewrite_tac[] >>
  qpat_x_assum `?!x. _` (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  qexists_tac `x` >> asm_rewrite_tac[]
QED

(* aux for 2.20 *)
Theorem fagt_2_20_aux_3:
  !(C : ('o, 'm) cat) A B Cc D D'' f g f' g' f'' g''.
    is_category C /\
    is_pushout C (A, B, Cc, D) (f, g) (f', g') /\
    is_pushout C (A, B, Cc, D'') (f, g) (f'', g'') ==>
    ?d. iso C D D'' d /\
        C.comp Cc D D'' d f' = f'' /\
        C.comp B D D'' d g' = g''
Proof
  rpt strip_tac >>
  `D'' IN C.obj /\ g'' IN C.hom B D'' /\ f'' IN C.hom Cc D'' /\
   C.comp A Cc D'' f'' g = C.comp A B D'' g'' f /\
   D IN C.obj /\ g' IN C.hom B D /\ f' IN C.hom Cc D /\
   C.comp A Cc D f' g = C.comp A B D g' f /\
   A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ f IN C.hom A B /\ g IN C.hom A Cc` by
    fs[fagt_2_16_def] >>
  qspecl_then [`C`, `A`, `B`, `Cc`, `D`, `f`, `g`, `f'`, `g'`, `D''`, `g''`, `f''`]
    mp_tac fagt_2_20_aux_2 >>
  asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`C`, `A`, `B`, `Cc`, `D''`, `f`, `g`, `f''`, `g''`, `D`, `g'`, `f'`]
    mp_tac fagt_2_20_aux_2 >>
  asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.comp D D'' D x' x IN C.hom D D /\ C.comp D'' D D'' x x' IN C.hom D'' D''` by
    metis_tac[] >>
  `C.comp B D D (C.comp D D'' D x' x) g' = g' /\
   C.comp Cc D D (C.comp D D'' D x' x) f' = f'` by
    (conj_tac >| [
       qpat_x_assum `!A B Cc D f g h. _ ==> C.comp A B D (C.comp B Cc D h g) f = _`
         (qspecl_then [`B`, `D`, `D''`, `D`, `g'`, `x`, `x'`] mp_tac),
       qpat_x_assum `!A B Cc D f g h. _ ==> C.comp A B D (C.comp B Cc D h g) f = _`
         (qspecl_then [`Cc`, `D`, `D''`, `D`, `f'`, `x`, `x'`] mp_tac)] >>
     asm_rewrite_tac[]) >>
  `C.comp B D'' D'' (C.comp D'' D D'' x x') g'' = g'' /\
   C.comp Cc D'' D'' (C.comp D'' D D'' x x') f'' = f''` by
    (conj_tac >| [
       qpat_x_assum `!A B Cc D f g h. _ ==> C.comp A B D (C.comp B Cc D h g) f = _`
         (qspecl_then [`B`, `D''`, `D`, `D''`, `g''`, `x'`, `x`] mp_tac),
       qpat_x_assum `!A B Cc D f g h. _ ==> C.comp A B D (C.comp B Cc D h g) f = _`
         (qspecl_then [`Cc`, `D''`, `D`, `D''`, `f''`, `x'`, `x`] mp_tac)] >>
     asm_rewrite_tac[]) >>
  `C.comp D D'' D x' x = C.id D` by
    (qspecl_then [`C`, `A`, `B`, `Cc`, `D`, `f`, `g`, `f'`, `g'`, `D`,
                  `C.comp D D'' D x' x`, `C.id D`] mp_tac fagt_2_20_aux_1 >>
     disch_then irule >> metis_tac[]) >>
  `C.comp D'' D D'' x x' = C.id D''` by
    (qspecl_then [`C`, `A`, `B`, `Cc`, `D''`, `f`, `g`, `f''`, `g''`, `D''`,
                  `C.comp D'' D D'' x x'`, `C.id D''`] mp_tac fagt_2_20_aux_1 >>
     disch_then irule >> metis_tac[]) >>
  qexists_tac `x` >> asm_rewrite_tac[fagt_A_9_def] >>
  qexists_tac `x'` >> asm_rewrite_tac[]
QED

(* aux for 2.20 *)
Theorem fagt_2_20_aux_4:
  !(C : ('o, 'm) cat) A B Cc D E F f g f' g' e e' e''.
    is_category C /\
    is_pushout C (A, B, Cc, D) (f, g) (f', g') /\
    is_pushout C (B, E, D, F) (e, g') (e', e'') ==>
    is_pushout C (A, E, Cc, F)
      (C.comp A B E e f, g)
      (C.comp Cc D F e' f', e'')
Proof
  rpt strip_tac >>
  qpat_assum `is_pushout C (A,B,Cc,D) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_assum `is_pushout C (B,E,D,_) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rewrite_tac[fagt_2_16_def] >>
  `C.comp A B E e f IN C.hom A E` by metis_tac[] >>
  `C.comp Cc D F' e' f' IN C.hom Cc F'` by metis_tac[] >>
  let
    fun AS l = qpat_assum `!A B Cc D f g h. _ ==> C.comp A B D (C.comp B Cc D h g) f = _`
                 (qspecl_then l mp_tac) >> impl_tac >- asm_rewrite_tac[] >> strip_tac
  in
  AS [`A`, `Cc`, `D`, `F'`, `g`, `f'`, `e'`] >>
  AS [`A`, `B`, `D`, `F'`, `f`, `g'`, `e'`] >>
  AS [`A`, `B`, `E`, `F'`, `f`, `e`, `e''`] >>
  `C.comp A Cc F' (C.comp Cc D F' e' f') g = C.comp A E F' e'' (C.comp A B E e f)` by
     metis_tac[] >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  (* mediating map: first through (1), then through (2) *)
  `C.comp B E X h e IN C.hom B X` by metis_tac[] >>
  AS [`A`, `B`, `E`, `X`, `f`, `e`, `h`] >>
  `?y. y IN C.hom D X /\ C.comp B D X y g' = C.comp B E X h e /\
       C.comp Cc D X y f' = k` by
     (qspecl_then [`C`, `A`, `B`, `Cc`, `D`, `f`, `g`, `f'`, `g'`, `X`,
                   `C.comp B E X h e`, `k`] mp_tac fagt_2_20_aux_2 >>
      impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
      rewrite_tac[]) >>
  `?x. x IN C.hom F' X /\ C.comp E F' X x e'' = h /\ C.comp D F' X x e' = y` by
     (qspecl_then [`C`, `B`, `E`, `D`, `F'`, `e`, `g'`, `e'`, `e''`, `X`, `h`, `y`]
        mp_tac fagt_2_20_aux_2 >> impl_tac >- asm_rewrite_tac[] >>
      rewrite_tac[]) >>
  AS [`Cc`, `D`, `F'`, `X`, `f'`, `e'`, `x`] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `x` >> metis_tac[]) >>
  `!z. z IN C.hom F' X /\ C.comp E F' X z e'' = h /\
       C.comp Cc F' X z (C.comp Cc D F' e' f') = k ==> z = x`
    suffices_by metis_tac[] >>
  rpt strip_tac >>
  (* uniqueness: z agrees with x after e'', and z e' = y by (1) *)
  AS [`Cc`, `D`, `F'`, `X`, `f'`, `e'`, `z`] >>
  AS [`B`, `D`, `F'`, `X`, `g'`, `e'`, `z`] >>
  AS [`B`, `E`, `F'`, `X`, `e`, `e''`, `z`] >>
  `C.comp D F' X z e' IN C.hom D X` by metis_tac[] >>
  `C.comp D F' X z e' = y` by
     (qspecl_then [`C`, `A`, `B`, `Cc`, `D`, `f`, `g`, `f'`, `g'`, `X`,
                   `C.comp D F' X z e'`, `y`] mp_tac fagt_2_20_aux_1 >>
      impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
      rewrite_tac[]) >>
  qspecl_then [`C`, `B`, `E`, `D`, `F'`, `e`, `g'`, `e'`, `e''`, `X`, `z`, `x`]
    mp_tac fagt_2_20_aux_1 >> impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  rewrite_tac[]
  end
QED

(* aux for 2.20 *)
Theorem fagt_2_20_aux_5:
  !(C : ('o, 'm) cat) A B Cc D E F f g f' g' e e' e''.
    is_category C /\
    e IN C.hom B E /\ e' IN C.hom D F /\ e'' IN C.hom E F /\
    C.comp B E F e'' e = C.comp B D F e' g' /\
    is_pushout C (A, B, Cc, D) (f, g) (f', g') /\
    is_pushout C (A, E, Cc, F)
      (C.comp A B E e f, g)
      (C.comp Cc D F e' f', e'') ==>
    is_pushout C (B, E, D, F) (e, g') (e', e'')
Proof
  rpt strip_tac >>
  qpat_assum `is_pushout C (A,B,Cc,D) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_assum `is_pushout C (A,E,Cc,_) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rewrite_tac[fagt_2_16_def] >> asm_rewrite_tac[] >> rpt strip_tac >>
  let
    fun AS l = qpat_assum `!A B Cc D f g h. _ ==> C.comp A B D (C.comp B Cc D h g) f = _`
                 (qspecl_then l mp_tac) >> impl_tac >- asm_rewrite_tac[] >> strip_tac
  in
  (* mediating map from the outer pushout, applied to (h, k f') *)
  `C.comp Cc D X k f' IN C.hom Cc X` by metis_tac[] >>
  AS [`A`, `Cc`, `D`, `X`, `g`, `f'`, `k`] >>
  AS [`A`, `B`, `D`, `X`, `f`, `g'`, `k`] >>
  AS [`A`, `B`, `E`, `X`, `f`, `e`, `h`] >>
  `C.comp A Cc X (C.comp Cc D X k f') g = C.comp A E X h (C.comp A B E e f)` by
     metis_tac[] >>
  `?x. x IN C.hom F' X /\ C.comp E F' X x e'' = h /\
       C.comp Cc F' X x (C.comp Cc D F' e' f') = C.comp Cc D X k f'` by
     (qspecl_then [`C`, `A`, `E`, `Cc`, `F'`, `C.comp A B E e f`, `g`,
                   `C.comp Cc D F' e' f'`, `e''`, `X`, `h`, `C.comp Cc D X k f'`]
        mp_tac fagt_2_20_aux_2 >> impl_tac >- asm_rewrite_tac[] >>
      rewrite_tac[]) >>
  AS [`Cc`, `D`, `F'`, `X`, `f'`, `e'`, `x`] >>
  AS [`B`, `D`, `F'`, `X`, `g'`, `e'`, `x`] >>
  AS [`B`, `E`, `F'`, `X`, `e`, `e''`, `x`] >>
  (* x e' = k by uniqueness in (1) *)
  `C.comp D F' X x e' IN C.hom D X` by metis_tac[] >>
  `C.comp D F' X x e' = k` by
     (qspecl_then [`C`, `A`, `B`, `Cc`, `D`, `f`, `g`, `f'`, `g'`, `X`,
                   `C.comp D F' X x e'`, `k`] mp_tac fagt_2_20_aux_1 >>
      impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
      rewrite_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `x` >> asm_rewrite_tac[]) >>
  `!z. z IN C.hom F' X /\ C.comp E F' X z e'' = h /\
       C.comp D F' X z e' = k ==> z = x`
    suffices_by metis_tac[] >>
  rpt strip_tac >>
  (* uniqueness by the outer pushout *)
  AS [`Cc`, `D`, `F'`, `X`, `f'`, `e'`, `z`] >>
  qspecl_then [`C`, `A`, `E`, `Cc`, `F'`, `C.comp A B E e f`, `g`,
               `C.comp Cc D F' e' f'`, `e''`, `X`, `z`, `x`]
    mp_tac fagt_2_20_aux_1 >>
  impl_tac >- (asm_rewrite_tac[fagt_2_16_def] >> metis_tac[]) >>
  rewrite_tac[]
  end
QED

(* Fact 2.20 p31 l32 | deps: Def 2.10, Def 2.13, Def 2.16, Rem A.18 | proof: book *)
Theorem fagt_2_20:
  (!(C : ('o, 'm) cat) A B Cc D D'' f g f' g' f'' g''.
    is_category C /\
    is_pushout C (A, B, Cc, D) (f, g) (f', g') /\
    is_pushout C (A, B, Cc, D'') (f, g) (f'', g'') ==>
    (?d. iso C D D'' d /\
         C.comp Cc D D'' d f' = f'' /\
         C.comp B D D'' d g' = g'')) /\
  (!(C : ('o, 'm) cat) A B Cc D E F f g f' g' e e' e''.
    is_category C /\
    is_pushout C (A, B, Cc, D) (f, g) (f', g') /\
    is_pushout C (B, E, D, F) (e, g') (e', e'') ==>
    is_pushout C (A, E, Cc, F)
      (C.comp A B E e f, g)
      (C.comp Cc D F e' f', e'')) /\
  (!(C : ('o, 'm) cat) A B Cc D E F f g f' g' e e' e''.
    is_category C /\
    e IN C.hom B E /\ e' IN C.hom D F /\ e'' IN C.hom E F /\
    C.comp B E F e'' e = C.comp B D F e' g' /\
    is_pushout C (A, B, Cc, D) (f, g) (f', g') /\
    is_pushout C (A, E, Cc, F)
      (C.comp A B E e f, g)
      (C.comp Cc D F e' f', e'') ==>
    is_pushout C (B, E, D, F) (e, g') (e', e''))
Proof
  metis_tac[fagt_2_20_aux_3, fagt_2_20_aux_4, fagt_2_20_aux_5]
QED
