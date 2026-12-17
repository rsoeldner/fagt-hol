Theory graph2_1

Ancestors pred_set

Datatype:
  graph = <| V : 'v set ;
             E : 'e set ;
             s : 'e -> 'v ;
             t : 'e -> 'v |>
End

(* Def 2.1 p21 l24 | deps: - | proof: book *)
Definition fagt_2_1_def:
  wf_graph (G : ('v, 'e) graph) <=>
    (!e. e IN G.E ==> G.s e IN G.V) /\
    (!e. e IN G.E ==> G.t e IN G.V)
End

(* Claim 2.2-c1 p21 l31 | deps: Def 2.1 | proof: book *)
Theorem fagt_2_2_c1:
  (!(G : ('v, 'e) graph).
     wf_graph G ==>
     ((!e e'. e IN G.E /\ e' IN G.E /\
              (G.s e, G.t e) = (G.s e', G.t e') ==> e = e') <=>
      (!e e'. e IN G.E /\ e' IN G.E /\ e <> e' ==>
              ~(G.s e = G.s e' /\ G.t e = G.t e')))) /\
  (!(V : 'v set) (R : ('v # 'v) set).
     (!p. p IN R ==> FST p IN V /\ SND p IN V) ==>
     wf_graph <| V := V ; E := R ; s := FST ; t := SND |> /\
     (!e e'. e IN R /\ e' IN R /\ e <> e' ==>
             ~(FST e = FST e' /\ SND e = SND e'))) /\
  (!(G : ('v, 'e) graph).
     wf_graph G /\
     (!e e'. e IN G.E /\ e' IN G.E /\ e <> e' ==>
             ~(G.s e = G.s e' /\ G.t e = G.t e')) ==>
     ?H b.
       H = <| V := G.V ;
               E := IMAGE (\e. (G.s e, G.t e)) G.E ;
               s := FST ; t := SND |> /\
       wf_graph H /\
       (!e e'. e IN H.E /\ e' IN H.E /\ e <> e' ==>
               ~(H.s e = H.s e' /\ H.t e = H.t e')) /\
       (!e. e IN G.E ==> b e IN H.E) /\
       (!e. e IN G.E ==> b e = (G.s e, G.t e)) /\
       (!e e'. e IN G.E /\ e' IN G.E /\ b e = b e' ==> e = e') /\
       (!p. p IN H.E ==> ?e. e IN G.E /\ b e = p))
Proof
rw[] >> rw[fagt_2_1_def] >> rw[] >> fs[pairTheory.PAIR_FST_SND_EQ] >> fs[] >> TRY (qexists_tac `\e. (G.s e, G.t e)`) >> fs[] >> fs[fagt_2_1_def, pairTheory.PAIR_FST_SND_EQ] >> rw[] >> fs[] >> TRY (qexists_tac `e`) >> rw[] >> metis_tac[]
QED

Datatype:
  gmor = <| fV : 'v1 -> 'v2 ; fE : 'e1 -> 'e2 |>
End

(* aux for 2.4 *)
Definition restrict_def:
  restrict S f = (\x. if x IN S then f x else ARB)
End

(* Def 2.4 p22 l19 | deps: Def 2.1 | proof: book *)
Definition fagt_2_4_def:
  is_gmor (G1 : ('v1, 'e1) graph) (G2 : ('v2, 'e2) graph)
          (f : ('v1, 'v2, 'e1, 'e2) gmor) <=>
    (!v. v IN G1.V ==> f.fV v IN G2.V) /\
    (!e. e IN G1.E ==> f.fE e IN G2.E) /\
    (!v. v NOTIN G1.V ==> f.fV v = ARB) /\
    (!e. e NOTIN G1.E ==> f.fE e = ARB) /\
    (!e. e IN G1.E ==> f.fV (G1.s e) = G2.s (f.fE e)) /\
    (!e. e IN G1.E ==> f.fV (G1.t e) = G2.t (f.fE e))
End

(* Def 2.6 p22 l50 | deps: Def 2.1, Def 2.4 | proof: book *)
Definition fagt_2_6_def:
  is_typed_graph TG G type <=> is_gmor G TG type
End

Definition fagt_2_6_mor_def:
  is_typed_gmor TG G1 type1 G2 type2 f <=>
    is_typed_graph TG G1 type1 /\
    is_typed_graph TG G2 type2 /\
    is_gmor G1 G2 f /\
    (!v. v IN G1.V ==> type2.fV (f.fV v) = type1.fV v) /\
    (!e. e IN G1.E ==> type2.fE (f.fE e) = type1.fE e)
End

Datatype:
  lgraph = <| base : ('v, 'e) graph ;
              lV : 'v -> 'lv ;
              lE : 'e -> 'le |>
End

(* Def 2.8 p23 l49 | deps: Def 2.1, Def 2.4 | proof: book *)
Definition fagt_2_8_def:
  is_labeled_graph LV LE LG <=>
    wf_graph LG.base /\
    (!v. v IN LG.base.V ==> LG.lV v IN LV) /\
    (!v. v NOTIN LG.base.V ==> LG.lV v = ARB) /\
    (!e. e IN LG.base.E ==> LG.lE e IN LE) /\
    (!e. e NOTIN LG.base.E ==> LG.lE e = ARB)
End

Definition fagt_2_8_mor_def:
  is_labeled_gmor LV LE G1 G2 f <=>
    is_labeled_graph LV LE G1 /\
    is_labeled_graph LV LE G2 /\
    is_gmor G1.base G2.base f /\
    (!v. v IN G1.base.V ==> G2.lV (f.fV v) = G1.lV v) /\
    (!e. e IN G1.base.E ==> G2.lE (f.fE e) = G1.lE e)
End

Definition fagt_2_4_inj_def:
  gmor_inj (G1 : ('v1, 'e1) graph) (G2 : ('v2, 'e2) graph)
           (f : ('v1, 'v2, 'e1, 'e2) gmor) <=>
    is_gmor G1 G2 f /\
    (!v1 v2. v1 IN G1.V /\ v2 IN G1.V /\ f.fV v1 = f.fV v2 ==> v1 = v2) /\
    (!e1 e2. e1 IN G1.E /\ e2 IN G1.E /\ f.fE e1 = f.fE e2 ==> e1 = e2)
End

Definition fagt_2_4_surj_def:
  gmor_surj (G1 : ('v1, 'e1) graph) (G2 : ('v2, 'e2) graph)
            (f : ('v1, 'v2, 'e1, 'e2) gmor) <=>
    is_gmor G1 G2 f /\
    (!v2. v2 IN G2.V ==> ?v1. v1 IN G1.V /\ f.fV v1 = v2) /\
    (!e2. e2 IN G2.E ==> ?e1. e1 IN G1.E /\ f.fE e1 = e2)
End

Definition fagt_2_4_iso_def:
  gmor_iso (G1 : ('v1, 'e1) graph) (G2 : ('v2, 'e2) graph)
           (f : ('v1, 'v2, 'e1, 'e2) gmor) <=>
    gmor_inj G1 G2 f /\ gmor_surj G1 G2 f
End

(* Fact 2.5 p22 l34 | deps: Def 2.1, Def 2.4 | proof: book *)
Theorem fagt_2_5:
  !(G1 : ('v1, 'e1) graph) (G2 : ('v2, 'e2) graph) (G3 : ('v3, 'e3) graph)
   (f : ('v1, 'v2, 'e1, 'e2) gmor) (g : ('v2, 'v3, 'e2, 'e3) gmor).
    wf_graph G1 /\ wf_graph G2 /\ wf_graph G3 /\
    is_gmor G1 G2 f /\ is_gmor G2 G3 g ==>
    is_gmor G1 G3
      <| fV := restrict G1.V (\v. g.fV (f.fV v)) ;
         fE := restrict G1.E (\e. g.fE (f.fE e)) |>
Proof
rw[fagt_2_4_def, fagt_2_1_def, restrict_def]
QED

(* Claim 2.7-c1 p23 l17 | deps: Def 2.1, Def 2.4, Def 2.6 | proof: book *)
Theorem fagt_2_7_c1:
  !(s : 'vt) (t : 'vt) (e : 'et)
   (G : ('v, 'e) graph) (type : ('v, 'et, 'e, 'vt) gmor).
    wf_graph G /\ s <> t /\
    is_typed_graph
      <| V := {s; t} ; E := {e} ; s := (\x. s) ; t := (\x. t) |>
      G type ==>
    (!x. x IN G.E ==> type.fV (G.s x) = s /\ type.fV (G.t x) = t) /\
    (!v. v IN G.V ==>
       ~(?x y. x IN G.E /\ y IN G.E /\ G.s x = v /\ G.t y = v)) /\
    (!x. x IN G.E ==> G.s x <> G.t x)
Proof
rw[fagt_2_6_def, fagt_2_4_def, fagt_2_1_def] >> metis_tac[]
QED

(* aux for 2.9-u1 *)
Definition fagt_2_9_u1_tg_def:
  tg_of_labels (LV : 'lv set) (LE : 'le set) =
    <| V := LV ;
       E := LV CROSS (LE CROSS LV) ;
       s := FST ;
       t := (\p. SND (SND p)) |>
End

(* Constr 2.9-u1 p24 l25 | deps: Def 2.1, Def 2.4, Def 2.6, Def 2.8, Fact 2.9 | proof: book *)
Definition fagt_2_9_u1_def:
  label_to_typed LG =
    (LG.base,
     <| fV := LG.lV ;
        fE := restrict LG.base.E (\e. (LG.lV (LG.base.s e),
                                      (LG.lE e,
                                       LG.lV (LG.base.t e)))) |>)
End

Definition fagt_2_9_u1_t2l_def:
  typed_to_label G type =
    <| base := G ;
       lV := type.fV ;
       lE := restrict G.E (\e. FST (SND (type.fE e))) |>
End

(* Fact 2.9 p24 l15 | deps: Def 2.1, Def 2.4, Def 2.6, Def 2.8, Constr 2.9-u1 | proof: book *)
Theorem fagt_2_9:
  (!(LV : 'lv set) (LE : 'le set) LG.
     is_labeled_graph LV LE LG ==>
     is_typed_graph (tg_of_labels LV LE) LG.base (SND (label_to_typed LG)) /\
     typed_to_label LG.base (SND (label_to_typed LG)) = LG) /\
  (!(LV : 'lv set) (LE : 'le set) G type.
     wf_graph G /\ is_typed_graph (tg_of_labels LV LE) G type ==>
     is_labeled_graph LV LE (typed_to_label G type) /\
     label_to_typed (typed_to_label G type) = (G, type)) /\
  (!(LV : 'lv set) (LE : 'le set) LG1 LG2 f.
     is_labeled_graph LV LE LG1 /\ is_labeled_graph LV LE LG2 ==>
     (is_labeled_gmor LV LE LG1 LG2 f <=>
      is_typed_gmor (tg_of_labels LV LE)
        (FST (label_to_typed LG1)) (SND (label_to_typed LG1))
        (FST (label_to_typed LG2)) (SND (label_to_typed LG2)) f)) /\
  (!(LV : 'lv set) (LE : 'le set) G1 type1 G2 type2 f.
     wf_graph G1 /\ is_typed_graph (tg_of_labels LV LE) G1 type1 /\
     wf_graph G2 /\ is_typed_graph (tg_of_labels LV LE) G2 type2 ==>
     (is_typed_gmor (tg_of_labels LV LE) G1 type1 G2 type2 f <=>
      is_labeled_gmor LV LE (typed_to_label G1 type1)
                          (typed_to_label G2 type2) f))
Proof
rw[fagt_2_9_u1_def, fagt_2_9_u1_tg_def, fagt_2_9_u1_t2l_def, fagt_2_8_def, fagt_2_8_mor_def, fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
rw[DB.fetch "graph2_1" "lgraph_component_equality", DB.fetch "graph2_1" "gmor_component_equality", FUN_EQ_THM] >>
rw[] >>
rw[EQ_IMP_THM] >>
rw[] >>
TRY (metis_tac[]) >>
((qpat_x_assum ‘∀e. e ∈ LG1.base.E ⇒ (if f.fE e ∈ LG2.base.E then (LG2.lV (LG2.base.s (f.fE e)),LG2.lE (f.fE e),LG2.lV (LG2.base.t (f.fE e))) else ARB) = (LG1.lV (LG1.base.s e),LG1.lE e,LG1.lV (LG1.base.t e))’ (fn th => qspecl_then [‘e’] mp_tac th) >> rw[]) ORELSE ALL_TAC) >>
metis_tac[pairTheory.PAIR_FST_SND_EQ, pairTheory.FST, pairTheory.SND]
QED
