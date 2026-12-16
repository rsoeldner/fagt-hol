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
