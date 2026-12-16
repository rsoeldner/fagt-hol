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
