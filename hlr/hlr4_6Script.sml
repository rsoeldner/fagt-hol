Theory hlr4_6

Ancestors pred_set list

Datatype:
  hgraph = <| V : 'v set ;
              E : 'e set ;
              s : 'e -> 'v list ;
              t : 'e -> 'v list |>
End

Datatype:
  hmor = <| fV : 'v1 -> 'v2 ; fE : 'e1 -> 'e2 |>
End

(* Def 4.17-u1 p90 l19 | deps: Fact 4.17 | proof: book *)
Definition fagt_4_17_u1_def:
  wf_hgraph (G : ('v, 'e) hgraph) <=>
    (!e. e IN G.E ==> set (G.s e) SUBSET G.V) /\
    (!e. e IN G.E ==> set (G.t e) SUBSET G.V)
End

Definition fagt_4_17_u1_hmor_def:
  is_hmor (G1 : ('v1, 'e1) hgraph) (G2 : ('v2, 'e2) hgraph)
          (f : ('v1, 'v2, 'e1, 'e2) hmor) <=>
    (!v. v IN G1.V ==> f.fV v IN G2.V) /\
    (!e. e IN G1.E ==> f.fE e IN G2.E) /\
    (!v. v NOTIN G1.V ==> f.fV v = ARB) /\
    (!e. e NOTIN G1.E ==> f.fE e = ARB) /\
    (!e. e IN G1.E ==> MAP f.fV (G1.s e) = G2.s (f.fE e)) /\
    (!e. e IN G1.E ==> MAP f.fV (G1.t e) = G2.t (f.fE e))
End

Definition fagt_4_17_u1_inj_def:
  inj_hmor (G1 : ('v1, 'e1) hgraph) (G2 : ('v2, 'e2) hgraph)
           (f : ('v1, 'v2, 'e1, 'e2) hmor) <=>
    is_hmor G1 G2 f /\
    (!v1 v2. v1 IN G1.V /\ v2 IN G1.V /\ f.fV v1 = f.fV v2 ==> v1 = v2) /\
    (!e1 e2. e1 IN G1.E /\ e2 IN G1.E /\ f.fE e1 = f.fE e2 ==> e1 = e2)
End
