Theory graph3_36u1

Ancestors graph2_1 graph2_2 graph3_1 graph3_2

Datatype:
  g336_item = G336Node 'vt | G336Edge 'et
End

(* aux for 3.36-u1: a graph is finite *)
Definition g336_fin_graph_def:
  g336_fin_graph (G : ('v,'e) graph) <=> FINITE G.V /\ FINITE G.E
End

(* aux for 3.36-u1: the production deletes an item of type t *)
Definition g336_deletes_def:
  g336_deletes ((L,tL),(K,tK),(R,tR),l,r) t <=>
    (?v. v IN L.V /\ G336Node (tL.fV v) = t /\ v NOTIN IMAGE l.fV K.V) \/
    (?e. e IN L.E /\ G336Edge (tL.fE e) = t /\ e NOTIN IMAGE l.fE K.E)
End

(* aux for 3.36-u1: the production creates an item of type t *)
Definition g336_creates_def:
  g336_creates ((L,tL),(K,tK),(R,tR),l,r) t <=>
    (?v. v IN R.V /\ G336Node (tR.fV v) = t /\ v NOTIN IMAGE r.fV K.V) \/
    (?e. e IN R.E /\ G336Edge (tR.fE e) = t /\ e NOTIN IMAGE r.fE K.E)
End

(* aux for 3.36-u1: the type of an item of L is t *)
Definition g336_item_of_def:
  g336_item_of (L : ('v,'e) graph) tL t <=>
    (?v. v IN L.V /\ G336Node (tL.fV v) = t) \/
    (?e. e IN L.E /\ G336Edge (tL.fE e) = t)
End

(* aux for 3.36-u1: the deletion layer conditions for p *)
Definition g336_del_conds_def:
  g336_del_conds TG pl k0 cl dl p <=>
    (?t. g336_deletes p t) /\
    (!t. cl t <= dl t /\ dl t <= k0) /\
    (!t. g336_deletes p t ==> dl t <= pl p) /\
    (!t. g336_creates p t ==> cl t > pl p)
End

(* aux for 3.36-u1: the nondeletion layer conditions for p with NACs NS *)
Definition g336_nondel_conds_def:
  g336_nondel_conds TG pl NS cl ((L,tL),(K,tK),(R,tR),l,r) <=>
    (!t. ~g336_deletes ((L,tL),(K,tK),(R,tR),l,r) t) /\
    (?N tN n n'. (N,tN,n) IN NS /\
       is_typed_gmor TG N tN R tR n' /\ gmor_inj N R n' /\
       (!v. v IN K.V ==> n'.fV (n.fV (l.fV v)) = r.fV v) /\
       (!e. e IN K.E ==> n'.fE (n.fE (l.fE e)) = r.fE e)) /\
    (!t. g336_item_of L tL t ==>
         cl t <= pl ((L,tL),(K,tK),(R,tR),l,r)) /\
    (!t. g336_creates ((L,tL),(K,tK),(R,tR),l,r) t ==>
         cl t > pl ((L,tL),(K,tK),(R,tR),l,r))
End

(* Def 3.36-u1 p63 l5 | deps: Def 3.4, Def 3.47, Def 12.15, Thm 12.26 | proof: book *)
Definition fagt_3_36_u1_def:
  fagt_3_36_u1 (TG,P,S,tS) pl k0 NACp cl dl del <=>
    is_typed_graph_grammar (TG,P,S,tS) /\
    g336_fin_graph TG /\ g336_fin_graph S /\ FINITE P /\
    (!L tL K tK R tR l r.
       ((L,tL),(K,tK),(R,tR),l,r) IN P ==>
       g336_fin_graph L /\ g336_fin_graph K /\ g336_fin_graph R /\
       pl ((L,tL),(K,tK),(R,tR),l,r) <= k0 /\
       (!N tN n. (N,tN,n) IN NACp ((L,tL),(K,tK),(R,tR),l,r) ==>
          wf_graph N /\ is_typed_graph TG N tN /\
          is_typed_gmor TG L tL N tN n) /\
       if del (pl ((L,tL),(K,tK),(R,tR),l,r))
       then g336_del_conds TG pl k0 cl dl ((L,tL),(K,tK),(R,tR),l,r)
       else g336_nondel_conds TG pl (NACp ((L,tL),(K,tK),(R,tR),l,r)) cl
              ((L,tL),(K,tK),(R,tR),l,r))
End
