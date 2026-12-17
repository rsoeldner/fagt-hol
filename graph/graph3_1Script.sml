Theory graph3_1

Ancestors graph2_1

(* Def 3.1 p37 l29 | deps: Def 2.1, Def 2.4, Def 2.6 | proof: book *)
Definition fagt_3_1_def:
  is_prod (L : ('v,'e) graph) (K : ('v,'e) graph) (R : ('v,'e) graph)
          (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor) <=>
    wf_graph L /\ wf_graph K /\ wf_graph R /\
    gmor_inj K L l /\ gmor_inj K R r
End

(* aux for 3.1 *)
Definition is_tprod_def:
  is_tprod TG
    (L : ('v,'e) graph) (tL : ('v,'vt,'e,'et) gmor)
    (K : ('v,'e) graph) (tK : ('v,'vt,'e,'et) gmor)
    (R : ('v,'e) graph) (tR : ('v,'vt,'e,'et) gmor)
    (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor) <=>
    wf_graph L /\ wf_graph K /\ wf_graph R /\
    is_typed_graph TG L tL /\ is_typed_graph TG K tK /\
    is_typed_graph TG R tR /\
    is_typed_gmor TG K tK L tL l /\
    is_typed_gmor TG K tK R tR r /\
    gmor_inj K L l /\ gmor_inj K R r
End

(* aux for 3.1 *)
Definition prod_inv_def:
  prod_inv (L, K, R, l, r) = (R, K, L, r, l)
End

Definition tprod_inv_def:
  tprod_inv ((L, tL), (K, tK), (R, tR), l, r) =
    ((R, tR), (K, tK), (L, tL), r, l)
End

(* aux for 3.1 *)
Theorem fagt_3_1_aux_1:
  (!(L : ('v,'e) graph) (K : ('v,'e) graph) (R : ('v,'e) graph)
    (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor).
     is_prod L K R l r ==> is_prod R K L r l) /\
  (!TG (L : ('v,'e) graph) (K : ('v,'e) graph) (R : ('v,'e) graph)
    (tL : ('v,'vt,'e,'et) gmor) (tK : ('v,'vt,'e,'et) gmor)
    (tR : ('v,'vt,'e,'et) gmor)
    (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor).
     is_tprod TG L tL K tK R tR l r ==>
     is_tprod TG R tR K tK L tL r l)
Proof
  rw[fagt_3_1_def, is_tprod_def]
QED
