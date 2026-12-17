Theory graph3_2

Ancestors graph2_1 graph3_1

(* aux for 3.9 *)
Definition gluing_points_def:
  gluing_points (K : ('v,'e) graph) (l : ('v,'v,'e,'e) gmor) =
    (IMAGE l.fV K.V, IMAGE l.fE K.E)
End

Definition identification_points_def:
  identification_points (L : ('v,'e) graph) (m : ('v,'v,'e,'e) gmor) =
    ({v | v IN L.V /\ (?w. w IN L.V /\ w <> v /\ m.fV v = m.fV w)},
     {e | e IN L.E /\ (?f. f IN L.E /\ f <> e /\ m.fE e = m.fE f)})
End

Definition dangling_points_def:
  dangling_points (L : ('v,'e) graph) (G : ('v,'e) graph)
                  (m : ('v,'v,'e,'e) gmor) =
    {v | v IN L.V /\
         (?e. e IN G.E /\ e NOTIN IMAGE m.fE L.E /\
              (G.s e = m.fV v \/ G.t e = m.fV v))}
End

(* Def 3.9 p44 l55 | deps: Def 3.1, Def 2.1, Def 2.4 | proof: book *)
Definition fagt_3_9_def:
  gluing_condition
    (L : ('v,'e) graph) (K : ('v,'e) graph) (R : ('v,'e) graph)
    (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor)
    (G : ('v,'e) graph) (m : ('v,'v,'e,'e) gmor) <=>
    is_prod L K R l r /\ wf_graph G /\ is_gmor L G m /\
    (FST (identification_points L m) UNION dangling_points L G m)
      SUBSET FST (gluing_points K l) /\
    SND (identification_points L m) SUBSET SND (gluing_points K l)
End

(* aux for 3.9 *)
Definition tgluing_condition_def:
  tgluing_condition
    TG
    (L : ('v,'e) graph) (tL : ('v,'vt,'e,'et) gmor)
    (K : ('v,'e) graph) (tK : ('v,'vt,'e,'et) gmor)
    (R : ('v,'e) graph) (tR : ('v,'vt,'e,'et) gmor)
    (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor)
    (G : ('v,'e) graph) (tG : ('v,'vt,'e,'et) gmor)
    (m : ('v,'v,'e,'e) gmor) <=>
    is_tprod TG L tL K tK R tR l r /\
    is_typed_graph TG G tG /\
    is_typed_gmor TG L tL G tG m /\
    (FST (identification_points L m) UNION dangling_points L G m)
      SUBSET FST (gluing_points K l) /\
    SND (identification_points L m) SUBSET SND (gluing_points K l)
End
