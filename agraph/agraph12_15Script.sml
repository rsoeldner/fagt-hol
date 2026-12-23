Theory agraph12_15

Ancestors agraph8_1 pred_set

Datatype:
  agtype = TyV 'vg | TyE 'eg | TyNA 'ena | TyEA 'eea
End

(* aux for 12.15: TYPE, all items of TG except the data nodes *)
Definition f1215_TYPE_def:
  f1215_TYPE (TG : ('eea,'eg,'ena,'s,'vg) egraph) =
    IMAGE TyV TG.VG UNION IMAGE TyE TG.EG UNION
    IMAGE TyNA TG.ENA UNION IMAGE TyEA TG.EEA
End

(* aux for 12.15: TYPE is finite when TG has finitely many graph and attribute items *)
Theorem fagt_12_15_aux_TYPE_finite:
  !TG. FINITE TG.VG /\ FINITE TG.EG /\ FINITE TG.ENA /\ FINITE TG.EEA ==>
       FINITE (f1215_TYPE TG)
Proof
  rw[f1215_TYPE_def]
QED
