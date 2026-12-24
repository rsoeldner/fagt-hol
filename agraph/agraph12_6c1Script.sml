Theory agraph12_6c1

Ancestors agraph12_5 hlr7_8 agraph8_1 pred_set

(* aux for 12.6-c1: X1 has one Class node v with a cname edge e to the data node ptype *)
Definition c126_X1_def:
  c126_X1 (D : 'vd set) (v : 'vg) (e : 'ena) (ptype : 'vd) =
    <| VG := {v}; EG := ({} : 'eg set); VD := D;
       ENA := {e}; EEA := ({} : 'eea set);
       sourceG := (\x. v); targetG := (\x. v);
       sourceNA := (\x. v); targetNA := (\x. ptype);
       sourceEA := (\x. ARB); targetEA := (\x. ARB) |>
End

(* aux for 12.6-c1: for M' = all morphisms, NAC(x) means no p : X -> G with p o x = m *)
Theorem fagt_12_6_c1_aux_all:
  !(C : ('o,'m) cat) Mp L G m X x.
    (!P Q h. h IN C.hom P Q ==> h IN Mp) ==>
    (nac_sat C Mp L G m X x <=>
     L IN C.obj /\ G IN C.obj /\ X IN C.obj /\
     m IN C.hom L G /\ x IN C.hom L X /\
     ~(?p. p IN C.hom X G /\ C.comp L X G p x = m))
Proof
  rw[fagt_7_8_nac_def] >> metis_tac[]
QED
