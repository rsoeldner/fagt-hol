Theory agraph12_2c2

Ancestors agraph12_1 hlr7_2 agraph8_4 agraph8_1 algB_16 algB_1 pred_set

(* aux for 12.2-c2: the graph with no graph items and data nodes the carriers of an algebra *)
Definition c122_empty_def:
  c122_empty (Sd : 's set) (D : ('a,'o,'s) alg) =
    <| VG := ({} : 'vg set); EG := ({} : 'eg set);
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := ({} : 'ena set); EEA := ({} : 'eea set);
       sourceG := (\e. ARB); targetG := (\e. ARB);
       sourceNA := (\e. ARB); targetNA := (\e. ARB);
       sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
End

(* aux for 12.2-c2: one node v with two attribute edges v -> m and v -> p *)
Definition c122_C_def:
  c122_C (Sd : 's set) (D : ('a,'o,'s) alg) (v : 'vg) (e1 : 'ena) (e2 : 'ena) m p =
    <| VG := {v}; EG := ({} : 'eg set);
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := {e1; e2}; EEA := ({} : 'eea set);
       sourceG := (\e. ARB); targetG := (\e. ARB);
       sourceNA := (\e. v); targetNA := (\e. if e = e1 then m else p);
       sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
End

(* aux for 12.2-c2: PC(a) holds vacuously when no M' morphism P -> G exists (part (i)) *)
Theorem fagt_12_2_c2_aux_vac:
  !C Mp G P Cc a.
    G IN C.obj /\ P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\
    (!p. p IN C.hom P G ==> p NOTIN Mp) ==>
    con_sat C Mp G (con_atom P Cc a)
Proof
  rw[fagt_7_2_def] >> metis_tac[]
QED
