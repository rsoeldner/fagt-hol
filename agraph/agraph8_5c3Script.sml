Theory agraph8_5c3

Ancestors agraph8_5c2 agraph8_1 pred_set list

Datatype:
  ex85_vg = X_m | X_c | X_par num
End

Datatype:
  ex85_eg = X_mpar num | X_parc num
End

Datatype:
  ex85_ena = X_mname | X_noOfPars | X_cname | X_pname num | X_kind num
End

Datatype:
  ex85_eea = X_order num
End

(* characters numbered as in Ex B.10: A..Z = 0..25, a..z = 26..51, 0..9 = 52..61 *)
(* Constr 8.5-c3 p174 l10 | deps: Def 8.1, Constr 8.5-c2 | proof: book *)
Definition fagt_8_5_c3_def:
  fagt_8_5_c3 =
    <| VG := {X_m; X_c; X_par 1; X_par 2; X_par 3} ;
       EG := {X_mpar 1; X_mpar 2; X_mpar 3; X_parc 1; X_parc 2; X_parc 3} ;
       VD := {v | v IN fagt_8_5_c2.carrier DS_nat \/
                  v IN fagt_8_5_c2.carrier DS_string \/
                  v IN fagt_8_5_c2.carrier DS_pDK} ;
       ENA := {X_mname; X_noOfPars; X_cname; X_pname 1; X_pname 2;
               X_kind 1; X_kind 2; X_kind 3} ;
       EEA := {X_order 1; X_order 2; X_order 3} ;
       sourceG := (\e. case e of X_mpar i => X_m | X_parc i => X_par i) ;
       targetG := (\e. case e of X_mpar i => X_par i | X_parc i => X_c) ;
       sourceNA := (\e. case e of X_mname => X_m | X_noOfPars => X_m
                                | X_cname => X_c | X_pname i => X_par i
                                | X_kind i => X_par i) ;
       targetNA := (\e. case e of
                          X_mname => V_string [26; 29; 29]
                        | X_noOfPars => V_nat 3
                        | X_cname => V_string [13; 26; 45]
                        | X_pname i => V_string [41; 52 + i]
                        | X_kind i => V_pdk (if i = 3 then PK_return else PK_in)) ;
       sourceEA := (\e. case e of X_order i => X_mpar i) ;
       targetEA := (\e. case e of X_order i => V_nat i) |>
End

(* Constr 8.5-c3 p174 l10 | deps: Def 8.1, Constr 8.5-c2 | proof: own *)
Theorem fagt_8_5_c3:
  wf_egraph fagt_8_5_c3
Proof
  simp[fagt_8_1_def, fagt_8_5_c3_def] >> rpt conj_tac >> Cases >>
  simp[fagt_8_5_c2_def, dsig_carrier_def] >> rw[] >> simp[]
QED
