Theory agraph12_17c1

Ancestors agraph12_15 agraph9_22u5 agraph8_4 agraph8_1 pred_set

(* aux for 12.17-c1: TG has one graph node type, so TYPE has one graph item and the attribute type *)
Theorem fagt_12_17_c1_aux_1:
  !t. f1215_img <|fVG := I; fEG := I; fENA := I; fEEA := I|> (TyV t) = TyV t
Proof
  simp[f1215_img_def]
QED

(* aux for 12.17-c1: G_k, the v-node 0 with node attribute edges i |-> i for i < k into N *)
Definition f1217_G_def:
  f1217_G (k : num) =
    <| VG := {0n} ; EG := {} ; VD := (UNIV : num set) ; ENA := {i | i < k} ; EEA := {} ;
       sourceG := (\e. 0n) ; targetG := (\e. 0n) ;
       sourceNA := (\e. 0n) ; targetNA := (\e. e) ;
       sourceEA := (\e. 0n) ; targetEA := (\e. 0n) |>
End

(* aux for 12.17-c1: every G_k, in particular G_0, is an attributed graph over the standard NAT algebra *)
Theorem fagt_12_17_c1_aux_G:
  !k. is_attr_graph nat_sig nat_SD (f1217_G k) nat_std
Proof
  simp[fagt_8_4_def, fagt_8_1_def, f1217_G_def, nat_SD_def, nat_sig_def,
       fagt_9_22_u5_aux_std, EXTENSION] >>
  rw[] >> qexists_tac `UNIV` >> simp[] >> qexists_tac `NAT_sort_nat` >> simp[]
QED
