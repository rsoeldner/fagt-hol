Theory agraph12_18

Ancestors agraph12_15 pred_set

(* aux for 12.18: T0 are start types, T0 within TYPE and containing type(x) of each typed item x of G0 *)
Definition f1218_start_types_def:
  f1218_start_types TG G0 T0 <=>
    T0 SUBSET f1215_TYPE TG /\
    !x. f1215_item_in TG (FST (FST G0), SND G0) x ==> f1215_type (SND G0) x IN T0
End

(* max over no creating production is taken as 0 (MAX_SET {} = 0), so cl(t) = 1 there *)
(* Def 12.18 p253 l3 | deps: Def 12.15, 12.16-u1, 12.14-u1 | proof: book *)
Definition fagt_12_18_def:
  layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0 =
    ((\t. if t IN T0 then 0
          else MAX_SET (IMAGE pl {p | p IN P /\ f1215_creates TG p t}) + 1),
     (\t. if ?p. p IN P /\ f1215_deletes TG p t
          then MIN_SET (IMAGE pl {p | p IN P /\ f1215_deletes TG p t})
          else k0 + 1))
End

(* aux for 12.18: dl(t) <= k0 + 1 when every production has layer at most k0 *)
Theorem fagt_12_18_aux_dl_le:
  !DSIG Sd zc TG P G0 pl k0 T0 t.
    (!p. p IN P ==> pl p <= k0) ==>
    SND (layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0) t <= k0 + 1
Proof
  rw[fagt_12_18_def] >>
  `IMAGE pl {p | p IN P /\ f1215_deletes TG p t} <> {}` by
    (simp[EXTENSION] >> metis_tac[]) >>
  drule MIN_SET_LEM >> rw[] >> gvs[] >> res_tac >> simp[]
QED
