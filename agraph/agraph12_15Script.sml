Theory agraph12_15

Ancestors agraph12_14u1 agraph12_5 agraph9_4 agraph9_2 agraph9_1 agraph8_8 agraph8_7 agraph8_6 agraph8_1 catA_1 pred_set

Datatype:
  agtype = TyV 'vg | TyE 'eg | TyNA 'ena | TyEA 'eea
End

(* aux for 12.15: the items of an E-graph except the data nodes *)
Definition f1215_items_def:
  f1215_items (G : ('vg,'eg,'vd,'ena,'eea) egraph) =
    IMAGE TyV G.VG UNION IMAGE TyE G.EG UNION
    IMAGE TyNA G.ENA UNION IMAGE TyEA G.EEA
End

(* aux for 12.15: TYPE, all items of TG except the data nodes *)
Definition f1215_TYPE_def:
  f1215_TYPE (TG : ('vg,'eg,'vd,'ena,'eea) egraph) = f1215_items TG
End

(* aux for 12.15: the image of an item under an E-graph morphism *)
Definition f1215_img_def:
  f1215_img f (TyV v) = TyV (f.fVG v) /\
  f1215_img f (TyE e) = TyE (f.fEG e) /\
  f1215_img f (TyNA e) = TyNA (f.fENA e) /\
  f1215_img f (TyEA e) = TyEA (f.fEEA e)
End

(* aux for 12.15: type(x) for an item x of a graph typed by t *)
Definition f1215_type_def:
  f1215_type t x = f1215_img (FST t) x
End

(* aux for 12.15: x in L of 12.16-u1, an item of L with type in TYPE *)
Definition f1215_item_in_def:
  f1215_item_in TG (GL,tL) x <=>
    x IN f1215_items GL /\ f1215_type tL x IN f1215_TYPE TG
End

(* aux for 12.15: p deletes t of 12.16-u1 *)
Definition f1215_deletes_def:
  f1215_deletes TG (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) t <=>
    ?x. x IN f1215_items GL /\ f1215_type tL x = t /\ t IN f1215_TYPE TG /\
        x NOTIN IMAGE (f1215_img (FST l)) (f1215_items GK)
End

(* aux for 12.15: p creates t of 12.16-u1 *)
Definition f1215_creates_def:
  f1215_creates TG (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) t <=>
    ?x. x IN f1215_items GR /\ f1215_type tR x = t /\ t IN f1215_TYPE TG /\
        x NOTIN IMAGE (f1215_img (FST r)) (f1215_items GK)
End

(* aux for 12.15: m |= NAC_p, m satisfies every NAC(n : L -> N) of the set *)
Definition f1215_nacs_sat_def:
  f1215_nacs_sat DSIG Sd zc TG Mp L G m NS <=>
    !N n. (N,n) IN NS ==> agraph_nac_sat DSIG Sd zc TG Mp L G m N n
End

(* aux for 12.15: G => H by a production of layer k at a match with m |= NAC_p *)
Definition f1215_step_def:
  f1215_step DSIG Sd zc TG Mp P pl NACp k G H <=>
    ?Alg GL tL GK tK GR tR l r m D kk f n g.
      (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P /\
      pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) = k /\
      attr_dpo_step DSIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r G m D kk f H n g /\
      f1215_nacs_sat DSIG Sd zc TG Mp ((GL,Alg),tL) G (((GL,Alg),tL),(m,G))
        (NACp (Alg,(GL,tL),(GK,tK),(GR,tR),l,r))
End

(* aux for 12.15: G is derivable in layer k, layers being applied as long as possible in order *)
Inductive f1215_derivable:
  (!DSIG Sd zc TG Mp P pl NACp k0 G0.
     f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 0 G0) /\
  (!DSIG Sd zc TG Mp P pl NACp k0 G0 k G H.
     f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G /\
     f1215_step DSIG Sd zc TG Mp P pl NACp k G H ==>
     f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k H) /\
  (!DSIG Sd zc TG Mp P pl NACp k0 G0 k G.
     f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G /\ k < k0 /\
     (!H. ~f1215_step DSIG Sd zc TG Mp P pl NACp k G H) ==>
     f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 (k + 1) G)
End

(* aux for 12.15: card {x in G | type(x) in TYPE} is finite *)
Definition f1215_fin_graph_def:
  f1215_fin_graph TG G <=>
    FINITE {x | f1215_item_in TG (FST (FST G), SND G) x}
End

(* aux for 12.15: GG is finitary *)
Definition f1215_finitary_def:
  f1215_finitary ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp del <=>
    f1215_fin_graph TG G0 /\
    !k G. k <= k0 /\ f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G ==>
      f1215_fin_graph TG G /\
      (~del k ==>
       !Alg GL tL GK tK GR tR l r.
         (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P /\
         pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) = k ==>
         FINITE {m | m IN (AGraphs_ATG DSIG Sd zc TG).hom ((GL,Alg),tL) G /\
                     f1215_nacs_sat DSIG Sd zc TG Mp ((GL,Alg),tL) G m
                       (NACp (Alg,(GL,tL),(GK,tK),(GR,tR),l,r))})
End

(* aux for 12.15: the deletion layer conditions 1 to 4 for p *)
Definition f1215_del_conds_def:
  f1215_del_conds TG pl k0 cl dl p <=>
    (?t. f1215_deletes TG p t) /\
    (!t. t IN f1215_TYPE TG ==> cl t <= dl t /\ dl t <= k0) /\
    (!t. f1215_deletes TG p t ==> dl t <= pl p) /\
    (!t. f1215_creates TG p t ==> cl t > pl p)
End

(* aux for 12.15: the nondeletion layer conditions 1 to 4 for p *)
Definition f1215_nondel_conds_def:
  f1215_nondel_conds DSIG Sd zc TG Mp pl NACp cl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) <=>
    ((GK,tK) = (GL,tL) /\ l = (AGraphs DSIG Sd).id (GL,Alg)) /\
    (?N n n'. (N,n) IN NACp (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) /\
              n' IN (AGraphs_ATG DSIG Sd zc TG).hom N ((GR,Alg),tR) /\ n' IN Mp /\
              (AGraphs_ATG DSIG Sd zc TG).comp ((GL,Alg),tL) N ((GR,Alg),tR) n' n =
              (((GL,Alg),tL),(r,((GR,Alg),tR)))) /\
    (!x. f1215_item_in TG (GL,tL) x ==>
         cl (f1215_type tL x) <= pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r)) /\
    (!t. f1215_creates TG (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) t ==>
         cl t > pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r))
End

(* Def 12.15 p250 l34 | deps: Assum 12.14-u1, Def 9.4, Def 9.1, Def 8.7, Def 12.5 | proof: book *)
Definition fagt_12_15_def:
  is_layered_grammar ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del <=>
    is_typed_attr_grammar ((DSIG,Sd,zc,TG,P),G0) /\
    (!Alg GL tL GK tK GR tR l r.
       (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P ==>
       pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) <= k0 /\
       !N n. (N,n) IN NACp (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) ==>
             N IN (AGraphs_ATG DSIG Sd zc TG).obj /\
             n IN (AGraphs_ATG DSIG Sd zc TG).hom ((GL,Alg),tL) N) /\
    f1215_finitary ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp del /\
    (!p. p IN P ==>
         if del (pl p) then f1215_del_conds TG pl k0 cl dl p
         else f1215_nondel_conds DSIG Sd zc TG Mp pl NACp cl p)
End

(* aux for 12.15: TYPE is finite when TG has finitely many graph and attribute items *)
Theorem fagt_12_15_aux_TYPE_finite:
  !TG. FINITE TG.VG /\ FINITE TG.EG /\ FINITE TG.ENA /\ FINITE TG.EEA ==>
       FINITE (f1215_TYPE TG)
Proof
  rw[f1215_TYPE_def, f1215_items_def]
QED

(* aux for 12.15: without productions only the start graph is derivable *)
Theorem fagt_12_15_aux_empty_derivable:
  !DSIG Sd zc TG Mp P pl NACp k0 G0 k G.
    f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G ==> P = {} ==> G = G0
Proof
  ho_match_mp_tac f1215_derivable_ind >> rw[f1215_step_def] >> gvs[]
QED

(* aux for 12.15: a grammar without productions and with a finitary start graph is layered *)
Theorem fagt_12_15_aux_empty:
  !DSIG Sd zc TG G0 Mp pl k0 NACp cl dl del.
    is_typed_attr_grammar ((DSIG,Sd,zc,TG,{}),G0) /\ f1215_fin_graph TG G0 ==>
    is_layered_grammar ((DSIG,Sd,zc,TG,{}),G0) Mp pl k0 NACp cl dl del
Proof
  rw[fagt_12_15_def, f1215_finitary_def] >>
  imp_res_tac fagt_12_15_aux_empty_derivable >> gvs[]
QED
