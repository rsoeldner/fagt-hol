Theory agraph12_19

Ancestors agraph9_4 agraph9_1 agraph12_18 agraph12_16u1 agraph12_15 pred_set

(* aux for 12.19: deletion condition 3, p deletes t implies dl(t) <= pl(p) *)
Theorem fagt_12_19_aux_1:
  !DSIG Sd zc TG P G0 pl k0 T0 p t.
    p IN P /\ f1215_deletes TG p t /\ FINITE P ==>
    SND (layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0) t <= pl p
Proof
  rw[fagt_12_18_def]
  >- (`IMAGE pl {p | p IN P /\ f1215_deletes TG p t} <> {}` by
        (simp[EXTENSION] >> metis_tac[]) >>
      drule MIN_SET_LEM >> strip_tac >> first_x_assum irule >>
      simp[] >> metis_tac[])
  >- metis_tac[]
QED

(* aux for 12.19: condition 4, p creates t and t not in T0 implies cl(t) > pl(p) *)
Theorem fagt_12_19_aux_4:
  !DSIG Sd zc TG P G0 pl k0 T0 p t.
    p IN P /\ f1215_creates TG p t /\ t NOTIN T0 /\ FINITE P ==>
    pl p < FST (layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0) t
Proof
  rw[fagt_12_18_def] >>
  `pl p <= MAX_SET (IMAGE pl {p | p IN P /\ f1215_creates TG p t})`
    suffices_by simp[] >>
  irule in_max_set >> conj_tac
  >- (irule IMAGE_FINITE >> irule SUBSET_FINITE >> qexists_tac `P` >>
      simp[SUBSET_DEF]) >>
  simp[] >> metis_tac[]
QED

(* deletion condition 2 is concluded with bound k0 + 1, the bound of general condition 2 (Def 12.18 gives dl = k0 + 1) *)
(* deletion vs nondeletion is the layer kind del (pl p), as in Def 12.15 *)
(* Lem 12.19 p253 l11 | deps: Def 12.18, Def 12.15, 12.16-u1, 12.14-u1 | proof: book *)
Theorem fagt_12_19:
  !DSIG Sd zc TG P G0 Mp pl k0 NACp T0 del A GL tL GK tK GR tR l r.
    is_typed_attr_grammar ((DSIG,Sd,zc,TG,P),G0) /\
    FINITE P /\ (A,(GL,tL),(GK,tK),(GR,tR),l,r) IN P /\
    (* general condition 1 *)
    (!q t. q IN P /\ f1215_creates TG q t ==> t NOTIN T0) /\
    (* general condition 2 *)
    (!t. t IN f1215_TYPE TG ==>
         FST (layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0) t <=
         SND (layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0) t /\
         SND (layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0) t <= k0 + 1) /\
    (* reduced deletion condition 1 *)
    (del (pl (A,(GL,tL),(GK,tK),(GR,tR),l,r)) ==>
     ?t. f1215_deletes TG (A,(GL,tL),(GK,tK),(GR,tR),l,r) t) /\
    (* reduced nondeletion conditions 1 to 3 *)
    (~del (pl (A,(GL,tL),(GK,tK),(GR,tR),l,r)) ==>
     ((GK,tK) = (GL,tL) /\ l = (AGraphs DSIG Sd).id (GL,A) /\
      is_M_typed_mor DSIG Sd zc TG (GK,A) tK (GR,A) tR r) /\
     (?N n n'. (N,n) IN NACp (A,(GL,tL),(GK,tK),(GR,tR),l,r) /\
               n' IN (AGraphs_ATG DSIG Sd zc TG).hom N ((GR,A),tR) /\ n' IN Mp /\
               (AGraphs_ATG DSIG Sd zc TG).comp ((GL,A),tL) N ((GR,A),tR) n' n =
               (((GL,A),tL),(r,((GR,A),tR)))) /\
     (!x. f1215_item_in TG (GL,tL) x ==>
          FST (layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0) (f1215_type tL x) <=
          pl (A,(GL,tL),(GK,tK),(GR,tR),l,r))) ==>
    if del (pl (A,(GL,tL),(GK,tK),(GR,tR),l,r))
    then f1215_del_conds TG pl (k0 + 1)
           (FST (layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0))
           (SND (layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0))
           (A,(GL,tL),(GK,tK),(GR,tR),l,r)
    else f1215_nondel_conds DSIG Sd zc TG Mp pl NACp
           (FST (layer_assign ((DSIG,Sd,zc,TG,P),G0) pl k0 T0))
           (A,(GL,tL),(GK,tK),(GR,tR),l,r)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `del (pl (A,(GL,tL),(GK,tK),(GR,tR),l,r))` >>
  fs[f1215_del_conds_def, f1215_nondel_conds_def, arithmeticTheory.GREATER_DEF] >>
  rpt strip_tac >>
  TRY (irule fagt_12_19_aux_1 >> metis_tac[] >> NO_TAC) >>
  TRY (irule fagt_12_19_aux_4 >> metis_tac[] >> NO_TAC) >>
  metis_tac[]
QED
