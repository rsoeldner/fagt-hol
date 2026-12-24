Theory agraph12_25

Ancestors agraph12_25b agraph12_25a agraph12_22 agraph12_24 agraph12_21 agraph12_15 agraph12_14u1 agraph12_5 agraph11_11 agraph11_5 agraph9_4 agraph9_2 agraph8_10 agraph8_8 agraph8_7 agraph4_11c8 hlr7_8 pred_set

(* aux for 12.25: a nondeletion production has the type conditions on L and R *)
Theorem fagt_12_25_aux_1:
  !DSIG Sd zc TG Mp pl NACp cl p.
    f1215_nondel_conds DSIG Sd zc TG Mp pl NACp cl p ==>
    !t. f1215_creates TG p t ==> cl t > pl p
Proof
  simp[pairTheory.FORALL_PROD, f1215_nondel_conds_def]
QED

(* aux for 12.25: in a nondeletion production every typed item of L has cl <= pl p, and K = L with l = id *)
Theorem fagt_12_25_aux_L:
  !DSIG Sd zc TG Mp pl NACp cl Alg GL tL GK tK GR tR l r.
    f1215_nondel_conds DSIG Sd zc TG Mp pl NACp cl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) ==>
    (GK,tK) = (GL,tL) /\ l = (AGraphs DSIG Sd).id (GL,Alg) /\
    !x. f1215_item_in TG (GL,tL) x ==>
        cl (f1215_type tL x) <= pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r)
Proof
  simp_tac std_ss [f1215_nondel_conds_def] >> rpt strip_tac >> fs[]
QED

(* aux for 12.25: the matches of p into G that satisfy the NACs of p *)
Definition f1225_msat_def:
  f1225_msat DSIG Sd zc TG Mp NACp G (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) =
    {m | m IN (AGraphs_ATG DSIG Sd zc TG).hom ((GL,Alg),tL) G /\
         f1215_nacs_sat DSIG Sd zc TG Mp ((GL,Alg),tL) G m
           (NACp (Alg,(GL,tL),(GK,tK),(GR,tR),l,r))}
End

(* aux for 12.25: the pairs (p, m) of a production of layer k and a match into G satisfying its NACs *)
Definition f1225_pm_def:
  f1225_pm DSIG Sd zc TG Mp P pl NACp k G =
    {(p,m) | p IN P /\ pl p = k /\ m IN f1225_msat DSIG Sd zc TG Mp NACp G p}
End

(* aux for 12.25: a finite family of finite sets has a finite sum *)
Theorem fagt_12_25_aux_12:
  !(P : 'a set) Q (f : 'a -> 'b set).
    FINITE P /\ (!p. p IN P /\ Q p ==> FINITE (f p)) ==>
    FINITE {(p,m) | p IN P /\ Q p /\ m IN f p}
Proof
  rpt strip_tac >>
  `{(p,m) | p IN P /\ Q p /\ m IN f p} =
   BIGUNION (IMAGE (\p. IMAGE (\m. (p,m)) (f p)) {p | p IN P /\ Q p})` by
    (rewrite_tac[EXTENSION] >> Cases >>
     simp[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >>
  `FINITE {p | p IN P /\ Q p}` by
    (irule SUBSET_FINITE >> qexists_tac `P` >> simp[SUBSET_DEF]) >>
  simp[PULL_EXISTS]
QED

(* aux for 12.25: a NAC-satisfying match of a layer-k production into H has an essential match into G that satisfies the NACs and differs from the match just used *)
Theorem fagt_12_25_aux_13:
  !DSIG Sd zc TG Mp pl NACp (cl : ('eea,'eg,'ena,'vg) agtype -> num) k A0
     (GL : ('eea,'eg,'ena,'s,'vg) egraph) tL GR tR r AG tG AH tH d0 m n
     A' GL' tL' GK' tK' GR' tR' l' r' m1.
    is_attr_type_graph DSIG Sd zc TG /\ agraph_nondel_assum DSIG Sd zc TG Mp /\
    f1215_nondel_conds DSIG Sd zc TG Mp pl NACp cl (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r) /\
    pl (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r) = k /\
    f1215_nondel_conds DSIG Sd zc TG Mp pl NACp cl (A',(GL',tL'),(GK',tK'),(GR',tR'),l',r') /\
    pl (A',(GL',tL'),(GK',tK'),(GR',tR'),l',r') = k /\
    (AG,tG) IN (AGraphs_ATG DSIG Sd zc TG).obj /\ ((GR,A0),tR) IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    is_M_typed_mor DSIG Sd zc TG AG tG AH tH d0 /\
    (((GR,A0),tR),(n,(AH,tH))) IN Mp /\
    (((GR,A0),tR),(n,(AH,tH))) IN (AGraphs_ATG DSIG Sd zc TG).hom ((GR,A0),tR) (AH,tH) /\
    (AGraphs_ATG DSIG Sd zc TG).comp ((GL,A0),tL) (AG,tG) (AH,tH) ((AG,tG),(d0,(AH,tH))) (((GL,A0),tL),(m,(AG,tG))) =
    (AGraphs_ATG DSIG Sd zc TG).comp ((GL,A0),tL) ((GR,A0),tR) (AH,tH) (((GR,A0),tR),(n,(AH,tH))) (((GL,A0),tL),(r,((GR,A0),tR))) /\
    (!y. y IN f1215_items (FST AH) ==>
         (?x. x IN f1215_items (FST AG) /\ f1215_img (FST d0) x = y) \/
         f1215_creates TG (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r) (f1215_type tH y)) /\
    m1 IN (AGraphs_ATG DSIG Sd zc TG).hom ((GL',A'),tL') (AH,tH) /\
    f1215_nacs_sat DSIG Sd zc TG Mp ((GL',A'),tL') (AH,tH) m1 (NACp (A',(GL',tL'),(GK',tK'),(GR',tR'),l',r')) ==>
    ?m'. m' IN (AGraphs_ATG DSIG Sd zc TG).hom ((GL',A'),tL') (AG,tG) /\
         (AGraphs_ATG DSIG Sd zc TG).comp ((GL',A'),tL') (AG,tG) (AH,tH) ((AG,tG),(d0,(AH,tH))) m' = m1 /\
         f1215_nacs_sat DSIG Sd zc TG Mp ((GL',A'),tL') (AG,tG) m' (NACp (A',(GL',tL'),(GK',tK'),(GR',tR'),l',r')) /\
         ((A',(GL',tL'),(GK',tK'),(GR',tR'),l',r') = (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r) ==> m' <> (((GL,A0),tL),(m,(AG,tG))))
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_12_24_aux_cat >> strip_tac >>
  qpat_x_assum `agraph_nondel_assum _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_12_14_u1_def]) >>
  qpat_x_assum `is_adhesive_hlr_category _ _` kall_tac >>
  qpat_x_assum `po_closed_along_M _ _ _` kall_tac >>
  `!x. f1215_item_in TG (GL',tL') x ==> cl (f1215_type tL' x) <= k` by
    metis_tac[fagt_12_25_aux_L] >>
  `!t. f1215_creates TG (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r) t ==> cl t > k` by metis_tac[fagt_12_25_aux_1] >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`cl`,`k`,`f1215_creates TG (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r)`,`A'`,`GL'`,`tL'`,
               `AG`,`tG`,`AH`,`tH`,`d0`,`m1`] mp_tac fagt_12_25_aux_10 >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  `INJ zc DSIG.sorts UNIV` by
    (qpat_x_assum `is_attr_type_graph _ _ _ _` mp_tac >> simp[fagt_8_7_atg_def]) >>
  `((AG,tG),(d0,(AH,tH))) IN (AGraphs_ATG DSIG Sd zc TG).hom (AG,tG) (AH,tH) /\ ((AG,tG),(d0,(AH,tH))) IN Mp` by
    (conj_tac
     >- (qpat_assum `INJ zc _ _` (fn hz => rewrite_tac[MATCH_MP fagt_4_11_c8_aux_hom hz]) >> fs[fagt_8_10_typed_def])
     >> qpat_x_assum `_ SUBSET Mp` mp_tac >> rewrite_tac[SUBSET_DEF] >>
     disch_then irule >>
     asm_rewrite_tac[fagt_11_11_aux_33, fagt_4_11_c8_aux_memM]) >>
  qexists_tac `m'` >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (qpat_x_assum `f1215_nacs_sat _ _ _ _ _ _ _ _ _` mp_tac >>
      rewrite_tac[f1215_nacs_sat_def, fagt_12_5_def] >> rpt strip_tac >>
      qpat_x_assum `!N n. (N,n) IN _ ==> nac_sat _ _ _ _ _ _ _` drule >> strip_tac >>
      qspecl_then [`(AGraphs_ATG DSIG Sd zc TG)`,`Mp`,`((GL',A'),tL')`,`N`,`(AG,tG)`,`(AH,tH)`,
                   `((AG,tG),(d0,(AH,tH)))`,`m'`,`n'`] mp_tac fagt_12_25_aux_8 >>
      impl_tac >- (asm_rewrite_tac[] >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC)
  >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  fs[] >> rpt BasicProvers.VAR_EQ_TAC >>
  qpat_x_assum `f1215_nondel_conds _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [f1215_nondel_conds_def]) >>
  qpat_x_assum `f1215_nacs_sat _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [f1215_nacs_sat_def, fagt_12_5_def]) >>
  disch_then drule >> strip_tac >>
  qspecl_then [`(AGraphs_ATG DSIG Sd zc TG)`,`Mp`,`((GK',A'),tK')`,`N`,`((GR,A'),tR)`,`(AH,tH)`,`n'`,`n''`,`(((GR,A'),tR),(n,(AH,tH)))`]
    mp_tac fagt_12_25_aux_9 >>
  asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 12.25: the left-hand side of a production as an object of AGraphs_ATG *)
Definition f1225_lhs_def:
  f1225_lhs (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) = ((GL,Alg),tL)
End

(* aux for 12.25: G => H by a production of layer k at a match in MM with m |= NAC_p (f1215_step with matches in MM) *)
Definition f1225_step_def:
  f1225_step MM DSIG Sd zc TG Mp P pl NACp k G H <=>
    ?Alg GL tL GK tK GR tR l r m D kk f n g.
      (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P /\
      pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) = k /\
      attr_dpo_step DSIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r G m D kk f H n g /\
      (((GL,Alg),tL),(m,G)) IN MM /\
      f1215_nacs_sat DSIG Sd zc TG Mp ((GL,Alg),tL) G (((GL,Alg),tL),(m,G))
        (NACp (Alg,(GL,tL),(GK,tK),(GR,tR),l,r))
End

(* aux for 12.25: G is derivable in layer k with matches in MM (f1215_derivable with matches in MM) *)
Inductive f1225_derivable:
  (!MM DSIG Sd zc TG Mp P pl NACp k0 G0.
     f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 0 G0) /\
  (!MM DSIG Sd zc TG Mp P pl NACp k0 G0 k G H.
     f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 k G /\
     f1225_step MM DSIG Sd zc TG Mp P pl NACp k G H ==>
     f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 k H) /\
  (!MM DSIG Sd zc TG Mp P pl NACp k0 G0 k G.
     f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 k G /\ k < k0 /\
     (!H. ~f1225_step MM DSIG Sd zc TG Mp P pl NACp k G H) ==>
     f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 (k + 1) G)
End

(* aux for 12.25: GG is finitary, with matches in MM (f1215_finitary with matches in MM) *)
Definition f1225_finitary_def:
  f1225_finitary MM ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp del <=>
    f1215_fin_graph TG G0 /\
    !k G. k <= k0 /\ f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 k G ==>
      f1215_fin_graph TG G /\
      (~del k ==>
       !Alg GL tL GK tK GR tR l r.
         (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P /\
         pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) = k ==>
         FINITE {m | m IN (AGraphs_ATG DSIG Sd zc TG).hom ((GL,Alg),tL) G /\
                     f1215_nacs_sat DSIG Sd zc TG Mp ((GL,Alg),tL) G m
                       (NACp (Alg,(GL,tL),(GK,tK),(GR,tR),l,r))})
End

(* aux for 12.25: GG is a layered grammar with matches in MM (Def 12.15 with matches in MM) *)
Definition f1225_layered_def:
  f1225_layered MM ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del <=>
    is_typed_attr_grammar ((DSIG,Sd,zc,TG,P),G0) /\
    (!Alg GL tL GK tK GR tR l r.
       (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P ==>
       pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) <= k0 /\
       !N n. (N,n) IN NACp (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) ==>
             N IN (AGraphs_ATG DSIG Sd zc TG).obj /\
             n IN (AGraphs_ATG DSIG Sd zc TG).hom ((GL,Alg),tL) N) /\
    f1225_finitary MM ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp del /\
    (!p. p IN P ==>
         if del (pl p) then f1215_del_conds TG pl k0 cl dl p
         else f1215_nondel_conds DSIG Sd zc TG Mp pl NACp cl p)
End

(* aux for 12.25: an infinite layer-ordered transformation sequence with matches in MM (f1221_inf_seq with matches in MM) *)
Definition f1225_inf_seq_def:
  f1225_inf_seq MM DSIG Sd zc TG Mp P pl NACp k0 G0 seq lay <=>
    seq 0 = G0 /\
    (!k. k < lay 0 ==> !H. ~f1225_step MM DSIG Sd zc TG Mp P pl NACp k G0 H) /\
    (!i. f1225_step MM DSIG Sd zc TG Mp P pl NACp (lay i) (seq i) (seq (SUC i)) /\
         lay i <= lay (SUC i) /\ lay (SUC i) <= k0 /\
         !k. lay i <= k /\ k < lay (SUC i) ==>
             !H. ~f1225_step MM DSIG Sd zc TG Mp P pl NACp k (seq (SUC i)) H)
End

(* aux for 12.25: GG with matches in MM terminates (Def 12.21 with matches in MM) *)
Definition f1225_terminates_def:
  f1225_terminates MM ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp <=>
    ~?seq lay. f1225_inf_seq MM DSIG Sd zc TG Mp P pl NACp k0 G0 seq lay
End

(* aux for 12.25: with all morphisms as matches the step is that of Def 12.15 *)
Theorem fagt_12_25_aux_15:
  !DSIG Sd zc TG Mp P pl NACp k G H.
    f1225_step UNIV DSIG Sd zc TG Mp P pl NACp k G H <=>
    f1215_step DSIG Sd zc TG Mp P pl NACp k G H
Proof
  rewrite_tac[f1225_step_def, f1215_step_def, IN_UNIV]
QED

(* aux for 12.25: derivability with all morphisms as matches gives that of Def 12.15 *)
Theorem fagt_12_25_aux_21:
  !MM DSIG Sd zc TG Mp P pl NACp k0 G0 k G.
    f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 k G ==> MM = UNIV ==>
    f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G
Proof
  ho_match_mp_tac f1225_derivable_ind >> rpt strip_tac >> gvs[fagt_12_25_aux_15] >>
  metis_tac[f1215_derivable_rules]
QED

(* aux for 12.25: derivability of Def 12.15 gives that with all morphisms as matches *)
Theorem fagt_12_25_aux_22:
  !DSIG Sd zc TG Mp P pl NACp k0 G0 k G.
    f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G ==>
    f1225_derivable UNIV DSIG Sd zc TG Mp P pl NACp k0 G0 k G
Proof
  ho_match_mp_tac f1215_derivable_ind >> rpt strip_tac >>
  metis_tac[f1225_derivable_rules, fagt_12_25_aux_15]
QED

(* aux for 12.25: with all morphisms as matches derivability is that of Def 12.15 *)
Theorem fagt_12_25_aux_16:
  !DSIG Sd zc TG Mp P pl NACp k0 G0 k G.
    f1225_derivable UNIV DSIG Sd zc TG Mp P pl NACp k0 G0 k G <=>
    f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G
Proof
  metis_tac[fagt_12_25_aux_21, fagt_12_25_aux_22]
QED

(* aux for 12.25: with all morphisms as matches the local notions are Def 12.15 and Def 12.21 *)
Theorem fagt_12_25_aux_17:
  !DSIG Sd zc TG P G0 Mp pl k0 NACp cl dl del.
    (f1225_layered UNIV ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del <=>
     is_layered_grammar ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del) /\
    (f1225_terminates UNIV ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp <=>
     layered_terminates ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp)
Proof
  rewrite_tac[f1225_layered_def, fagt_12_15_def, f1225_finitary_def, f1215_finitary_def,
              f1225_terminates_def, fagt_12_21_def, f1225_inf_seq_def, f1221_inf_seq_def,
              fagt_12_25_aux_15, fagt_12_25_aux_16]
QED

(* aux for 12.25: a graph of layer k where the layers up to k' admit no step is derivable in layer k' *)
Theorem fagt_12_25_aux_18:
  !d MM DSIG Sd zc TG Mp P pl NACp k0 G0 k G.
    f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 k G /\ k + d <= k0 /\
    (!j. k <= j /\ j < k + d ==> !H. ~f1225_step MM DSIG Sd zc TG Mp P pl NACp j G H) ==>
    f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 (k + d) G
Proof
  Induct >- simp[] >>
  rpt strip_tac >>
  `f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 (k + d) G` by
    (first_x_assum irule >> simp[]) >>
  `k + SUC d = (k + d) + 1` by decide_tac >>
  pop_assum SUBST1_TAC >>
  irule (cj 3 f1225_derivable_rules) >> simp[]
QED

(* aux for 12.25: every graph of an infinite layered sequence is derivable in its layer *)
Theorem fagt_12_25_aux_19:
  !MM DSIG Sd zc TG Mp P pl NACp k0 G0 seq lay.
    f1225_inf_seq MM DSIG Sd zc TG Mp P pl NACp k0 G0 seq lay ==>
    !i. f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 (lay i) (seq i)
Proof
  rpt gen_tac >> strip_tac >> fs[f1225_inf_seq_def] >>
  `!i. lay i <= k0` by (Cases >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  Induct
  >- (qspecl_then [`lay 0`,`MM`,`DSIG`,`Sd`,`zc`,`TG`,`Mp`,`P`,`pl`,`NACp`,`k0`,`seq 0`,`0`,`seq 0`]
        mp_tac fagt_12_25_aux_18 >>
      simp[f1225_derivable_rules])
  >> `f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 (lay i) (seq (SUC i))` by
       metis_tac[f1225_derivable_rules] >>
  `lay i <= lay (SUC i)` by metis_tac[] >>
  `?d. lay (SUC i) = lay i + d` by metis_tac[arithmeticTheory.LESS_EQ_EXISTS] >>
  qspecl_then [`d`,`MM`,`DSIG`,`Sd`,`zc`,`TG`,`Mp`,`P`,`pl`,`NACp`,`k0`,`G0`,`lay i`,`seq (SUC i)`]
    mp_tac fagt_12_25_aux_18 >>
  impl_tac >- (rpt strip_tac >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 12.25: a measure per layer that drops at every step from a derivable graph of that layer rules out infinite layered sequences *)
Theorem fagt_12_25_aux_20:
  !MM DSIG Sd zc TG Mp P pl NACp k0 G0 mu.
    (!k G H. k <= k0 /\ f1225_derivable MM DSIG Sd zc TG Mp P pl NACp k0 G0 k G /\
             f1225_step MM DSIG Sd zc TG Mp P pl NACp k G H ==> mu k H < mu k G) ==>
    ~?seq lay. f1225_inf_seq MM DSIG Sd zc TG Mp P pl NACp k0 G0 seq lay
Proof
  rpt strip_tac >>
  drule fagt_12_25_aux_19 >> strip_tac >>
  fs[f1225_inf_seq_def] >>
  `!i. lay i <= k0` by (Cases >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `WF ($< LEX $<)` by simp[pairTheory.WF_LEX, prim_recTheory.WF_LESS] >>
  fs[relationTheory.WF_DEF] >>
  first_x_assum (qspec_then `\x. ?i. x = (k0 - lay i, mu (lay i) (seq i))` mp_tac) >>
  simp[PULL_EXISTS] >>
  gen_tac >> Cases_on `?i. min = (k0 - lay i, mu (lay i) (seq i))` >> gvs[] >>
  disj2_tac >> qexists_tac `SUC i` >> simp[pairTheory.LEX_DEF] >>
  `lay i <= lay (SUC i) /\ lay (SUC i) <= k0 /\ lay i <= k0 /\
   f1225_step MM DSIG Sd zc TG Mp P pl NACp (lay i) (seq i) (seq (SUC i))` by metis_tac[] >>
  Cases_on `lay i = lay (SUC i)`
  >- (qpat_x_assum `!k G H. _` (qspecl_then [`lay i`, `seq i`, `seq (SUC i)`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  disj1_tac >> decide_tac
QED

(* aux for 12.25: the number of pairs (p, NAC-satisfying match) of layer k drops at every step of the nondeleting layer k *)
Theorem fagt_12_25_aux_14:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     P G0 Mp pl k0 NACp cl dl del k G H.
    f1225_layered Mp ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del /\
    agraph_nondel_assum DSIG Sd zc TG Mp /\
    FINITE {p | p IN P /\ ~del (pl p)} /\
    ~del k /\
    k <= k0 /\ f1225_derivable Mp DSIG Sd zc TG Mp P pl NACp k0 G0 k G /\
    f1225_step Mp DSIG Sd zc TG Mp P pl NACp k G H ==>
    CARD (f1225_pm DSIG Sd zc TG Mp P pl NACp k H) <
    CARD (f1225_pm DSIG Sd zc TG Mp P pl NACp k G)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `f1225_layered _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [f1225_layered_def, f1225_finitary_def,
       fagt_9_4_grammar_def, fagt_9_4_def]) >>
  `!p. p IN P /\ pl p = k ==> f1215_nondel_conds DSIG Sd zc TG Mp pl NACp cl p /\ pl p <= k0` by
    (gen_tac >> strip_tac >>
     `?a b c d e f g h i. p = (a,(b,c),(d,e),(f,g),h,i)` by metis_tac[pairTheory.PAIR] >>
     metis_tac[]) >>
  (* 1, 7 *)
  `FINITE (f1225_pm DSIG Sd zc TG Mp P pl NACp k G)` by
    (`f1225_pm DSIG Sd zc TG Mp P pl NACp k G =
      {(p,m) | p IN {p | p IN P /\ ~del (pl p)} /\ pl p = k /\
               m IN f1225_msat DSIG Sd zc TG Mp NACp G p}` by
       (rewrite_tac[f1225_pm_def, EXTENSION] >> Cases >>
        simp[] >> metis_tac[]) >>
     pop_assum SUBST1_TAC >>
     qspecl_then [`{p | p IN P /\ ~del (pl p)}`,`\p. pl p = k`,`f1225_msat DSIG Sd zc TG Mp NACp G`]
       mp_tac fagt_12_25_aux_12 >>
     BETA_TAC >> disch_then irule >> asm_rewrite_tac[] >> gen_tac >> strip_tac >>
     `?a b c d e f g h i. p = (a,(b,c),(d,e),(f,g),h,i)` by metis_tac[pairTheory.PAIR] >>
     BasicProvers.VAR_EQ_TAC >> rewrite_tac[f1225_msat_def] >> fs[] >> metis_tac[]) >>
  qpat_x_assum `f1225_step _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [f1225_step_def]) >>
  rename1 `(A0,(GL,tL),(GK,tK),(GR,tR),l,r) IN P` >>
  `f1215_nondel_conds DSIG Sd zc TG Mp pl NACp cl (A0,(GL,tL),(GK,tK),(GR,tR),l,r)` by
    metis_tac[] >>
  drule fagt_12_25_aux_L >>
  rewrite_tac[pairTheory.PAIR_EQ] >> strip_tac >>
  qpat_x_assum `GK = GL` SUBST_ALL_TAC >>
  qpat_x_assum `tK = tL` SUBST_ALL_TAC >>
  qpat_x_assum `l = _` SUBST_ALL_TAC >>
  qabbrev_tac `p = (A0,(GL,tL),(GL,tL),(GR,tR),(AGraphs DSIG Sd).id (GL,A0),r)` >>
  qabbrev_tac `mA = (((GL,A0),tL),(m,G))` >>
  `mA IN Mp` by (qunabbrev_tac `mA` >> first_assum ACCEPT_TAC) >>
  (* 3 *)
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`Mp`,`A0`,`GL`,`tL`,`GR`,`tR`,`r`,`G`,`m`,`D`,`kk`,`f`,`H`,`n`,`g`]
    mp_tac fagt_12_25_aux_11 >>
  (impl_tac >- (qunabbrev_tac `mA` >> asm_rewrite_tac[])) >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `mA IN (AGraphs_ATG DSIG Sd zc TG).hom ((GL,A0),tL) (AG,tG)` by
    (qunabbrev_tac `mA` >> fs[fagt_9_2_def]) >>
  qabbrev_tac `dA = ((AG,tG),(d0,(AH,tH)))` >>
  (* 2, 4, 5, 6, 8 *)
  `(p,mA) IN f1225_pm DSIG Sd zc TG Mp P pl NACp (pl p) (AG,tG)` by
    (rewrite_tac[f1225_pm_def] >> simp[] >>
     qunabbrev_tac `p` >> qunabbrev_tac `mA` >>
     asm_rewrite_tac[f1225_msat_def] >> simp[] >> fs[]) >>
  irule fagt_12_22_aux_card >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`{q | q IN f1225_pm DSIG Sd zc TG Mp P pl NACp (pl p) (AG,tG) /\ q <> (p,mA)}`,
                `\q. q`,
                `\q. (FST q, (AGraphs_ATG DSIG Sd zc TG).comp (f1225_lhs (FST q)) (AG,tG) (AH,tH) dA (SND q))`,
                `(p,mA)`] >>
  BETA_TAC >> rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
  rewrite_tac[SUBSET_DEF] >> Cases >>
  rewrite_tac[f1225_pm_def] >> simp[] >> strip_tac >>
  rename1 `p1 IN P` >> rename1 `m1 IN f1225_msat _ _ _ _ _ _ _ p1` >>
  `?A' GL' tL' GK' tK' GR' tR' l' r'. p1 = (A',(GL',tL'),(GK',tK'),(GR',tR'),l',r')` by
    metis_tac[pairTheory.PAIR] >>
  BasicProvers.VAR_EQ_TAC >>
  qpat_x_assum `m1 IN _` (strip_assume_tac o SIMP_RULE (srw_ss()) [f1225_msat_def]) >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`Mp`,`pl`,`NACp`,`cl`,`pl p`,`A0`,`GL`,`tL`,`GR`,`tR`,`r`,
               `AG`,`tG`,`AH`,`tH`,`d0`,`m`,`n`,
               `A'`,`GL'`,`tL'`,`GK'`,`tK'`,`GR'`,`tR'`,`l'`,`r'`,`m1`] mp_tac fagt_12_25_aux_13 >>
  impl_tac
  >- (qunabbrev_tac `p` >> qunabbrev_tac `mA` >> qunabbrev_tac `dA` >>
      asm_rewrite_tac[] >> metis_tac[]) >>
  strip_tac >>
  qexists_tac `((A',(GL',tL'),(GK',tK'),(GR',tR'),l',r'),m')` >>
  asm_rewrite_tac[f1225_lhs_def, f1225_msat_def, pairTheory.FST, pairTheory.SND] >>
  qunabbrev_tac `dA` >> asm_rewrite_tac[] >>
  qunabbrev_tac `p` >> qunabbrev_tac `mA` >>
  conj_tac >- (simp[f1225_msat_def] >> asm_rewrite_tac[]) >>
  once_rewrite_tac[pairTheory.PAIR_EQ] >> strip_tac >> res_tac
QED

(* Lem 12.25 p256 l3 | deps: Lem 12.24, Def 12.23, Def 12.15, Def 12.16-u1, Def 12.21, Assum 12.14-u1, Def 12.5 | proof: own *)
Theorem fagt_12_25:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     P G0 Mp pl k0 NACp cl dl del.
    f1225_layered Mp ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del /\
    agraph_nondel_assum DSIG Sd zc TG Mp /\ FINITE P /\
    (!k. k <= k0 ==> ~del k) ==>
    f1225_terminates Mp ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp
Proof
  rpt strip_tac >> rewrite_tac[f1225_terminates_def] >>
  (* 9 *)
  irule fagt_12_25_aux_20 >>
  qexists_tac `\k G. CARD (f1225_pm DSIG Sd zc TG Mp P pl NACp k G)` >>
  rpt strip_tac >> BETA_TAC >>
  (* 1 to 8 *)
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`P`,`G0`,`Mp`,`pl`,`k0`,`NACp`,`cl`,`dl`,`del`,`k`,`G`,`H`]
    mp_tac fagt_12_25_aux_14 >>
  `FINITE {p | p IN P /\ ~del (pl p)}` by
    (irule SUBSET_FINITE >> qexists_tac `P` >> simp[SUBSET_DEF]) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED
