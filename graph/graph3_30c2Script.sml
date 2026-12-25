Theory graph3_30c2

Ancestors graph3_30c1 graph3_28 graph3_11 graph3_18 graph3_29 graph3_27u1 hlr6_12 hlr6_7 hlr5_2 hlr5_1 graph3_33t agraph11_11 hlr6_2c2 graph3_8c1 graph3_6u1 graph3_2 graph2_2 graph2_1 pred_set

(* aux for 3.30-c2: G''_0 with p = 0 (loops 0 non-active, 1 start), t = 2, r = 3, edges 4 : t -> p, 5 : t -> r *)
Definition e330b_G_def:
  e330b_G = <| V := {0n; 2n; 3n} ; E := {0n; 1n; 4n; 5n} ; s := sf_S.s ; t := sf_S.t |>
End

(* aux for 3.30-c2: the typing of G''_0 *)
Definition e330b_tG_def:
  e330b_tG = <|
    fV := \v. if v = 0 then 0n else if v = 2 then 1 else if v = 3 then 2 else ARB ;
    fE := \e. if e = 0 then 0n else if e = 1 then 1 else if e = 4 then 6 else
              if e = 5 then 7 else ARB |> : (num,num,num,num) gmor
End

(* aux for 3.30-c2: k'_0 : S -> G''_0 identifies p_1, p_2 and their loops *)
Definition e330b_k_def:
  e330b_k = <|
    fV := restrict sf_S.V (\v : num. if v = 1 then 0 else v) ;
    fE := restrict sf_S.E (\e : num. if e = 2 then 0 else if e = 3 then 1 else e) |>
    : (num,num,num,num) gmor
End

(* aux for 3.30-c2: k'_0 as an arrow of the tagged category *)
Definition e330b_tk_def:
  e330b_tk = ((sf_S,sf_tS),(e330b_k,(e330b_G,e330b_tG)))
End

(* aux for 3.30-c2: G''_0 is a typed graph and k'_0 a typed morphism *)
Theorem e330b_typed:
  wf_graph sf_S /\ wf_graph e330b_G /\ is_typed_graph ME_TG e330b_G e330b_tG /\
  is_typed_gmor ME_TG sf_S sf_tS e330b_G e330b_tG e330b_k
Proof
  `wf_graph sf_S` by (simp[fagt_2_1_def, sf_S_def] >> rw[]) >>
  `wf_graph e330b_G` by (simp[fagt_2_1_def, e330b_G_def, sf_S_def] >> rw[]) >>
  `is_gmor sf_S e330b_G e330b_k` by
    (simp[fagt_2_4_def, e330b_G_def, sf_S_def, e330b_k_def, restrict_def] >> rw[]) >>
  `is_typed_graph ME_TG e330b_G e330b_tG` by
    (PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, ME_TG_def, e330b_G_def,
       e330b_tG_def, sf_S_def] >>
     SIMP_TAC (srw_ss()) [IN_INSERT, NOT_IN_EMPTY] >> rpt strip_tac >> rw[]) >>
  asm_rewrite_tac[fagt_2_6_mor_def] >> rpt conj_tac
  >- ACCEPT_TAC fagt_3_6_u1_aux_S_typed
  >> simp[sf_S_def, e330b_k_def, restrict_def, e330b_tG_def, sf_tS_def] >> rw[]
QED

(* aux for 3.30-c2: S, G''_0 and k'_0 elementwise *)
Theorem e330b_facts:
  (!x. x IN sf_S.V <=> x = 0 \/ x = 1 \/ x = 2 \/ x = 3) /\
  (!x. x IN sf_S.E <=> x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5) /\
  (!x. x IN e330b_G.V <=> x = 0 \/ x = 2 \/ x = 3) /\
  (!x. x IN e330b_G.E <=> x = 0 \/ x = 1 \/ x = 4 \/ x = 5) /\
  e330b_k.fV 0 = 0 /\ e330b_k.fV 1 = 0 /\ e330b_k.fV 2 = 2 /\ e330b_k.fV 3 = 3 /\
  e330b_k.fE 0 = 0 /\ e330b_k.fE 1 = 1 /\ e330b_k.fE 2 = 0 /\ e330b_k.fE 3 = 1 /\
  e330b_k.fE 4 = 4 /\ e330b_k.fE 5 = 5 /\
  sf_S.s 0 = 0 /\ sf_S.t 0 = 0 /\ sf_S.s 1 = 0 /\ sf_S.t 1 = 0 /\
  sf_S.s 2 = 1 /\ sf_S.t 2 = 1 /\ sf_S.s 3 = 1 /\ sf_S.t 3 = 1 /\
  sf_S.s 4 = 2 /\ sf_S.t 4 = 0 /\ sf_S.s 5 = 2 /\ sf_S.t 5 = 3 /\
  e330b_G.s = sf_S.s /\ e330b_G.t = sf_S.t
Proof
  simp[sf_S_def, e330b_G_def, e330b_k_def, restrict_def]
QED

(* aux for 3.30-c2: boundary {p_1, p_2} with their four loops, context {p} with its two loops *)
Theorem e330b_bd:
  (gbd2 sf_S e330b_G e330b_k).V = {0; 1} /\ (gbd2 sf_S e330b_G e330b_k).E = {0; 1; 2; 3} /\
  (gctx2 sf_S e330b_G e330b_k).V = {0} /\ (gctx2 sf_S e330b_G e330b_k).E = {0; 1}
Proof
  strip_assume_tac e330b_facts >>
  `gbd2E sf_S e330b_k = {0; 1; 2; 3}` by
    (PURE_REWRITE_TAC[gbd2E_def, EXTENSION] >> simp_tac (srw_ss()) [] >>
     asm_rewrite_tac[] >>
     simp_tac bool_ss [RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM,
                       UNWIND_THM2] >>
     gen_tac >> EQ_TAC >> strip_tac >> gvs[]) >>
  `(gbd2 sf_S e330b_G e330b_k).V = {0; 1}` by
    (PURE_REWRITE_TAC[gbd2_def, EXTENSION] >> simp_tac (srw_ss()) [] >>
     asm_rewrite_tac[IN_INSERT, NOT_IN_EMPTY] >>
     simp_tac bool_ss [RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM,
                       UNWIND_THM2, DISJ_IMP_THM, FORALL_AND_THM] >>
     gen_tac >> EQ_TAC >> strip_tac >> gvs[]) >>
  `(gbd2 sf_S e330b_G e330b_k).E = {0; 1; 2; 3}` by (qpat_x_assum `gbd2E _ _ = _` (SUBST1_TAC o SYM) >> simp[gbd2_def]) >>
  asm_rewrite_tac[] >>
  PURE_REWRITE_TAC[gctx2_def] >> simp_tac (srw_ss()) [EXTENSION] >>
  asm_rewrite_tac[IN_INSERT, NOT_IN_EMPTY] >>
  simp_tac bool_ss [RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM,
                    UNWIND_THM2, DISJ_IMP_THM, FORALL_AND_THM] >>
  conj_tac >> gen_tac >> EQ_TAC >> strip_tac >> gvs[]
QED

(* aux for 3.30-c2: a pushout of the tagged category of typed graphs is a pushout of graphs *)
Theorem e330b_po:
  !(A : (num,num) graph # (num,num,num,num) gmor) B Cc D x y z w.
    is_pushout (tag_cat (GraphsTG ME_TG)) (A,B,Cc,D) (x,y) (z,w) ==>
    ?x0 y0 z0 w0. x = (A,(x0,B)) /\ y = (A,(y0,Cc)) /\ z = (Cc,(z0,D)) /\ w = (B,(w0,D)) /\
      x0 IN (GraphsTG ME_TG).hom A B /\ y0 IN (GraphsTG ME_TG).hom A Cc /\
      z0 IN (GraphsTG ME_TG).hom Cc D /\ w0 IN (GraphsTG ME_TG).hom B D /\
      is_pushout Graphs (FST A,FST B,FST Cc,FST D) (x0,y0) (z0,w0)
Proof
  rpt strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
  qexistsl_tac [`m0`,`f0`,`n0`,`g0`] >> asm_rewrite_tac[] >>
  rpt conj_tac >> TRY (fs[fagt_2_16_def] >> NO_TAC) >>
  irule fagt_3_33_aux_18 >> rewrite_tac[INFINITE_NUM_UNIV] >> qexists_tac `ME_TG` >>
  asm_rewrite_tac[fagt_3_6_u1_aux_TG_wf]
QED

(* aux for 3.30-c2: there is no extension diagram over the productions of t and k'_0 *)
Theorem e330b_noext:
  !Gn Gn' kn.
    ~is_extension_diagram (tag_cat (GraphsTG ME_TG)) (tag_mono (GraphsTG ME_TG))
       (MAP FST e330_ts) (sf_S,sf_tS) (e330b_G,e330b_tG) e330b_tk Gn Gn' kn
Proof
  rpt gen_tac >>
  PURE_REWRITE_TAC[e330_ts_def, e330_st_def, listTheory.MAP, e330b_tk_def] >>
  ONCE_REWRITE_TAC[fagt_6_7_cases] >> simp_tac (srw_ss()) [] >>
  rpt strip_tac >> CCONTR_TAC >>
  pop_assum (strip_assume_tac o PURE_REWRITE_RULE [DE_MORGAN_THM, NOT_CLAUSES]) >>
  qpat_x_assum `is_direct_trans _ _ _ ((sf_S,sf_tS),_,_) _`
    (strip_assume_tac o PURE_REWRITE_RULE [fagt_5_2_def]) >>
  qpat_x_assum `is_pushout _ (_,_,_,(sf_S,sf_tS)) _ _` (strip_assume_tac o MATCH_MP e330b_po) >>
  qpat_x_assum `is_pushout _ (_,(sf_S,sf_tS),_,_) _ _` (strip_assume_tac o MATCH_MP e330b_po) >>
  fs[] >> rpt BasicProvers.VAR_EQ_TAC >>
  `step_facts sf_L sf_K (FST D) sf_S sf_l y0 x0' w0` by
    (qspecl_then [`sf_K`,`sf_L`,`FST D`,`sf_S`,`sf_l`,`y0`,`x0'`,`w0`] mp_tac fagt_3_11_aux_fwd >>
     asm_rewrite_tac[INFINITE_NUM_UNIV, fagt_3_10_c1_aux_2g] >> strip_tac) >>
  `gmor_inj (FST D) sf_S x0'` by
    (qpat_x_assum `step_facts _ _ _ _ _ _ _ _` mp_tac >>
     rewrite_tac[step_facts_def, fagt_2_4_inj_def] >> strip_tac >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  qspecl_then [`FST D`,`sf_S`,`FST D'`,`e330b_G`,`x0'`,`y0'`,`z0'`,`e330b_k`] mp_tac
    fagt_3_11_aux_fwd >>
  asm_rewrite_tac[INFINITE_NUM_UNIV] >> strip_tac >>
  `!b b'. (b = 0 /\ b' = 2) \/ (b = 2 /\ b' = 0) ==> ?a. a IN (FST D).E /\ x0'.fE a = b` by
    (rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
     qpat_x_assum `!b1 b2. b1 IN sf_S.E /\ _ ==> _` irule >>
     rewrite_tac[e330b_facts] >> simp_tac arith_ss [] >>
     TRY (qexists_tac `2` >> rewrite_tac[e330b_facts] >> simp_tac arith_ss [] >> NO_TAC) >>
     qexists_tac `0` >> rewrite_tac[e330b_facts] >> simp_tac arith_ss []) >>
  `is_typed_gmor ME_TG sf_L sf_tL sf_S sf_tS w0` by
    (qpat_x_assum `w0 IN _` mp_tac >> simp[GraphsTG_def]) >>
  `w0.fE 0 IN sf_S.E /\ sf_tS.fE (w0.fE 0) = sf_tL.fE 0` by
    (qpat_x_assum `is_typed_gmor _ sf_L _ _ _ w0` mp_tac >>
     simp_tac std_ss [fagt_2_6_mor_def, fagt_2_4_def] >> strip_tac >>
     `0 IN sf_L.E` by simp[sf_L_def] >> metis_tac[]) >>
  `w0.fE 0 = 0 \/ w0.fE 0 = 2` by
    (qpat_x_assum `w0.fE 0 IN _` mp_tac >> rewrite_tac[e330b_facts] >>
     qpat_x_assum `sf_tS.fE _ = _` mp_tac >>
     qabbrev_tac `e = w0.fE 0` >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
     fs[sf_tS_def, sf_tL_def]) >>
  `?c. c IN (FST D).E /\ x0'.fE c = w0.fE 0` by metis_tac[] >>
  qpat_x_assum `step_facts sf_L _ _ _ _ _ _ _` mp_tac >> rewrite_tac[step_facts_def] >> strip_tac >>
  `0 IN sf_L.E` by simp[sf_L_def] >>
  qpat_x_assum `!b c. b IN sf_L.E /\ c IN (FST D).E /\ _ ==> _`
    (qspecl_then [`0`,`c`] mp_tac) >>
  asm_rewrite_tac[] >> simp_tac (srw_ss()) [sf_K_def]
QED

(* aux for 3.30-c2: the boundary B, typed as a subgraph of S *)
Definition e330b_B_def:
  e330b_B = (gbd2 sf_S e330b_G e330b_k,
             gmor_comp (gbd2 sf_S e330b_G e330b_k) sf_tS (gmor_id (gbd2 sf_S e330b_G e330b_k)))
End

(* aux for 3.30-c2: the context C, typed as a subgraph of G''_0 *)
Definition e330b_C_def:
  e330b_C = (gctx2 sf_S e330b_G e330b_k,
             gmor_comp (gctx2 sf_S e330b_G e330b_k) e330b_tG (gmor_id (gctx2 sf_S e330b_G e330b_k)))
End

(* Claim 3.30-c2 p58 l1 | deps: Thm 3.28, Thm 3.29, Constr 3.27-u1, Ex 3.6, Def 3.9, Constr 3.6-u1 | proof: own *)
Theorem fagt_3_30_c2:
  (FST e330b_B).V = {0; 1} /\ (FST e330b_B).E = {0; 1; 2; 3} /\
  (FST e330b_C).V = {0} /\ (FST e330b_C).E = {0; 1} /\
  tg_boundary_context ME_TG (sf_S,sf_tS) (e330b_G,e330b_tG) e330b_tk e330b_B e330b_C
    (e330b_B,(gmor_id (FST e330b_B),(sf_S,sf_tS)))
    (e330b_B,(gbu2 sf_S e330b_G e330b_k,e330b_C))
    (e330b_C,(gmor_id (FST e330b_C),(e330b_G,e330b_tG))) /\
  (!D d0 dn. ~tg_consistent ME_TG e330_ts (sf_S,sf_tS) D (e7_H,e7_tH) d0 dn
                (e330b_G,e330b_tG) e330b_tk) /\
  !G5' k5. ~tg_extension_diagram ME_TG (MAP FST e330_ts) (sf_S,sf_tS) (e330b_G,e330b_tG)
              e330b_tk (e7_H,e7_tH) G5' k5
Proof
  `!G5' k5. ~tg_extension_diagram ME_TG (MAP FST e330_ts) (sf_S,sf_tS) (e330b_G,e330b_tG)
              e330b_tk (e7_H,e7_tH) G5' k5` by
    rewrite_tac[fagt_3_27_u1_typed_def, e330b_noext] >>
  `(FST e330b_B).V = {0; 1} /\ (FST e330b_B).E = {0; 1; 2; 3} /\
   (FST e330b_C).V = {0} /\ (FST e330b_C).E = {0; 1}` by
    simp[e330b_B_def, e330b_C_def, e330b_bd] >>
  `!D d0 dn. ~tg_consistent ME_TG e330_ts (sf_S,sf_tS) D (e7_H,e7_tH) d0 dn
                (e330b_G,e330b_tG) e330b_tk` by
    (rpt strip_tac >>
     qspecl_then [`ME_TG`,`e330_ts`,`(sf_S,sf_tS)`,`D`,`(e7_H,e7_tH)`,`d0`,`dn`,
                  `(e330b_G,e330b_tG)`,`e330b_tk`]
       mp_tac (CONJUNCT2 (MATCH_MP (Q.INST_TYPE [`:'v` |-> `:num`, `:'e` |-> `:num`] fagt_3_28)
                 (CONJ INFINITE_NUM_UNIV INFINITE_NUM_UNIV))) >>
     asm_rewrite_tac[fagt_3_6_u1_aux_TG_wf]) >>
  asm_rewrite_tac[] >>
  strip_assume_tac e330b_typed >>
  assume_tac fagt_3_6_u1_aux_S_typed >> assume_tac fagt_3_6_u1_aux_TG_wf >>
  `(sf_S,sf_tS) IN (GraphsTG ME_TG).obj /\ (e330b_G,e330b_tG) IN (GraphsTG ME_TG).obj /\
   e330b_k IN (GraphsTG ME_TG).hom (sf_S,sf_tS) (e330b_G,e330b_tG)` by
    simp[GraphsTG_def] >>
  mp_tac (MATCH_MP (Q.INST_TYPE [`:'v` |-> `:num`, `:'e` |-> `:num`, `:'vt` |-> `:num`,
                                 `:'et` |-> `:num`] e330_ipo)
            (CONJ INFINITE_NUM_UNIV INFINITE_NUM_UNIV)) >>
  disch_then (qspecl_then [`ME_TG`,`sf_S`,`sf_tS`,`e330b_G`,`e330b_tG`,`e330b_k`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  rewrite_tac[fagt_3_27_u1_tboundary_def, e330b_B_def, e330b_C_def, e330b_tk_def,
              pairTheory.FST]
QED
