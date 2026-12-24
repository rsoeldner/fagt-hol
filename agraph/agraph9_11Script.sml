Theory agraph9_11

Ancestors agraph9_9 agraph9_2 agraph9_1 agraph9_8 agraph9_7 agraph11_3 agraph10_7 agraph8_16 agraph8_12 agraph8_11c4 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c8 agraph4_11c5 hlr4_26 hlr4_13 hlr4_4 hlr5_29 graph3_13 catA_1 catA_1b

(* aux for 9.11: the weak adhesive HLR property of AGraphs_ATG *)
Theorem fagt_9_11_aux_weak:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph).
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) ==>
    is_weak_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (atg_M SIG Sd zc TG)
Proof
  rpt strip_tac >> irule fagt_5_29_aux_adh_weak >> irule fagt_4_11_c5 >>
  asm_rewrite_tac[]
QED

(* aux for 9.11: AGraphs_ATG is a category *)
Theorem fagt_9_11_aux_cat:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph).
    is_attr_type_graph SIG Sd zc TG ==> is_category (AGraphs_ATG SIG Sd zc TG)
Proof
  rpt strip_tac >> REWRITE_TAC [fagt_8_8_def] >> irule fagt_11_3_aux_slice >>
  REWRITE_TAC [fagt_8_12_aux_cat] >> fs[fagt_8_7_atg_def, fagt_8_6_def]
QED

(* aux for 9.11: pushout (2) exists, since r is in M *)
Theorem fagt_9_11_aux_po2:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
     GL tL GK tK GR tR l r D k.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) /\
    is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r /\
    k IN (AGraphs_ATG SIG Sd zc TG).hom ((GK,Ad),tK) D /\
    D IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    ?H n g.
      is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GR,Ad),tR),D,H)
        ((((GK,Ad),tK),(r,((GR,Ad),tR))), k)
        (g, (((GR,Ad),tR),(n,H)))
Proof
  rpt strip_tac >>
  `is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GR,Ad) tR r` by fs[fagt_9_1_def] >>
  `is_typed_attr_gmor SIG Sd zc TG (GK,Ad) tK (GR,Ad) tR r` by
    fs[fagt_8_10_typed_def] >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `(((GK,Ad),tK),(r,((GR,Ad),tR))) IN
     (AGraphs_ATG SIG Sd zc TG).hom ((GK,Ad),tK) ((GR,Ad),tR)` by
    simp[fagt_4_11_c8_aux_hom] >>
  `((GK,Ad),tK) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   ((GR,Ad),tR) IN (AGraphs_ATG SIG Sd zc TG).obj` by
    (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd zc TG).hom _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_8_8_def, fagt_A_5_def]) >>
     simp[fagt_8_8_def, fagt_A_5_def] >> gvs[]) >>
  `is_weak_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (atg_M SIG Sd zc TG)` by
    metis_tac[fagt_9_11_aux_weak] >>
  qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (assume_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
  first_x_assum (qspecl_then [`((GK,Ad),tK)`,`((GR,Ad),tR)`,`D`,
    `(((GK,Ad),tK),(r,((GR,Ad),tR)))`,`k`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> disj1_tac >> simp[fagt_4_11_c8_aux_memM]) >>
  strip_tac >>
  `?H0 tH. D' = (H0,tH)` by metis_tac[pairTheory.pair_CASES] >>
  BasicProvers.VAR_EQ_TAC >>
  `g' IN (AGraphs_ATG SIG Sd zc TG).hom ((GR,Ad),tR) (H0,tH)` by
    (qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `g' IN _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz])) >>
  BasicProvers.VAR_EQ_TAC >>
  metis_tac[]
QED

(* Fact 9.11 p190 l9 | deps: Def 9.1, Def 9.2, Def 9.7, Fact 9.9, Fact 8.12, Def 8.10, Thm 11.11, Thm 4.26, Def A.17 | proof: own *)
Theorem fagt_9_11:
  (INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
   INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) ==>
   !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
      GL tL GK tK GR tR l r G m.
     is_attr_type_graph SIG Sd zc TG /\
     (((GL,Ad),tL),(m,G)) IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Ad),tL) G /\
     attr_applicable SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r G m ==>
     (?D k f H n g. attr_dpo_step SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g) /\
     (!D k f H n g D' k' f' H' n' g'.
        attr_dpo_step SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g /\
        attr_dpo_step SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r G m D' k' f' H' n' g' ==>
        ?i j. iso (AGraphs_ATG SIG Sd zc TG) D D' i /\
              iso (AGraphs_ATG SIG Sd zc TG) H H' j /\
              (AGraphs_ATG SIG Sd zc TG).comp ((GK,Ad),tK) D D' i k = k' /\
              (AGraphs_ATG SIG Sd zc TG).comp D D' G f' i = f /\
              (AGraphs_ATG SIG Sd zc TG).comp ((GR,Ad),tR) H H' j (((GR,Ad),tR),(n,H)) =
                (((GR,Ad),tR),(n',H')) /\
              (AGraphs_ATG SIG Sd zc TG).comp D H H' j g =
                (AGraphs_ATG SIG Sd zc TG).comp D D' H' g' i))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_9_11_aux_cat] >>
  `is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r` by
    fs[fagt_9_7_def] >>
  `is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GL,Ad) tL l` by fs[fagt_9_1_def] >>
  conj_tac
  >- (qpat_x_assum `attr_applicable _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [fagt_9_7_def]) >>
      `k IN (AGraphs_ATG SIG Sd zc TG).hom ((GK,Ad),tK) D /\
       D IN (AGraphs_ATG SIG Sd zc TG).obj` by
        (qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
         asm_rewrite_tac[]) >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ad`,`GL`,`tL`,`GK`,`tK`,`GR`,`tR`,`l`,`r`,`D`,`k`]
        mp_tac fagt_9_11_aux_po2 >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      qexistsl_tac [`D`,`k`,`f`,`H`,`n`,`g`] >>
      simp[fagt_9_2_def] >> asm_rewrite_tac[])
  >> rpt gen_tac >> strip_tac >>
  `is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GL,Ad),tL),D,G)
     ((((GK,Ad),tK),(l,((GL,Ad),tL))), k) (f, (((GL,Ad),tL),(m,G))) /\
   is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GL,Ad),tL),D',G)
     ((((GK,Ad),tK),(l,((GL,Ad),tL))), k') (f', (((GL,Ad),tL),(m,G))) /\
   is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GR,Ad),tR),D,H)
     ((((GK,Ad),tK),(r,((GR,Ad),tR))), k) (g, (((GR,Ad),tR),(n,H))) /\
   is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GR,Ad),tR),D',H')
     ((((GK,Ad),tK),(r,((GR,Ad),tR))), k') (g', (((GR,Ad),tR),(n',H')))` by
    fs[fagt_9_2_def] >>
  `?i. iso (AGraphs_ATG SIG Sd zc TG) D D' i /\
       (AGraphs_ATG SIG Sd zc TG).comp ((GK,Ad),tK) D D' i k = k' /\
       (AGraphs_ATG SIG Sd zc TG).comp D D' G f' i = f` by
    (irule fagt_9_9_aux_9 >> asm_rewrite_tac[] >>
     qexistsl_tac [`((GL,Ad),tL)`,`(((GK,Ad),tK),(l,((GL,Ad),tL)))`,
                   `(((GL,Ad),tL),(m,G))`] >>
     asm_rewrite_tac[fagt_4_11_c8_aux_memM]) >>
  pop_assum strip_assume_tac >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`((GK,Ad),tK)`,`((GR,Ad),tR)`,`D`,`D'`,`H`,`H'`,
               `(((GK,Ad),tK),(r,((GR,Ad),tR)))`,`k`,`k'`,`g`,
               `(((GR,Ad),tR),(n,H))`,`g'`,`(((GR,Ad),tR),(n',H'))`,`i`]
    mp_tac fagt_3_13_aux_unique >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >> qexistsl_tac [`i`,`x`] >> asm_rewrite_tac[]
QED
