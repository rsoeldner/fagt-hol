Theory agraph12_2c5

Ancestors agraph12_2c2 agraph4_11c8 agraph12_1 hlr7_2 agraph11_3 agraph9_21c3 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 12.2-c5: ground terms are terms over any variables *)
Theorem fagt_12_2_c5_aux_wf:
  !t. wf_term SIG (\s. EMPTY) t ==> wf_term SIG X t
Proof
  ho_match_mp_tac sigma_term_induction >>
  rw[wf_term_def] >> qexists_tac `w` >> fs[listTheory.EVERY_MEM]
QED

(* aux for 12.2-c5: ground terms lie in the carriers of T_DSIG(X) *)
Theorem fagt_12_2_c5_aux_in:
  !SIG X s t.
    t IN (term_alg SIG (\s. (EMPTY:'x set))).carrier s ==>
    t IN (term_alg SIG (X : 's -> 'x set)).carrier s
Proof
  rw[fagt_B_15_def, fagt_B_13_def] >> metis_tac[fagt_12_2_c5_aux_wf]
QED

(* aux for 12.2-c5: the inclusion T_DSIG -> T_DSIG(X) is a homomorphism *)
Theorem fagt_12_2_c5_aux_incl:
  !SIG (X : 's -> 'x set).
    wf_sig SIG ==>
    is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) (term_alg SIG X)
      (\s t. if t IN (term_alg SIG (\s. (EMPTY:'x set))).carrier s then t else ARB)
Proof
  rpt strip_tac >> simp[fagt_B_8_def, fagt_B_16_aux_alg] >> rpt conj_tac
  >- (rw[] >> metis_tac[fagt_12_2_c5_aux_in]) >>
  rpt strip_tac >>
  `(term_alg SIG (\s. (EMPTY:'x set))).opfn op args IN
     (term_alg SIG (\s. (EMPTY:'x set))).carrier s` by
    (`is_alg SIG (term_alg SIG (\s. (EMPTY:'x set)))` by simp[fagt_B_16_aux_alg] >>
     fs[fagt_B_7_def] >> metis_tac[]) >>
  `GENLIST (\i. if EL i args IN (term_alg SIG (\s. (EMPTY:'x set))).carrier (EL i w)
                then EL i args else ARB) (LENGTH w) = args` by
    simp[listTheory.LIST_EQ_REWRITE] >>
  simp[] >>
  `!i. i < LENGTH w ==> EL i args IN fagt_B_13 SIG (\s. (EMPTY:'x set)) (EL i w) /\
                        EL i args IN fagt_B_13 SIG X (EL i w)` by
    (rpt strip_tac >> fs[fagt_B_16_aux_car] >>
     metis_tac[fagt_12_2_c5_aux_in, fagt_B_16_aux_car]) >>
  `(term_alg SIG (\s. (EMPTY:'x set))).opfn op args =
     (if args = [] then TConst s op else TOp s op args) /\
   (term_alg SIG X).opfn op args =
     (if args = [] then TConst s op else TOp s op args)` by
    (conj_tac >> irule fagt_B_16_aux_opfn >> metis_tac[]) >>
  fs[]
QED

(* aux for 12.2-c5: a homomorphism out of T_DSIG(X) agrees with evaluation on ground terms *)
Theorem fagt_12_2_c5_aux_evc:
  !SIG (X : 's -> 'x set) D h s t.
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) D h /\
    t IN (term_alg SIG (\s. (EMPTY:'x set))).carrier s ==>
    eval_hom SIG D s t = h s t
Proof
  rpt strip_tac >>
  `is_alg SIG D` by fs[fagt_B_8_def] >>
  drule_then (qspec_then `X` assume_tac) fagt_12_2_c5_aux_incl >>
  drule_all fagt_B_11_c1_aux_8 >> strip_tac >>
  drule_all fagt_B_16_aux_evu >> strip_tac >>
  pop_assum (SUBST1_TAC o SYM) >> simp[]
QED

(* aux for 12.2-c5: with surjective evaluation no homomorphism out of T_DSIG(X) is injective *)
Theorem fagt_12_2_c5_aux_noinj:
  !SIG (X : 's -> 'x set) D h str m.
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) D h /\ str IN SIG.sorts /\ m IN X str /\
    (!s. SURJ (eval_hom SIG D s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (D.carrier s)) ==>
    ~INJ (h str) ((term_alg SIG X).carrier str) (D.carrier str)
Proof
  rpt strip_tac >>
  `TVar str m IN (term_alg SIG X).carrier str` by
    simp[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >>
  `h str (TVar str m) IN D.carrier str` by fs[fagt_B_8_def] >>
  `?t. t IN (term_alg SIG (\s. (EMPTY:'x set))).carrier str /\
       eval_hom SIG D str t = h str (TVar str m)` by metis_tac[SURJ_DEF] >>
  `eval_hom SIG D str t = h str t` by metis_tac[fagt_12_2_c5_aux_evc] >>
  `t IN (term_alg SIG X).carrier str` by metis_tac[fagt_12_2_c5_aux_in] >>
  `t = TVar str m` by metis_tac[INJ_DEF] >>
  fs[fagt_B_15_def, fagt_B_13_def, wf_term_def]
QED

(* aux for 12.2-c5: an M morphism of AGraphs_ATG is a bijective homomorphism on data *)
Theorem fagt_12_2_c5_aux_fromM:
  !SIG Sd zc TG P A tP G D tG m.
    (((P,A),tP),(m,((G,D),tG))) IN atg_M SIG Sd zc TG ==>
    is_hom SIG A D (SND m) /\ !s. BIJ (SND m s) (A.carrier s) (D.carrier s)
Proof
  rpt gen_tac >> simp[atg_M_def] >> strip_tac >>
  fs[fagt_8_10_typed_def, fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  gen_tac >> Cases_on `s IN SIG.sorts` >- simp[] >>
  `is_alg SIG A /\ is_alg SIG D` by fs[fagt_B_8_def] >>
  fs[fagt_B_7_def, BIJ_EMPTY]
QED

(* aux for 12.2-c5: an injective morphism of AGraphs_ATG, surjective on data, is in M *)
Theorem fagt_12_2_c5_aux_toM:
  !SIG Sd zc TG P A tP G D tG M.
    INJ zc SIG.sorts UNIV /\ M IN (AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG) /\ M IN agM0 SIG Sd zc TG /\
    (!s. SURJ (SND (FST (SND M)) s) (A.carrier s) (D.carrier s)) ==>
    M IN atg_M SIG Sd zc TG
Proof
  rpt gen_tac >> simp[fagt_12_2_c2_aux_hom] >> strip_tac >>
  gvs[agM0_def, inj_amor_def, atg_M_def, fagt_8_10_typed_def, fagt_8_10_def,
      fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def, BIJ_DEF] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 12.2-c5: a map agreeing with a composite of bijections is a bijection *)
Theorem fagt_12_2_c5_aux_bijc:
  !f g h A B C.
    BIJ f A B /\ BIJ g B C /\ (!x. x IN A ==> h x = g (f x)) ==> BIJ h A C
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 12.2-c5: on ground terms, evaluation in D factors through any T0 -> D *)
Theorem fagt_12_2_c5_aux_fac:
  !SIG T0 i0 D f s t.
    wf_sig SIG /\ is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    is_hom SIG T0 D f /\ t IN (term_alg SIG (\s. (EMPTY:'x set))).carrier s ==>
    eval_hom SIG D s t = f s (i0 s t)
Proof
  rpt strip_tac >>
  `is_alg SIG D` by fs[fagt_B_8_def] >>
  `(\s x. if x IN (term_alg SIG (\s. (EMPTY:'x set))).carrier s then f s (i0 s x) else ARB) =
   eval_hom SIG D` by
    (irule fagt_B_16_aux_evu >> simp[] >> irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  fs[FUN_EQ_THM] >> pop_assum (qspecl_then [`s`, `t`] mp_tac) >> simp[]
QED

(* M' = M of Def 8.10; "D is isomorphic to T_DSIG" read as: the evaluation T_DSIG -> D is bijective *)
(* Claim 12.2-c5 p239 l38 | deps: Def 12.1, Def 8.10, Claim 12.2-c2 | proof: book *)
Theorem fagt_12_2_c5:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Method mname str
   (X : 's -> 'x set) T0 i0 TX iX v e1 e2 m p tE tC a G D tG.
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    str IN Sd /\ m IN X str /\ p IN X str /\ m <> p /\ e1 <> e2 /\
    ((c122_empty Sd T0, T0), tE) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) IN
      (AGraphs_ATG SIG Sd zc TG).obj /\
    (FST tC).fVG v = Method /\ (FST tC).fENA e1 = mname /\ (FST tC).fENA e2 = mname /\
    a IN (AGraphs_ATG SIG Sd zc TG).hom
           ((c122_empty Sd T0, T0), tE)
           ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    (~(!s. BIJ (eval_hom SIG D s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (D.carrier s)) ==>
     agraph_con_sat SIG Sd zc TG (atg_M SIG Sd zc TG) ((G,D),tG)
       (con_atom ((c122_empty Sd T0, T0), tE)
          ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) a)) /\
    ((!s. BIJ (eval_hom SIG D s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (D.carrier s)) ==>
     ~agraph_con_sat SIG Sd zc TG (atg_M SIG Sd zc TG) ((G,D),tG)
        (con_atom ((c122_empty Sd T0, T0), tE)
           ((c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)), TX), tC) a))
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `Cg = c122_C Sd TX v e1 e2 (iX str (TVar str m)) (iX str (TVar str p)) :
                    ('eea,'eg,'ena,'s,'vg) egraph` >>
  `is_attr_graph SIG Sd G D` by
    fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >>
  `is_alg SIG D /\ Sd SUBSET SIG.sorts` by fs[fagt_8_4_def] >>
  `str IN SIG.sorts` by fs[SUBSET_DEF] >>
  `INJ zc SIG.sorts UNIV` by fs[fagt_8_7_atg_def] >>
  rewrite_tac[fagt_12_1_def] >> conj_tac
  >- (strip_tac >> irule fagt_12_2_c2_aux_vac >> asm_rewrite_tac[] >>
      rpt strip_tac >> qpat_x_assum `~_` mp_tac >> simp[] >>
      qpat_x_assum `p' IN (AGraphs_ATG SIG Sd zc TG).hom _ _` (strip_assume_tac o REWRITE_RULE [fagt_12_2_c2_aux_hom]) >>
      gvs[] >> drule fagt_12_2_c5_aux_fromM >> strip_tac >>
      gen_tac >>
      qspecl_then [`i0 s`, `SND m' s`, `eval_hom SIG D s`,
                   `(term_alg SIG (\s. (EMPTY:'x set))).carrier s`, `T0.carrier s`, `D.carrier s`]
        mp_tac fagt_12_2_c5_aux_bijc >> simp[] >> disch_then irule >>
      rpt strip_tac >> irule fagt_12_2_c5_aux_fac >> simp[] >> metis_tac[]) >>
  strip_tac >> rewrite_tac[fagt_7_2_def] >> strip_tac >>
  `!s. INJ (eval_hom SIG D s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (D.carrier s) /\
       SURJ (eval_hom SIG D s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (D.carrier s)` by
    metis_tac[BIJ_DEF] >>
  qspecl_then [`SIG`, `Sd`, `zc`,`TG`, `T0`, `i0`, `tE`, `G`, `D`, `tG`]
    mp_tac fagt_12_2_c2_aux_emb >>
  impl_tac >- simp[] >> strip_tac >>
  `p' IN atg_M SIG Sd zc TG` by
    (qspecl_then [`SIG`, `Sd`, `zc`,`TG`, `c122_empty Sd T0`, `T0`, `tE`, `G`, `D`, `tG`, `p'`]
       mp_tac fagt_12_2_c5_aux_toM >> simp[] >> disch_then irule >>
     qpat_x_assum `p' IN (AGraphs_ATG SIG Sd zc TG).hom _ _` (strip_assume_tac o REWRITE_RULE [fagt_12_2_c2_aux_hom]) >>
     gvs[] >>
     `is_hom SIG T0 D (SND m')` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
     rw[SURJ_DEF] >- fs[fagt_B_8_def] >>
     `?t. t IN (term_alg SIG (\s. (EMPTY:'x set))).carrier s /\ eval_hom SIG D s t = x` by
       (qpat_x_assum `!s. INJ _ _ _ /\ SURJ _ _ _`
          (qspec_then `s` (strip_assume_tac o REWRITE_RULE [SURJ_DEF])) >>
        metis_tac[]) >>
     qexists_tac `i0 s t` >> conj_tac
     >- (fs[fagt_B_8_def] >> metis_tac[])
     >- metis_tac[fagt_12_2_c5_aux_fac]) >>
  first_x_assum drule_all >> strip_tac >>
  qpat_x_assum `q IN (AGraphs_ATG SIG Sd zc TG).hom _ _` (strip_assume_tac o REWRITE_RULE [fagt_12_2_c2_aux_hom]) >>
  gvs[] >> drule fagt_12_2_c5_aux_fromM >> strip_tac >>
  qspecl_then [`SIG`, `term_alg SIG X`, `TX`, `D`, `SND m'`, `iX`] mp_tac fagt_B_11_c1_aux_8 >>
  impl_tac >- simp[] >> strip_tac >>
  qspecl_then [`SIG`, `X`, `D`,
               `\s x. if x IN (term_alg SIG X).carrier s then SND m' s (iX s x) else ARB`,
               `str`, `m`] mp_tac fagt_12_2_c5_aux_noinj >> simp[] >>
  `BIJ (\x. if x IN (term_alg SIG X).carrier str then SND m' str (iX str x) else ARB)
     ((term_alg SIG X).carrier str) (D.carrier str)` by
    (qspecl_then [`iX str`, `SND m' str`,
                  `\x. if x IN (term_alg SIG X).carrier str then SND m' str (iX str x) else ARB`,
                  `(term_alg SIG X).carrier str`, `TX.carrier str`, `D.carrier str`]
       mp_tac fagt_12_2_c5_aux_bijc >> simp[]) >>
  fs[BIJ_DEF]
QED
