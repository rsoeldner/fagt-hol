Theory agraph9_15c2

Ancestors agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_12 catA_28c3 catA_1 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 pred_set

(* aux for 9.15-c2: if m maps a node of L outside the image of g, no j has g o j = m *)
Theorem fagt_9_15_c2_aux_noj:
  !SIG Sd L D G g m j x.
    x IN (FST L).VG /\ (!y. y IN (FST D).VG ==> (FST g).fVG y <> (FST m).fVG x) /\
    j IN (AGraphs SIG Sd).hom L D ==>
    (AGraphs SIG Sd).comp L D G g j <> m
Proof
  rw[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >> strip_tac >>
  `(FST m).fVG x = (FST g).fVG ((FST j).fVG x)` by
    (pop_assum (SUBST1_TAC o SYM) >> simp[egmor_comp_def]) >>
  metis_tac[]
QED

(* aux for 9.15-c2: the same in AGraphs_ATG, in the shape Def 9.12 uses *)
Theorem fagt_9_15_c2_aux_noj_atg:
  !SIG Sd zc TG L D G g m j x.
    x IN (FST (FST L)).VG /\
    (!y. y IN (FST (FST D)).VG ==> (FST (FST (SND g))).fVG y <> (FST m).fVG x) /\
    j IN (AGraphs_ATG SIG Sd zc TG).hom L D ==>
    (AGraphs_ATG SIG Sd zc TG).comp L D G g j <> (L,(m,G))
Proof
  rw[fagt_8_8_def, fagt_A_28_c3_aux_3, fagt_A_28_c3_aux_4] >>
  simp[fagt_8_6_def, egmor_comp_def] >> strip_tac >>
  `(FST m).fVG x = (FST (FST (SND g))).fVG ((FST m').fVG x)` by
    (qpat_x_assum `_ = m` (SUBST1_TAC o SYM) >> simp[]) >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >> metis_tac[]
QED

(* aux for 9.15-c2: if m2 hits a node of H that g1 does not reach, the two steps are not sequentially independent *)
Theorem fagt_9_15_c2_aux_seq:
  !SIG Sd zc TG p1 Alg2 GL2 tL2 K2 R2 l2 r2 G m1 D1 k1 f1 H n1 g1 m2 D2 k2 f2 G' n2 g2 x.
    x IN GL2.VG /\
    (!y. y IN (FST (FST D1)).VG ==> (FST (FST (SND g1))).fVG y <> (FST m2).fVG x) ==>
    ~attr_seq_indep SIG Sd zc TG p1 (Alg2,(GL2,tL2),K2,R2,l2,r2) G
       (m1,D1,k1,f1,H,n1,g1) (m2,D2,k2,f2,G',n2,g2)
Proof
  rpt gen_tac >> strip_tac >> PairCases_on `p1` >> PairCases_on `K2` >>
  PairCases_on `R2` >> rw[fagt_9_12_seq_def] >>
  CCONTR_TAC >> fs[] >>
  drule_at (Pos last) fagt_9_15_c2_aux_noj_atg >> simp[] >> metis_tac[]
QED

(* Claim 9.15-c2 p192 l39 | deps: Ex 9.6, Def 9.12, Rem 9.13, Def 9.2 | proof: own *)
Theorem fagt_9_15_c2:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addClass_L,mm_addClass_tL) (mm_addClass_K,mm_addClass_tK)
    (mm_addClass_R,mm_addClass_tR) mm_addClass_k mm_addClass_k
    c915_AG1 (c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv) c915_AG1
    (c915_ob mm_T mm_addClass_F mm_addClass_typ {} {},
     (c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv, c915_AG1))
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_AG1) c915_AG2
    (c915_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. MM_it 5) c915_dv)
    (c915_AG1, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
                  (\v. v) (\e. e) (\x. x), c915_AG2)) /\
  !m3 D3 k3 f3 AG3 n3 g3.
    (FST m3).fVG (MM_it 2) = MM_it 4 ==>
    (!j. j IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
            ((mm_addParameter_L,mm_T),mm_addParameter_tL) c915_AG1 ==>
         (AGraphs_ATG mm_sig mm_SD I mm_TG).comp
           ((mm_addParameter_L,mm_T),mm_addParameter_tL) c915_AG1 c915_AG2
           (c915_AG1, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
                         (\v. v) (\e. e) (\x. x), c915_AG2)) j <>
         (((mm_addParameter_L,mm_T),mm_addParameter_tL),(m3,c915_AG2))) /\
    ~attr_seq_indep mm_sig mm_SD I mm_TG mm_addClass mm_addParameter c915_AG1
       (c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv, c915_AG1,
        (c915_ob mm_T mm_addClass_F mm_addClass_typ {} {},
         (c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv, c915_AG1)),
        (AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_AG1, c915_AG2,
        c915_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. MM_it 5) c915_dv,
        (c915_AG1, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
                      (\v. v) (\e. e) (\x. x), c915_AG2)))
       (m3,D3,k3,f3,AG3,n3,g3)
Proof
  `!y. y IN (FST (FST c915_AG1)).VG ==>
       (FST (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
               (\v. v) (\e. e) (\x. x))).fVG y <> MM_it 4` by
    simp[c915_AG1_def, c915_ob_def, c915_mor_def, c915_Fa_def, fagt_9_15_c1_aux_gr] >>
  `MM_it 2 IN (FST (FST ((mm_addParameter_L,mm_T),mm_addParameter_tL))).VG /\
   MM_it 2 IN mm_addParameter_L.VG` by
    simp[mm_addParameter_L_def, mm_addParameter_F_def, fagt_9_15_c1_aux_gr] >>
  conj_tac >- ACCEPT_TAC fagt_9_15_c1_aux_s2 >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`mm_sig`, `mm_SD`, `I`, `mm_TG`,
        `((mm_addParameter_L,mm_T),mm_addParameter_tL)`, `c915_AG1`, `c915_AG2`,
        `(c915_AG1, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
                      (\v. v) (\e. e) (\x. x), c915_AG2))`, `m3`, `j`, `MM_it 2`]
        mp_tac fagt_9_15_c2_aux_noj_atg >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp[c915_AG1_def, c915_ob_def, c915_mor_def, c915_Fa_def, fagt_9_15_c1_aux_gr, mm_addParameter_L_def, mm_addParameter_F_def] >> NO_TAC) >> ASM_SIMP_TAC std_ss []) >>
      ASM_REWRITE_TAC[])
  >> REWRITE_TAC[mm_addClass_def, mm_addParameter_def] >>
  irule fagt_9_15_c2_aux_seq >> qexists_tac `MM_it 2` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp[c915_AG1_def, c915_ob_def, c915_mor_def, c915_Fa_def, fagt_9_15_c1_aux_gr, mm_addParameter_L_def, mm_addParameter_F_def] >> NO_TAC) >> ASM_SIMP_TAC std_ss []
QED
