Theory agraph10_20c1c1a

Ancestors agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_4c3a agraph10_2 agraph9_11 agraph9_7 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph4_11c9 agraph8_7 hlr7_18c1 hlr5_23d graph2_3b catA_1b catA_1 pred_set

(* aux for 10.20-c1: a direct transformation may start from an isomorphic object *)
Theorem fagt_10_20_c1_aux_c1_src:
  !SIG Sd zc TG Ad GL tL GK tK GR tR l r G0 G i m0 m D k f H n g.
    attr_dpo_step SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r G0 m0 D k f H n g /\
    iso (AGraphs_ATG SIG Sd zc TG) G0 G i /\
    (AGraphs_ATG SIG Sd zc TG).comp ((GL,Ad),tL) G0 G i (((GL,Ad),tL),(m0,G0)) =
      (((GL,Ad),tL),(m,G)) ==>
    attr_dpo_step SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r G m D k
      ((AGraphs_ATG SIG Sd zc TG).comp D G0 G i f) H n g
Proof
  rpt gen_tac >> REWRITE_TAC[fagt_9_2_def] >> strip_tac >>
  `G0 IN (AGraphs_ATG SIG Sd zc TG).obj` by fs[fagt_A_9_def] >>
  drule fagt_4_11_c9_aux_cat >> strip_tac >>
  drule_then (drule_at (Pos last)) (cj 2 fagt_A_18_c1) >> disch_then drule >>
  asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[] >>
  imp_res_tac fagt_5_23_aux_po_parts
QED

(* aux for 10.20-c1: a pullback stays one when a side object is replaced along an iso *)
Theorem fagt_10_20_c1_aux_c1_pbside:
  !(C : ('o,'m) cat) N B B0 Cc D f g f' g' b bi.
    is_category C /\ is_pullback C (N,B0,Cc,D) (f,g) (f',g') /\ B IN C.obj /\
    b IN C.hom B B0 /\ bi IN C.hom B0 B /\
    C.comp B0 B B0 b bi = C.id B0 /\ C.comp B B0 B bi b = C.id B ==>
    is_pullback C (N,B,Cc,D) (f, C.comp B B0 D g b) (C.comp N B0 B bi f', g')
Proof
  rpt gen_tac >> strip_tac >> drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  qpat_x_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE[fagt_A_22_def]) >>
  REWRITE_TAC[fagt_A_22_def] >>
  `C.comp B B0 D g b IN C.hom B D /\ C.comp N B0 B bi f' IN C.hom N B` by metis_tac[] >>
  asm_rewrite_tac[] >> conj_tac
  >- (`C.comp N B D (C.comp B B0 D g b) (C.comp N B0 B bi f') =
       C.comp N B0 D g (C.comp N B B0 b (C.comp N B0 B bi f'))` by metis_tac[] >>
      `C.comp N B B0 b (C.comp N B0 B bi f') = C.comp N B0 B0 (C.comp B0 B B0 b bi) f'` by
        metis_tac[] >>
      metis_tac[])
  >> rpt strip_tac >>
  `C.comp X B B0 b h IN C.hom X B0` by metis_tac[] >>
  `C.comp X B D (C.comp B B0 D g b) h = C.comp X B0 D g (C.comp X B B0 b h)` by metis_tac[] >>
  `!x. x IN C.hom X N ==>
       (C.comp X N B (C.comp N B0 B bi f') x = h <=> C.comp X N B0 f' x = C.comp X B B0 b h)` by
    (rpt strip_tac >>
     `C.comp X N B0 f' x IN C.hom X B0` by metis_tac[] >>
     `C.comp X N B (C.comp N B0 B bi f') x = C.comp X B0 B bi (C.comp X N B0 f' x)` by
       metis_tac[] >>
     pop_assum SUBST1_TAC >> eq_tac >> strip_tac
     >- (qpat_x_assum `_ = h` (SUBST1_TAC o SYM) >>
         `C.comp X B B0 b (C.comp X B0 B bi (C.comp X N B0 f' x)) =
          C.comp X B0 B0 (C.comp B0 B B0 b bi) (C.comp X N B0 f' x)` by metis_tac[] >>
         metis_tac[])
     >> asm_rewrite_tac[] >>
     `C.comp X B0 B bi (C.comp X B B0 b h) = C.comp X B B (C.comp B B0 B bi b) h` by
       metis_tac[] >>
     metis_tac[]) >>
  first_x_assum (qspecl_then [`X`,`C.comp X B B0 b h`,`k`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  REWRITE_TAC[EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 10.20-c1: a pullback stays one when the common codomain is replaced along an iso *)
Theorem fagt_10_20_c1_aux_c1_pbcod:
  !(C : ('o,'m) cat) N B Cc D D' f g f' g' d.
    is_category C /\ is_pullback C (N,B,Cc,D) (f,g) (f',g') /\ iso C D D' d ==>
    is_pullback C (N,B,Cc,D') (C.comp Cc D D' d f, C.comp B D D' d g) (f',g')
Proof
  rpt gen_tac >> strip_tac >> drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  qpat_x_assum `iso _ _ _ _` (strip_assume_tac o REWRITE_RULE[fagt_A_9_def]) >>
  qpat_x_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE[fagt_A_22_def]) >>
  REWRITE_TAC[fagt_A_22_def] >>
  `C.comp Cc D D' d f IN C.hom Cc D' /\ C.comp B D D' d g IN C.hom B D'` by metis_tac[] >>
  asm_rewrite_tac[] >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[] >>
  `C.comp X Cc D f k IN C.hom X D /\ C.comp X B D g h IN C.hom X D` by metis_tac[] >>
  `C.comp X D D' d (C.comp X Cc D f k) = C.comp X D D' d (C.comp X B D g h)` by metis_tac[] >>
  `!y. y IN C.hom X D ==> C.comp X D' D j (C.comp X D D' d y) = y` by
    (rpt strip_tac >>
     `C.comp X D' D j (C.comp X D D' d y) = C.comp X D D (C.comp D D' D j d) y` by metis_tac[] >>
     metis_tac[]) >>
  metis_tac[]
QED

(* aux for 10.20-c1: a commuting square of isos, with both isos inverted *)
Theorem fagt_10_20_c1_aux_c1_sq:
  !(C : ('o,'m) cat) D D' H H' a ai b bi g g'.
    is_category C /\ D IN C.obj /\ D' IN C.obj /\ H IN C.obj /\ H' IN C.obj /\
    a IN C.hom D D' /\ ai IN C.hom D' D /\ b IN C.hom H H' /\ bi IN C.hom H' H /\
    g IN C.hom D H /\ g' IN C.hom D' H' /\
    C.comp D' D D' a ai = C.id D' /\ C.comp H H' H bi b = C.id H /\
    C.comp D H H' b g = C.comp D D' H' g' a ==>
    C.comp D' D H g ai = C.comp D' H' H bi g'
Proof
  rpt strip_tac >> drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  `C.comp D' D H g ai IN C.hom D' H` by metis_tac[] >>
  `C.comp D' D H' (C.comp D H H' b g) ai = g'` by metis_tac[] >>
  `C.comp D' H H' b (C.comp D' D H g ai) = g'` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 10.20-c1: two equal composites into P' stay equal along b : P' -> P, with g o ai = b o g' *)
Theorem fagt_10_20_c1_aux_c1_tri:
  !(C : ('o,'m) cat) N D D' E P P' ai b g g' f v z w.
    is_category C /\ N IN C.obj /\ D IN C.obj /\ D' IN C.obj /\ E IN C.obj /\ P IN C.obj /\ P' IN C.obj /\
    ai IN C.hom D' D /\ b IN C.hom P' P /\ g IN C.hom D P /\ g' IN C.hom D' P' /\
    f IN C.hom E P' /\ z IN C.hom N D' /\ w IN C.hom N E /\
    C.comp D' D P g ai = C.comp D' P' P b g' /\
    C.comp N D' P' g' z = C.comp N E P' f w /\ C.comp E P' P b f = v ==>
    C.comp N D P g (C.comp N D' D ai z) = C.comp N E P v w
Proof
  rpt strip_tac >> drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  `C.comp N D P g (C.comp N D' D ai z) = C.comp N D' P (C.comp D' D P g ai) z` by metis_tac[] >>
  `C.comp N D' P (C.comp D' P' P b g') z = C.comp N P' P b (C.comp N D' P' g' z)` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 10.20-c1: two steps with the same match: the isos between contexts and results, with inverses *)
Theorem fagt_10_20_c1_aux_c1_uniq:
  !A GL tL GK tK GR tR l r G m D k f H n g D' k' f' H' n' g'.
    attr_dpo_step mm_sig mm_SD I mm_TG A (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g /\
    attr_dpo_step mm_sig mm_SD I mm_TG A (GL,tL) (GK,tK) (GR,tR) l r G m D' k' f' H' n' g' ==>
    ?a ai b.
      a IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D D' /\ ai IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D' D /\ iso (AGraphs_ATG mm_sig mm_SD I mm_TG) H' H b /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D' D D' a ai = (AGraphs_ATG mm_sig mm_SD I mm_TG).id D' /\ (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D D' D ai a = (AGraphs_ATG mm_sig mm_SD I mm_TG).id D /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D D' G f' a = f /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D' D H g ai = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D' H' H b g'
Proof
  rpt strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `is_attr_type_graph mm_sig mm_SD I mm_TG` by simp[fagt_9_6_u1_aux_atg] >>
  `(((GL,A),tL),(m,G)) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((GL,A),tL) G /\
   attr_applicable mm_sig mm_SD I mm_TG A (GL,tL) (GK,tK) (GR,tR) l r G m` by
    (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_9_2_def]) >>
     asm_rewrite_tac[fagt_9_7_def] >> qexistsl_tac [`D`,`k`,`f`] >> first_assum ACCEPT_TAC) >>
  mp_tac (INST_TYPE [``:'vg`` |-> ``:mm_el``, ``:'eg`` |-> ``:mm_el``, ``:'ena`` |-> ``:mm_el``,
    ``:'eea`` |-> ``:mm_el``, ``:'s`` |-> ``:mm_el``, ``:'o`` |-> ``:dsig_op``] fagt_9_11) >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`A`,`GL`,`tL`,`GK`,`tK`,`GR`,`tR`,`l`,`r`,`G`,`m`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`D`,`k`,`f`,`H`,`n`,`g`,`D'`,`k'`,`f'`,`H'`,`n'`,`g'`] mp_tac o CONJUNCT2) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  imp_res_tac fagt_10_20_c1_aux_legs >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `iso _ _ _ _` (strip_assume_tac o REWRITE_RULE[fagt_A_9_def])) >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  qexistsl_tac [`i`,`j''`,`j'`] >> asm_rewrite_tac[fagt_A_9_def] >> conj_tac
  >- (qexists_tac `j` >> asm_rewrite_tac[]) >>
  irule fagt_10_20_c1_aux_c1_sq >> asm_rewrite_tac[] >>
  qexistsl_tac [`i`,`j`] >> asm_rewrite_tac[]
QED

(* aux for 10.20-c1: strict joins built from steps from an isomorphic overlap Q' join the given pair *)
Theorem fagt_10_20_c1_aux_c1_join:
  !A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
   A3 GL3 tL3 GK3 tK3 GR3 tR3 l3 r3 A4 GL4 tL4 GK4 tK4 GR4 tR4 l4 r4
   A5 GL5 tL5 GK5 tK5 GR5 tR5 l5 r5
   Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2
   Q' i a1 D1' k1' f1' P1' n1' g1' a2 D2' k2' f2' P2' n2' g2'
   m3 E3 k3 f3 X1 n3 g3 m4 E4 k4 f4 X n4 g4 m5 E5 k5 f5 n5 g5
   N3 d3 d4 N z1 z2 z3 z4.
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q o1 D1 k1 f1 P1 n1 g1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q o2 D2 k2 f2 P2 n2 g2 /\
    iso (AGraphs_ATG mm_sig mm_SD I mm_TG) Q' Q i /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((GL1,A1),tL1) Q' Q i (((GL1,A1),tL1),(a1,Q')) = (((GL1,A1),tL1),(o1,Q)) /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((GL2,A2),tL2) Q' Q i (((GL2,A2),tL2),(a2,Q')) = (((GL2,A2),tL2),(o2,Q)) /\
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q' a1 D1' k1' f1' P1' n1' g1' /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q' a2 D2' k2' f2' P2' n2' g2' /\
    attr_dpo_step mm_sig mm_SD I mm_TG A3 (GL3,tL3) (GK3,tK3) (GR3,tR3) l3 r3 P1' m3 E3 k3 f3 X1 n3 g3 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A4 (GL4,tL4) (GK4,tK4) (GR4,tR4) l4 r4 X1 m4 E4 k4 f4 X n4 g4 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A5 (GL5,tL5) (GK5,tK5) (GR5,tR5) l5 r5 P2' m5 E5 k5 f5 X n5 g5 /\
    is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (N3,E4,E3,X1) (g3,f4) (d4,d3) /\
    is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (N,D1',D2',Q') (f2',f1') (z1,z2) /\
    z3 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom N N3 /\ z4 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom N E5 /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D1' P1' g1' z1 = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N N3 P1' ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp N3 E3 P1' f3 d3) z3 /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D2' P2' g2' z2 = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N E5 P2' f5 z4 /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N N3 X ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp N3 E4 X g4 d4) z3 = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N E5 X g5 z4 ==>
    c1020_sj Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)
      [(A3,(GL3,tL3),(GK3,tK3),(GR3,tR3),l3,r3); (A4,(GL4,tL4),(GK4,tK4),(GR4,tR4),l4,r4)]
      [(A5,(GL5,tL5),(GK5,tK5),(GR5,tR5),l5,r5)]
Proof
  rpt gen_tac >> strip_tac >>
  `attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q o1 D1' k1'
     ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp D1' Q' Q i f1') P1' n1' g1' /\
   attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q o2 D2' k2'
     ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp D2' Q' Q i f2') P2' n2' g2'` by
    (conj_tac >> irule fagt_10_20_c1_aux_c1_src >> asm_rewrite_tac[]
     >- (qexists_tac `a1` >> asm_rewrite_tac[]) >> qexists_tac `a2` >> asm_rewrite_tac[]) >>
  `?a ai b. a IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D1 D1' /\ ai IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D1' D1 /\ iso (AGraphs_ATG mm_sig mm_SD I mm_TG) P1' P1 b /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D1' D1 D1' a ai = (AGraphs_ATG mm_sig mm_SD I mm_TG).id D1' /\ (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D1 D1' D1 ai a = (AGraphs_ATG mm_sig mm_SD I mm_TG).id D1 /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D1 D1' Q ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp D1' Q' Q i f1') a = f1 /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D1' D1 P1 g1 ai = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D1' P1' P1 b g1'` by
    (irule fagt_10_20_c1_aux_c1_uniq >> metis_tac[]) >>
  `?c ci d. c IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D2 D2' /\ ci IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D2' D2 /\ iso (AGraphs_ATG mm_sig mm_SD I mm_TG) P2' P2 d /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D2' D2 D2' c ci = (AGraphs_ATG mm_sig mm_SD I mm_TG).id D2' /\ (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D2 D2' D2 ci c = (AGraphs_ATG mm_sig mm_SD I mm_TG).id D2 /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D2 D2' Q ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp D2' Q' Q i f2') c = f2 /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D2' D2 P2 g2 ci = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D2' P2' P2 d g2'` by
    (irule fagt_10_20_c1_aux_c1_uniq >> metis_tac[]) >>
  `?m3'. (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((GL3,A3),tL3) P1' P1 b (((GL3,A3),tL3),(m3,P1')) = (((GL3,A3),tL3),(m3',P1))` by
    simp[fagt_10_20_c1_aux_xcomp] >>
  `?m5'. (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((GL5,A5),tL5) P2' P2 d (((GL5,A5),tL5),(m5,P2')) = (((GL5,A5),tL5),(m5',P2))` by
    simp[fagt_10_20_c1_aux_xcomp] >>
  `attr_dpo_step mm_sig mm_SD I mm_TG A3 (GL3,tL3) (GK3,tK3) (GR3,tR3) l3 r3 P1 m3' E3 k3
     ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp E3 P1' P1 b f3) X1 n3 g3` by
    (irule fagt_10_20_c1_aux_c1_src >> asm_rewrite_tac[] >> qexists_tac `m3` >> asm_rewrite_tac[]) >>
  `attr_dpo_step mm_sig mm_SD I mm_TG A5 (GL5,tL5) (GK5,tK5) (GR5,tR5) l5 r5 P2 m5' E5 k5
     ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp E5 P2' P2 d f5) X n5 g5` by
    (irule fagt_10_20_c1_aux_c1_src >> asm_rewrite_tac[] >> qexists_tac `m5` >> asm_rewrite_tac[]) >>
  qpat_assum `attr_dpo_step _ _ _ _ A3 _ _ _ _ _ P1 _ _ _ _ _ _ _` (fn t1 =>
    qpat_assum `attr_dpo_step _ _ _ _ A4 _ _ _ _ _ X1 _ _ _ _ _ _ _` (fn t2 =>
      qpat_assum `is_pullback _ (N3,_,_,_) _ _` (fn t3 =>
        assume_tac (MATCH_MP fagt_10_4_c3_aux_two (LIST_CONJ [t1,t2,t3]))))) >>
  qpat_assum `attr_dpo_step _ _ _ _ A5 _ _ _ _ _ P2 _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_span1) >>
  imp_res_tac fagt_10_20_c1_aux_legs >>
  rpt (qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac) >>
  qpat_assum `is_pullback _ (N3,_,_,_) _ _` (strip_assume_tac o cj 1 o REWRITE_RULE[fagt_A_22_def]) >>
  qpat_assum `is_pullback _ (N3,_,_,_) _ _` (strip_assume_tac o REWRITE_RULE[fagt_A_22_def]) >>
  qpat_assum `is_pullback _ (N,_,_,_) _ _` (strip_assume_tac o REWRITE_RULE[fagt_A_22_def]) >>
  qpat_x_assum `is_pullback _ (N3,_,_,_) _ _` kall_tac >>
  rpt (qpat_x_assum `!X. _` kall_tac) >>
  `is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (N,D1,D2,Q) (f2,f1) ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D1' D1 ai z1, (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D2' D2 ci z2)` by
    (`is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (N,D1',D2',Q) ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp D2' Q' Q i f2', (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D1' Q' Q i f1') (z1,z2)` by
       (irule fagt_10_20_c1_aux_c1_pbcod >> asm_rewrite_tac[]) >>
     `is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (N,D1,D2',Q) ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp D2' Q' Q i f2', f1) ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D1' D1 ai z1, z2)` by
       (qpat_x_assum `_ = f1` (SUBST1_TAC o SYM) >>
        irule fagt_10_20_c1_aux_c1_pbside >> asm_rewrite_tac[]) >>
     irule fagt_2_25_c1_aux_pb_swap >>
     qpat_x_assum `_ = f2` (SUBST1_TAC o SYM) >>
     irule fagt_10_20_c1_aux_c1_pbside >> asm_rewrite_tac[] >>
     irule fagt_2_25_c1_aux_pb_swap >> asm_rewrite_tac[]) >>
  rewrite_tac[c1020_sj_def] >>
  qmatch_asmsub_abbrev_tac `attr_derived_span _ _ _ _ ts3 P1 N3 X _ _` >>
  qexistsl_tac [`X`,`ts3`,`ts`,`N3`,`E5`,`(AGraphs_ATG mm_sig mm_SD I mm_TG).comp N3 E3 P1 ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp E3 P1' P1 b f3) d3`,
    `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp N3 E4 X g4 d4`,`(AGraphs_ATG mm_sig mm_SD I mm_TG).comp E5 P2' P2 d f5`,`g5`,`N`,
    `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D1' D1 ai z1`,`(AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D2' D2 ci z2`,`z3`,`z4`] >>
  asm_rewrite_tac[] >>
  `MAP FST ts3 = [(A3,(GL3,tL3),(GK3,tK3),(GR3,tR3),l3,r3); (A4,(GL4,tL4),(GK4,tK4),(GR4,tR4),l4,r4)]` by
    simp[Abbr `ts3`] >>
  asm_rewrite_tac[] >>
  `b IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom P1' P1 /\ d IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom P2' P2` by
    (rpt (qpat_x_assum `iso _ _ _ _` (strip_assume_tac o REWRITE_RULE[fagt_A_9_def])) >>
     asm_rewrite_tac[]) >>
  conj_tac
  >- (irule fagt_10_20_c1_aux_c1_tri >> asm_rewrite_tac[] >>
      qexistsl_tac [`P1'`,`b`,`(AGraphs_ATG mm_sig mm_SD I mm_TG).comp N3 E3 P1' f3 d3`,`g1'`] >> asm_rewrite_tac[] >>
      qpat_x_assum `is_category _` (strip_assume_tac o MATCH_MP fagt_7_18_c1_aux_laws) >>
      conj_tac
      >- (CONV_TAC SYM_CONV >> first_assum irule >> asm_rewrite_tac[]) >>
      first_assum irule >> asm_rewrite_tac[])
  >> irule fagt_10_20_c1_aux_c1_tri >> asm_rewrite_tac[] >>
  qexistsl_tac [`P2'`,`d`,`f5`,`g2'`] >> asm_rewrite_tac[]
QED
