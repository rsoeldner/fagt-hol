Theory graph3_25c1

Ancestors graph3_23c1 graph3_22 graph3_21c2 graph3_17c2 graph3_21u1 graph3_6c6 graph3_6c5 graph3_6c4 graph3_6c3 graph3_6u1 hlr7_1c1 hlr7_1c5 hlr5_18 hlr5_16 hlr5_9 hlr5_2 hlr5_1 hlr4_18 agraph11_11 graph3_2 graph3_1 graph2_2 graph2_1 catA_1 pred_set

(* aux for 3.25-c1: a typed graph morphism f : A -> B as an arrow of tag_cat (GraphsTG TG) *)
Definition c325_tm_def:
  c325_tm A f B = (A,(f,B))
End

(* aux for 3.25-c1: a typed direct transformation is one of tag_cat (GraphsTG TG) over trgtg_M *)
Theorem c325_step:
  !TG (L : (num,num) graph) tL K tK R tR l r G tG m D tD k f H tH n g.
    tdpo_step TG L tL K tK R tR l r G tG m D tD k f H tH n g ==>
    is_direct_trans (tag_cat (GraphsTG TG)) (trgtg_M TG)
      ((L,tL),(K,tK),(R,tR),c325_tm (K,tK) l (L,tL),c325_tm (K,tK) r (R,tR))
      ((G,tG),(D,tD),(H,tH))
      (c325_tm (L,tL) m (G,tG), c325_tm (K,tK) k (D,tD), c325_tm (R,tR) n (H,tH),
       c325_tm (D,tD) f (G,tG), c325_tm (D,tD) g (H,tH))
Proof
  rw[c325_tm_def, tdpo_step_def, fagt_5_2_def, fagt_5_1_def, fagt_11_11_aux_6,
     fagt_11_11_aux_1, trgtg_M_def, is_tprod_def] >>
  fs[fagt_2_16_def, GraphsTG_def]
QED

(* aux for 3.25-c1: enter+setFlag of Ex 3.23 as a direct typed transformation *)
Theorem c325_par_step:
  tdpo_step ME_TG c323_L c323_tL c323_K c323_tK c323_R c323_tR c323_l c323_r
    t1_H t1_tH c323_m c323_D c323_tD c323_k c323_f e6_H e6_tH c323_n c323_g
Proof
  assume_tac c323_tprod >> assume_tac c323_typed >> assume_tac c323_pos >>
  fs[tdpo_step_def, GraphsTG_def]
QED

(* aux for 3.25-c1: the components of the parallel match and comatch *)
Theorem c325_split:
  gmor_comp en_L c323_m (c71_inj c323_pc c323_pc en_L) = e5_m /\
  gmor_comp sf_L c323_m (c71_inj2 c323_pc c323_pc sf_L) = e6_m /\
  gmor_comp en_R c323_n (c71_inj c323_pc c323_pc en_R) = e5_n /\
  gmor_comp sf_R c323_n (c71_inj2 c323_pc c323_pc sf_R) = e6_n
Proof
  assume_tac fagt_3_6_u1_aux_enter_tprod >> assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  assume_tac c323_T >> assume_tac fagt_3_6_c5_aux_T2 >> assume_tac fagt_3_6_c6_aux_T3 >>
  fs[is_tprod_def, fagt_2_6_mor_def] >>
  rewrite_tac[c323_m_def, c323_n_def] >> rpt conj_tac >>
  metis_tac[c323_cp_ok]
QED

(* aux for 3.25-c1: a composite equals h when they agree on A and h is ARB outside A *)
Theorem c325_ceq:
  !(A : ('v,'e) graph) (g : ('v,'v,'e,'e) gmor) f h.
    (!v. v NOTIN A.V ==> h.fV v = ARB) /\ (!e. e NOTIN A.E ==> h.fE e = ARB) /\
    (!v. v IN A.V ==> g.fV (f.fV v) = h.fV v) /\
    (!e. e IN A.E ==> g.fE (f.fE e) = h.fE e) ==>
    gmor_comp A g f = h
Proof
  rw[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
  rw[] >> fs[]
QED

fun ceq_tac ths =
  irule c325_ceq >> PURE_REWRITE_TAC ths >>
  SIMP_TAC (srw_ss()) [IN_INSERT, NOT_IN_EMPTY, DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[];

(* aux for 3.25-c1: the triangles of enter; setFlag, computed *)
Theorem c325_tri1:
  gmor_comp en_R e6_f e5_n = e5_n
Proof
  ceq_tac [en_R_def, e6_f_def, e5_n_def]
QED

Theorem c325_tri2:
  gmor_comp sf_L e5_g e6_m = e6_m
Proof
  ceq_tac [sf_L_def, e5_g_def, e6_m_def]
QED

Theorem c325_tri3:
  gmor_comp sf_L e5_f e6_m = e6_m
Proof
  ceq_tac [sf_L_def, e5_f_def, e6_m_def]
QED

Theorem c325_tri4:
  gmor_comp en_R e6_g e5_n = e5_n
Proof
  ceq_tac [en_R_def, e6_g_def, e5_n_def]
QED

(* aux for 3.25-c1: the triangles of setFlag; enter, computed *)
Theorem c325_tri5:
  gmor_comp sf_R c321c2_f2 c321c2_n1 = c321c2_n1
Proof
  ceq_tac [sf_R_def, c321c2_f2_def, c321c2_n1_def]
QED

Theorem c325_tri6:
  gmor_comp en_L c321c2_g1 e5_m = c321c2_m2
Proof
  ceq_tac [en_L_def, c321c2_g1_def, e5_m_def, c321c2_m2_def]
QED

Theorem c325_tri7:
  gmor_comp en_L e6_f e5_m = e5_m
Proof
  ceq_tac [en_L_def, e6_f_def, e5_m_def]
QED

Theorem c325_tri8:
  gmor_comp sf_R c321c2_g2 c321c2_n1 = e6_n
Proof
  ceq_tac [sf_R_def, c321c2_g2_def, c321c2_n1_def, e6_n_def]
QED

(* aux for 3.25-c1: the morphisms i and j of both sequences are typed *)
Theorem c325_ij:
  is_typed_gmor ME_TG en_R en_tR e6_D e6_tD e5_n /\
  is_typed_gmor ME_TG sf_L sf_tL e5_D e5_tD e6_m /\
  is_typed_gmor ME_TG sf_R sf_tR c321c2_D2 c321c2_tD2 c321c2_n1 /\
  is_typed_gmor ME_TG en_L en_tL e6_D c321c2_tD1 e5_m
Proof
  assume_tac fagt_3_6_u1_aux_enter_tprod >> assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  assume_tac fagt_3_21_c2_aux_tyD1 >> assume_tac fagt_3_21_c2_aux_tyD2 >>
  fs[is_tprod_def, fagt_2_6_mor_def] >>
  `is_typed_graph ME_TG e6_D e6_tD /\ is_typed_graph ME_TG e5_D e5_tD` by
    (assume_tac fagt_3_6_c6 >> assume_tac fagt_3_6_c5 >>
     fs[tdpo_step_def, fagt_2_16_def, GraphsTG_def]) >>
  asm_rewrite_tac[] >>
  PURE_REWRITE_TAC[fagt_2_4_def, en_R_def, en_tR_def, e6_D_def, e6_tD_def, e5_n_def,
    sf_L_def, sf_tL_def, e5_D_def, e5_tD_def, e6_m_def, sf_R_def, sf_tR_def,
    c321c2_D2_def, c321c2_tD2_def, c321c2_n1_def, en_L_def, en_tL_def,
    c321c2_tD1_def, e5_m_def, e5_tH_def, t1_H_def, t1_tH_def, sf_H_def, sf_tH_def,
    ex321_G3p_def, ex321_tG3p_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[] >> fs[]
QED

(* aux for 3.25-c1: enter+setFlag of Ex 3.23 as a parallel production of tag_cat (GraphsTG ME_TG) *)
Theorem c325_par_prod:
  is_parallel_production (tag_cat (GraphsTG ME_TG)) (trgtg_M ME_TG)
    ((en_L,en_tL),(en_K,en_tK),(en_R,en_tR),
     c325_tm (en_K,en_tK) en_l (en_L,en_tL),c325_tm (en_K,en_tK) en_r (en_R,en_tR))
    ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),
     c325_tm (sf_K,sf_tK) sf_l (sf_L,sf_tL),c325_tm (sf_K,sf_tK) sf_r (sf_R,sf_tR))
    ((c323_L,c323_tL),(c323_K,c323_tK),(c323_R,c323_tR),
     c325_tm (c323_K,c323_tK) c323_l (c323_L,c323_tL),
     c325_tm (c323_K,c323_tK) c323_r (c323_R,c323_tR))
    (c325_tm (en_L,en_tL) (c71_inj c323_pc c323_pc en_L) (c323_L,c323_tL),
     c325_tm (sf_L,sf_tL) (c71_inj2 c323_pc c323_pc sf_L) (c323_L,c323_tL))
    (c325_tm (en_K,en_tK) (c71_inj c323_pc c323_pc en_K) (c323_K,c323_tK),
     c325_tm (sf_K,sf_tK) (c71_inj2 c323_pc c323_pc sf_K) (c323_K,c323_tK))
    (c325_tm (en_R,en_tR) (c71_inj c323_pc c323_pc en_R) (c323_R,c323_tR),
     c325_tm (sf_R,sf_tR) (c71_inj2 c323_pc c323_pc sf_R) (c323_R,c323_tR))
Proof
  assume_tac fagt_3_23_c1 >>
  assume_tac (MATCH_MP c325_step fagt_3_6_c5) >>
  assume_tac (MATCH_MP c325_step fagt_3_6_c6) >>
  assume_tac (MATCH_MP c325_step c325_par_step) >>
  fs[fagt_3_22_typed_trans_def, fagt_5_16_trans_def, fagt_5_16_def, fagt_5_2_def] >>
  simp[c325_tm_def, fagt_7_1_c1_aux_1, fagt_11_11_aux_1]
QED

(* Claim 3.25-c1 p53 l37 | deps: Thm 3.24, Def 3.22, Constr 3.6-u1, Claim 3.6-c5, Claim 3.6-c6, Claim 3.17-c2, Claim 3.21-c2, Claim 3.23-c1 | proof: own *)
Theorem fagt_3_25_c1:
  is_sequential_independent (tag_cat (GraphsTG ME_TG)) (trgtg_M ME_TG)
    ((en_L,en_tL),(en_K,en_tK),(en_R,en_tR),
     c325_tm (en_K,en_tK) en_l (en_L,en_tL),c325_tm (en_K,en_tK) en_r (en_R,en_tR))
    ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),
     c325_tm (sf_K,sf_tK) sf_l (sf_L,sf_tL),c325_tm (sf_K,sf_tK) sf_r (sf_R,sf_tR))
    ((t1_H,t1_tH),(e5_D,e5_tD),(t1_H,e5_tH))
    (c325_tm (en_L,en_tL) e5_m (t1_H,t1_tH),c325_tm (en_K,en_tK) e5_k (e5_D,e5_tD),
     c325_tm (en_R,en_tR) e5_n (t1_H,e5_tH),c325_tm (e5_D,e5_tD) e5_f (t1_H,t1_tH),
     c325_tm (e5_D,e5_tD) e5_g (t1_H,e5_tH))
    ((e6_D,e6_tD),(e6_H,e6_tH))
    (c325_tm (sf_L,sf_tL) e6_m (t1_H,e5_tH),c325_tm (sf_K,sf_tK) e6_k (e6_D,e6_tD),
     c325_tm (sf_R,sf_tR) e6_n (e6_H,e6_tH),c325_tm (e6_D,e6_tD) e6_f (t1_H,e5_tH),
     c325_tm (e6_D,e6_tD) e6_g (e6_H,e6_tH)) /\
  is_parallel_direct_trans (tag_cat (GraphsTG ME_TG)) (trgtg_M ME_TG)
    ((en_L,en_tL),(en_K,en_tK),(en_R,en_tR),
     c325_tm (en_K,en_tK) en_l (en_L,en_tL),c325_tm (en_K,en_tK) en_r (en_R,en_tR))
    ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),
     c325_tm (sf_K,sf_tK) sf_l (sf_L,sf_tL),c325_tm (sf_K,sf_tK) sf_r (sf_R,sf_tR))
    ((c323_L,c323_tL),(c323_K,c323_tK),(c323_R,c323_tR),
     c325_tm (c323_K,c323_tK) c323_l (c323_L,c323_tL),
     c325_tm (c323_K,c323_tK) c323_r (c323_R,c323_tR))
    (c325_tm (en_L,en_tL) (c71_inj c323_pc c323_pc en_L) (c323_L,c323_tL),
     c325_tm (sf_L,sf_tL) (c71_inj2 c323_pc c323_pc sf_L) (c323_L,c323_tL))
    (c325_tm (en_K,en_tK) (c71_inj c323_pc c323_pc en_K) (c323_K,c323_tK),
     c325_tm (sf_K,sf_tK) (c71_inj2 c323_pc c323_pc sf_K) (c323_K,c323_tK))
    (c325_tm (en_R,en_tR) (c71_inj c323_pc c323_pc en_R) (c323_R,c323_tR),
     c325_tm (sf_R,sf_tR) (c71_inj2 c323_pc c323_pc sf_R) (c323_R,c323_tR))
    (t1_H,t1_tH) (c323_D,c323_tD) (e6_H,e6_tH)
    (c325_tm (c323_L,c323_tL) c323_m (t1_H,t1_tH),c325_tm (c323_K,c323_tK) c323_k (c323_D,c323_tD),
     c325_tm (c323_R,c323_tR) c323_n (e6_H,e6_tH),c325_tm (c323_D,c323_tD) c323_f (t1_H,t1_tH),
     c325_tm (c323_D,c323_tD) c323_g (e6_H,e6_tH)) /\
  par_seq_corr (tag_cat (GraphsTG ME_TG))
    ((en_L,en_tL),(sf_L,sf_tL),(c323_L,c323_tL))
    (c325_tm (en_L,en_tL) (c71_inj c323_pc c323_pc en_L) (c323_L,c323_tL),
     c325_tm (sf_L,sf_tL) (c71_inj2 c323_pc c323_pc sf_L) (c323_L,c323_tL))
    ((en_R,en_tR),(sf_R,sf_tR),(c323_R,c323_tR))
    (c325_tm (en_R,en_tR) (c71_inj c323_pc c323_pc en_R) (c323_R,c323_tR),
     c325_tm (sf_R,sf_tR) (c71_inj2 c323_pc c323_pc sf_R) (c323_R,c323_tR))
    ((t1_H,t1_tH),(e6_H,e6_tH))
    (c325_tm (c323_L,c323_tL) c323_m (t1_H,t1_tH),c325_tm (c323_R,c323_tR) c323_n (e6_H,e6_tH))
    ((e5_D,e5_tD),(t1_H,e5_tH),(e6_D,e6_tD))
    (c325_tm (en_L,en_tL) e5_m (t1_H,t1_tH),c325_tm (en_R,en_tR) e5_n (t1_H,e5_tH),
     c325_tm (e5_D,e5_tD) e5_f (t1_H,t1_tH),c325_tm (e5_D,e5_tD) e5_g (t1_H,e5_tH))
    (c325_tm (sf_L,sf_tL) e6_m (t1_H,e5_tH),c325_tm (sf_R,sf_tR) e6_n (e6_H,e6_tH),
     c325_tm (e6_D,e6_tD) e6_f (t1_H,e5_tH),c325_tm (e6_D,e6_tD) e6_g (e6_H,e6_tH)) /\
  is_sequential_independent (tag_cat (GraphsTG ME_TG)) (trgtg_M ME_TG)
    ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),
     c325_tm (sf_K,sf_tK) sf_l (sf_L,sf_tL),c325_tm (sf_K,sf_tK) sf_r (sf_R,sf_tR))
    ((en_L,en_tL),(en_K,en_tK),(en_R,en_tR),
     c325_tm (en_K,en_tK) en_l (en_L,en_tL),c325_tm (en_K,en_tK) en_r (en_R,en_tR))
    ((t1_H,t1_tH),(e6_D,c321c2_tD1),(ex321_G3p,ex321_tG3p))
    (c325_tm (sf_L,sf_tL) e6_m (t1_H,t1_tH),c325_tm (sf_K,sf_tK) e6_k (e6_D,c321c2_tD1),
     c325_tm (sf_R,sf_tR) c321c2_n1 (ex321_G3p,ex321_tG3p),
     c325_tm (e6_D,c321c2_tD1) e6_f (t1_H,t1_tH),
     c325_tm (e6_D,c321c2_tD1) c321c2_g1 (ex321_G3p,ex321_tG3p))
    ((c321c2_D2,c321c2_tD2),(e6_H,e6_tH))
    (c325_tm (en_L,en_tL) c321c2_m2 (ex321_G3p,ex321_tG3p),
     c325_tm (en_K,en_tK) c321c2_k2 (c321c2_D2,c321c2_tD2),
     c325_tm (en_R,en_tR) e5_n (e6_H,e6_tH),
     c325_tm (c321c2_D2,c321c2_tD2) c321c2_f2 (ex321_G3p,ex321_tG3p),
     c325_tm (c321c2_D2,c321c2_tD2) c321c2_g2 (e6_H,e6_tH)) /\
  par_seq_corr (tag_cat (GraphsTG ME_TG))
    ((sf_L,sf_tL),(en_L,en_tL),(c323_L,c323_tL))
    (c325_tm (sf_L,sf_tL) (c71_inj2 c323_pc c323_pc sf_L) (c323_L,c323_tL),
     c325_tm (en_L,en_tL) (c71_inj c323_pc c323_pc en_L) (c323_L,c323_tL))
    ((sf_R,sf_tR),(en_R,en_tR),(c323_R,c323_tR))
    (c325_tm (sf_R,sf_tR) (c71_inj2 c323_pc c323_pc sf_R) (c323_R,c323_tR),
     c325_tm (en_R,en_tR) (c71_inj c323_pc c323_pc en_R) (c323_R,c323_tR))
    ((t1_H,t1_tH),(e6_H,e6_tH))
    (c325_tm (c323_L,c323_tL) c323_m (t1_H,t1_tH),c325_tm (c323_R,c323_tR) c323_n (e6_H,e6_tH))
    ((e6_D,c321c2_tD1),(ex321_G3p,ex321_tG3p),(c321c2_D2,c321c2_tD2))
    (c325_tm (sf_L,sf_tL) e6_m (t1_H,t1_tH),
     c325_tm (sf_R,sf_tR) c321c2_n1 (ex321_G3p,ex321_tG3p),
     c325_tm (e6_D,c321c2_tD1) e6_f (t1_H,t1_tH),
     c325_tm (e6_D,c321c2_tD1) c321c2_g1 (ex321_G3p,ex321_tG3p))
    (c325_tm (en_L,en_tL) c321c2_m2 (ex321_G3p,ex321_tG3p),
     c325_tm (en_R,en_tR) e5_n (e6_H,e6_tH),
     c325_tm (c321c2_D2,c321c2_tD2) c321c2_f2 (ex321_G3p,ex321_tG3p),
     c325_tm (c321c2_D2,c321c2_tD2) c321c2_g2 (e6_H,e6_tH))
Proof
  assume_tac (MATCH_MP c325_step fagt_3_6_c5) >>
  assume_tac (MATCH_MP c325_step fagt_3_6_c6) >>
  assume_tac (MATCH_MP c325_step fagt_3_21_c2_aux_step1) >>
  assume_tac (MATCH_MP c325_step fagt_3_21_c2_aux_step2) >>
  assume_tac (MATCH_MP c325_step c325_par_step) >>
  assume_tac c325_par_prod >>
  asm_rewrite_tac[fagt_5_9_def, fagt_5_18_corr_def, fagt_5_16_trans_def] >>
  simp[c325_tm_def, fagt_11_11_aux_1, GraphsTG_def, c325_split, c325_ij,
       c325_tri1, c325_tri2, c325_tri3, c325_tri4, c325_tri5, c325_tri6,
       c325_tri7, c325_tri8] >>
  simp[PULL_EXISTS] >> rpt conj_tac >>
  metis_tac[c325_ij, c325_tri1, c325_tri2, c325_tri3, c325_tri4, c325_tri5,
            c325_tri6, c325_tri7, c325_tri8]
QED
