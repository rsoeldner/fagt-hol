Theory agraph10_8c1

Ancestors agraph10_8u1 agraph10_5u1 agraph10_5 pred_set

(* aux for 10.8-c1: the candidate boundary L without the noOfPars edge *)
Definition ex108c1_B_def:
  ex108c1_B = ex108_L with ENA := {}
End

(* aux for 10.8-c1: the starred sets over m_3 *)
Theorem fagt_10_8_c1_aux_star:
  bc_vstar (ex108_L, ex96_T) (ex108_AG2, fagt_8_5_c2) (ex108_m3G, ex108_m3D) = {N_1; N_2} /\
  bc_estar (ex108_L, ex96_T) (ex108_AG2, fagt_8_5_c2) (ex108_m3G, ex108_m3D) = {} /\
  bc_nstar (ex108_L, ex96_T) (ex108_m3G, ex108_m3D) = {} /\
  bc_astar (ex108_L, ex96_T) (ex108_m3G, ex108_m3D) = {}
Proof
  simp[bc_vstar_def, bc_estar_def, bc_nstar_def, bc_astar_def, EXTENSION,
       ex108_L_def, ex108_AG2_def, ex108_m3G_def] >>
  rpt strip_tac >> eq_tac >> rw[] >> gvs[] >>
  TRY (disj1_tac >> qexists_tac `A_mname` >> simp[] >> NO_TAC) >>
  disj1_tac >> qexists_tac `A_cname` >> simp[]
QED

(* aux for 10.8-c1: L without attribute edges is a boundary candidate *)
Theorem fagt_10_8_c1_aux_cand:
  bc_cand (ex108_L, ex96_T) (ex108_AG2, fagt_8_5_c2) (ex108_m3G, ex108_m3D) ex108c1_B
Proof
  rewrite_tac[bc_cand_def, fagt_10_8_c1_aux_star] >>
  simp[ex108c1_B_def, ex108_L_def]
QED

(* aux for 10.8-c1: the boundary graph *)
Theorem fagt_10_8_c1_aux_B:
  (FST (bc_boundary (ex108_L, ex96_T) (ex108_AG2, fagt_8_5_c2) (ex108_m3G, ex108_m3D))).VG =
    {N_1; N_2} /\
  (FST (bc_boundary (ex108_L, ex96_T) (ex108_AG2, fagt_8_5_c2) (ex108_m3G, ex108_m3D))).EG = {} /\
  (FST (bc_boundary (ex108_L, ex96_T) (ex108_AG2, fagt_8_5_c2) (ex108_m3G, ex108_m3D))).ENA = {} /\
  (FST (bc_boundary (ex108_L, ex96_T) (ex108_AG2, fagt_8_5_c2) (ex108_m3G, ex108_m3D))).EEA = {}
Proof
  assume_tac fagt_10_8_c1_aux_cand >>
  simp[fagt_10_5_u1_B_def, EXTENSION] >> rpt conj_tac >> gen_tac
  >- (simp[Once ex108_L_def] >> eq_tac >> rw[] >>
      fs[bc_cand_def, fagt_10_8_c1_aux_star, SUBSET_DEF])
  >- simp[ex108_L_def]
  >- (disj2_tac >> qexists_tac `ex108c1_B` >> simp[ex108c1_B_def])
  >- simp[ex108_L_def]
QED

(* Claim 10.8-c1 p213 l4 | deps: Def 10.5, Constr 10.5-u1, Constr 10.8-u1 | proof: own *)
Theorem fagt_10_8_c1:
  (!a a'. a IN ex108_L.VG /\ a' IN ex108_L.VG /\ a <> a' ==>
          ex108_m3G.fVG a <> ex108_m3G.fVG a') /\
  (!e e'. e IN ex108_L.ENA /\ e' IN ex108_L.ENA /\ e <> e' ==>
          ex108_m3G.fENA e <> ex108_m3G.fENA e') /\
  bc_vstar (ex108_L, ex96_T) (ex108_AG2, fagt_8_5_c2) (ex108_m3G, ex108_m3D) = {N_1; N_2} /\
  (let B = FST (bc_boundary (ex108_L, ex96_T) (ex108_AG2, fagt_8_5_c2) (ex108_m3G, ex108_m3D))
   in B.VG = {N_1; N_2} /\ B.EG = {} /\ B.ENA = {} /\ B.EEA = {} /\
      B.VD = ex108_L.VD) /\
  (let C = FST (bc_context (ex108_L, ex96_T) (ex108_AG2, fagt_8_5_c2) (ex108_m3G, ex108_m3D))
   in C.VG = {N_v; N_c} /\ C.EG = {} /\ C.ENA = {A_mname; A_cname} /\ C.EEA = {} /\
      C.VD = ex108_AG2.VD /\ C.sourceNA = ex108_AG2.sourceNA /\
      C.targetNA = ex108_AG2.targetNA)
Proof
  rewrite_tac[fagt_10_8_c1_aux_star] >> simp_tac std_ss [LET_THM] >>
  rewrite_tac[fagt_10_8_c1_aux_B] >>
  simp[fagt_10_5_u1_C_def, fagt_10_8_c1_aux_B] >>
  simp[fagt_10_5_u1_B_def, ex108_L_def, ex108_AG2_def, ex108_m3G_def, EXTENSION] >>
  rw[] >> gvs[] >> rw[] >> Cases_on `x` >> simp[]
QED
