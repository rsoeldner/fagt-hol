Theory hlr5_24c1

Ancestors hlr5_22c1 hlr5_21 hlr5_20 hlr5_11c4 hlr5_11c2 hlr5_11c1 hlr5_5c1 hlr5_7c1 hlr5_2 hlr5_1 graph2_2 graph2_1 catA_1 pred_set

(* Claim 5.24-c1 p122 l4 | deps: Thm 5.23, Def 5.21, Claim 5.22-c1, Claim 5.11-c4 | proof: own *)
Theorem fagt_5_24_c1:
  e512_D.V = {0; 1; 3} /\ e512_D.E = {0; 1} /\
  (!x. x IN e512_D.E ==> e512_D.s x = 0 /\ e512_D.t x = 1) /\
  e57_G.V = {0; 1; 2; 3} /\ e57_G.E = {0; 1; 2} /\
  e57_G.s 2 = 2 /\ e57_G.t 2 = 0 /\
  (!x. x IN e512_D.E ==> e57_G.s x = 0 /\ e57_G.t x = 1) /\
  e522_Y.V = {1} /\ e522_Y.E = {} /\
  e57_R2.V = {0; 1} /\ e57_R2.E = {0} /\ e57_R2.s 0 = 0 /\ e57_R2.t 0 = 1 /\
  is_E_concurrent_production Graphs e57_M e522_E'
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    e57_L2 e522_e1 (e57_incl e57_L2)
    (e522_Y,e522_Y,e57_R2,e57_incl e522_Y,e57_incl e522_Y) /\
  is_direct_trans Graphs e57_M
    (e522_Y,e522_Y,e57_R2,e57_incl e522_Y,e57_incl e522_Y)
    (e512_D,e512_D,e57_G)
    (e522_m,e522_m,e55_n2,e57_incl e512_D,e57_incl e512_D) /\
  e522_m.fV 1 = 0 /\ e55_n2.fV 0 = 2 /\ e55_n2.fV 1 = 0 /\ e55_n2.fE 0 = 2 /\
  e57_S.V = e512_D.V UNION {2} /\ e57_S.E = e512_D.E /\
  is_E_related Graphs e57_M e522_E'
    (e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3)
    (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2)
    e57_L2 e522_e1 (e57_incl e57_L2)
    (e512_D,e512_D,e57_S)
    (e57_incl e511_K3,e57_incl e511_K3,e512_m3,e57_incl e512_D,e57_incl e512_D)
    (e57_S,e57_G)
    (e57_m2,e57_m2,e55_n2,e57_incl e57_S,e57_incl e57_S)
Proof
  rewrite_tac[fagt_5_22_c1] >>
  rw[e512_D_def, e57_G_def, e522_Y_def, e57_R2_def, e522_m_def, e55_n2_def,
     e57_S_def, EXTENSION] >> rw[] >> metis_tac[]
QED
