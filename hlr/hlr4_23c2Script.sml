Theory hlr4_23c2

Ancestors hlr4_23c1 hlr4_21h hlr4_21b hlr4_21a hlr4_21u1 hlr4_20 agraph11_11 hlr4_6 hlr4_4 hlr4_1 hlr4_1b catA_4 catA_1b catA_1 graph2_2 graph2_1 pred_set

(* aux for 4.23-c2: the net X, places (x,y), no transitions *)
Definition ex423_X_def:
  ex423_X = ptx_net {Pa 1 1; Pa 2 2; Pa 1 2; Pa 2 1} ({} : tr423 set) (\p. 0)
End

(* aux for 4.23-c2: the net Y, places 1 and 2, no transitions *)
Definition ex423_Y_def:
  ex423_Y = ptx_net {Pb 1; Pb 2} ({} : tr423 set) (\p. 0)
End

(* aux for 4.23-c2: the net Z, places 1' and 2', no transitions *)
Definition ex423_Z_def:
  ex423_Z = ptx_net {Pc 1; Pc 2} ({} : tr423 set) (\p. 0)
End

(* aux for 4.23-c2: the net U, place 1, no transitions *)
Definition ex423_U_def:
  ex423_U = ptx_net {Pb 1} ({} : tr423 set) (\p. 0)
End

(* aux for 4.23-c2: X -> A, inclusion of places *)
Definition ex423_xa_def:
  ex423_xa = (ptx_mor {Pa 1 1; Pa 2 2; Pa 1 2; Pa 2 1} (\q. q)
              : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c2: X -> Y, (x,y) |-> x *)
Definition ex423_xy_def:
  ex423_xy = (ptx_mor {Pa 1 1; Pa 2 2; Pa 1 2; Pa 2 1}
                (\q. case q of Pa x y => Pb x | _ => Pd)
              : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c2: X -> Z, (x,y) |-> y *)
Definition ex423_xz_def:
  ex423_xz = (ptx_mor {Pa 1 1; Pa 2 2; Pa 1 2; Pa 2 1}
                (\q. case q of Pa x y => Pc y | _ => Pd)
              : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c2: Y -> B, inclusion of places *)
Definition ex423_yb_def:
  ex423_yb = (ptx_mor {Pb 1; Pb 2} (\q. q) : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c2: Y -> U, constant *)
Definition ex423_yu_def:
  ex423_yu = (ptx_mor {Pb 1; Pb 2} (\q. Pb 1) : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c2: m : Z -> C, inclusion of places *)
Definition ex423_m_def:
  ex423_m = (ptx_mor {Pc 1; Pc 2} (\q. q) : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c2: Z -> U, constant *)
Definition ex423_zu_def:
  ex423_zu = (ptx_mor {Pc 1; Pc 2} (\q. Pb 1) : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c2: U -> D, 1 |-> p *)
Definition ex423_ud_def:
  ex423_ud = (ptx_mor {Pb 1} (\q. Pd) : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c2: pushforward along a one-point set *)
Theorem fagt_4_23_c2_aux_1:
  !(a : 'a) (f : 'a -> 'b) w b. ms_push {a} f w b = if f a = b then w a else 0
Proof
  rpt gen_tac >> simp[fagt_4_23_c1_aux_1] >>
  `{x | x = a /\ f x = b} = if f a = b then {a} else {}` by
    (rw[EXTENSION] >> metis_tac[]) >>
  rw[SUM_IMAGE_SING, SUM_IMAGE_THM]
QED

(* aux for 4.23-c2: the new nets are objects and the new maps morphisms *)
Theorem fagt_4_23_c2_aux_2:
  wf_ptnet ex423_X /\ wf_ptnet ex423_Y /\ wf_ptnet ex423_Z /\ wf_ptnet ex423_U /\
  is_ptmor ex423_X ex423_A ex423_xa /\ is_ptmor ex423_X ex423_Y ex423_xy /\
  is_ptmor ex423_X ex423_Z ex423_xz /\ is_ptmor ex423_Y ex423_B ex423_yb /\
  is_ptmor ex423_Y ex423_U ex423_yu /\ is_ptmor ex423_Z ex423_C ex423_m /\
  is_ptmor ex423_Z ex423_U ex423_zu /\ is_ptmor ex423_U ex423_D ex423_ud
Proof
  rpt conj_tac >>
  simp[fagt_4_21_u1_def, fagt_4_21_u1_ptmor_def, ex423_X_def, ex423_Y_def,
       ex423_Z_def, ex423_U_def, ex423_xa_def, ex423_xy_def, ex423_xz_def,
       ex423_yb_def, ex423_yu_def, ex423_m_def, ex423_zu_def, ex423_ud_def,
       ptx_net_def, ptx_mor_def, restrict_def, ex423_A_def, ex423_B_def,
       ex423_C_def, ex423_D_def] >>
  rw[] >> simp[]
QED

(* aux for 4.23-c2: the cube commutes *)
Theorem fagt_4_23_c2_aux_3:
  ptmor_comp ex423_X ex423_zu ex423_xz = ptmor_comp ex423_X ex423_yu ex423_xy /\
  ptmor_comp ex423_X ex423_m ex423_xz = ptmor_comp ex423_X ex423_p2 ex423_xa /\
  ptmor_comp ex423_X ex423_p1 ex423_xa = ptmor_comp ex423_X ex423_yb ex423_xy /\
  ptmor_comp ex423_Y ex423_g1 ex423_yb = ptmor_comp ex423_Y ex423_ud ex423_yu /\
  ptmor_comp ex423_A ex423_g1 ex423_p1 = ptmor_comp ex423_A ex423_g2 ex423_p2 /\
  ptmor_comp ex423_Z ex423_g2 ex423_m = ptmor_comp ex423_Z ex423_ud ex423_zu
Proof
  rpt conj_tac >> rw[fagt_4_21_aux_52] >>
  gvs[ex423_X_def, ex423_Y_def, ex423_Z_def, ex423_U_def, ex423_xa_def,
      ex423_xy_def, ex423_xz_def, ex423_yb_def, ex423_yu_def, ex423_m_def,
      ex423_zu_def, ex423_ud_def, ptx_net_def, ptx_mor_def, restrict_def,
      ex423_A_def, ex423_B_def, ex423_C_def, ex423_D_def, ex423_g1_def,
      ex423_g2_def, ex423_p1_def, ex423_p2_def]
QED

(* aux for 4.23-c2: the back face X, Y, Z, U is a pullback *)
Theorem fagt_4_23_c2_aux_4:
  is_pullback PTNets (ex423_X, ex423_Y, ex423_Z, ex423_U)
    (ex423_zu, ex423_yu) (ex423_xy, ex423_xz)
Proof
  simp[ex423_X_def, ex423_Y_def, ex423_Z_def, ex423_U_def, ex423_xy_def,
       ex423_xz_def, ex423_yu_def, ex423_zu_def] >>
  irule fagt_4_21_aux_56 >> rw[] >> gvs[] >>
  FIRST (map (fn w => qexists_tac w >> simp[] >> NO_TAC)
    [`Pa 1 1`, `Pa 1 2`, `Pa 2 1`, `Pa 2 2`])
QED

(* aux for 4.23-c2: the left face X, A, Z, C is a pullback *)
Theorem fagt_4_23_c2_aux_5:
  is_pullback PTNets (ex423_X, ex423_A, ex423_Z, ex423_C)
    (ex423_m, ex423_p2) (ex423_xa, ex423_xz)
Proof
  irule fagt_4_21_aux_29 >>
  simp[fagt_4_23_c1_aux_4, fagt_4_23_c2_aux_2, fagt_4_23_c2_aux_3] >>
  rpt conj_tac
  >- (DISJ1_TAC >> simp[ex423_Z_def, ex423_m_def, ptx_net_def, ptx_mor_def,
                        restrict_def] >> rw[] >> gvs[])
  >> irule fagt_4_2_aux_pb_mk >>
  simp[Sets_def, ex423_X_def, ex423_Z_def, ex423_A_def, ex423_C_def,
       ex423_xa_def, ex423_xz_def, ex423_m_def, ex423_p2_def, ptx_net_def,
       ptx_mor_def, restrict_def] >>
  rw[] >> gvs[] >> simp[EXISTS_UNIQUE_THM] >> rw[] >> gvs[] >>
  FIRST (map (fn w => qexists_tac w >> simp[] >> NO_TAC)
    [`Pa 1 1`, `Pa 1 2`, `Pa 2 1`, `Pa 2 2`, `Pb 1`, `Pb 2`])
QED

(* aux for 4.23-c2: the front face Y, B, U, D is a pullback *)
Theorem fagt_4_23_c2_aux_6:
  is_pullback PTNets (ex423_Y, ex423_B, ex423_U, ex423_D)
    (ex423_ud, ex423_g1) (ex423_yb, ex423_yu)
Proof
  irule fagt_4_21_aux_29 >>
  simp[fagt_4_23_c1_aux_4, fagt_4_23_c2_aux_2, fagt_4_23_c2_aux_3] >>
  rpt conj_tac
  >- (DISJ1_TAC >> simp[ex423_U_def, ex423_ud_def, ptx_net_def, ptx_mor_def,
                        restrict_def] >> rw[] >> gvs[])
  >> irule fagt_4_2_aux_pb_mk >>
  simp[Sets_def, ex423_Y_def, ex423_U_def, ex423_B_def, ex423_D_def,
       ex423_yb_def, ex423_yu_def, ex423_ud_def, ex423_g1_def, ptx_net_def,
       ptx_mor_def, restrict_def] >>
  rw[] >> gvs[] >> simp[EXISTS_UNIQUE_THM] >> rw[] >> gvs[] >>
  FIRST (map (fn w => qexists_tac w >> simp[] >> NO_TAC)
    [`Pa 1 1`, `Pa 1 2`, `Pa 2 1`, `Pa 2 2`, `Pb 1`, `Pb 2`])
QED

(* aux for 4.23-c2: the bottom face Z, C, U, D is a pushout *)
Theorem fagt_4_23_c2_aux_7:
  is_pushout PTNets (ex423_Z, ex423_C, ex423_U, ex423_D)
    (ex423_m, ex423_zu) (ex423_ud, ex423_g2)
Proof
  simp[fagt_2_16_def, fagt_4_21_aux_51, fagt_4_23_c1_aux_4, fagt_4_23_c2_aux_2,
       fagt_4_23_c2_aux_3] >>
  rpt gen_tac >> strip_tac >>
  `k.fP (Pb 1) = h.fP (Pc 1) /\ k.fP (Pb 1) = h.fP (Pc 2)` by
    (qpat_x_assum `ptmor_comp _ k _ = _` mp_tac >>
     simp[fagt_4_21_aux_52, ex423_Z_def, ptx_net_def, ex423_zu_def,
          ex423_m_def, ptx_mor_def, restrict_def]) >>
  `Pc 1 IN ex423_C.places /\ Pc 2 IN ex423_C.places /\ Tr2 IN ex423_C.trans /\
   Pb 1 IN ex423_U.places` by
    simp[ex423_C_def, ex423_U_def, ptx_net_def] >>
  `k.fP (Pb 1) IN X.places /\ h.fT Tr2 IN X.trans /\
   X.pre (h.fT Tr2) = ms_push ex423_C.places h.fP (ex423_C.pre Tr2) /\
   X.post (h.fT Tr2) = ms_push ex423_C.places h.fP (ex423_C.post Tr2)` by
    metis_tac[fagt_4_21_u1_ptmor_def] >>
  `ms_push ex423_C.places h.fP (ex423_C.pre Tr2) =
     (\q. if k.fP (Pb 1) = q then 2 else 0) /\
   ms_push ex423_C.places h.fP (ex423_C.post Tr2) = (\q. 0)` by
    (simp[ex423_C_def, fagt_4_21_aux_65, fagt_4_21_aux_64, FUN_EQ_THM] >>
     rw[] >> metis_tac[]) >>
  qabbrev_tac `x0 = <| fP := restrict {Pd} (\q. k.fP (Pb 1));
                       fT := restrict {Tr3} (\t. h.fT Tr2) |>
                  : (pl423,pl423,tr423,tr423) ptmor` >>
  `is_ptmor ex423_D X x0` by
    (simp[fagt_4_21_u1_ptmor_def, Abbr`x0`, ex423_D_def, restrict_def,
          fagt_4_23_c2_aux_1, fagt_4_21_aux_64] >>
     simp[FUN_EQ_THM, fagt_4_23_c2_aux_1] >> rw[] >> metis_tac[]) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `x0` >> simp[] >>
      qpat_x_assum `is_ptmor ex423_C X h` (fn th => assume_tac th >>
        simp[MATCH_MP (cj 2 fagt_4_21_aux_52) th]) >>
      qpat_x_assum `is_ptmor ex423_U X k` (fn th => assume_tac th >>
        simp[MATCH_MP (cj 2 fagt_4_21_aux_52) th]) >>
      simp[Abbr`x0`, ex423_C_def, ex423_U_def, ex423_g2_def, ex423_ud_def,
           ptx_net_def, ptx_mor_def, restrict_def] >>
      rw[] >> metis_tac[]) >>
  qx_genl_tac [`x`, `y`] >> strip_tac >>
  `x.fP Pd = k.fP (Pb 1) /\ y.fP Pd = k.fP (Pb 1) /\
   x.fT Tr3 = h.fT Tr2 /\ y.fT Tr3 = h.fT Tr2` by
    (rpt (qpat_x_assum `ptmor_comp _ _ _ = _` mp_tac) >>
     simp[fagt_4_21_aux_52 |> cj 1 |> GSYM |> SIMP_RULE bool_ss [], fagt_4_21_aux_57,
          ex423_C_def, ex423_U_def, ex423_g2_def, ex423_ud_def,
          ptx_net_def, ptx_mor_def, restrict_def] >>
     rpt strip_tac >> metis_tac[]) >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
  fs[fagt_4_21_u1_ptmor_def, ex423_D_def] >> rw[] >> metis_tac[]
QED

(* aux for 4.23-c2: a test net with places 1, 2 and two transitions *)
Definition ex423_W_def:
  ex423_W =
    <| places := {Pb 1; Pb 2} ; trans := {Tr0; Tr0p} ;
       pre := (\t q. if q = Pb 1 \/ q = Pb 2 then 1 else 0) ;
       post := (\t q. 0) |>
End

(* aux for 4.23-c2: the top face X, A, Y, B is not a pushout *)
Theorem fagt_4_23_c2_aux_8:
  ~is_pushout PTNets (ex423_X, ex423_A, ex423_Y, ex423_B)
     (ex423_xa, ex423_xy) (ex423_yb, ex423_p1)
Proof
  rewrite_tac[fagt_2_16_def, fagt_4_21_aux_51] >> strip_tac >>
  qabbrev_tac `h = <| fP := ex423_p1.fP ; fT := restrict ex423_A.trans (\t. t) |>
                   : (pl423,pl423,tr423,tr423) ptmor` >>
  `wf_ptnet ex423_W /\ is_ptmor ex423_A ex423_W h /\
   is_ptmor ex423_Y ex423_W ex423_yb` by
    (simp[fagt_4_21_u1_def, fagt_4_21_u1_ptmor_def, Abbr`h`, ex423_W_def,
          ex423_A_def, ex423_Y_def, ex423_yb_def, ex423_p1_def, ptx_net_def,
          ptx_mor_def, restrict_def, fagt_4_21_aux_64] >>
     rw[] >> gvs[fagt_4_21_aux_66] >>
     rw[fagt_4_21_aux_65, FUN_EQ_THM] >> rw[] >> gvs[]) >>
  first_x_assum (qspecl_then [`ex423_W`, `h`, `ex423_yb`] mp_tac) >>
  impl_tac
  >- (simp[] >> rw[fagt_4_21_aux_52] >>
      gvs[Abbr`h`, ex423_X_def, ex423_xa_def, ex423_xy_def, ex423_yb_def,
          ex423_p1_def, ex423_A_def, ptx_net_def, ptx_mor_def, restrict_def]) >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  `(x : (pl423,pl423,tr423,tr423) ptmor).fT (ex423_p1.fT Tr0) = Tr0 /\
   x.fT (ex423_p1.fT Tr0p) = Tr0p` by
    (qpat_x_assum `ptmor_comp ex423_A x ex423_p1 = _` mp_tac >>
     simp[fagt_4_21_aux_57, Abbr`h`] >>
     simp[ex423_A_def, restrict_def]) >>
  ntac 2 (pop_assum mp_tac) >> simp_tac (srw_ss()) [ex423_p1_def, ex423_A_def, restrict_def]
QED

(* aux for 4.23-c2: the bottom square is not a van Kampen square *)
Theorem fagt_4_23_c2_aux_9:
  ~is_van_kampen_square PTNets ex423_Z ex423_C ex423_U ex423_D
     ex423_m ex423_zu ex423_g2 ex423_ud
Proof
  rewrite_tac[fagt_4_1_def] >> strip_tac >>
  first_x_assum (qspecl_then
    [`ex423_X`,`ex423_A`,`ex423_Y`,`ex423_B`,
     `ex423_xz`,`ex423_p2`,`ex423_yu`,`ex423_g1`,
     `ex423_xa`,`ex423_xy`,`ex423_p1`,`ex423_yb`] mp_tac) >>
  rewrite_tac[fagt_4_21_aux_51, fagt_4_23_c1_aux_4, fagt_4_23_c2_aux_2,
              fagt_4_23_c2_aux_4, fagt_4_23_c2_aux_5, fagt_4_23_c2_aux_6,
              fagt_4_23_c2_aux_8] >>
  `is_pullback PTNets (ex423_A,ex423_B,ex423_C,ex423_D)
     (ex423_g2,ex423_g1) (ex423_p1,ex423_p2)` by metis_tac[fagt_4_23_c1] >>
  asm_rewrite_tac[] >>
  metis_tac[fagt_4_23_c2_aux_3]
QED

(* Claim 4.23-c2 p94 l1 | deps: Def 4.1, Def 4.9, Fact 4.21, Claim 4.23-c1 | proof: own *)
Theorem fagt_4_23_c2:
  is_pushout PTNets (ex423_Z, ex423_C, ex423_U, ex423_D)
    (ex423_m, ex423_zu) (ex423_ud, ex423_g2) /\
  inj_ptmor ex423_Z ex423_C ex423_m /\
  is_pullback PTNets (ex423_X, ex423_Y, ex423_Z, ex423_U)
    (ex423_zu, ex423_yu) (ex423_xy, ex423_xz) /\
  is_pullback PTNets (ex423_X, ex423_A, ex423_Z, ex423_C)
    (ex423_m, ex423_p2) (ex423_xa, ex423_xz) /\
  is_pullback PTNets (ex423_Y, ex423_B, ex423_U, ex423_D)
    (ex423_ud, ex423_g1) (ex423_yb, ex423_yu) /\
  is_pullback PTNets (ex423_A, ex423_B, ex423_C, ex423_D)
    (ex423_g2, ex423_g1) (ex423_p1, ex423_p2) /\
  ~is_pushout PTNets (ex423_X, ex423_A, ex423_Y, ex423_B)
     (ex423_xa, ex423_xy) (ex423_yb, ex423_p1) /\
  ~is_van_kampen_square PTNets ex423_Z ex423_C ex423_U ex423_D
     ex423_m ex423_zu ex423_g2 ex423_ud /\
  ~is_adhesive_hlr_category
     (tag_cat (PTNets : ((pl423,pl423,tr423,tr423) ptmor, (pl423,tr423) ptnet) cat))
     ptnets_M
Proof
  `inj_ptmor ex423_Z ex423_C ex423_m` by
    (simp[fagt_4_21_u1_inj_def, fagt_4_23_c2_aux_2] >>
     simp[ex423_Z_def, ex423_m_def, ptx_net_def, ptx_mor_def, restrict_def] >>
     rw[] >> gvs[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (metis_tac[fagt_4_23_c1, fagt_4_23_c2_aux_4, fagt_4_23_c2_aux_5,
                 fagt_4_23_c2_aux_6, fagt_4_23_c2_aux_7, fagt_4_23_c2_aux_8,
                 fagt_4_23_c2_aux_9] >> NO_TAC) >>
  rewrite_tac[fagt_4_9_def] >>
  disch_then (assume_tac o last o CONJUNCTS) >>
  first_x_assum (qspecl_then [`ex423_Z`,`ex423_C`,`ex423_U`,`ex423_D`,
     `(ex423_Z,(ex423_m,ex423_C))`,`(ex423_Z,(ex423_zu,ex423_U))`,
     `(ex423_C,(ex423_g2,ex423_D))`,`(ex423_U,(ex423_ud,ex423_D))`] mp_tac) >>
  simp[fagt_11_11_aux_6, ptnets_M_def, fagt_4_23_c2_aux_7, fagt_4_23_c2_aux_2,
       fagt_4_23_c1_aux_4] >>
  metis_tac[fagt_4_20_aux_10, fagt_4_23_c2_aux_9]
QED
