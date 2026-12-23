Theory agraph12_2c2

Ancestors agraph12_1 hlr7_2 agraph9_21c3 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 12.2-c2: the graph with no graph items and data nodes the carriers of an algebra *)
Definition c122_empty_def:
  c122_empty (Sd : 's set) (D : ('a,'o,'s) alg) =
    <| VG := ({} : 'vg set); EG := ({} : 'eg set);
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := ({} : 'ena set); EEA := ({} : 'eea set);
       sourceG := (\e. ARB); targetG := (\e. ARB);
       sourceNA := (\e. ARB); targetNA := (\e. ARB);
       sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
End

(* aux for 12.2-c2: one node v with two attribute edges v -> m and v -> p *)
Definition c122_C_def:
  c122_C (Sd : 's set) (D : ('a,'o,'s) alg) (v : 'vg) (e1 : 'ena) (e2 : 'ena) m p =
    <| VG := {v}; EG := ({} : 'eg set);
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := {e1; e2}; EEA := ({} : 'eea set);
       sourceG := (\e. ARB); targetG := (\e. ARB);
       sourceNA := (\e. v); targetNA := (\e. if e = e1 then m else p);
       sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
End

(* aux for 12.2-c2: PC(a) holds vacuously when no M' morphism P -> G exists (part (i)) *)
Theorem fagt_12_2_c2_aux_vac:
  !C Mp G P Cc a.
    G IN C.obj /\ P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\
    (!p. p IN C.hom P G ==> p NOTIN Mp) ==>
    con_sat C Mp G (con_atom P Cc a)
Proof
  rw[fagt_7_2_def] >> metis_tac[]
QED

(* aux for 12.2-c2: a sortwise bijective homomorphism has an inverse homomorphism *)
Theorem fagt_12_2_c2_aux_inv:
  !SIG A B i.
    is_hom SIG A B i /\ (!s. BIJ (i s) (A.carrier s) (B.carrier s)) ==>
    ?k. is_hom SIG B A k /\
        (!s x. x IN A.carrier s ==> k s (i s x) = x) /\
        (!s y. y IN B.carrier s ==> i s (k s y) = y)
Proof
  rpt strip_tac >>
  qexists_tac `\s y. if y IN B.carrier s then LINV (i s) (A.carrier s) y else ARB` >>
  `!s x. x IN A.carrier s ==> i s x IN B.carrier s` by fs[fagt_B_8_def] >>
  `!s x. x IN A.carrier s ==> LINV (i s) (A.carrier s) (i s x) = x` by
    (rpt strip_tac >> irule LINV_DEF >> metis_tac[BIJ_DEF]) >>
  `!s y. y IN B.carrier s ==> i s (LINV (i s) (A.carrier s) y) = y` by
    metis_tac[BIJ_LINV_INV] >>
  `!s y. y IN B.carrier s ==> LINV (i s) (A.carrier s) y IN A.carrier s` by
    (rpt strip_tac >> `BIJ (LINV (i s) (A.carrier s)) (B.carrier s) (A.carrier s)`
       by metis_tac[BIJ_LINV_BIJ] >> fs[BIJ_DEF, INJ_DEF]) >>
  reverse conj_tac >- simp[] >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  simp[fagt_B_8_def] >> rpt strip_tac >>
  qabbrev_tac `args' = GENLIST (\j. LINV (i (EL j w)) (A.carrier (EL j w)) (EL j args)) (LENGTH w)` >>
  `B.opfn op args IN B.carrier s` by
    (qpat_x_assum `is_alg SIG B` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
     first_x_assum irule >> metis_tac[]) >>
  `GENLIST (\i'. if EL i' args IN B.carrier (EL i' w)
                 then LINV (i (EL i' w)) (A.carrier (EL i' w)) (EL i' args) else ARB)
           (LENGTH w) = args'` by
    (simp[Abbr `args'`, listTheory.GENLIST_FUN_EQ]) >>
  simp[] >>
  `LENGTH args' = LENGTH w /\
   (!j. j < LENGTH w ==> EL j args' IN A.carrier (EL j w))` by simp[Abbr `args'`] >>
  `i s (A.opfn op args') =
   B.opfn op (GENLIST (\j. i (EL j w) (EL j args')) (LENGTH w))` by
    (first_x_assum irule >> simp[]) >>
  `GENLIST (\j. i (EL j w) (EL j args')) (LENGTH w) = args` by
    (irule listTheory.LIST_EQ >> simp[Abbr `args'`]) >>
  `A.opfn op args' IN A.carrier s` by
    (qpat_x_assum `is_alg SIG A` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
     first_x_assum irule >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 12.2-c2: an injective homomorphism precomposed with an isomorphism *)
Theorem fagt_12_2_c2_aux_pre:
  !SIG A B D i f.
    is_hom SIG A B i /\ (!s. BIJ (i s) (A.carrier s) (B.carrier s)) /\
    is_hom SIG B D f /\ (!s. INJ (f s) (B.carrier s) (D.carrier s)) ==>
    ?h. is_hom SIG A D h /\ (!s. INJ (h s) (A.carrier s) (D.carrier s)) /\
        (!s x. x IN A.carrier s ==> h s x = f s (i s x))
Proof
  rpt strip_tac >>
  qexists_tac `\s x. if x IN A.carrier s then f s (i s x) else ARB` >>
  conj_tac >- (irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  simp[] >> gen_tac >>
  `BIJ (i s) (A.carrier s) (B.carrier s) /\ INJ (f s) (B.carrier s) (D.carrier s)` by simp[] >>
  fs[BIJ_DEF, INJ_DEF]
QED

(* aux for 12.2-c2: an injective homomorphism transported along an isomorphism *)
Theorem fagt_12_2_c2_aux_post:
  !SIG A B D i h.
    is_hom SIG A B i /\ (!s. BIJ (i s) (A.carrier s) (B.carrier s)) /\
    is_hom SIG A D h /\ (!s. INJ (h s) (A.carrier s) (D.carrier s)) ==>
    ?f. is_hom SIG B D f /\ (!s. INJ (f s) (B.carrier s) (D.carrier s)) /\
        (!s x. x IN A.carrier s ==> f s (i s x) = h s x)
Proof
  rpt strip_tac >>
  drule_all fagt_12_2_c2_aux_inv >> strip_tac >>
  `!s y. y IN B.carrier s ==> k s y IN A.carrier s` by fs[fagt_B_8_def] >>
  `!s x. x IN A.carrier s ==> i s x IN B.carrier s` by fs[fagt_B_8_def] >>
  qexists_tac `\s y. if y IN B.carrier s then h s (k s y) else ARB` >>
  conj_tac >- (irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  simp[] >> gen_tac >>
  `INJ (h s) (A.carrier s) (D.carrier s)` by simp[] >>
  fs[INJ_DEF] >> metis_tac[]
QED

(* aux for 12.2-c2: a copy of the ground term algebra is initial *)
Theorem fagt_12_2_c2_aux_init:
  !SIG T0 i0 D f g.
    wf_sig SIG /\ is_hom SIG (term_alg SIG (\s. EMPTY)) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. EMPTY)).carrier s) (T0.carrier s)) /\
    is_hom SIG T0 D f /\ is_hom SIG T0 D g ==> f = g
Proof
  rpt strip_tac >>
  `is_alg SIG D` by fs[fagt_B_8_def] >>
  `(\s x. if x IN (term_alg SIG (\s. EMPTY)).carrier s then f s (i0 s x) else ARB) =
   eval_hom SIG D /\
   (\s x. if x IN (term_alg SIG (\s. EMPTY)).carrier s then g s (i0 s x) else ARB) =
   eval_hom SIG D` by
    (conj_tac >> irule fagt_B_16_aux_evu >> simp[] >>
     irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  simp[FUN_EQ_THM] >> qx_genl_tac [`s`, `y`] >>
  Cases_on `y IN T0.carrier s`
  >- (`?t. t IN (term_alg SIG (\s. EMPTY)).carrier s /\ i0 s t = y` by
        (`BIJ (i0 s) ((term_alg SIG (\s. EMPTY)).carrier s) (T0.carrier s)` by simp[] >>
         fs[BIJ_DEF, SURJ_DEF]) >>
      fs[FUN_EQ_THM] >> metis_tac[])
  >- fs[fagt_B_8_def]
QED
