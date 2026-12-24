Theory hlr4_23c1

Ancestors hlr4_21h hlr4_21b hlr4_21a hlr4_21u1 catA_4 graph2_2 graph2_1 pred_set

(* aux for 4.23-c1: places p, 1, 2, 1', 2' and (x,y) of the example *)
Datatype:
  pl423 = Pd | Pb num | Pc num | Pa num num
End

(* aux for 4.23-c1: transitions t_3, t_1, t_2, t_0, t_0' of the example *)
Datatype:
  tr423 = Tr3 | Tr1 | Tr2 | Tr0 | Tr0p
End

(* aux for 4.23-c1: the net D *)
Definition ex423_D_def:
  ex423_D =
    <| places := {Pd} ; trans := {Tr3} ;
       pre := (\t q. if q = Pd then 2 else 0) ; post := (\t q. 0) |>
End

(* aux for 4.23-c1: the net B *)
Definition ex423_B_def:
  ex423_B =
    <| places := {Pb 1; Pb 2} ; trans := {Tr1} ;
       pre := (\t q. if q = Pb 1 \/ q = Pb 2 then 1 else 0) ; post := (\t q. 0) |>
End

(* aux for 4.23-c1: the net C *)
Definition ex423_C_def:
  ex423_C =
    <| places := {Pc 1; Pc 2} ; trans := {Tr2} ;
       pre := (\t q. if q = Pc 1 \/ q = Pc 2 then 1 else 0) ; post := (\t q. 0) |>
End

(* aux for 4.23-c1: the net A *)
Definition ex423_A_def:
  ex423_A =
    <| places := {Pa 1 1; Pa 2 2; Pa 1 2; Pa 2 1} ; trans := {Tr0; Tr0p} ;
       pre := (\t q. if t = Tr0 then (if q = Pa 1 1 \/ q = Pa 2 2 then 1 else 0)
                     else (if q = Pa 1 2 \/ q = Pa 2 1 then 1 else 0)) ;
       post := (\t q. 0) |>
End

(* aux for 4.23-c1: the morphism g_1 : B -> D *)
Definition ex423_g1_def:
  ex423_g1 =
    (<| fP := restrict ex423_B.places (\q. Pd) ;
       fT := restrict ex423_B.trans (\t. Tr3) |> : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c1: the morphism g_2 : C -> D *)
Definition ex423_g2_def:
  ex423_g2 =
    (<| fP := restrict ex423_C.places (\q. Pd) ;
       fT := restrict ex423_C.trans (\t. Tr3) |> : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c1: the morphism p_1 : A -> B, (x,y) |-> x *)
Definition ex423_p1_def:
  ex423_p1 =
    (<| fP := restrict ex423_A.places (\q. case q of Pa x y => Pb x | _ => Pd) ;
       fT := restrict ex423_A.trans (\t. Tr1) |> : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c1: the morphism p_2 : A -> C, (x,y) |-> y *)
Definition ex423_p2_def:
  ex423_p2 =
    (<| fP := restrict ex423_A.places (\q. case q of Pa x y => Pc y | _ => Pd) ;
       fT := restrict ex423_A.trans (\t. Tr2) |> : (pl423,pl423,tr423,tr423) ptmor)
End

(* aux for 4.23-c1: the pushforward over a finite set, without the support condition *)
Theorem fagt_4_23_c1_aux_1:
  !(A : 'a set) (f : 'a -> 'b) w b.
    FINITE A ==> ms_push A f w b = SUM_IMAGE w {a | a IN A /\ f a = b}
Proof
  rw[ms_push_def] >>
  qabbrev_tac `S1 = {a | a IN A /\ w a <> 0 /\ f a = b}` >>
  qabbrev_tac `S0 = {a | a IN A /\ w a = 0 /\ f a = b}` >>
  `FINITE S1 /\ FINITE S0` by
    (conj_tac >> irule SUBSET_FINITE >> qexists_tac `A` >>
     simp[Abbr`S1`, Abbr`S0`, SUBSET_DEF]) >>
  `{a | a IN A /\ f a = b} = S1 UNION S0` by
    (simp[Abbr`S1`, Abbr`S0`, EXTENSION] >> metis_tac[]) >>
  `S1 INTER S0 = {}` by
    (simp[Abbr`S1`, Abbr`S0`, EXTENSION] >> metis_tac[]) >>
  `SUM_IMAGE w S0 = 0` by simp[SUM_IMAGE_ZERO, Abbr`S0`] >>
  simp[SUM_IMAGE_UNION, SUM_IMAGE_THM]
QED

(* aux for 4.23-c1: the multisets on P_A with marginals 1+2 and 1'+2' are
   pre(t_0) and pre(t_0') *)
Theorem fagt_4_23_c1_aux_2:
  !w. fcm_multiset ex423_A.places w /\
      ms_push ex423_A.places ex423_p1.fP w = ex423_B.pre Tr1 /\
      ms_push ex423_A.places ex423_p2.fP w = ex423_C.pre Tr2 ==>
      w = ex423_A.pre Tr0 \/ w = ex423_A.pre Tr0p
Proof
  rpt strip_tac >>
  `FINITE ex423_A.places` by simp[ex423_A_def] >>
  `!i. {a | a IN ex423_A.places /\ ex423_p1.fP a = Pb i} = {Pa i 1; Pa i 2} INTER ex423_A.places /\
       {a | a IN ex423_A.places /\ ex423_p2.fP a = Pc i} = {Pa 1 i; Pa 2 i} INTER ex423_A.places` by
    (rw[EXTENSION, ex423_A_def, ex423_p1_def, ex423_p2_def, restrict_def] >>
     eq_tac >> rw[] >> gvs[]) >>
  `w (Pa 1 1) + w (Pa 1 2) = 1 /\ w (Pa 2 1) + w (Pa 2 2) = 1 /\
   w (Pa 1 1) + w (Pa 2 1) = 1 /\ w (Pa 1 2) + w (Pa 2 2) = 1` by
    (qpat_x_assum `ms_push _ ex423_p1.fP _ = _`
       (fn th => map_every (fn n => assume_tac (AP_THM th n)) [``Pb 1``, ``Pb 2``]) >>
     qpat_x_assum `ms_push _ ex423_p2.fP _ = _`
       (fn th => map_every (fn n => assume_tac (AP_THM th n)) [``Pc 1``, ``Pc 2``]) >>
     gvs[fagt_4_23_c1_aux_1] >>
     gvs[ex423_A_def, ex423_B_def, ex423_C_def, SUM_IMAGE_THM, SUM_IMAGE_SING,
         DELETE_NON_ELEMENT_RWT, INSERT_INTER]) >>
  `!q. q NOTIN ex423_A.places ==> w q = 0` by fs[fcm_multiset_def] >>
  `(w (Pa 1 1) = 1 /\ w (Pa 1 2) = 0 /\ w (Pa 2 1) = 0 /\ w (Pa 2 2) = 1) \/
   (w (Pa 1 1) = 0 /\ w (Pa 1 2) = 1 /\ w (Pa 2 1) = 1 /\ w (Pa 2 2) = 0)` by
    decide_tac
  >| [disj1_tac, disj2_tac] >>
  simp[FUN_EQ_THM, ex423_A_def] >> qx_gen_tac `q` >>
  Cases_on `q IN ex423_A.places` >> gvs[ex423_A_def]
QED

(* aux for 4.23-c1: places of A are given by their two projections *)
Theorem fagt_4_23_c1_aux_3:
  !a b. a IN ex423_A.places /\ b IN ex423_A.places /\
        ex423_p1.fP a = ex423_p1.fP b /\ ex423_p2.fP a = ex423_p2.fP b ==> a = b
Proof
  rw[ex423_A_def, ex423_p1_def, ex423_p2_def, restrict_def] >> gvs[]
QED

(* aux for 4.23-c1: the four nets are objects and the four maps morphisms *)
Theorem fagt_4_23_c1_aux_4:
  wf_ptnet ex423_A /\ wf_ptnet ex423_B /\ wf_ptnet ex423_C /\ wf_ptnet ex423_D /\
  is_ptmor ex423_B ex423_D ex423_g1 /\ is_ptmor ex423_C ex423_D ex423_g2 /\
  is_ptmor ex423_A ex423_B ex423_p1 /\ is_ptmor ex423_A ex423_C ex423_p2
Proof
  rpt conj_tac >>
  simp[fagt_4_21_u1_def, fagt_4_21_u1_ptmor_def, fagt_4_21_aux_64] >>
  simp[ex423_A_def, ex423_B_def, ex423_C_def, ex423_D_def, ex423_g1_def,
       ex423_g2_def, ex423_p1_def, ex423_p2_def, restrict_def, fagt_4_21_aux_64,
       fagt_4_21_aux_66] >>
  rw[] >>
  TRY (rw[fcm_multiset_def] >> irule SUBSET_FINITE >>
       qexists_tac `{Pd; Pa 1 1; Pa 2 2; Pa 1 2; Pa 2 1}` >>
       rw[SUBSET_DEF] >> pop_assum mp_tac >> rw[] >> NO_TAC) >>
  rw[fagt_4_21_aux_65, FUN_EQ_THM] >> rw[] >> gvs[]
QED

(* aux for 4.23-c1: the square commutes *)
Theorem fagt_4_23_c1_aux_5:
  ptmor_comp ex423_A ex423_g1 ex423_p1 = ptmor_comp ex423_A ex423_g2 ex423_p2
Proof
  rw[fagt_4_21_aux_52] >>
  gvs[ex423_A_def, ex423_B_def, ex423_C_def, ex423_g1_def, ex423_g2_def,
      ex423_p1_def, ex423_p2_def, restrict_def]
QED

(* aux for 4.23-c1: the universal property of the square in PTNets *)
Theorem fagt_4_23_c1_aux_6:
  !(X : (pl423,tr423) ptnet) h k.
    wf_ptnet X /\ is_ptmor X ex423_B h /\ is_ptmor X ex423_C k /\
    ptmor_comp X ex423_g2 k = ptmor_comp X ex423_g1 h ==>
    ?!x. is_ptmor X ex423_A x /\
         ptmor_comp X ex423_p1 x = h /\ ptmor_comp X ex423_p2 x = k
Proof
  rpt strip_tac >>
  `!p. p IN X.places ==> (h.fP p = Pb 1 \/ h.fP p = Pb 2) /\
                         (k.fP p = Pc 1 \/ k.fP p = Pc 2)` by
    (fs[fagt_4_21_u1_ptmor_def, ex423_B_def, ex423_C_def] >> metis_tac[]) >>
  `!t. t IN X.trans ==> h.fT t = Tr1 /\ k.fT t = Tr2` by
    (fs[fagt_4_21_u1_ptmor_def, ex423_B_def, ex423_C_def] >> metis_tac[]) >>
  qabbrev_tac `xP = restrict X.places
     (\p. case (h.fP p, k.fP p) of (Pb i, Pc j) => Pa i j | _ => Pd)` >>
  `!p. p IN X.places ==> xP p IN ex423_A.places /\
                         ex423_p1.fP (xP p) = h.fP p /\ ex423_p2.fP (xP p) = k.fP p` by
    (gen_tac >> strip_tac >> first_x_assum drule >>
     rw[Abbr`xP`, restrict_def] >>
     simp[ex423_A_def, ex423_p1_def, ex423_p2_def, restrict_def]) >>
  `!p. p NOTIN X.places ==> xP p = ARB` by simp[Abbr`xP`, restrict_def] >>
  `!t. t IN X.trans ==>
       ms_push ex423_A.places ex423_p1.fP (ms_push X.places xP (X.pre t)) =
         ex423_B.pre Tr1 /\
       ms_push ex423_A.places ex423_p2.fP (ms_push X.places xP (X.pre t)) =
         ex423_C.pre Tr2 /\
       fcm_multiset ex423_A.places (ms_push X.places xP (X.pre t))` by
    (gen_tac >> strip_tac >>
     `fcm_multiset X.places (X.pre t)` by fs[fagt_4_21_u1_def] >>
     `!x. x IN X.places ==> xP x IN ex423_A.places` by metis_tac[] >>
     simp[fagt_4_21_aux_1, fagt_4_21_aux_mem] >>
     `ms_push X.places (\x. ex423_p1.fP (xP x)) = ms_push X.places h.fP /\
      ms_push X.places (\x. ex423_p2.fP (xP x)) = ms_push X.places k.fP` by
       (conj_tac >> irule fagt_4_21_aux_3 >> simp[]) >>
     simp[] >> fs[fagt_4_21_u1_ptmor_def] >> metis_tac[]) >>
  `ex423_A.pre Tr0 <> ex423_A.pre Tr0p` by
    (simp[ex423_A_def, FUN_EQ_THM] >> qexists_tac `Pa 1 1` >> simp[]) >>
  `!t. t IN X.trans ==> !p. X.post t p = 0` by
    (rpt strip_tac >> CCONTR_TAC >>
     `fcm_multiset X.places (X.post t)` by fs[fagt_4_21_u1_def] >>
     `p IN X.places` by (fs[fcm_multiset_def] >> metis_tac[]) >>
     `ms_push X.places h.fP (X.post t) (h.fP p) <> 0` by
       (irule fagt_4_21_aux_pos >> simp[]) >>
     `ms_push X.places h.fP (X.post t) = ex423_B.post Tr1` by
       (fs[fagt_4_21_u1_ptmor_def] >> metis_tac[]) >>
     fs[ex423_B_def]) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fP := xP ;
        fT := restrict X.trans (\t. if ms_push X.places xP (X.pre t) = ex423_A.pre Tr0
                                    then Tr0 else Tr0p) |>` >>
      `is_ptmor X ex423_A <| fP := xP ;
        fT := restrict X.trans (\t. if ms_push X.places xP (X.pre t) = ex423_A.pre Tr0
                                    then Tr0 else Tr0p) |>` by
        (simp[fagt_4_21_u1_ptmor_def, restrict_def] >> rpt strip_tac >>
         TRY (rw[] >> simp[ex423_A_def] >> NO_TAC) >>
         TRY (first_x_assum drule >> simp[] >> NO_TAC) >>
         TRY (res_tac >> NO_TAC) >>
         TRY (rw[] >> irule EQ_SYM >> irule fagt_4_23_c1_aux_2 >> simp[] >> NO_TAC) >>
         TRY (rw[] >> `ms_push X.places xP (X.pre tr) = ex423_A.pre Tr0p` by
                (qspec_then `ms_push X.places xP (X.pre tr)` mp_tac fagt_4_23_c1_aux_2 >>
                 simp[]) >> simp[] >> NO_TAC) >>
         `X.post tr = (\p. 0)` by simp[FUN_EQ_THM] >>
         simp[fagt_4_21_aux_64] >> simp[ex423_A_def]) >>
      simp[] >> conj_tac
      >- (qpat_x_assum `is_ptmor X ex423_B h` (fn th => assume_tac th >>
            simp[MATCH_MP (cj 2 fagt_4_21_aux_52) th]) >>
          simp[restrict_def] >> rw[] >> simp[ex423_p1_def, restrict_def] >>
          simp[ex423_A_def] >> rw[])
      >> qpat_x_assum `is_ptmor X ex423_C k` mp_tac >>
      disch_then (fn th => assume_tac th >> mp_tac (MATCH_MP (cj 2 fagt_4_21_aux_52) th)) >>
      disch_then (fn th => simp[th]) >>
      simp[restrict_def] >> rw[] >> simp[ex423_p2_def, restrict_def] >>
      simp[ex423_A_def] >> rw[])
  >> qx_genl_tac [`x`, `y`] >> strip_tac >>
  `!p. p IN X.places ==> ex423_p1.fP (x.fP p) = ex423_p1.fP (y.fP p) /\
                         ex423_p2.fP (x.fP p) = ex423_p2.fP (y.fP p)` by
    (rpt strip_tac >>
     qpat_x_assum `ptmor_comp X ex423_p1 x = _` (mp_tac o Q.AP_TERM `ptmor_fP`) >>
     qpat_x_assum `ptmor_comp X ex423_p1 y = _` (mp_tac o Q.AP_TERM `ptmor_fP`) >>
     qpat_x_assum `ptmor_comp X ex423_p2 x = _` (mp_tac o Q.AP_TERM `ptmor_fP`) >>
     qpat_x_assum `ptmor_comp X ex423_p2 y = _` (mp_tac o Q.AP_TERM `ptmor_fP`) >>
     simp[ptmor_comp_def, restrict_def, FUN_EQ_THM] >> rpt strip_tac >>
     rpt (first_x_assum (qspec_then `p` mp_tac)) >> simp[]) >>
  `!p. p IN X.places ==> x.fP p = y.fP p` by
    (rpt strip_tac >> irule fagt_4_23_c1_aux_3 >>
     `x.fP p IN ex423_A.places /\ y.fP p IN ex423_A.places` by
       fs[fagt_4_21_u1_ptmor_def] >>
     simp[]) >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
  conj_tac
  >- (gen_tac >> Cases_on `x' IN X.places` >> fs[fagt_4_21_u1_ptmor_def])
  >> qx_gen_tac `t` >> Cases_on `t IN X.trans` >- (
  `ms_push X.places x.fP = ms_push X.places y.fP` by
    (irule fagt_4_21_aux_3 >> simp[]) >>
  `ex423_A.pre (x.fT t) = ex423_A.pre (y.fT t)` by
    (fs[fagt_4_21_u1_ptmor_def] >> metis_tac[]) >>
  `x.fT t IN ex423_A.trans /\ y.fT t IN ex423_A.trans` by
    fs[fagt_4_21_u1_ptmor_def] >>
  qpat_x_assum `ex423_A.pre Tr0 <> _` mp_tac >>
  fs[ex423_A_def] >> gvs[]) >>
  fs[fagt_4_21_u1_ptmor_def]
QED

(* Claim 4.23-c1 p93 l12 | deps: Fact 4.21 | proof: own *)
Theorem fagt_4_23_c1:
  is_pullback PTNets (ex423_A, ex423_B, ex423_C, ex423_D)
    (ex423_g2, ex423_g1) (ex423_p1, ex423_p2) /\
  ~inj_ptmor ex423_B ex423_D ex423_g1 /\ ~inj_ptmor ex423_C ex423_D ex423_g2 /\
  ~inj_ptmor ex423_A ex423_B ex423_p1 /\ ~inj_ptmor ex423_A ex423_C ex423_p2 /\
  ~is_pullback Sets (ex423_A.trans, ex423_B.trans, ex423_C.trans, ex423_D.trans)
    (ex423_g2.fT, ex423_g1.fT) (ex423_p1.fT, ex423_p2.fT)
Proof
  rpt conj_tac
  >- (simp[fagt_2_22_def, fagt_4_21_aux_51, fagt_4_23_c1_aux_4] >>
      metis_tac[fagt_4_23_c1_aux_5, fagt_4_23_c1_aux_6])
  >- (rewrite_tac[fagt_4_21_u1_inj_def] >> strip_tac >>
      first_x_assum (qspecl_then [`Pb 1`, `Pb 2`] mp_tac) >>
      rpt (pop_assum kall_tac) >>
      simp_tac (srw_ss()) [ex423_g1_def, ex423_B_def, restrict_def])
  >- (rewrite_tac[fagt_4_21_u1_inj_def] >> strip_tac >>
      first_x_assum (qspecl_then [`Pc 1`, `Pc 2`] mp_tac) >>
      rpt (pop_assum kall_tac) >>
      simp_tac (srw_ss()) [ex423_g2_def, ex423_C_def, restrict_def])
  >- (rewrite_tac[fagt_4_21_u1_inj_def] >> strip_tac >>
      first_x_assum (qspecl_then [`Pa 1 1`, `Pa 1 2`] mp_tac) >>
      rpt (pop_assum kall_tac) >>
      simp_tac (srw_ss()) [ex423_p1_def, ex423_A_def, restrict_def])
  >- (rewrite_tac[fagt_4_21_u1_inj_def] >> strip_tac >>
      first_x_assum (qspecl_then [`Pa 1 1`, `Pa 2 1`] mp_tac) >>
      rpt (pop_assum kall_tac) >>
      simp_tac (srw_ss()) [ex423_p2_def, ex423_A_def, restrict_def])
  >> rewrite_tac[fagt_2_22_def] >> strip_tac >>
  qpat_x_assum `!X h k. _`
    (qspecl_then [`{Tr0}`, `restrict {Tr0} (\t. Tr1)`, `restrict {Tr0} (\t. Tr2)`] mp_tac) >>
  rpt (pop_assum kall_tac) >>
  simp_tac (srw_ss()) [Sets_def, restrict_def, ex423_A_def, ex423_B_def, ex423_C_def,
    ex423_D_def, ex423_g1_def, ex423_g2_def, ex423_p1_def, ex423_p2_def,
    EXISTS_UNIQUE_THM] >>
  rpt strip_tac >> disj2_tac >>
  qexistsl_tac [`\t. if t = Tr0 then Tr0 else ARB`, `\t. if t = Tr0 then Tr0p else ARB`] >>
  simp[FUN_EQ_THM] >> rw[] >> rw[] >> qexists_tac `Tr0` >> simp[]
QED
