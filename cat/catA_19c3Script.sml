Theory catA_19c3

Ancestors algB_9 algB_8 algB_7 algB_1 graph2_2 catA_1 pred_set list

(* aux for A.19-c3: one sort, one binary operation *)
Definition c3_sig_def:
  c3_sig = <| sorts := (UNIV : unit set) ;
              ops := \(w : unit list, s : unit).
                       if w = [(); ()] then {()} else ({} : unit set) |>
End

(* aux for A.19-c3: the empty algebra *)
Definition c3_A_def:
  c3_A = <| carrier := (\s : unit. ({} : num set)) ;
            opfn := (\op : unit. \args : num list. (ARB : num)) |>
End

(* aux for A.19-c3: the one-point algebra {0} *)
Definition c3_B_def:
  c3_B = <| carrier := (\s : unit. {0n}) ;
            opfn := (\op : unit. \args. if args = [0n; 0] then 0n else ARB) |>
End

(* aux for A.19-c3: the one-point algebra {1} *)
Definition c3_C_def:
  c3_C = <| carrier := (\s : unit. {1n}) ;
            opfn := (\op : unit. \args. if args = [1n; 1] then 1n else ARB) |>
End

(* aux for A.19-c3: the test algebra {0,1,2}, with h(x,y) = 2 for mixed arguments *)
Definition c3_X_def:
  c3_X = <| carrier := (\s : unit. {0n; 1; 2}) ;
            opfn := (\op : unit. \args.
                       if LENGTH args = 2 /\ EVERY (\x. x IN {0n; 1; 2}) args then
                         (if args = [0; 0] then 0n else if args = [1; 1] then 1 else 2)
                       else ARB) |>
End

(* aux for A.19-c3: the morphism out of the empty algebra *)
Definition c3_f_def:
  c3_f = (\s : unit. \x : num. (ARB : num))
End

(* aux for A.19-c3: B -> X *)
Definition c3_u_def:
  c3_u = (\s : unit. \x : num. if x = 0 then 0n else ARB)
End

(* aux for A.19-c3: C -> X *)
Definition c3_v_def:
  c3_v = (\s : unit. \x : num. if x = 1 then 1n else ARB)
End

(* aux for A.19-c3 *)
Theorem c3_len2:
  !l : 'a list. LENGTH l = 2 <=> ?a b. l = [a; b]
Proof
  Cases >> simp[] >> Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[]
QED

(* aux for A.19-c3 *)
Theorem c3_ops:
  op IN c3_sig.ops (w, s) <=> w = [(); ()]
Proof
  rw[c3_sig_def]
QED

(* aux for A.19-c3 *)
Theorem c3_wf:
  wf_sig c3_sig
Proof
  rw[fagt_B_1_def, c3_sig_def] >>
  rw[DISJOINT_DEF, EXTENSION] >> Cases_on `w = [(); ()]` >> simp[] >>
  Cases_on `w' = [(); ()]` >> fs[]
QED

(* aux for A.19-c3: unfold the argument condition for the one binary operation *)
Theorem c3_args:
  (LENGTH args = LENGTH [(); ()] /\
   !i. i < LENGTH [(); ()] ==> EL i args IN P (EL i [(); ()])) <=>
  ?a b. args = [a; b] /\ a IN P () /\ b IN P ()
Proof
  eq_tac
  >- (strip_tac >> `?a b. args = [a; b]` by metis_tac[c3_len2, LENGTH] >>
      fs[] >> first_assum (qspec_then `0` mp_tac) >>
      first_x_assum (qspec_then `1` mp_tac) >> simp[])
  >> strip_tac >> simp[] >> Cases >> simp[] >> Cases_on `n` >> simp[]
QED

(* aux for A.19-c3 *)
Theorem c3_algs:
  is_alg c3_sig c3_A /\ is_alg c3_sig c3_B /\ is_alg c3_sig c3_C /\
  is_alg c3_sig c3_X
Proof
  rw[fagt_B_7_def, c3_ops] >>
  fs[c3_sig_def, c3_A_def, c3_B_def, c3_C_def, c3_X_def] >> rw[] >>
  fs[c3_len2] >> rw[] >>
  fs[DECIDE ``i < 2 <=> i = 0 \/ i = 1``, DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[] >> fs[]
QED

(* aux for A.19-c3 *)
Theorem c3_homs:
  is_hom c3_sig c3_A c3_B c3_f /\ is_hom c3_sig c3_A c3_C c3_f /\
  is_hom c3_sig c3_B c3_X c3_u /\ is_hom c3_sig c3_C c3_X c3_v
Proof
  rw[fagt_B_8_def, c3_algs, c3_ops] >>
  fs[c3_A_def, c3_B_def, c3_C_def, c3_X_def, c3_f_def, c3_u_def, c3_v_def] >>
  rw[] >> fs[c3_len2] >> rw[] >>
  fs[DECIDE ``i < 2 <=> i = 0 \/ i = 1``, DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[] >> fs[] >> EVAL_TAC
QED

(* aux for A.19-c3: a pushout in Sets is jointly surjective *)
Theorem c3_sets_cover:
  is_pushout Sets (A,B,C,D) (f,g) (f',g') /\ (z : num) IN D ==>
  (?b. b IN B /\ g' b = z) \/ (?c. c IN C /\ f' c = z)
Proof
  rw[fagt_2_16_def] >> spose_not_then strip_assume_tac >>
  first_x_assum (qspecl_then [`{0n; 1}`, `\b. if b IN B then 0n else ARB`,
                              `\c. if c IN C then 0n else ARB`] mp_tac) >>
  impl_tac >- (fs[Sets_def, FUN_EQ_THM] >> rw[] >> metis_tac[]) >>
  rw[EXISTS_UNIQUE_THM] >> disj2_tac >>
  qexistsl_tac [`\x. if x IN D then 0n else ARB`,
                `\x. if x IN D then (if x = z then 1 else 0n) else ARB`] >>
  fs[Sets_def, FUN_EQ_THM] >> rw[] >> qexists_tac `z` >> simp[]
QED

(* Claim A.19-c3 p335 l8 | deps: Def A.17, Ex A.3, Def B.9 | proof: own *)
Theorem fagt_A_19_c3:
  wf_sig c3_sig /\
  is_hom c3_sig c3_A c3_B c3_f /\ is_hom c3_sig c3_A c3_C c3_f /\
  !D f' g'.
    is_pushout Sets (c3_A.carrier (), c3_B.carrier (), c3_C.carrier (), D.carrier ())
      (c3_f (), c3_f ()) (f' (), g' ()) ==>
    ~is_pushout (Alg c3_sig) (c3_A, c3_B, c3_C, D) (c3_f, c3_f) (f', g')
Proof
  rw[c3_wf, c3_homs] >> strip_tac >>
  qpat_x_assum `is_pushout (Alg _) _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_x_assum (qspecl_then [`c3_X`, `c3_u`, `c3_v`] mp_tac) >>
  impl_tac
  >- (simp[fagt_B_9_def, c3_algs, c3_homs] >> rw[FUN_EQ_THM, c3_A_def]) >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [fagt_B_9_def]) >>
  `x () (g' () 0) = 0` by
    (qpat_x_assum `(\s x'. _) = c3_u` (mp_tac o C AP_THM ``0n`` o C AP_THM ``()``) >>
     simp[c3_B_def, c3_u_def]) >>
  `x () (f' () 1) = 1` by
    (qpat_x_assum `(\s x'. _) = c3_v` (mp_tac o C AP_THM ``1n`` o C AP_THM ``()``) >>
     simp[c3_C_def, c3_v_def]) >>
  `g' () 0 IN D.carrier ()` by
    (qpat_x_assum `is_hom c3_sig c3_B D g'` mp_tac >>
     simp[fagt_B_8_def, c3_B_def]) >>
  `f' () 1 IN D.carrier ()` by
    (qpat_x_assum `is_hom c3_sig c3_C D f'` mp_tac >>
     simp[fagt_B_8_def, c3_C_def]) >>
  qabbrev_tac `d = D.opfn () [g' () 0; f' () 1]` >>
  `d IN D.carrier ()` by
    (qpat_x_assum `is_alg c3_sig D` mp_tac >> simp[fagt_B_7_def] >> strip_tac >>
     qunabbrev_tac `d` >> first_x_assum irule >> qexists_tac `[(); ()]` >>
     simp[c3_ops] >> Cases >> simp[] >> Cases_on `n` >> simp[]) >>
  `x () d = 2` by
    (qpat_x_assum `is_hom c3_sig D c3_X x` mp_tac >> simp[fagt_B_8_def] >>
     strip_tac >> qunabbrev_tac `d` >>
     first_x_assum (qspecl_then [`[(); ()]`, `[g' () 0; f' () 1]`] mp_tac) >>
     impl_tac >- (simp[c3_ops] >> Cases >> simp[] >> Cases_on `n` >> simp[]) >>
     simp[c3_X_def] >> EVAL_TAC >> simp[]) >>
  drule_all c3_sets_cover >> simp[c3_B_def, c3_C_def] >>
  metis_tac[DECIDE ``0n <> 2 /\ 1n <> 2``]
QED
