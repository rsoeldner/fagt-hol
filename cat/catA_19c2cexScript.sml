Theory catA_19c2cex

Ancestors algB_9 algB_8 algB_7 algB_1 graph2_2 catA_1 pred_set list cardinal

(* aux for A.19-c2: one sort, one binary operation per set of numbers *)
Definition cx_sig_def:
  cx_sig = <| sorts := (UNIV : unit set) ;
              ops := \(w : unit list, s : unit).
                       if w = [(); ()] then (UNIV : (num -> bool) set) else {} |>
End

(* aux for A.19-c2: the empty algebra *)
Definition cx_A_def:
  cx_A = <| carrier := (\s : unit. ({} : num set)) ;
            opfn := (\op : num -> bool. \args : num list. (ARB : num)) |>
End

(* aux for A.19-c2: the one-point algebra {0} *)
Definition cx_B_def:
  cx_B = <| carrier := (\s : unit. {0n}) ;
            opfn := (\op : num -> bool. \args. if args = [0n; 0] then 0n else ARB) |>
End

(* aux for A.19-c2: the one-point algebra {1} *)
Definition cx_C_def:
  cx_C = <| carrier := (\s : unit. {1n}) ;
            opfn := (\op : num -> bool. \args. if args = [1n; 1] then 1n else ARB) |>
End

(* aux for A.19-c2: the test algebra {0,1,2,3}; mixed arguments give 2 under k, 3 otherwise *)
Definition cx_X_def:
  cx_X (k : num -> bool) =
    <| carrier := (\s : unit. {0n; 1; 2; 3}) ;
       opfn := (\op. \args.
                  if LENGTH args = 2 /\ EVERY (\x. x IN {0n; 1; 2; 3}) args then
                    (if args = [0; 0] then 0n else if args = [1; 1] then 1
                     else if op = k then 2 else 3)
                  else ARB) |>
End

(* aux for A.19-c2: the morphism out of the empty algebra *)
Definition cx_f_def:
  cx_f = (\s : unit. \x : num. (ARB : num))
End

(* aux for A.19-c2: B -> X *)
Definition cx_u_def:
  cx_u = (\s : unit. \x : num. if x = 0 then 0n else ARB)
End

(* aux for A.19-c2: C -> X *)
Definition cx_v_def:
  cx_v = (\s : unit. \x : num. if x = 1 then 1n else ARB)
End

(* aux for A.19-c2 *)
Theorem cx_len2:
  !l : 'a list. LENGTH l = 2 <=> ?a b. l = [a; b]
Proof
  Cases >> simp[] >> Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[]
QED

(* aux for A.19-c2 *)
Theorem cx_ops:
  op IN cx_sig.ops (w, s) <=> w = [(); ()]
Proof
  rw[cx_sig_def]
QED

(* aux for A.19-c2 *)
Theorem cx_wf:
  wf_sig cx_sig
Proof
  rw[fagt_B_1_def, cx_sig_def] >>
  rw[DISJOINT_DEF, EXTENSION] >> Cases_on `w = [(); ()]` >> simp[] >>
  Cases_on `w' = [(); ()]` >> fs[]
QED

(* aux for A.19-c2 *)
Theorem cx_algs:
  is_alg cx_sig cx_A /\ is_alg cx_sig cx_B /\ is_alg cx_sig cx_C /\
  !k. is_alg cx_sig (cx_X k)
Proof
  rw[fagt_B_7_def, cx_ops] >>
  fs[cx_sig_def, cx_A_def, cx_B_def, cx_C_def, cx_X_def] >> rw[] >>
  fs[cx_len2] >> rw[] >>
  fs[DECIDE ``i < 2 <=> i = 0 \/ i = 1``, DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[] >> fs[]
QED

(* aux for A.19-c2 *)
Theorem cx_homs:
  is_hom cx_sig cx_A cx_B cx_f /\ is_hom cx_sig cx_A cx_C cx_f /\
  !k. is_hom cx_sig cx_B (cx_X k) cx_u /\ is_hom cx_sig cx_C (cx_X k) cx_v
Proof
  rw[fagt_B_8_def, cx_algs, cx_ops] >>
  fs[cx_A_def, cx_B_def, cx_C_def, cx_X_def, cx_f_def, cx_u_def, cx_v_def] >>
  rw[] >> fs[cx_len2] >> rw[] >>
  fs[DECIDE ``i < 2 <=> i = 0 \/ i = 1``, DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[] >> fs[] >> EVAL_TAC
QED

(* aux for A.19-c2: with more operations than carrier elements no pushout exists, although univ(:num) is infinite *)
Theorem fagt_A_19_c2_aux_cex:
  INFINITE univ(:num) /\ wf_sig cx_sig /\
  cx_f IN (Alg cx_sig).hom cx_A cx_B /\ cx_f IN (Alg cx_sig).hom cx_A cx_C /\
  ~?D f' g'. is_pushout (Alg cx_sig) (cx_A, cx_B, cx_C, D) (cx_f, cx_f) (f', g')
Proof
  simp[cx_wf, fagt_B_9_def, cx_homs] >> rpt strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [fagt_B_9_def]) >>
  `g' () 0 IN D.carrier ()` by
    (qpat_x_assum `is_hom cx_sig cx_B D g'` mp_tac >> simp[fagt_B_8_def, cx_B_def]) >>
  `f' () 1 IN D.carrier ()` by
    (qpat_x_assum `is_hom cx_sig cx_C D f'` mp_tac >> simp[fagt_B_8_def, cx_C_def]) >>
  `!j k. j <> k ==> D.opfn j [g' () 0; f' () 1] <> D.opfn k [g' () 0; f' () 1]` by
    (rpt strip_tac >>
     first_x_assum (qspecl_then [`cx_X k`, `cx_u`, `cx_v`] mp_tac) >>
     impl_tac
     >- (simp[cx_algs, cx_homs] >> rw[FUN_EQ_THM, cx_A_def]) >>
     disch_then (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
     `x () (g' () 0) = 0` by
       (qpat_x_assum `(\s x'. _) = cx_u` (mp_tac o C AP_THM ``0n`` o C AP_THM ``()``) >>
        simp[cx_B_def, cx_u_def]) >>
     `x () (f' () 1) = 1` by
       (qpat_x_assum `(\s x'. _) = cx_v` (mp_tac o C AP_THM ``1n`` o C AP_THM ``()``) >>
        simp[cx_C_def, cx_v_def]) >>
     `!op. x () (D.opfn op [g' () 0; f' () 1]) = (cx_X k).opfn op [0; 1]` by
       (gen_tac >> qpat_x_assum `is_hom cx_sig D (cx_X k) x` mp_tac >>
        simp[fagt_B_8_def] >> strip_tac >>
        first_x_assum (qspecl_then [`[(); ()]`, `op`, `[g' () 0; f' () 1]`] mp_tac) >>
        impl_tac >- (simp[cx_ops] >> Cases >> simp[] >> Cases_on `n` >> simp[]) >>
        simp[] >> EVAL_TAC >> simp[]) >>
     `x () (D.opfn j [g' () 0; f' () 1]) = x () (D.opfn k [g' () 0; f' () 1])` by
       metis_tac[] >>
     pop_assum mp_tac >> ASM_REWRITE_TAC [] >> simp[cx_X_def]) >>
  mp_tac (INST_TYPE [alpha |-> ``:num``] CANTOR_THM_UNIV) >>
  simp[cardleq_def, INJ_DEF] >>
  qexists_tac `\k. D.opfn k [g' () 0; f' () 1]` >> metis_tac[]
QED
