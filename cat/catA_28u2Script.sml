Theory catA_28u2

Ancestors algB_14 algB_7 algB_1 pred_set list

(* S with OP, plus a constant x^A : -> s per x in CA s and x^B : -> s per x in CB s *)
Definition csig_def:
  csig SIG CA CB =
    <| sorts := SIG.sorts ;
       ops := \(w,s).
         IMAGE INL (SIG.ops (w,s)) UNION
         (if w = [] /\ s IN SIG.sorts then
            IMAGE (\x. INR (INL (s,x))) (CA s) UNION
            IMAGE (\x. INR (INR (s,x))) (CB s)
          else EMPTY) |>
End

(* A as an algebra over Sigma + OP_A: x^A denotes x *)
Definition ext_left_def:
  ext_left SIG A (B : ('b,'o,'s) alg) =
    <| carrier := A.carrier ;
       opfn := \(op : 'o + ('s # 'a + 's # 'b)) args.
         case op of
           INL op0 => A.opfn op0 args
         | INR (INL p) =>
             if args = [] /\ FST p IN SIG.sorts /\ SND p IN A.carrier (FST p)
             then SND p else ARB
         | INR (INR _) => ARB |>
End

(* B as an algebra over Sigma + OP_B: x^B denotes x *)
Definition ext_right_def:
  ext_right SIG (A : ('a,'o,'s) alg) B =
    <| carrier := B.carrier ;
       opfn := \(op : 'o + ('s # 'a + 's # 'b)) args.
         case op of
           INL op0 => B.opfn op0 args
         | INR (INR p) =>
             if args = [] /\ FST p IN SIG.sorts /\ SND p IN B.carrier (FST p)
             then SND p else ARB
         | INR (INL _) => ARB |>
End

(* E: ground equations of Sigma + OP_A valid in A, and of Sigma + OP_B valid in B *)
Definition coprod_eqs_def:
  coprod_eqs SIG A B =
    {(t,t') | ?s. t IN fagt_B_13_ground (csig SIG A.carrier (\s. EMPTY)) s /\
                  t' IN fagt_B_13_ground (csig SIG A.carrier (\s. EMPTY)) s /\
                  eval_term (ext_left SIG A B) t =
                  eval_term (ext_left SIG A B) t'} UNION
    {(t,t') | ?s. t IN fagt_B_13_ground (csig SIG (\s. EMPTY) B.carrier) s /\
                  t' IN fagt_B_13_ground (csig SIG (\s. EMPTY) B.carrier) s /\
                  eval_term (ext_right SIG A B) t =
                  eval_term (ext_right SIG A B) t'}
End

(* aux for A.28-u2: terms stay well formed in a larger signature with the same sorts *)
Theorem fagt_A_28_u2_aux_mono:
  !SIG X t. wf_term SIG X t ==>
    !SIG'. SIG'.sorts = SIG.sorts /\ (!w s. SIG.ops (w,s) SUBSET SIG'.ops (w,s)) ==>
    wf_term SIG' X t
Proof
  ho_match_mp_tac wf_term_ind >> rw[wf_term_def] >>
  fs[SUBSET_DEF, EVERY_MEM] >> qexists_tac `w` >> simp[]
QED

(* aux for A.28-u2: Sigma(A+B) is a signature *)
Theorem fagt_A_28_u2_aux_sig:
  !SIG CA CB. wf_sig SIG ==> wf_sig (csig SIG CA CB)
Proof
  rw[fagt_B_1_def, csig_def] >>
  rw[IN_DISJOINT] >> fs[IN_DISJOINT] >> TRY (Cases_on `x`) >> fs[] >>
  TRY (Cases_on `y`) >> fs[] >> metis_tac[pairTheory.PAIR_EQ]
QED

(* aux for A.28-u2: A is an algebra over Sigma + OP_A *)
Theorem fagt_A_28_u2_aux_left:
  !SIG A B. is_alg SIG A ==>
    is_alg (csig SIG A.carrier (\s. EMPTY)) (ext_left SIG A B)
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_B_7_def] >> rpt conj_tac
  >- simp[csig_def, ext_left_def]
  >- (rpt gen_tac >> simp[csig_def] >> strip_tac
      >- (fs[ext_left_def] >> first_x_assum irule >> metis_tac[])
      >> Cases_on `w = []` >> fs[] >> Cases_on `s IN SIG.sorts` >> fs[] >>
      fs[ext_left_def])
  >> rpt gen_tac >> simp[csig_def] >> strip_tac >> Cases_on `op`
  >- (simp[ext_left_def] >>
      qpat_x_assum `!op args. _ ==> A.opfn op args = ARB` match_mp_tac >>
      rpt strip_tac >>
      qpat_x_assum `!w s. _ ==> _ ==> ?i. _` (qspecl_then [`w`,`s`] mp_tac) >>
      simp[ext_left_def])
  >> rename1 `INR y` >> Cases_on `y` >> simp[ext_left_def] >>
  rename1 `INR (INL p)` >> Cases_on `p` >> simp[] >>
  Cases_on `args = [] /\ q IN SIG.sorts /\ r IN A.carrier q` >> simp[] >>
  qpat_x_assum `!w s. _ ==> _ ==> ?i. _` (qspecl_then [`[]`,`q`] mp_tac) >>
  simp[]
QED

(* aux for A.28-u2: B is an algebra over Sigma + OP_B *)
Theorem fagt_A_28_u2_aux_right:
  !SIG A B. is_alg SIG B ==>
    is_alg (csig SIG (\s. EMPTY) B.carrier) (ext_right SIG A B)
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_B_7_def] >> rpt conj_tac
  >- simp[csig_def, ext_right_def]
  >- (rpt gen_tac >> simp[csig_def] >> strip_tac
      >- (fs[ext_right_def] >> first_x_assum irule >> metis_tac[])
      >> Cases_on `w = []` >> fs[] >> Cases_on `s IN SIG.sorts` >> fs[] >>
      fs[ext_right_def])
  >> rpt gen_tac >> simp[csig_def] >> strip_tac >> Cases_on `op`
  >- (simp[ext_right_def] >>
      qpat_x_assum `!op args. _ ==> B.opfn op args = ARB` match_mp_tac >>
      rpt strip_tac >>
      qpat_x_assum `!w s. _ ==> _ ==> ?i. _` (qspecl_then [`w`,`s`] mp_tac) >>
      simp[ext_right_def])
  >> rename1 `INR y` >> Cases_on `y` >> simp[ext_right_def] >>
  rename1 `INR (INR p)` >> Cases_on `p` >> simp[] >>
  Cases_on `args = [] /\ q IN SIG.sorts /\ r IN B.carrier q` >> simp[] >>
  qpat_x_assum `!w s. _ ==> _ ==> ?i. _` (qspecl_then [`[]`,`q`] mp_tac) >>
  simp[]
QED

(* Constr A.28-u2 p341 l43 | deps: Def B.1, Def B.7, Def B.14, Def B.15 | proof: own *)
Definition fagt_A_28_u2_def:
  fagt_A_28_u2 SIG A B =
    (csig SIG A.carrier B.carrier, coprod_eqs SIG A B)
End

(* Constr A.28-u2 p341 l43 | deps: Def B.1, Def B.7, Def B.14, Def B.15 | proof: own *)
Theorem fagt_A_28_u2:
  !SIG A B.
    wf_sig SIG /\ is_alg SIG A /\ is_alg SIG B ==>
    wf_sig (FST (fagt_A_28_u2 SIG A B)) /\
    is_alg (csig SIG A.carrier (\s. EMPTY)) (ext_left SIG A B) /\
    is_alg (csig SIG (\s. EMPTY) B.carrier) (ext_right SIG A B) /\
    !t t'. (t,t') IN SND (fagt_A_28_u2 SIG A B) ==>
      ?s. t IN fagt_B_13_ground (FST (fagt_A_28_u2 SIG A B)) s /\
          t' IN fagt_B_13_ground (FST (fagt_A_28_u2 SIG A B)) s
Proof
  rpt gen_tac >> strip_tac >>
  simp[fagt_A_28_u2_def, fagt_A_28_u2_aux_sig, fagt_A_28_u2_aux_left,
       fagt_A_28_u2_aux_right] >>
  rw[coprod_eqs_def, fagt_B_13_ground_def, fagt_B_13_def] >>
  TRY (qexists_tac `term_sort t`) >> simp[] >> rpt conj_tac >>
  irule fagt_A_28_u2_aux_mono >>
  first_assum (irule_at Any) >> simp[csig_def, SUBSET_DEF] >> rw[] >> simp[]
QED
