Theory agraph12_17c1

Ancestors relation agraph11_5 agraph9_19u1 agraph12_21 agraph12_15 agraph12_6c1 agraph12_3c1 agraph12_2c3 agraph12_2c2 hlr6_21c1 hlr7_8 agraph12_5 agraph9_4 agraph9_2 agraph9_1 agraph4_11c9 agraph4_11c8 agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_3 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 numpair arithmetic list pred_set

(* aux for 12.17-c1: the signature NAT of Ex B.3 with the sort nat named 0 *)
Definition f1217_sig_def:
  f1217_sig =
    <| sorts := {0n};
       ops := \(w,s).
         if s = 0n then
           if w = [] then {NAT_zero}
           else if w = [0n] then {NAT_succ}
           else if w = [0n; 0n] then {NAT_add; NAT_mult}
           else EMPTY
         else EMPTY |>
End

(* aux for 12.17-c1: the algebra N of the natural numbers *)
Definition f1217_N_def:
  f1217_N =
    <| carrier := (\s. if s = 0n then (UNIV : num set) else {}) ;
       opfn := (\op args.
         case (op, args) of
           (NAT_zero, []) => 0n
         | (NAT_succ, [x]) => x + 1
         | (NAT_add, [x; y]) => x + y
         | (NAT_mult, [x; y]) => x * y
         | _ => ARB) |>
End

(* aux for 12.17-c1: a copy of T_NAT({x}) on the numbers, x = 0, zero = 1, succ t = 3t+2, add t u = 3<t,u>+3, mult t u = 3<t,u>+4 *)
Definition f1217_T_def:
  f1217_T =
    <| carrier := (\s. if s = 0n then (UNIV : num set) else {}) ;
       opfn := (\op args.
         case (op, args) of
           (NAT_zero, []) => 1n
         | (NAT_succ, [x]) => 3 * x + 2
         | (NAT_add, [x; y]) => 3 * (x *, y) + 3
         | (NAT_mult, [x; y]) => 3 * (x *, y) + 4
         | _ => ARB) |>
End

(* aux for 12.17-c1: the value in N of a term of the copy when x is assigned k *)
Definition f1217_ev_def:
  f1217_ev (k : num) (n : num) =
    if n = 0 then k
    else if n = 1 then 0
    else if (n - 2) MOD 3 = 0 then f1217_ev k ((n - 2) DIV 3) + 1
    else if (n - 2) MOD 3 = 1 then
      f1217_ev k (nfst ((n - 2) DIV 3)) + f1217_ev k (nsnd ((n - 2) DIV 3))
    else f1217_ev k (nfst ((n - 2) DIV 3)) * f1217_ev k (nsnd ((n - 2) DIV 3))
Termination
  WF_REL_TAC `measure SND` >> rw[] >>
  TRY (irule LESS_EQ_LESS_TRANS >> qexists_tac `(n - 2) DIV 3` >>
       simp[nsnd_le, nfst_le, DIV_LT_X] >> NO_TAC) >>
  simp[DIV_LT_X]
End

(* aux for 12.17-c1: the homomorphism from the copy to N that sends x to k *)
Definition f1217_evh_def:
  f1217_evh k = (\(s : num) (n : num). if s = 0 then f1217_ev k n else ARB)
End

(* aux for 12.17-c1: NAT is a signature *)
Theorem fagt_12_17_c1_aux_sig:
  wf_sig f1217_sig
Proof
  simp[fagt_B_1_def, f1217_sig_def] >> conj_tac
  >- (rpt gen_tac >> rw[] >> fs[SUBSET_DEF] >> rw[] >>
      Cases_on `w` >> fs[] >> Cases_on `t` >> fs[] >> Cases_on `t'` >> fs[] >>
      metis_tac[])
  >- (rpt gen_tac >> rw[] >> fs[] >> rw[DISJOINT_DEF, EXTENSION] >> metis_tac[])
QED

(* aux for 12.17-c1: the operations of NAT *)
Theorem fagt_12_17_c1_aux_ops:
  !op w s. op IN f1217_sig.ops (w,s) <=>
           s = 0 /\ (w = [] /\ op = NAT_zero \/ w = [0] /\ op = NAT_succ \/
                     w = [0;0] /\ (op = NAT_add \/ op = NAT_mult))
Proof
  rw[f1217_sig_def] >> metis_tac[]
QED

(* aux for 12.17-c1: both algebras have all numbers as elements of sort nat *)
Theorem fagt_12_17_c1_aux_car:
  f1217_N.carrier s = (if s = 0 then UNIV else {}) /\
  f1217_T.carrier s = (if s = 0 then UNIV else {})
Proof
  simp[f1217_N_def, f1217_T_def]
QED

(* aux for 12.17-c1: N and the copy of T_NAT({x}) are NAT-algebras *)
Theorem fagt_12_17_c1_aux_alg:
  is_alg f1217_sig f1217_N /\ is_alg f1217_sig f1217_T
Proof
  simp[fagt_B_7_def, fagt_12_17_c1_aux_ops, fagt_12_17_c1_aux_car] >> rpt conj_tac >>
  TRY (simp[f1217_sig_def] >> NO_TAC) >>
  TRY (rw[] >> NO_TAC) >>
  rpt strip_tac >> simp[f1217_N_def, f1217_T_def] >>
  Cases_on `op` >> Cases_on `args` >> simp[] >>
  TRY (Cases_on `t` >> simp[]) >> TRY (Cases_on `t'` >> simp[]) >>
  TRY (Cases_on `t''` >> simp[]) >>
  CCONTR_TAC >> fs[] >>
  TRY (first_x_assum (qspec_then `[]` mp_tac) >> simp[] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `[0]` mp_tac) >> simp[] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `[0;0]` mp_tac) >> simp[] >>
       rpt strip_tac >> Cases_on `i` >> fs[] >> Cases_on `n` >> fs[] >> NO_TAC) >>
  `i = 0 \/ i = 1` by decide_tac >> gvs[]
QED

(* aux for 12.17-c1: evaluation at x = k is a homomorphism to N with x |-> k *)
Theorem fagt_12_17_c1_aux_evh:
  !k. is_hom f1217_sig f1217_T f1217_N (f1217_evh k) /\ f1217_evh k 0 0 = k
Proof
  gen_tac >> reverse conj_tac
  >- simp[f1217_evh_def, Once f1217_ev_def] >>
  simp[fagt_B_8_def, fagt_12_17_c1_aux_alg, fagt_12_17_c1_aux_car,
       fagt_12_17_c1_aux_ops] >>
  rpt conj_tac
  >- rw[f1217_evh_def]
  >- rw[f1217_evh_def]
  >> rpt gen_tac >> strip_tac >> gvs[]
  >- (simp[f1217_evh_def, f1217_T_def, f1217_N_def] >> simp[Once f1217_ev_def])
  >- (Cases_on `args` >> fs[] >>
      simp[f1217_evh_def, f1217_T_def, f1217_N_def] >>
      CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [f1217_ev_def])) >>
      `(3 * h) MOD 3 = 0 /\ (3 * h) DIV 3 = h` by simp[] >> simp[])
  >- (Cases_on `args` >> fs[] >> Cases_on `t` >> fs[] >>
      simp[f1217_evh_def, f1217_T_def, f1217_N_def] >>
      CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [f1217_ev_def])) >>
      `(3 * h *, h' + 1) MOD 3 = 1 /\ (3 * h *, h' + 1) DIV 3 = h *, h'` by
        simp[] >>
      simp[GENLIST_CONS])
  >> Cases_on `args` >> fs[] >> Cases_on `t` >> fs[] >>
  simp[f1217_evh_def, f1217_T_def, f1217_N_def] >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [f1217_ev_def])) >>
  `(3 * h *, h' + 2) MOD 3 = 2 /\ (3 * h *, h' + 2) DIV 3 = h *, h'` by simp[] >>
  simp[GENLIST_CONS]
QED

(* aux for 12.17-c1: the elements of N and of the copy of T_NAT({x}) *)
Definition f1217_car_def:
  f1217_car = (\s : num. if s = 0 then univ(:num) else {})
End

(* aux for 12.17-c1: the type graph, one node type 0 and one node attribute 0 from it to the sort nat *)
Definition f1217_TG_def:
  f1217_TG =
    <| VG := {0n} ; EG := ({} : num set) ; VD := {0n} ; ENA := {0n} ; EEA := ({} : num set) ;
       sourceG := (\e. 0n) ; targetG := (\e. 0n) ;
       sourceNA := (\e. 0n) ; targetNA := (\e. 0n) ;
       sourceEA := (\e. 0n) ; targetEA := (\e. 0n) |>
End

(* aux for 12.17-c1: one node 0 with the attribute edges E, the edge e going to the data node tgt e *)
Definition f1217_gr_def:
  f1217_gr (E : num set) (tgt : num -> num) =
    <| VG := {0n} ; EG := ({} : num set) ; VD := univ(:num) ; ENA := E ; EEA := ({} : num set) ;
       sourceG := (\e. 0n) ; targetG := (\e. 0n) ;
       sourceNA := (\e. 0n) ; targetNA := tgt ;
       sourceEA := (\e. 0n) ; targetEA := (\e. 0n) |>
End

(* aux for 12.17-c1: the typing of such a graph *)
Definition f1217_ty_def:
  f1217_ty (E : num set) =
    (<| fVG := (\v : num. if v = 0 then 0n else ARB) ; fVD := (\x : num. 0n) ;
        fEG := (\e : num. (ARB : num)) ; fENA := (\e. if e IN E then 0n else ARB) ;
        fEEA := (\e : num. (ARB : num)) |>,
     (\(s : num) (x : num). if s = 0 then 0n else ARB))
End

(* aux for 12.17-c1: the morphism between such graphs given by an edge map and a homomorphism *)
Definition f1217_mor_def:
  f1217_mor (E : num set) (fE : num -> num) (h : num -> num -> num) =
    (<| fVG := (\v : num. if v = 0 then 0n else ARB) ; fVD := (\x. h 0 x) ;
        fEG := (\e : num. (ARB : num)) ; fENA := (\e. if e IN E then fE e else ARB) ;
        fEEA := (\e : num. (ARB : num)) |>, h)
End

(* aux for 12.17-c1: the identity homomorphism *)
Definition f1217_idh_def:
  f1217_idh = (\(s : num) (x : num). if s = 0 then x else ARB)
End

(* aux for 12.17-c1: the carriers *)
Theorem fagt_12_17_c1_aux_carr:
  f1217_N.carrier = f1217_car /\ f1217_T.carrier = f1217_car
Proof
  simp[f1217_N_def, f1217_T_def, f1217_car_def]
QED

(* aux for 12.17-c1: the type graph is an attributed type graph *)
Theorem fagt_12_17_c1_aux_atg:
  is_attr_graph f1217_sig {0} f1217_TG (final_alg f1217_sig)
Proof
  simp[fagt_8_4_def, fagt_8_1_def, f1217_TG_def] >>
  simp[fagt_B_11_c1_aux_2, fagt_12_17_c1_aux_sig] >>
  simp[fagt_B_11_def, f1217_sig_def]
QED

(* aux for 12.17-c1: the graphs are typed attributed graphs *)
Theorem fagt_12_17_c1_aux_obj:
  !A E tgt.
    is_alg f1217_sig A /\ A.carrier = f1217_car ==>
    is_typed_attr_graph f1217_sig {0} f1217_TG (f1217_gr E tgt, A) (f1217_ty E)
Proof
  rpt strip_tac >>
  `is_attr_graph f1217_sig {0} (f1217_gr E tgt) A` by
    (simp[fagt_8_4_def, fagt_8_1_def, f1217_gr_def, f1217_car_def] >>
     simp[f1217_sig_def]) >>
  simp[fagt_8_7_def, fagt_8_7_atg_def, fagt_12_17_c1_aux_atg] >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_12_17_c1_aux_atg] >>
  rpt conj_tac
  >- (simp[fagt_8_1_egmor_def, f1217_gr_def, f1217_TG_def, f1217_ty_def] >> rw[])
  >- (`SND (f1217_ty E) = (\s x. if x IN A.carrier s then s else ARB)` by
        (simp[f1217_ty_def, FUN_EQ_THM, f1217_car_def] >> rw[] >> fs[]) >>
      pop_assum SUBST1_TAC >> irule fagt_B_11_c1_aux_5 >>
      simp[fagt_12_17_c1_aux_sig])
  >> simp[f1217_ty_def]
QED

(* aux for 12.17-c1: the morphisms are typed attributed graph morphisms *)
Theorem fagt_12_17_c1_aux_mor:
  !A B E tgt E' tgt' fE h.
    is_alg f1217_sig A /\ A.carrier = f1217_car /\
    is_alg f1217_sig B /\ B.carrier = f1217_car /\
    is_hom f1217_sig A B h /\
    (!e. e IN E ==> fE e IN E' /\ tgt' (fE e) = h 0 (tgt e)) ==>
    is_typed_attr_gmor f1217_sig {0} f1217_TG (f1217_gr E tgt, A) (f1217_ty E)
      (f1217_gr E' tgt', B) (f1217_ty E') (f1217_mor E fE h)
Proof
  rpt strip_tac >>
  simp[fagt_8_7_mor_def, fagt_12_17_c1_aux_obj] >>
  `is_typed_attr_graph f1217_sig {0} f1217_TG (f1217_gr E tgt, A) (f1217_ty E) /\
   is_typed_attr_graph f1217_sig {0} f1217_TG (f1217_gr E' tgt', B) (f1217_ty E')` by
    simp[fagt_12_17_c1_aux_obj] >>
  conj_tac
  >- (fs[fagt_8_7_def, fagt_8_6_def, fagt_8_4_mor_def] >>
      simp[f1217_mor_def] >>
      simp[fagt_8_1_egmor_def, f1217_gr_def] >> rw[])
  >> simp[fagt_8_6_def, f1217_mor_def, f1217_ty_def, egmor_comp_def, f1217_gr_def,
          egmor_component_equality, FUN_EQ_THM, f1217_car_def] >>
  rw[] >> gvs[]
QED

(* aux for 12.17-c1: with an injective edge map and a bijective homomorphism they are in M *)
Theorem fagt_12_17_c1_aux_morM:
  !A B E tgt E' tgt' fE h.
    is_alg f1217_sig A /\ A.carrier = f1217_car /\
    is_alg f1217_sig B /\ B.carrier = f1217_car /\
    is_hom f1217_sig A B h /\
    (!e. e IN E ==> fE e IN E' /\ tgt' (fE e) = h 0 (tgt e)) /\
    INJ fE E E' /\ BIJ (h 0) UNIV UNIV ==>
    is_M_typed_mor f1217_sig {0} f1217_TG (f1217_gr E tgt, A) (f1217_ty E)
      (f1217_gr E' tgt', B) (f1217_ty E') (f1217_mor E fE h)
Proof
  rpt strip_tac >>
  `is_typed_attr_gmor f1217_sig {0} f1217_TG (f1217_gr E tgt, A) (f1217_ty E)
     (f1217_gr E' tgt', B) (f1217_ty E') (f1217_mor E fE h)` by
    (irule fagt_12_17_c1_aux_mor >> simp[]) >>
  simp[fagt_8_10_typed_def, fagt_8_10_def] >>
  conj_tac >- fs[fagt_8_7_mor_def] >>
  simp[f1217_mor_def, f1217_gr_def, f1217_car_def] >>
  rpt conj_tac
  >- simp[INJ_DEF]
  >- (fs[INJ_DEF] >> rw[])
  >> simp[f1217_sig_def]
QED

(* aux for 12.17-c1: the identity homomorphism is one, and is the identity of AGraphs *)
Theorem fagt_12_17_c1_aux_idh:
  !A E tgt.
    is_alg f1217_sig A /\ A.carrier = f1217_car ==>
    is_hom f1217_sig A A f1217_idh /\ BIJ (f1217_idh 0) UNIV UNIV /\
    (AGraphs f1217_sig {0}).id (f1217_gr E tgt, A) = f1217_mor E (\e. e) f1217_idh
Proof
  rpt gen_tac >> strip_tac >>
  `f1217_idh = (\s x. if x IN A.carrier s then x else ARB)` by
    (simp[f1217_idh_def, FUN_EQ_THM, f1217_car_def] >> rw[] >> fs[]) >>
  rpt conj_tac
  >- (pop_assum SUBST1_TAC >> irule fagt_B_11_c1_aux_7 >> simp[])
  >- (pop_assum kall_tac >> simp[f1217_idh_def, BIJ_DEF, INJ_DEF, SURJ_DEF])
  >> pop_assum kall_tac >> simp[fagt_8_6_def, f1217_mor_def, egmor_id_def, f1217_gr_def,
          egmor_component_equality, FUN_EQ_THM] >>
  simp[f1217_idh_def, f1217_car_def] >> rw[] >> gvs[]
QED

(* aux for 12.17-c1: L, one node, over the copy of T_NAT({x}) *)
Definition f1217_GL_def:
  f1217_GL = f1217_gr {} (\e. 0)
End

(* aux for 12.17-c1: N = R, the node with one attribute edge to the variable x = 0 *)
Definition f1217_GR_def:
  f1217_GR = f1217_gr {0} (\e. 0)
End

(* aux for 12.17-c1: r = n : L -> R, the inclusion *)
Definition f1217_r_def:
  f1217_r = f1217_mor {} (\e. e) f1217_idh
End

(* aux for 12.17-c1: the production p = (L <- L -> R) *)
Definition f1217_p_def:
  f1217_p =
    (f1217_T, (f1217_GL, f1217_ty {}), (f1217_GL, f1217_ty {}), (f1217_GR, f1217_ty {0}),
     (AGraphs f1217_sig {0}).id (f1217_GL, f1217_T), f1217_r)
End

(* aux for 12.17-c1: L and N as objects of AGraphs_ATG, and the NAC morphism n *)
Definition f1217_Lo_def:
  f1217_Lo = ((f1217_GL, f1217_T), f1217_ty {})
End

Definition f1217_No_def:
  f1217_No = ((f1217_GR, f1217_T), f1217_ty {0})
End

Definition f1217_n_def:
  f1217_n = (f1217_Lo, (f1217_r, f1217_No))
End

(* aux for 12.17-c1: G_k, the node with attribute edges i |-> i for i < k, over N *)
Definition f1217_G_def:
  f1217_G (k : num) = ((f1217_gr (count k) (\e. e), f1217_N), f1217_ty (count k))
End

(* aux for 12.17-c1: the match m_k : L -> G with m_k(x) = k *)
Definition f1217_m_def:
  f1217_m (k : num) = f1217_mor {} (\e. e) (f1217_evh k)
End

(* aux for 12.17-c1: cl(v) = 0 and cl(a) = 1 *)
Definition f1217_cl_def:
  f1217_cl (TyV (v : num)) = 0n /\ f1217_cl (TyE (e : num)) = 0 /\
  f1217_cl (TyNA (a : num)) = 1 /\ f1217_cl (TyEA (b : num)) = 0
End

(* aux for 12.17-c1: the graphs are objects of AGraphs_ATG *)
Theorem fagt_12_17_c1_aux_objm:
  !A E tgt.
    is_alg f1217_sig A /\ A.carrier = f1217_car ==>
    ((f1217_gr E tgt, A), f1217_ty E) IN (AGraphs_ATG f1217_sig {0} f1217_TG).obj
Proof
  rpt strip_tac >>
  qspecl_then [`A`,`E`,`tgt`] mp_tac fagt_12_17_c1_aux_obj >>
  simp[fagt_8_7_def, fagt_8_8_def, fagt_A_5_def]
QED

(* aux for 12.17-c1: AGraphs_ATG over NAT and TG is a category *)
Theorem fagt_12_17_c1_aux_cat:
  is_category (AGraphs_ATG f1217_sig {0} f1217_TG)
Proof
  irule fagt_4_11_c9_aux_cat >>
  qexists_tac `((f1217_gr {} (\e. 0), f1217_N), f1217_ty {})` >>
  irule fagt_12_17_c1_aux_objm >>
  simp[fagt_12_17_c1_aux_alg, fagt_12_17_c1_aux_carr]
QED

(* aux for 12.17-c1: a morphism p : N -> G with p o n = m needs an attribute edge to m(x) *)
Theorem fagt_12_17_c1_aux_nac:
  !E tgt B h p.
    p IN (AGraphs_ATG f1217_sig {0} f1217_TG).hom f1217_No ((f1217_gr E tgt, B), f1217_ty E) /\
    (AGraphs_ATG f1217_sig {0} f1217_TG).comp f1217_Lo f1217_No
       ((f1217_gr E tgt, B), f1217_ty E) p f1217_n =
    (f1217_Lo, (f1217_mor {} (\e. e) h, ((f1217_gr E tgt, B), f1217_ty E))) ==>
    ?e. e IN E /\ tgt e = h 0 0
Proof
  rpt gen_tac >> simp[f1217_No_def] >> strip_tac >>
  drule fagt_12_6_c1_aux_unp >> strip_tac >>
  qexists_tac `qG.fENA 0` >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `0 IN f1217_GR.ENA /\ f1217_GR.targetNA 0 = 0 /\ (f1217_gr E tgt).ENA = E /\
   (f1217_gr E tgt).targetNA = tgt` by simp[f1217_GR_def, f1217_gr_def] >>
  conj_tac >- metis_tac[] >>
  `qG.fVD 0 = h 0 0` suffices_by metis_tac[] >>
  qpat_x_assum `_ = (f1217_Lo, _)` mp_tac >>
  asm_simp_tac (srw_ss()) [f1217_n_def, f1217_Lo_def, f1217_r_def, fagt_8_8_def, fagt_A_5_def,
       fagt_8_6_def] >>
  simp[egmor_comp_def, f1217_mor_def, f1217_GL_def, f1217_gr_def, egmor_component_equality,
       FUN_EQ_THM, f1217_idh_def] >>
  strip_tac >> fs[]
QED

(* aux for 12.17-c1: the identity homomorphism in the form of AGraphs *)
Theorem fagt_12_17_c1_aux_idheq:
  f1217_idh = (\s x. if x IN f1217_car s then x else ARB)
Proof
  simp[f1217_idh_def, FUN_EQ_THM, f1217_car_def] >> rw[] >> fs[]
QED

(* aux for 12.17-c1: p is a typed attributed production *)
Theorem fagt_12_17_c1_aux_prod:
  is_typed_attr_production f1217_sig {0} f1217_TG f1217_T (f1217_GL, f1217_ty {})
    (f1217_GL, f1217_ty {}) (f1217_GR, f1217_ty {0})
    ((AGraphs f1217_sig {0}).id (f1217_GL, f1217_T)) f1217_r
Proof
  `is_alg f1217_sig f1217_T /\ f1217_T.carrier = f1217_car` by
    simp[fagt_12_17_c1_aux_alg, fagt_12_17_c1_aux_carr] >>
  drule_all fagt_12_17_c1_aux_idh >> strip_tac >>
  simp[fagt_9_1_def, f1217_GL_def, f1217_GR_def, f1217_r_def] >>
  rpt conj_tac
  >- (irule fagt_12_17_c1_aux_morM >> simp[INJ_DEF])
  >- (irule fagt_12_17_c1_aux_morM >> simp[INJ_DEF])
  >> simp[f1217_mor_def, fagt_12_17_c1_aux_idheq]
QED

(* aux for 12.17-c1: the pushout of sets for the node *)
Theorem fagt_12_17_c1_aux_spo1:
  spo {0n} {0} {0} (\v. if v = 0 then 0n else ARB) (\v. if v = 0 then 0 else ARB) {0}
    (\v. if v = 0 then 0 else ARB) (\v. if v = 0 then 0 else ARB)
Proof
  simp[spo_def] >> rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `po_rel _ f f` >>
  `EQC (po_rel {0} f f) (INL 0) (INR 0)` by
    (irule EQC_R >> simp[po_rel_def, Abbr `f`]) >>
  `EQC (po_rel {0} f f) (INR 0) (INL 0)` by (irule EQC_SYM >> simp[]) >>
  Cases_on `u` >> Cases_on `v` >> gvs[po_ok_def, po_val_def]
QED

(* aux for 12.17-c1: the pushout of sets for the missing edges *)
Theorem fagt_12_17_c1_aux_spo0:
  !f g. spo {} {} {} f g {} (\e : num. (ARB : num)) (\e. ARB)
Proof
  simp[spo_def] >> rpt strip_tac >>
  Cases_on `u` >> Cases_on `v` >> gvs[po_ok_def]
QED

(* aux for 12.17-c1: the pushout of sets for the attribute edges, the new edge is k *)
Theorem fagt_12_17_c1_aux_spoE:
  !f g k. spo {} {0n} (count k) f g (count (k + 1))
            (\e. if e < k then e else ARB) (\e. if e = 0 then k else ARB)
Proof
  rpt gen_tac >>
  `!u v. EQC (po_rel {} f g) u v ==> u = v` by
    (ho_match_mp_tac EQC_INDUCTION >> simp[po_rel_def]) >>
  simp[spo_def] >> conj_tac
  >- (rw[] >> Cases_on `z = k` >> simp[] >> qexists_tac `z` >> simp[]) >>
  rpt strip_tac >> eq_tac
  >- (strip_tac >> `u = v` suffices_by simp[EQC_REFL] >>
      Cases_on `u` >> Cases_on `v` >> gvs[po_ok_def, po_val_def])
  >> strip_tac >> res_tac >> gvs[]
QED

(* aux for 12.17-c1: the componentwise pushout of R <- L -> G_k is G_(k+1) *)
Theorem fagt_12_17_c1_aux_apo:
  !k. apo (f1217_GL, f1217_T) (f1217_GR, f1217_T) (f1217_gr (count k) (\e. e), f1217_N)
          f1217_r (f1217_m k)
          (f1217_gr (count (k + 1)) (\e. e), f1217_N)
          (f1217_mor (count k) (\e. e) f1217_idh) (f1217_mor {0} (\e. k) (f1217_evh k))
Proof
  gen_tac >>
  simp[apo_def, f1217_GL_def, f1217_GR_def, f1217_gr_def, f1217_r_def, f1217_m_def,
       f1217_mor_def, fagt_12_17_c1_aux_spo1, fagt_12_17_c1_aux_spo0,
       fagt_12_17_c1_aux_spoE, fagt_12_17_c1_aux_carr] >>
  rpt conj_tac
  >- simp[f1217_idh_def]
  >- (simp[FUN_EQ_THM, set_inv_def, f1217_idh_def])
  >- simp[fagt_12_17_c1_aux_idheq]
  >- (simp[FUN_EQ_THM, alg_inv_def, fagt_12_17_c1_aux_carr, f1217_car_def, f1217_evh_def,
           f1217_idh_def] >> rw[] >> gvs[])
  >> simp[fagt_12_17_c1_aux_evh, f1217_idh_def]
QED

(* aux for 12.17-c1: morphisms of AGraphs_ATG between the graphs *)
Theorem fagt_12_17_c1_aux_homm:
  !A B E tgt E' tgt' fE h.
    is_alg f1217_sig A /\ A.carrier = f1217_car /\
    is_alg f1217_sig B /\ B.carrier = f1217_car /\
    is_hom f1217_sig A B h /\
    (!e. e IN E ==> fE e IN E' /\ tgt' (fE e) = h 0 (tgt e)) ==>
    (((f1217_gr E tgt, A), f1217_ty E),
     (f1217_mor E fE h, ((f1217_gr E' tgt', B), f1217_ty E'))) IN
    (AGraphs_ATG f1217_sig {0} f1217_TG).hom ((f1217_gr E tgt, A), f1217_ty E)
      ((f1217_gr E' tgt', B), f1217_ty E')
Proof
  rpt strip_tac >> simp[fagt_4_11_c8_aux_hom] >>
  irule fagt_12_17_c1_aux_mor >> simp[]
QED

(* aux for 12.17-c1: a match with m(x) not attributed in the graph satisfies the NAC *)
Theorem fagt_12_17_c1_aux_sat:
  !Mp E tgt h.
    is_hom f1217_sig f1217_T f1217_N h /\ (!e. e IN E ==> tgt e <> h 0 0) ==>
    f1215_nacs_sat f1217_sig {0} f1217_TG Mp f1217_Lo
      ((f1217_gr E tgt, f1217_N), f1217_ty E)
      (f1217_Lo, (f1217_mor {} (\e. e) h, ((f1217_gr E tgt, f1217_N), f1217_ty E)))
      {(f1217_No, f1217_n)}
Proof
  rpt strip_tac >>
  `is_alg f1217_sig f1217_T /\ f1217_T.carrier = f1217_car /\
   is_alg f1217_sig f1217_N /\ f1217_N.carrier = f1217_car` by
    simp[fagt_12_17_c1_aux_alg, fagt_12_17_c1_aux_carr] >>
  `is_hom f1217_sig f1217_T f1217_T f1217_idh /\ is_hom f1217_sig f1217_N f1217_N f1217_idh` by
    metis_tac[fagt_12_17_c1_aux_idh] >>
  simp[f1215_nacs_sat_def, fagt_12_5_def, fagt_7_8_nac_def] >>
  rpt conj_tac
  >- (simp[f1217_Lo_def, f1217_GL_def] >> irule fagt_12_17_c1_aux_objm >> simp[])
  >- (irule fagt_12_17_c1_aux_objm >> simp[])
  >- (simp[f1217_No_def, f1217_GR_def] >> irule fagt_12_17_c1_aux_objm >> simp[])
  >- (simp[f1217_Lo_def, f1217_GL_def] >> irule fagt_12_17_c1_aux_homm >> simp[])
  >- (simp[f1217_n_def, f1217_Lo_def, f1217_No_def, f1217_GL_def, f1217_GR_def,
           f1217_r_def] >>
      irule fagt_12_17_c1_aux_homm >> simp[] >> simp[f1217_idh_def])
  >> CCONTR_TAC >> fs[] >>
  qspecl_then [`E`,`tgt`,`f1217_N`,`h`,`p`] mp_tac fagt_12_17_c1_aux_nac >>
  asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 12.17-c1: the identity of L in AGraphs_ATG *)
Theorem fagt_12_17_c1_aux_idL:
  (f1217_Lo, ((AGraphs f1217_sig {0}).id (f1217_GL,f1217_T), f1217_Lo)) =
  (AGraphs_ATG f1217_sig {0} f1217_TG).id f1217_Lo
Proof
  simp[fagt_8_8_def, fagt_A_5_def, f1217_Lo_def]
QED

(* aux for 12.17-c1: the direct transformation G_k => G_(k+1) by p at m_k *)
Theorem fagt_12_17_c1_aux_step:
  !k. ?D kk f n g.
    attr_dpo_step f1217_sig {0} f1217_TG f1217_T (f1217_GL, f1217_ty {})
      (f1217_GL, f1217_ty {}) (f1217_GR, f1217_ty {0})
      ((AGraphs f1217_sig {0}).id (f1217_GL, f1217_T)) f1217_r
      (f1217_G k) (f1217_m k) D kk f (f1217_G (k + 1)) n g
Proof
  gen_tac >>
  `is_alg f1217_sig f1217_T /\ f1217_T.carrier = f1217_car /\
   is_alg f1217_sig f1217_N /\ f1217_N.carrier = f1217_car` by
    simp[fagt_12_17_c1_aux_alg, fagt_12_17_c1_aux_carr] >>
  `is_hom f1217_sig f1217_T f1217_T f1217_idh /\ is_hom f1217_sig f1217_N f1217_N f1217_idh` by
    metis_tac[fagt_12_17_c1_aux_idh] >>
  qabbrev_tac `C = AGraphs_ATG f1217_sig {0} f1217_TG` >>
  qabbrev_tac `mm = (f1217_Lo, (f1217_m k, f1217_G k))` >>
  `is_hom f1217_sig f1217_T f1217_N (f1217_evh k)` by simp[fagt_12_17_c1_aux_evh] >>
  `mm IN C.hom f1217_Lo (f1217_G k)` by
    (simp[Abbr `mm`, Abbr `C`, f1217_Lo_def, f1217_G_def, f1217_GL_def, f1217_m_def] >>
     irule fagt_12_17_c1_aux_homm >> simp[]) >>
  `is_category C` by simp[Abbr `C`, fagt_12_17_c1_aux_cat] >>
  `f1217_Lo IN C.obj /\ f1217_G k IN C.obj` by
    (simp[Abbr `C`, f1217_Lo_def, f1217_G_def, f1217_GL_def] >> conj_tac >>
     irule fagt_12_17_c1_aux_objm >> simp[]) >>
  qunabbrev_tac `mm` >>
  qexistsl_tac [`f1217_G k`, `(f1217_Lo, (f1217_m k, f1217_G k))`, `C.id (f1217_G k)`,
                `f1217_mor {0} (\e. k) (f1217_evh k)`,
                `(f1217_G k, (f1217_mor (count k) (\e. e) f1217_idh, f1217_G (k + 1)))`] >>
  simp[fagt_9_2_def, fagt_12_17_c1_aux_prod] >>
  `((f1217_GL,f1217_T),f1217_ty {}) = f1217_Lo` by simp[f1217_Lo_def] >>
  asm_rewrite_tac[] >> conj_tac
  >- (`(f1217_Lo, ((AGraphs f1217_sig {0}).id (f1217_GL,f1217_T), f1217_Lo)) = C.id f1217_Lo` by
        (qunabbrev_tac `C` >> rewrite_tac[fagt_12_17_c1_aux_idL]) >>
      pop_assum SUBST1_TAC >> irule e6_po_id_left >> asm_rewrite_tac[]) >>
  pop_assum kall_tac >>
  qspecl_then [`f1217_sig`, `{0}`, `f1217_TG`, `(f1217_GL, f1217_T)`, `f1217_ty {}`,
               `(f1217_GR, f1217_T)`, `f1217_ty {0}`,
               `(f1217_gr (count k) (\e. e), f1217_N)`, `f1217_ty (count k)`,
               `f1217_r`, `f1217_m k`,
               `(f1217_gr (count (k + 1)) (\e. e), f1217_N)`,
               `f1217_mor (count k) (\e. e) f1217_idh`,
               `f1217_mor {0} (\e. k) (f1217_evh k)`] mp_tac fagt_8_12_aux_typed >>
  impl_tac
  >- (simp[fagt_12_17_c1_aux_apo] >>
      mp_tac fagt_12_17_c1_aux_prod >> simp[fagt_9_1_def] >> strip_tac >>
      simp[f1217_GL_def, f1217_m_def] >> irule fagt_12_17_c1_aux_mor >> simp[]) >>
  strip_tac >>
  first_x_assum (qspec_then `f1217_ty (count (k + 1))` mp_tac) >>
  impl_tac
  >- (`is_typed_attr_gmor f1217_sig {0} f1217_TG (f1217_GR, f1217_T) (f1217_ty {0})
         (f1217_gr (count (k + 1)) (\e. e), f1217_N) (f1217_ty (count (k + 1)))
         (f1217_mor {0} (\e. k) (f1217_evh k)) /\
       is_typed_attr_gmor f1217_sig {0} f1217_TG
         (f1217_gr (count k) (\e. e), f1217_N) (f1217_ty (count k))
         (f1217_gr (count (k + 1)) (\e. e), f1217_N) (f1217_ty (count (k + 1)))
         (f1217_mor (count k) (\e. e) f1217_idh)` by
        (conj_tac
         >- (simp[f1217_GR_def] >> irule fagt_12_17_c1_aux_mor >>
             simp[fagt_12_17_c1_aux_evh])
         >> irule fagt_12_17_c1_aux_mor >> simp[] >> simp[f1217_idh_def]) >>
      fs[fagt_8_7_mor_def, fagt_8_7_def]) >>
  simp[Abbr `C`, f1217_G_def, f1217_Lo_def]
QED

(* aux for 12.17-c1: NAC_p = {n : L -> N} *)
Definition f1217_NAC_def:
  f1217_NAC = (\p : (num,nat_opn,num) alg #
                    ((num,num,num,num,num) egraph # 'a) # ((num,num,num,num,num) egraph # 'a) #
                    ((num,num,num,num,num) egraph # 'a) # 'b # 'b.
                 {(f1217_No, f1217_n)})
End

(* aux for 12.17-c1: the step G_k => G_(k+1) of layer 0 at m_k, with m_k |= NAC_p *)
Theorem fagt_12_17_c1_aux_lstep:
  !Mp k. f1215_step f1217_sig {0} f1217_TG Mp {f1217_p} (\p. 0) f1217_NAC 0
           (f1217_G k) (f1217_G (k + 1))
Proof
  rpt gen_tac >>
  simp[f1215_step_def, f1217_p_def, f1217_NAC_def] >>
  qspec_then `k` strip_assume_tac fagt_12_17_c1_aux_step >>
  qexistsl_tac [`f1217_m k`, `D`, `kk`, `f`, `n`, `g`] >> asm_rewrite_tac[] >>
  rewrite_tac[GSYM f1217_Lo_def, f1217_m_def, f1217_G_def] >>
  irule fagt_12_17_c1_aux_sat >>
  simp[fagt_12_17_c1_aux_evh]
QED

(* aux for 12.17-c1: the matches m_k into G_0 are morphisms, satisfy NAC_p and are distinct *)
Theorem fagt_12_17_c1_aux_inf:
  !Mp. INFINITE {m | m IN (AGraphs_ATG f1217_sig {0} f1217_TG).hom f1217_Lo (f1217_G 0) /\
                     f1215_nacs_sat f1217_sig {0} f1217_TG Mp f1217_Lo (f1217_G 0) m
                       {(f1217_No, f1217_n)}}
Proof
  gen_tac >>
  qabbrev_tac `mk = \k : num. (f1217_Lo, (f1217_m k, f1217_G 0))` >>
  irule INFINITE_SUBSET >> qexists_tac `IMAGE mk UNIV` >> conj_tac
  >- (irule IMAGE_11_INFINITE >> simp[Abbr `mk`, f1217_m_def, f1217_mor_def] >>
      rpt strip_tac >>
      `f1217_evh x 0 0 = f1217_evh y 0 0` by asm_rewrite_tac[] >>
      fs[fagt_12_17_c1_aux_evh]) >>
  simp[SUBSET_DEF, Abbr `mk`] >> gen_tac >> strip_tac >> rename1 `f1217_m j` >>
  pop_assum SUBST1_TAC >>
  `is_alg f1217_sig f1217_T /\ f1217_T.carrier = f1217_car /\
   is_alg f1217_sig f1217_N /\ f1217_N.carrier = f1217_car` by
    simp[fagt_12_17_c1_aux_alg, fagt_12_17_c1_aux_carr] >>
  `is_hom f1217_sig f1217_T f1217_N (f1217_evh j)` by simp[fagt_12_17_c1_aux_evh] >>
  conj_tac
  >- (simp[f1217_Lo_def, f1217_G_def, f1217_GL_def, f1217_m_def] >>
      irule fagt_12_17_c1_aux_homm >> simp[]) >>
  rewrite_tac[f1217_m_def, f1217_G_def] >>
  irule fagt_12_17_c1_aux_sat >> simp[]
QED

(* aux for 12.17-c1: layer 0 satisfies the nondeletion layer conditions when M' contains M *)
Theorem fagt_12_17_c1_aux_cond:
  !Mp. agraphs_atg_M f1217_sig {0} f1217_TG SUBSET Mp ==>
       f1215_nondel_conds f1217_sig {0} f1217_TG Mp (\p. 0) f1217_NAC f1217_cl f1217_p
Proof
  rpt strip_tac >>
  `is_alg f1217_sig f1217_T /\ f1217_T.carrier = f1217_car` by
    simp[fagt_12_17_c1_aux_alg, fagt_12_17_c1_aux_carr] >>
  `is_hom f1217_sig f1217_T f1217_T f1217_idh /\ BIJ (f1217_idh 0) UNIV UNIV` by
    metis_tac[fagt_12_17_c1_aux_idh] >>
  simp[f1217_p_def, f1215_nondel_conds_def, f1217_NAC_def] >>
  rewrite_tac[GSYM f1217_No_def, GSYM f1217_Lo_def] >>
  rpt conj_tac
  >- (qexists_tac `(f1217_No, (f1217_mor {0} (\e. e) f1217_idh, f1217_No))` >>
      `is_M_typed_mor f1217_sig {0} f1217_TG (f1217_GR, f1217_T) (f1217_ty {0})
         (f1217_GR, f1217_T) (f1217_ty {0}) (f1217_mor {0} (\e. e) f1217_idh)` by
        (simp[f1217_GR_def] >> irule fagt_12_17_c1_aux_morM >> simp[INJ_DEF] >>
         simp[f1217_idh_def]) >>
      rpt conj_tac
      >- (simp[f1217_No_def, fagt_4_11_c8_aux_hom] >> fs[fagt_8_10_typed_def])
      >- (fs[SUBSET_DEF] >> first_x_assum irule >>
          simp[fagt_11_5_ag_def, ag919_M_def, f1217_No_def])
      >> simp[f1217_n_def, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, f1217_Lo_def,
              f1217_No_def] >>
      simp[f1217_r_def, f1217_mor_def, egmor_comp_def, f1217_GL_def, f1217_gr_def,
           egmor_component_equality, FUN_EQ_THM, f1217_idh_def, f1217_car_def] >>
      rw[] >> gvs[])
  >- (simp[f1215_item_in_def, f1215_items_def, f1217_GL_def, f1217_gr_def] >>
      rpt strip_tac >> gvs[f1215_type_def, f1215_img_def, f1217_cl_def])
  >> simp[f1215_creates_def, f1215_items_def, f1217_GL_def, f1217_GR_def, f1217_gr_def] >>
  rpt strip_tac >> gvs[f1215_type_def, f1215_img_def, f1217_cl_def, f1217_ty_def] >>
  fs[f1217_r_def, f1217_mor_def]
QED

(* Claim 12.17-c1 p252 l50 | deps: Def 12.15, Def 12.5, Ex B.3 | proof: book *)
Theorem fagt_12_17_c1:
  is_typed_attr_grammar ((f1217_sig, {0}, f1217_TG, {f1217_p}), f1217_G 0) /\
  f1217_cl (TyV 0) = 0 /\ f1217_cl (TyNA 0) = 1 /\
  (!Mp. agraphs_atg_M f1217_sig {0} f1217_TG SUBSET Mp ==>
        f1215_nondel_conds f1217_sig {0} f1217_TG Mp (\p. 0) f1217_NAC f1217_cl f1217_p) /\
  (!Mp. INFINITE {m | m IN (AGraphs_ATG f1217_sig {0} f1217_TG).hom f1217_Lo (f1217_G 0) /\
                      f1215_nacs_sat f1217_sig {0} f1217_TG Mp f1217_Lo (f1217_G 0) m
                        (f1217_NAC f1217_p)}) /\
  (!Mp. ~f1215_finitary ((f1217_sig, {0}, f1217_TG, {f1217_p}), f1217_G 0) Mp (\p. 0) 0
           f1217_NAC (\k. F)) /\
  (!Mp k. ?D kk f n g.
     attr_dpo_step f1217_sig {0} f1217_TG f1217_T (f1217_GL, f1217_ty {})
       (f1217_GL, f1217_ty {}) (f1217_GR, f1217_ty {0})
       ((AGraphs f1217_sig {0}).id (f1217_GL, f1217_T)) f1217_r
       (f1217_G k) (f1217_m k) D kk f (f1217_G (k + 1)) n g /\
     SND (f1217_m k) 0 0 = k /\
     f1215_nacs_sat f1217_sig {0} f1217_TG Mp f1217_Lo (f1217_G k)
       (f1217_Lo, (f1217_m k, f1217_G k)) (f1217_NAC f1217_p)) /\
  (!Mp. f1221_inf_seq f1217_sig {0} f1217_TG Mp {f1217_p} (\p. 0) f1217_NAC 0
          (f1217_G 0) f1217_G (\i. 0))
Proof
  `is_alg f1217_sig f1217_T /\ f1217_T.carrier = f1217_car /\
   is_alg f1217_sig f1217_N /\ f1217_N.carrier = f1217_car` by
    simp[fagt_12_17_c1_aux_alg, fagt_12_17_c1_aux_carr] >>
  `f1217_NAC f1217_p = {(f1217_No, f1217_n)}` by simp[f1217_NAC_def] >>
  rpt conj_tac
  >- (simp[fagt_9_4_grammar_def, fagt_9_4_def, fagt_8_7_atg_def, fagt_12_17_c1_aux_atg] >>
      conj_tac
      >- (simp[f1217_p_def] >> rpt strip_tac >> gvs[fagt_12_17_c1_aux_prod]) >>
      simp[f1217_G_def] >> irule fagt_12_17_c1_aux_objm >> simp[])
  >- simp[f1217_cl_def]
  >- simp[f1217_cl_def]
  >- simp[fagt_12_17_c1_aux_cond]
  >- asm_simp_tac std_ss [fagt_12_17_c1_aux_inf]
  >- (gen_tac >> simp[f1215_finitary_def] >> disj2_tac >>
      qexists_tac `f1217_G 0` >> simp[Once f1215_derivable_cases] >> disj2_tac >>
      simp[f1217_p_def] >>
      rewrite_tac[GSYM f1217_Lo_def, GSYM f1217_p_def] >>
      asm_simp_tac std_ss [fagt_12_17_c1_aux_inf])
  >- (rpt gen_tac >>
      qspec_then `k` strip_assume_tac fagt_12_17_c1_aux_step >>
      qexistsl_tac [`D`, `kk`, `f`, `n`, `g`] >> asm_rewrite_tac[] >>
      conj_tac >- simp[f1217_m_def, f1217_mor_def, fagt_12_17_c1_aux_evh] >>
      rewrite_tac[f1217_m_def, f1217_G_def] >>
      irule fagt_12_17_c1_aux_sat >> simp[fagt_12_17_c1_aux_evh])
  >> gen_tac >> simp[f1221_inf_seq_def, ADD1, fagt_12_17_c1_aux_lstep]
QED
