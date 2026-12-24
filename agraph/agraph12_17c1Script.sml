Theory agraph12_17c1

Ancestors agraph12_21 agraph12_15 agraph12_6c1 agraph12_3c1 agraph12_2c3 agraph12_2c2 hlr6_21c1 hlr7_8 agraph12_5 agraph9_4 agraph9_2 agraph9_1 agraph4_11c9 agraph4_11c8 agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_3 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 numpair arithmetic list pred_set

(* aux for 12.17-c1: the signature NAT of Ex 9.22 with the sort nat named 0 *)
Definition f1217_sig_def:
  f1217_sig =
    <| sorts := {0n};
       ops := \(w,s).
         if s = 0n then
           if w = [] then {NAT_zero}
           else if w = [0n] then {NAT_succ}
           else if w = [0n; 0n] then {NAT_add}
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
         | _ => ARB) |>
End

(* aux for 12.17-c1: a copy of T_NAT({x}) on the numbers, x = 0, zero = 1, succ t = 2t+2, add t u = 2<t,u>+3 *)
Definition f1217_T_def:
  f1217_T =
    <| carrier := (\s. if s = 0n then (UNIV : num set) else {}) ;
       opfn := (\op args.
         case (op, args) of
           (NAT_zero, []) => 1n
         | (NAT_succ, [x]) => 2 * x + 2
         | (NAT_add, [x; y]) => 2 * (x *, y) + 3
         | _ => ARB) |>
End

(* aux for 12.17-c1: the value in N of a term of the copy when x is assigned k *)
Definition f1217_ev_def:
  f1217_ev (k : num) (n : num) =
    if n = 0 then k
    else if n = 1 then 0
    else if EVEN n then f1217_ev k ((n - 2) DIV 2) + 1
    else f1217_ev k (nfst ((n - 3) DIV 2)) + f1217_ev k (nsnd ((n - 3) DIV 2))
Termination
  WF_REL_TAC `measure SND` >> rw[] >>
  TRY (irule LESS_EQ_LESS_TRANS >> qexists_tac `(n - 3) DIV 2` >>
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
                     w = [0;0] /\ op = NAT_add)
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
      simp[EVEN_ADD, EVEN_MULT] >>
      `(2 * h) DIV 2 = h` by simp[] >> simp[])
  >> Cases_on `args` >> fs[] >> Cases_on `t` >> fs[] >>
  simp[f1217_evh_def, f1217_T_def, f1217_N_def] >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [f1217_ev_def])) >>
  simp[EVEN_ADD, EVEN_MULT] >>
  `(2 * h *, h') DIV 2 = h *, h'` by simp[] >>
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
