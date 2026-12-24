Theory case13_21c2

Ancestors case13_20 case13_18 case13_17 case13_16 case13_14 case13_11 case13_8 case13_7c1 case13_4 case13_1 agraph9_8 agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_10 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_3 graph2_1 algB_16 algB_15 algB_14 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 relation numpair arithmetic list pred_set

(* aux for 13.21-c2: in c137 (Ex 13.3) Screen=0, Figure=1, Circle=2; Circle is in clan Figure, Screen is not, and Circle's visible, x, y edges lie in the abstract closure *)
Theorem fagt_13_21_c2_aux_clan:
  2 IN clan c137_I 1 /\ 0 NOTIN clan c137_I 1 /\ clan c137_I 2 = {2} /\
  (2n,0n,1n) IN (abstract_closure c137_I c137_TG).ENA /\
  (2n,1n,0n) IN (abstract_closure c137_I c137_TG).ENA /\
  (2n,2n,0n) IN (abstract_closure c137_I c137_TG).ENA /\
  (0n,0n,2n) IN (abstract_closure c137_I c137_TG).EG
Proof
  simp[c137_clan, c137_EG, c137_ENA]
QED

(* aux for 13.21-c2: the data signature, sorts nat = 0 and bool = 1; operations zero = 0, succ = 1, add = 2, true = 3, false = 4 *)
Definition c1321_sig_def:
  c1321_sig =
    <| sorts := {0n; 1n};
       ops := \(w,s).
         if s = 0n then
           if w = [] then {0n}
           else if w = [0n] then {1n}
           else if w = [0n; 0n] then {2n}
           else EMPTY
         else if s = 1n then (if w = [] then {3n; 4n} else EMPTY)
         else EMPTY |>
End

(* aux for 13.21-c2: the data elements, numbers from 2 on for the sort nat, 0 and 1 for the sort bool *)
Definition c1321_car_def:
  c1321_car = (\s : num. if s = 0 then {x : num | 2 <= x} else if s = 1 then {0; 1} else {})
End

(* aux for 13.21-c2: the algebra on these elements with the given operations, undefined off the profiles *)
Definition c1321_mk_def:
  c1321_mk (raw : num -> num list -> num) =
    <| carrier := c1321_car ;
       opfn := (\op args.
         if ?w s. op IN c1321_sig.ops (w,s) /\ LENGTH args = LENGTH w /\
                  (!i. i < LENGTH w ==> EL i args IN c1321_car (EL i w))
         then raw op args else ARB) |>
End

(* aux for 13.21-c2: the natural numbers and truth values: n is n + 2, false is 0, true is 1 *)
Definition c1321_N_def:
  c1321_N = c1321_mk (\op args.
    if op = 0 then 2 else if op = 1 then HD args + 1
    else if op = 2 then HD args + EL 1 args - 2 else if op = 3 then 1 else 0)
End

(* aux for 13.21-c2: the code of the term t + u *)
Definition c1321_add_def:
  c1321_add (x : num) (y : num) = 2 * ((x - 2) *, (y - 2)) + 8
End

(* aux for 13.21-c2: a copy of the term algebra over x1 = 2, y1 = 3, dx = 4, dy = 5: zero = 6, succ t = 2(t-2)+7, t + u = 2<t-2,u-2>+8, false = 0, true = 1 *)
Definition c1321_T_def:
  c1321_T = c1321_mk (\op args.
    if op = 0 then 6 else if op = 1 then 2 * (HD args - 2) + 7
    else if op = 2 then c1321_add (HD args) (EL 1 args) else if op = 3 then 1 else 0)
End

(* aux for 13.21-c2: the value of a term of sort nat under x1, y1 |-> 10, dx |-> 50, dy |-> 0 *)
Definition c1321_ev_def:
  c1321_ev (n : num) =
    if n < 4 then 10n else if n = 4 then 50 else if n < 7 then 0
    else if (n - 7) MOD 2 = 0 then c1321_ev ((n - 7) DIV 2 + 2) + 1
    else c1321_ev (nfst ((n - 7) DIV 2) + 2) + c1321_ev (nsnd ((n - 7) DIV 2) + 2)
Termination
  WF_REL_TAC `measure I` >> rpt strip_tac >>
  `(n - 7) DIV 2 <= n - 7` by simp[DIV_LESS_EQ] >>
  `nfst ((n - 7) DIV 2) <= (n - 7) DIV 2 /\ nsnd ((n - 7) DIV 2) <= (n - 7) DIV 2` by
    simp[nfst_le, nsnd_le] >>
  simp[]
End

(* aux for 13.21-c2: the data part of the match, the homomorphism given by that assignment *)
Definition c1321_evh_def:
  c1321_evh = (\(s : num) (x : num).
    if s = 0 /\ 2 <= x then c1321_ev x + 2 else if s = 1 /\ x < 2 then x else ARB)
End

(* aux for 13.21-c2: the same on data nodes *)
Definition c1321_evV_def:
  c1321_evV = (\x : num. if x < 2 then x else c1321_ev x + 2)
End

(* aux for 13.21-c2: the identity homomorphism *)
Definition c1321_idh_def:
  c1321_idh = (\(s : num) (x : num). if x IN c1321_car s then x else ARB)
End

(* aux for 13.21-c2: the operations of the signature *)
Theorem fagt_13_21_c2_aux_ops:
  !op w s. op IN c1321_sig.ops (w,s) <=>
           s = 0 /\ (w = [] /\ op = 0 \/ w = [0] /\ op = 1 \/ w = [0;0] /\ op = 2) \/
           s = 1 /\ w = [] /\ (op = 3 \/ op = 4)
Proof
  rw[c1321_sig_def] >> metis_tac[]
QED

(* aux for 13.21-c2: it is a signature *)
Theorem fagt_13_21_c2_aux_sig:
  wf_sig c1321_sig
Proof
  simp[fagt_B_1_def, DISJOINT_DEF, EXTENSION, fagt_13_21_c2_aux_ops] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> gen_tac >> CCONTR_TAC >> gvs[c1321_sig_def])
  >> rpt gen_tac >> strip_tac >> gen_tac >> CCONTR_TAC >> gvs[]
QED

(* aux for 13.21-c2: the well-sorted argument lists of each operation *)
Theorem fagt_13_21_c2_aux_prof:
  !op w s args.
    op IN c1321_sig.ops (w,s) /\ LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN c1321_car (EL i w)) <=>
    op = 0 /\ args = [] /\ w = [] /\ s = 0 \/
    (?x. op = 1 /\ args = [x] /\ 2 <= x /\ w = [0] /\ s = 0) \/
    (?x y. op = 2 /\ args = [x; y] /\ 2 <= x /\ 2 <= y /\ w = [0;0] /\ s = 0) \/
    (op = 3 \/ op = 4) /\ args = [] /\ w = [] /\ s = 1
Proof
  rpt gen_tac >> simp[fagt_13_21_c2_aux_ops] >> eq_tac >> strip_tac >> gvs[]
  >- (Cases_on `args` >> gvs[c1321_car_def])
  >- (Cases_on `args` >> gvs[] >> Cases_on `t` >> gvs[] >>
      first_assum (qspec_then `0` mp_tac) >> first_x_assum (qspec_then `1` mp_tac) >>
      simp[c1321_car_def])
  >- simp[c1321_car_def]
  >> rpt strip_tac >> `i = 0 \/ i = 1` by decide_tac >> gvs[c1321_car_def]
QED

(* aux for 13.21-c2: operations closed on the elements give an algebra *)
Theorem fagt_13_21_c2_aux_mk:
  !raw.
    (!w s op args.
       op IN c1321_sig.ops (w,s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN c1321_car (EL i w)) ==>
       raw op args IN c1321_car s) ==>
    is_alg c1321_sig (c1321_mk raw)
Proof
  rpt strip_tac >> simp[fagt_B_7_def, c1321_mk_def] >> rpt conj_tac
  >- (simp[c1321_sig_def, c1321_car_def])
  >- (rpt strip_tac >> rw[] >> metis_tac[])
  >> rpt strip_tac >> rw[] >> metis_tac[]
QED

(* aux for 13.21-c2: N and the copy of the term algebra are algebras on the same elements *)
Theorem fagt_13_21_c2_aux_alg:
  is_alg c1321_sig c1321_N /\ is_alg c1321_sig c1321_T /\
  c1321_N.carrier = c1321_car /\ c1321_T.carrier = c1321_car
Proof
  simp[c1321_N_def, c1321_T_def] >> rpt conj_tac >>
  TRY (simp[c1321_mk_def] >> NO_TAC) >>
  irule fagt_13_21_c2_aux_mk >> simp[fagt_13_21_c2_aux_prof] >>
  rpt strip_tac >> gvs[c1321_car_def, c1321_add_def]
QED

(* aux for 13.21-c2: the operations on well-sorted arguments *)
Theorem fagt_13_21_c2_aux_opfn:
  c1321_N.opfn 0 [] = 2 /\ c1321_T.opfn 0 [] = 6 /\
  c1321_N.opfn 3 [] = 1 /\ c1321_T.opfn 3 [] = 1 /\
  c1321_N.opfn 4 [] = 0 /\ c1321_T.opfn 4 [] = 0 /\
  (!x. 2 <= x ==> c1321_N.opfn 1 [x] = x + 1 /\ c1321_T.opfn 1 [x] = 2 * (x - 2) + 7) /\
  (!x y. 2 <= x /\ 2 <= y ==>
         c1321_N.opfn 2 [x; y] = x + y - 2 /\ c1321_T.opfn 2 [x; y] = c1321_add x y)
Proof
  simp[c1321_N_def, c1321_T_def, c1321_mk_def, fagt_13_21_c2_aux_prof]
QED

(* aux for 13.21-c2: the values of the variables, of zero, of successors and of sums *)
Theorem fagt_13_21_c2_aux_ev:
  c1321_ev 2 = 10 /\ c1321_ev 3 = 10 /\ c1321_ev 4 = 50 /\ c1321_ev 5 = 0 /\
  c1321_ev 6 = 0 /\
  (!x. 2 <= x ==> c1321_ev (2 * (x - 2) + 7) = c1321_ev x + 1) /\
  (!x y. 2 <= x /\ 2 <= y ==> c1321_ev (c1321_add x y) = c1321_ev x + c1321_ev y)
Proof
  rpt conj_tac >> TRY (simp[Once c1321_ev_def] >> NO_TAC) >> rpt strip_tac >>
  simp[c1321_add_def] >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [c1321_ev_def])) >>
  qabbrev_tac `q = (x - 2) *, (y - 2)` >>
  `(2 * q + 1) MOD 2 = 1 /\ (2 * q + 1) DIV 2 = q` by simp[] >>
  simp[Abbr `q`]
QED

(* aux for 13.21-c2: the assignment extends to a homomorphism from the copy to N, and the identities are homomorphisms *)
Theorem fagt_13_21_c2_aux_hom:
  is_hom c1321_sig c1321_T c1321_N c1321_evh /\
  is_hom c1321_sig c1321_T c1321_T c1321_idh /\
  is_hom c1321_sig c1321_N c1321_N c1321_idh
Proof
  reverse conj_tac
  >- (qspecl_then [`c1321_sig`,`c1321_T`] mp_tac fagt_B_11_c1_aux_7 >>
      qspecl_then [`c1321_sig`,`c1321_N`] mp_tac fagt_B_11_c1_aux_7 >>
      simp[fagt_13_21_c2_aux_alg, GSYM c1321_idh_def]) >>
  simp[fagt_B_8_def, fagt_13_21_c2_aux_alg, fagt_13_21_c2_aux_prof] >>
  rpt conj_tac
  >- (rw[c1321_evh_def, c1321_car_def] >> gvs[])
  >- (rw[c1321_evh_def, c1321_car_def] >> gvs[])
  >> rpt gen_tac >> strip_tac >> gvs[]
  >> simp[fagt_13_21_c2_aux_opfn, GENLIST_CONS, c1321_evh_def, c1321_add_def,
          fagt_13_21_c2_aux_ev]
  >> simp[GSYM c1321_add_def, fagt_13_21_c2_aux_ev, fagt_13_21_c2_aux_opfn]
QED

(* aux for 13.21-c2: sets glued along a common part form a pushout of sets *)
Theorem fagt_13_21_c2_aux_spo:
  !A B C f g D f' g'.
    (!c. c IN C ==> f' c IN D) /\ (!b. b IN B ==> g' b IN D) /\
    (!c. c NOTIN C ==> f' c = ARB) /\ (!b. b NOTIN B ==> g' b = ARB) /\
    (!z. z IN D ==> (?b. b IN B /\ g' b = z) \/ (?c. c IN C /\ f' c = z)) /\
    (!a. a IN A ==> g a IN C /\ g' (f a) = f' (g a)) /\
    (!c1 c2. c1 IN C /\ c2 IN C /\ f' c1 = f' c2 ==> c1 = c2) /\
    (!b. b IN B ==>
         (?a. a IN A /\ f a = b) \/
         (!c. c IN C ==> g' b <> f' c) /\ (!b2. b2 IN B /\ g' b2 = g' b ==> b2 = b)) ==>
    spo A B C f g D f' g'
Proof
  rpt strip_tac >> simp[spo_def] >> rpt strip_tac >> reverse eq_tac
  >- (strip_tac >>
      `!a. a IN A ==> g' (f a) = f' (g a)` by metis_tac[] >>
      drule (GEN_ALL spo_aux_1) >> disch_then irule >> first_assum ACCEPT_TAC) >>
  `!b. b IN B /\ (?a. a IN A /\ f a = b) ==>
       ?c. c IN C /\ g' b = f' c /\ EQC (po_rel A f g) (INL b) (INR c)` by
    (rpt strip_tac >> qexists_tac `g a` >> rpt conj_tac
     >- metis_tac[] >- metis_tac[] >>
     irule EQC_R >> simp[po_rel_def] >> metis_tac[]) >>
  `!b c. b IN B /\ c IN C /\ g' b = f' c ==> EQC (po_rel A f g) (INL b) (INR c)` by
    (rpt strip_tac >>
     `?a. a IN A /\ f a = b` by metis_tac[] >>
     `?c0. c0 IN C /\ g' b = f' c0 /\ EQC (po_rel A f g) (INL b) (INR c0)` by metis_tac[] >>
     `c0 = c` by metis_tac[] >> fs[]) >>
  Cases_on `u` >> Cases_on `v` >> fs[po_ok_def, po_val_def] >> strip_tac
  >- (rename1 `g' b1 = g' b2` >>
      Cases_on `?a. a IN A /\ f a = b1`
      >- (`?c. c IN C /\ g' b1 = f' c /\ EQC (po_rel A f g) (INL b1) (INR c)` by metis_tac[] >>
          `EQC (po_rel A f g) (INL b2) (INR c)` by metis_tac[] >>
          metis_tac[EQC_SYM, EQC_TRANS]) >>
      `b2 = b1` by metis_tac[] >> simp[EQC_REFL])
  >> TRY (first_x_assum irule >> asm_rewrite_tac[] >> NO_TAC)
  >> TRY (irule EQC_SYM >> first_x_assum irule >> asm_rewrite_tac[] >> NO_TAC)
  >> `y = y'` by metis_tac[] >> simp[EQC_REFL]
QED

(* aux for 13.21-c2: the union of two sets is their pushout over a common part that is the intersection *)
Theorem fagt_13_21_c2_aux_spoI:
  !(A : num set) B C.
    A SUBSET B /\ A SUBSET C /\ B INTER C SUBSET A ==>
    spo A B C (\x. if x IN A then x else ARB) (\x. if x IN A then x else ARB) (B UNION C)
      (\x. if x IN C then x else ARB) (\x. if x IN B then x else ARB)
Proof
  rpt strip_tac >> irule fagt_13_21_c2_aux_spo >>
  fs[SUBSET_DEF] >> rw[] >> metis_tac[]
QED

(* aux for 13.21-c2: the graph part of an inclusion with the data-node map fv *)
Definition c1321_mg_def:
  c1321_mg (X : (num,num,num,num,num) egraph) (fv : num -> num) =
    <| fVG := (\v. if v IN X.VG then v else ARB) ; fVD := fv ;
       fEG := (\e. if e IN X.EG then e else ARB) ;
       fENA := (\e. if e IN X.ENA then e else ARB) ;
       fEEA := (\e. if e IN X.EEA then e else ARB) |>
End

(* aux for 13.21-c2: a graph on all data elements with an algebra on them is an attributed graph *)
Theorem fagt_13_21_c2_aux_ag:
  !X A. wf_egraph X /\ X.VD = UNIV /\ is_alg c1321_sig A /\ A.carrier = c1321_car ==>
        is_attr_graph c1321_sig {0;1} X A
Proof
  rpt strip_tac >>
  `{0n;1n} SUBSET c1321_sig.sorts` by simp[c1321_sig_def] >>
  `UNIV = BIGUNION (IMAGE c1321_car {0;1})` by
    (`!x. x IN c1321_car 0 \/ x IN c1321_car 1` by simp[c1321_car_def] >>
     simp[EXTENSION, PULL_EXISTS] >> metis_tac[]) >>
  `!s1 s2. s1 IN {0n;1n} /\ s2 IN {0n;1n} /\ s1 <> s2 ==>
           DISJOINT (c1321_car s1) (c1321_car s2)` by
    (rw[c1321_car_def, DISJOINT_DEF, EXTENSION] >> simp[]) >>
  asm_rewrite_tac[fagt_8_4_def] >> first_assum ACCEPT_TAC
QED

(* aux for 13.21-c2: inclusions that respect sources, targets and data are morphisms of AGraphs *)
Theorem fagt_13_21_c2_aux_homI:
  !X A Y B fv h.
    is_alg c1321_sig A /\ A.carrier = c1321_car /\
    is_alg c1321_sig B /\ B.carrier = c1321_car /\
    wf_egraph X /\ wf_egraph Y /\ X.VD = UNIV /\ Y.VD = UNIV /\
    is_hom c1321_sig A B h /\ (!s x. x IN c1321_car s ==> fv x = h s x) /\
    X.VG SUBSET Y.VG /\ X.EG SUBSET Y.EG /\ X.ENA SUBSET Y.ENA /\ X.EEA SUBSET Y.EEA /\
    (!e. e IN X.EG ==> Y.sourceG e = X.sourceG e /\ Y.targetG e = X.targetG e) /\
    (!e. e IN X.ENA ==> Y.sourceNA e = X.sourceNA e /\ Y.targetNA e = fv (X.targetNA e)) /\
    (!e. e IN X.EEA ==> Y.sourceEA e = X.sourceEA e /\ Y.targetEA e = fv (X.targetEA e)) ==>
    (c1321_mg X fv, h) IN (AGraphs c1321_sig {0;1}).hom (X,A) (Y,B)
Proof
  rpt strip_tac >>
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_13_21_c2_aux_ag] >>
  reverse conj_tac >- (simp[c1321_mg_def] >> metis_tac[]) >>
  fs[fagt_8_1_egmor_def, c1321_mg_def, fagt_8_1_def, SUBSET_DEF]
QED

(* aux for 13.21-c2: inclusions that are the identity on the data are in M *)
Theorem fagt_13_21_c2_aux_M:
  !X A Y.
    A.carrier = c1321_car /\
    (c1321_mg X (\x. x), c1321_idh) IN (AGraphs c1321_sig {0;1}).hom (X,A) (Y,A) /\
    X.VG SUBSET Y.VG /\ X.EG SUBSET Y.EG /\ X.ENA SUBSET Y.ENA /\ X.EEA SUBSET Y.EEA ==>
    is_M_attr_mor c1321_sig {0;1} (X,A) (Y,A) (c1321_mg X (\x. x), c1321_idh)
Proof
  rpt strip_tac >> simp[fagt_8_10_def] >>
  fs[c1321_mg_def, INJ_DEF, SUBSET_DEF, c1321_idh_def, BIJ_DEF, SURJ_DEF] >>
  metis_tac[]
QED

(* aux for 13.21-c2: the inverse of the identity homomorphism *)
Theorem fagt_13_21_c2_aux_alginv:
  !A s x. A.carrier = c1321_car /\ x IN c1321_car s ==> alg_inv A A c1321_idh s x = x
Proof
  rpt strip_tac >> simp[alg_inv_def] >> SELECT_ELIM_TAC >>
  rw[c1321_idh_def] >> metis_tac[]
QED

(* aux for 13.21-c2: gluing two graphs along a common subgraph is the componentwise pushout *)
Theorem fagt_13_21_c2_aux_apo:
  !X0 X1 X2 X3 A B fv h.
    A.carrier = c1321_car /\ B.carrier = c1321_car /\
    wf_egraph X1 /\ wf_egraph X2 /\
    X0.VD = UNIV /\ X1.VD = UNIV /\ X2.VD = UNIV /\ X3.VD = UNIV /\
    (!s x. x NOTIN c1321_car s ==> h s x = ARB) /\
    X0.VG SUBSET X1.VG /\ X0.VG SUBSET X2.VG /\ X1.VG INTER X2.VG SUBSET X0.VG /\
    X3.VG = X1.VG UNION X2.VG /\
    X0.EG SUBSET X1.EG /\ X0.EG SUBSET X2.EG /\ X1.EG INTER X2.EG SUBSET X0.EG /\
    X3.EG = X1.EG UNION X2.EG /\
    X0.ENA SUBSET X1.ENA /\ X0.ENA SUBSET X2.ENA /\ X1.ENA INTER X2.ENA SUBSET X0.ENA /\
    X3.ENA = X1.ENA UNION X2.ENA /\
    X0.EEA SUBSET X1.EEA /\ X0.EEA SUBSET X2.EEA /\ X1.EEA INTER X2.EEA SUBSET X0.EEA /\
    X3.EEA = X1.EEA UNION X2.EEA /\
    (!e. e IN X1.EG ==> X3.sourceG e = X1.sourceG e /\ X3.targetG e = X1.targetG e) /\
    (!e. e IN X2.EG ==> X3.sourceG e = X2.sourceG e /\ X3.targetG e = X2.targetG e) /\
    (!e. e IN X1.ENA ==> X3.sourceNA e = X1.sourceNA e /\ X3.targetNA e = fv (X1.targetNA e)) /\
    (!e. e IN X2.ENA ==> X3.sourceNA e = X2.sourceNA e /\ X3.targetNA e = X2.targetNA e) /\
    (!e. e IN X1.EEA ==> X3.sourceEA e = X1.sourceEA e /\ X3.targetEA e = fv (X1.targetEA e)) /\
    (!e. e IN X2.EEA ==> X3.sourceEA e = X2.sourceEA e /\ X3.targetEA e = X2.targetEA e) ==>
    apo (X0,A) (X1,A) (X2,B) (c1321_mg X0 (\x. x), c1321_idh) (c1321_mg X0 fv, h)
        (X3,B) (c1321_mg X2 (\x. x), c1321_idh) (c1321_mg X1 fv, h)
Proof
  rpt strip_tac >>
  simp[apo_def, c1321_mg_def, fagt_13_21_c2_aux_spoI] >>
  rpt conj_tac
  >- simp[FUN_EQ_THM, set_inv_def]
  >- simp[c1321_idh_def]
  >- (simp[FUN_EQ_THM] >> rpt gen_tac >> rw[fagt_13_21_c2_aux_alginv])
  >> rpt strip_tac >> fs[fagt_8_1_def]
QED
