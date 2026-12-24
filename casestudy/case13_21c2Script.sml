Theory case13_21c2

Ancestors algB_11on case13_20 case13_18 case13_17 case13_16 case13_14 case13_11 case13_8 case13_7c1 case13_4 case13_1 agraph9_8 agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_10 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_3 graph2_1 algB_16 algB_15 algB_14 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 relation numpair arithmetic list pred_set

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

(* aux for 13.21-c2: graphs on the nodes s = 0, c = 1: the edge has = 0 from s to c with id = 1, attribute edges 0 width, 1 height at s and 2 x, 3 y, 4 radius, 5 visible at c, with targets tgt *)
Definition c1321_gr_def:
  c1321_gr (VG : num set) (EG : num set) (ENA : num set) (EEA : num set) (tgt : num -> num) =
    <| VG := VG ; EG := EG ; VD := univ(:num) ; ENA := ENA ; EEA := EEA ;
       sourceG := (\e : num. 0n) ; targetG := (\e : num. 1n) ;
       sourceNA := (\e : num. if e < 2 then 0n else 1) ; targetNA := tgt ;
       sourceEA := (\e : num. 0n) ; targetEA := (\e : num. 3n) |>
End

(* aux for 13.21-c2: attribute values in L: x = x1, y = y1, visible = true *)
Definition c1321_tL_def:
  c1321_tL (e : num) = if e = 2 then 2n else if e = 3 then 3 else 1
End

(* aux for 13.21-c2: attribute values in R: x = x1 + dx, y = y1 + dy, visible = true *)
Definition c1321_tR_def:
  c1321_tR (e : num) =
    if e = 2 then c1321_add 2 4 else if e = 3 then c1321_add 3 5 else 1
End

(* aux for 13.21-c2: attribute values in G with x = v: width = height = 100, y = 10, radius = 5, visible = true *)
Definition c1321_tG_def:
  c1321_tG (v : num) (e : num) =
    if e < 2 then 102n else if e = 2 then v + 2 else if e = 3 then 12
    else if e = 4 then 7 else 1
End

(* aux for 13.21-c2: L and R of moveFigure, the node 1 with visible, x, y; K, the node with visible *)
Definition c1321_L_def: c1321_L = c1321_gr {1} {} {2;3;5} {} c1321_tL
End
Definition c1321_K_def: c1321_K = c1321_gr {1} {} {5} {} c1321_tL
End
Definition c1321_R_def: c1321_R = c1321_gr {1} {} {2;3;5} {} c1321_tR
End

(* aux for 13.21-c2: the graph G with x = v at c, and the context D, G without x and y *)
Definition c1321_G_def:
  c1321_G (v : num) = c1321_gr {0;1} {0} {0;1;2;3;4;5} {0} (c1321_tG v)
End
Definition c1321_D_def:
  c1321_D = c1321_gr {0;1} {0} {0;1;4;5} {0} (c1321_tG 10)
End

(* aux for 13.21-c2: the types of the attribute edges: width, height, x, y, radius, visible go to width1 = 4, height1 = 3, x = 1, y = 2, radius = 5, visible = 0 *)
Definition c1321_na_def:
  c1321_na (e : num) =
    if e = 0 then 4n else if e = 1 then 3 else if e = 2 then 1
    else if e = 3 then 2 else if e = 4 then 5 else 0
End

(* aux for 13.21-c2: the typing over Ex 13.3 with node types nt *)
Definition c1321_ty_def:
  c1321_ty (X : (num,num,num,num,num) egraph) (nt : num -> num) =
    <| fVG := (\v. if v IN X.VG then nt v else ARB) ;
       fVD := (\d : num. if d < 2 then 1n else 0) ;
       fEG := (\e. if e IN X.EG then 0n else ARB) ;
       fENA := (\e. if e IN X.ENA then c1321_na e else ARB) ;
       fEEA := (\e. if e IN X.EEA then 0n else ARB) |>
End

(* aux for 13.21-c2: the abstract typing, node 1 is a Figure; the concrete one, s is a Screen and c a Circle *)
Definition c1321_nA_def: c1321_nA = (\v : num. 1n)
End
Definition c1321_nC_def: c1321_nC = (\v : num. if v = 0 then 0n else 2)
End

(* aux for 13.21-c2: the graph parts of l = r (the inclusion of K), of the match m, of k, of l' = r' (the inclusion of D) and of the comatch m' *)
Definition c1321_lG_def: c1321_lG = c1321_mg c1321_K (\x. x)
End
Definition c1321_mG_def: c1321_mG = c1321_mg c1321_L c1321_evV
End
Definition c1321_kG_def: c1321_kG = c1321_mg c1321_K c1321_evV
End
Definition c1321_dG_def: c1321_dG = c1321_mg c1321_D (\x. x)
End
Definition c1321_nG_def: c1321_nG = c1321_mg c1321_R c1321_evV
End

(* aux for 13.21-c2: Ex 13.3 with A = {Figure} is an attributed type graph with inheritance *)
Theorem fagt_13_21_c2_aux_atgi:
  is_atgi c1321_sig {0;1} I c137_TG c137_I {1}
Proof
  simp[fagt_13_1_def, fagt_8_7_atg_def, fagt_8_4_def, fagt_2_1_def] >>
  simp[final_alg_on_is_alg, fagt_13_21_c2_aux_sig, INJ_DEF] >>
  simp[fagt_8_1_def, c137_TG_def, c137_I_def, final_alg_on_def, c1321_sig_def] >>
  rw[EXTENSION] >> metis_tac[]
QED

(* aux for 13.21-c2: the graphs are well formed *)
Theorem fagt_13_21_c2_aux_wf:
  wf_egraph c1321_L /\ wf_egraph c1321_K /\ wf_egraph c1321_R /\ wf_egraph c1321_D /\
  (!v. wf_egraph (c1321_G v))
Proof
  simp[fagt_8_1_def, c1321_L_def, c1321_K_def, c1321_R_def, c1321_D_def, c1321_G_def,
       c1321_gr_def] >> rw[] >> simp[]
QED

(* aux for 13.21-c2: the graphs have all data elements as data nodes *)
Theorem fagt_13_21_c2_aux_vd:
  c1321_L.VD = UNIV /\ c1321_K.VD = UNIV /\ c1321_R.VD = UNIV /\ c1321_D.VD = UNIV /\
  (!v. (c1321_G v).VD = UNIV)
Proof
  simp[c1321_L_def, c1321_K_def, c1321_R_def, c1321_D_def, c1321_G_def, c1321_gr_def]
QED

(* aux for 13.21-c2: the attribute edge types in the type graph of Ex 13.3 *)
Theorem fagt_13_21_c2_aux_TG:
  !e. e < 6 ==>
      c1321_na e < 10 /\
      c137_TG.sourceNA (c1321_na e) = (if e < 2 then 0 else if e = 4 then 2 else 1) /\
      c137_TG.targetNA (c1321_na e) = (if e = 5 then 1 else 0)
Proof
  gen_tac >> strip_tac >>
  `e = 0 \/ e = 1 \/ e = 2 \/ e = 3 \/ e = 4 \/ e = 5` by decide_tac >>
  asm_rewrite_tac[] >> EVAL_TAC
QED

(* aux for 13.21-c2: the other components of the type graph of Ex 13.3 *)
Theorem fagt_13_21_c2_aux_TGc:
  c137_TG.VG = {0;1;2;3;4} /\ c137_TG.VD = {0;1} /\ c137_TG.EG = {0} /\
  c137_TG.ENA = count 10 /\ c137_TG.EEA = {0} /\ c137_TG.sourceG 0 = 0 /\
  c137_TG.targetG 0 = 1 /\ c137_TG.sourceEA 0 = 0 /\ c137_TG.targetEA 0 = 0
Proof
  simp[c137_TG_def]
QED

(* aux for 13.21-c2: such a typing is a clan morphism *)
Theorem fagt_13_21_c2_aux_clanm:
  !VG EG ENA EEA tgt A nt.
    is_alg c1321_sig A /\ A.carrier = c1321_car /\
    wf_egraph (c1321_gr VG EG ENA EEA tgt) /\
    (!v. v IN VG ==> nt v < 5) /\ EG SUBSET {0} /\ ENA SUBSET count 6 /\ EEA SUBSET {0} /\
    (!e. e IN EG ==> nt 0 = 0 /\ 0 < nt 1) /\
    (!e. e IN ENA ==> (e < 2 ==> nt 0 = 0) /\ (2 <= e ==> 0 < nt 1) /\
                      (e = 4 ==> nt 1 = 2) /\ (tgt e < 2 <=> e = 5)) ==>
    is_clan_morphism c1321_sig {0;1} I c137_TG c137_I {1} (c1321_gr VG EG ENA EEA tgt) A
      (c1321_ty (c1321_gr VG EG ENA EEA tgt) nt)
Proof
  rpt strip_tac >>
  `clan c137_I 0 = {0} /\ clan c137_I 1 = {1;2;3;4} /\ clan c137_I 2 = {2}` by
    simp[c137_clan] >>
  `is_attr_graph c1321_sig {0;1} (c1321_gr VG EG ENA EEA tgt) A` by
    (irule fagt_13_21_c2_aux_ag >> simp[c1321_gr_def]) >>
  `!e. e IN ENA ==> e < 6` by fs[SUBSET_DEF] >>
  `(!e. e IN EG ==> 0 IN VG /\ 1 IN VG) /\
   (!e. e IN ENA ==> (if e < 2 then 0 else 1) IN VG) /\ (!e. e IN EEA ==> 0 IN EG)` by
    (fs[fagt_8_1_def, c1321_gr_def] >> metis_tac[]) >>
  asm_rewrite_tac[fagt_13_8_def, fagt_13_21_c2_aux_atgi] >>
  qpat_x_assum `wf_egraph _` kall_tac >> qpat_x_assum `is_attr_graph _ _ _ _` kall_tac >>
  `(!e. e IN EG ==> e = 0) /\ (!e. e IN EEA ==> e = 0)` by fs[SUBSET_DEF] >>
  qpat_x_assum `EG SUBSET _` kall_tac >> qpat_x_assum `EEA SUBSET _` kall_tac >>
  qpat_x_assum `ENA SUBSET _` kall_tac >>
  strip_assume_tac fagt_13_21_c2_aux_TGc >>
  `(!e. e IN EG ==> nt 1 < 5) /\ (!e. e IN ENA /\ 2 <= e ==> nt 1 < 5)` by
    (conj_tac >- (rpt strip_tac >> `1 IN VG` by metis_tac[] >> metis_tac[]) >>
     rpt strip_tac >> `~(e < 2)` by decide_tac >>
     `(if e < 2 then 0 else 1) IN VG` by metis_tac[] >>
     `1 IN VG` by (pop_assum mp_tac >> asm_rewrite_tac[]) >> metis_tac[]) >>
  simp_tac (srw_ss()) [c1321_ty_def, c1321_gr_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> res_tac >> simp[])
  >- rw[]
  >- simp[]
  >- (rpt strip_tac >> res_tac >> imp_res_tac fagt_13_21_c2_aux_TG >> simp[])
  >- simp[]
  >- (rw[c1321_car_def] >> gvs[])
  >- (rpt strip_tac >> res_tac >> simp[])
  >- (rpt strip_tac >> res_tac >> simp[])
  >- (rpt strip_tac >> res_tac >> imp_res_tac fagt_13_21_c2_aux_TG >>
      asm_rewrite_tac[] >> rw[] >> gvs[])
  >- (rpt strip_tac >> res_tac >> imp_res_tac fagt_13_21_c2_aux_TG >>
      asm_rewrite_tac[] >> rw[] >> gvs[])
  >- (rpt strip_tac >> res_tac >> gvs[])
  >> rpt strip_tac >> res_tac >> gvs[]
QED

(* aux for 13.21-c2: the match on data nodes *)
Theorem fagt_13_21_c2_aux_evV:
  c1321_evV 1 = 1 /\ c1321_evV 2 = 12 /\ c1321_evV 3 = 12 /\
  c1321_evV (c1321_add 2 4) = 62 /\ c1321_evV (c1321_add 3 5) = 12 /\
  (!x. c1321_evV x < 2 <=> x < 2) /\ (!x y. ~(c1321_add x y < 2)) /\
  (!s x. x IN c1321_car s ==> c1321_evV x = c1321_evh s x) /\
  (!s x. x NOTIN c1321_car s ==> c1321_evh s x = ARB) /\
  (!s x. x IN c1321_car s ==> c1321_idh s x = x) /\
  (!s x. x NOTIN c1321_car s ==> c1321_idh s x = ARB) /\
  c1321_evh 0 2 = 12 /\ c1321_evh 0 3 = 12 /\ c1321_evh 0 4 = 52 /\ c1321_evh 0 5 = 2
Proof
  `!x y. 8 <= c1321_add x y` by simp[c1321_add_def] >>
  `c1321_ev (c1321_add 2 4) = 60 /\ c1321_ev (c1321_add 3 5) = 10` by
    simp[fagt_13_21_c2_aux_ev] >>
  rpt conj_tac
  >- simp[c1321_evV_def]
  >- simp[c1321_evV_def, fagt_13_21_c2_aux_ev]
  >- simp[c1321_evV_def, fagt_13_21_c2_aux_ev]
  >- (`~(c1321_add 2 4 < 2)` by (first_x_assum (qspecl_then [`2`,`4`] mp_tac) >> decide_tac) >>
      asm_simp_tac std_ss [c1321_evV_def])
  >- (`~(c1321_add 3 5 < 2)` by (first_x_assum (qspecl_then [`3`,`5`] mp_tac) >> decide_tac) >>
      asm_simp_tac std_ss [c1321_evV_def])
  >- rw[c1321_evV_def]
  >- (rpt gen_tac >> first_x_assum (qspecl_then [`x`,`y`] mp_tac) >> decide_tac)
  >- (rpt gen_tac >> Cases_on `s = 0` >- (asm_simp_tac (srw_ss()) [c1321_car_def, c1321_evV_def, c1321_evh_def] >> strip_tac >> `~(x < 2)` by decide_tac >> asm_simp_tac std_ss []) >>
      Cases_on `s = 1` >> asm_simp_tac (srw_ss()) [c1321_car_def, c1321_evV_def, c1321_evh_def] >>
      strip_tac >> asm_simp_tac (srw_ss()) [])
  >- (rpt gen_tac >> Cases_on `s = 0` >- (asm_simp_tac (srw_ss()) [c1321_car_def, c1321_evh_def] >> strip_tac >> `~(2 <= x)` by decide_tac >> asm_simp_tac std_ss []) >>
      Cases_on `s = 1` >> asm_simp_tac (srw_ss()) [c1321_car_def, c1321_evh_def] >>
      strip_tac >> `~(x < 2)` by decide_tac >> asm_simp_tac std_ss [])
  >- simp[c1321_idh_def]
  >- simp[c1321_idh_def]
  >> simp[c1321_evh_def, fagt_13_21_c2_aux_ev]
QED

(* aux for 13.21-c2: the components of the graphs *)
Theorem fagt_13_21_c2_aux_fld:
  c1321_L = c1321_gr {1} {} {2;3;5} {} c1321_tL /\
  c1321_K = c1321_gr {1} {} {5} {} c1321_tL /\
  c1321_R = c1321_gr {1} {} {2;3;5} {} c1321_tR /\
  c1321_D = c1321_gr {0;1} {0} {0;1;4;5} {0} (c1321_tG 10) /\
  (!v. c1321_G v = c1321_gr {0;1} {0} {0;1;2;3;4;5} {0} (c1321_tG v))
Proof
  simp[c1321_L_def, c1321_K_def, c1321_R_def, c1321_D_def, c1321_G_def]
QED

(* aux for 13.21-c2: the typings are clan morphisms, the typings of G and H concrete *)
Theorem fagt_13_21_c2_aux_types:
  is_clan_morphism c1321_sig {0;1} I c137_TG c137_I {1} c1321_L c1321_T (c1321_ty c1321_L c1321_nA) /\
  is_clan_morphism c1321_sig {0;1} I c137_TG c137_I {1} c1321_K c1321_T (c1321_ty c1321_K c1321_nA) /\
  is_clan_morphism c1321_sig {0;1} I c137_TG c137_I {1} c1321_R c1321_T (c1321_ty c1321_R c1321_nA) /\
  (!v. is_concrete_clan_morphism c1321_sig {0;1} I c137_TG c137_I {1} (c1321_G v) c1321_N
         (c1321_ty (c1321_G v) c1321_nC))
Proof
  rewrite_tac[fagt_13_8_concrete_def, fagt_13_21_c2_aux_fld] >> rpt strip_tac >>
  TRY (irule fagt_13_21_c2_aux_clanm >>
       simp[fagt_13_21_c2_aux_alg, c1321_nA_def, c1321_nC_def, DISJ_IMP_THM, FORALL_AND_THM,
            c1321_tL_def, c1321_tR_def, c1321_tG_def, fagt_13_21_c2_aux_evV] >>
       simp[fagt_8_1_def, c1321_gr_def] >> NO_TAC) >>
  fs[c1321_ty_def, c1321_gr_def, c1321_nC_def] >> gvs[]
QED

(* aux for 13.21-c2: the objects and morphisms of the double pushout *)
Theorem fagt_13_21_c2_aux_homs:
  (c1321_L,c1321_T) IN (AGraphs c1321_sig {0;1}).obj /\
  (c1321_K,c1321_T) IN (AGraphs c1321_sig {0;1}).obj /\
  (c1321_R,c1321_T) IN (AGraphs c1321_sig {0;1}).obj /\
  (!v. (c1321_G v,c1321_N) IN (AGraphs c1321_sig {0;1}).obj) /\
  (c1321_lG,c1321_idh) IN (AGraphs c1321_sig {0;1}).hom (c1321_K,c1321_T) (c1321_L,c1321_T) /\
  (c1321_lG,c1321_idh) IN (AGraphs c1321_sig {0;1}).hom (c1321_K,c1321_T) (c1321_R,c1321_T) /\
  (c1321_mG,c1321_evh) IN (AGraphs c1321_sig {0;1}).hom (c1321_L,c1321_T) (c1321_G 10,c1321_N) /\
  (c1321_kG,c1321_evh) IN (AGraphs c1321_sig {0;1}).hom (c1321_K,c1321_T) (c1321_D,c1321_N)
Proof
  rpt conj_tac >> TRY gen_tac >>
  TRY (simp[fagt_8_6_def] >> irule fagt_13_21_c2_aux_ag >>
       simp[fagt_13_21_c2_aux_alg, fagt_13_21_c2_aux_wf, fagt_13_21_c2_aux_vd] >> NO_TAC) >>
  rewrite_tac[c1321_lG_def, c1321_mG_def, c1321_kG_def] >>
  irule fagt_13_21_c2_aux_homI >>
  simp[fagt_13_21_c2_aux_alg, fagt_13_21_c2_aux_wf, fagt_13_21_c2_aux_vd,
       fagt_13_21_c2_aux_hom, fagt_13_21_c2_aux_evV] >>
  simp[fagt_13_21_c2_aux_fld, c1321_gr_def, DISJ_IMP_THM, FORALL_AND_THM,
       c1321_tL_def, c1321_tR_def, c1321_tG_def, fagt_13_21_c2_aux_evV]
QED

(* aux for 13.21-c2: l = r is in M *)
Theorem fagt_13_21_c2_aux_lM:
  is_M_attr_mor c1321_sig {0;1} (c1321_K,c1321_T) (c1321_L,c1321_T) (c1321_lG,c1321_idh) /\
  is_M_attr_mor c1321_sig {0;1} (c1321_K,c1321_T) (c1321_R,c1321_T) (c1321_lG,c1321_idh)
Proof
  conj_tac >> rewrite_tac[c1321_lG_def] >> irule fagt_13_21_c2_aux_M >>
  rewrite_tac[GSYM c1321_lG_def, fagt_13_21_c2_aux_homs, fagt_13_21_c2_aux_alg] >>
  simp[fagt_13_21_c2_aux_fld, c1321_gr_def]
QED

(* aux for 13.21-c2: the two squares are pushouts in AGraphs *)
Theorem fagt_13_21_c2_aux_po:
  is_pushout (AGraphs c1321_sig {0;1})
    ((c1321_K,c1321_T),(c1321_L,c1321_T),(c1321_D,c1321_N),(c1321_G 10,c1321_N))
    ((c1321_lG,c1321_idh),(c1321_kG,c1321_evh)) ((c1321_dG,c1321_idh),(c1321_mG,c1321_evh)) /\
  is_pushout (AGraphs c1321_sig {0;1})
    ((c1321_K,c1321_T),(c1321_R,c1321_T),(c1321_D,c1321_N),(c1321_G 60,c1321_N))
    ((c1321_lG,c1321_idh),(c1321_kG,c1321_evh)) ((c1321_dG,c1321_idh),(c1321_nG,c1321_evh))
Proof
  conj_tac >> irule fagt_8_12_aux_po >>
  rewrite_tac[fagt_13_21_c2_aux_lM, fagt_13_21_c2_aux_homs] >>
  rewrite_tac[c1321_lG_def, c1321_mG_def, c1321_kG_def, c1321_dG_def, c1321_nG_def] >>
  irule fagt_13_21_c2_aux_apo >>
  simp[fagt_13_21_c2_aux_alg, fagt_13_21_c2_aux_wf, fagt_13_21_c2_aux_vd,
       fagt_13_21_c2_aux_evV] >>
  simp[fagt_13_21_c2_aux_fld, c1321_gr_def, DISJ_IMP_THM, FORALL_AND_THM,
       c1321_tL_def, c1321_tR_def, c1321_tG_def, fagt_13_21_c2_aux_evV] >>
  simp[SUBSET_DEF, EXTENSION] >> rw[] >> gvs[]
QED

(* aux for 13.21-c2: the typing with node types nt, by components *)
Theorem fagt_13_21_c2_aux_tyc:
  !VG EG ENA EEA tgt nt.
    (!v. v IN VG ==> (c1321_ty (c1321_gr VG EG ENA EEA tgt) nt).fVG v = nt v) /\
    (!d. (c1321_ty (c1321_gr VG EG ENA EEA tgt) nt).fVD d = if d < 2 then 1 else 0) /\
    (!e. e IN EG ==> (c1321_ty (c1321_gr VG EG ENA EEA tgt) nt).fEG e = 0) /\
    (!e. e IN ENA ==> (c1321_ty (c1321_gr VG EG ENA EEA tgt) nt).fENA e = c1321_na e) /\
    (!e. e IN EEA ==> (c1321_ty (c1321_gr VG EG ENA EEA tgt) nt).fEEA e = 0)
Proof
  simp[c1321_ty_def, c1321_gr_def]
QED

(* aux for 13.21-c2: a typing restricted along an inclusion is the typing of the smaller graph *)
Theorem fagt_13_21_c2_aux_tycomp:
  !VG EG ENA EEA tgt VG' EG' ENA' EEA' tgt' nt fv.
    VG SUBSET VG' /\ EG SUBSET EG' /\ ENA SUBSET ENA' /\ EEA SUBSET EEA' /\
    (!x. fv x < 2 <=> x < 2) ==>
    egmor_comp (c1321_gr VG EG ENA EEA tgt) (c1321_ty (c1321_gr VG' EG' ENA' EEA' tgt') nt)
      (c1321_mg (c1321_gr VG EG ENA EEA tgt) fv) =
    c1321_ty (c1321_gr VG EG ENA EEA tgt) nt
Proof
  rpt strip_tac >>
  simp[egmor_comp_def, c1321_ty_def, c1321_gr_def, c1321_mg_def, egmor_component_equality,
       FUN_EQ_THM] >>
  fs[SUBSET_DEF] >> rw[] >> metis_tac[]
QED

(* aux for 13.21-c2: moveFigure is an abstract production without NACs *)
Theorem fagt_13_21_c2_aux_prod:
  fagt_13_16 c1321_sig {0;1} I c137_TG c137_I {1}
    (c1321_L,c1321_T) (c1321_K,c1321_T) (c1321_R,c1321_T)
    (c1321_lG,c1321_idh) (c1321_lG,c1321_idh)
    (c1321_ty c1321_L c1321_nA, c1321_ty c1321_K c1321_nA, c1321_ty c1321_R c1321_nA) {}
Proof
  simp[fagt_13_16, fagt_13_21_c2_aux_types, fagt_13_21_c2_aux_evV, fagt_13_21_c2_aux_alg] >>
  qspecl_then [] strip_assume_tac fagt_13_21_c2_aux_homs >>
  rpt conj_tac
  >- (qpat_x_assum `_ IN _.hom _ (c1321_L,_)` mp_tac >> simp[fagt_8_6_def])
  >- (qpat_x_assum `_ IN _.hom _ (c1321_R,_)` mp_tac >> simp[fagt_8_6_def])
  >- (rewrite_tac[c1321_lG_def, fagt_13_21_c2_aux_fld] >>
      irule fagt_13_21_c2_aux_tycomp >> simp[])
  >- (rewrite_tac[c1321_lG_def, fagt_13_21_c2_aux_fld] >>
      irule fagt_13_21_c2_aux_tycomp >> simp[])
  >> simp[c1321_lG_def, fagt_13_21_c2_aux_fld, c1321_gr_def, c1321_mg_def]
QED

(* aux for 13.21-c2: type_G o m refines type_L *)
Theorem fagt_13_21_c2_aux_ref:
  egmor_comp c1321_L (c1321_ty (c1321_G 10) c1321_nC) c1321_mG = c1321_ty c1321_L c1321_nC /\
  fagt_13_14 c1321_sig {0;1} I c137_TG c137_I {1} c1321_L c1321_T
    (egmor_comp c1321_L (c1321_ty (c1321_G 10) c1321_nC) c1321_mG) (c1321_ty c1321_L c1321_nA)
Proof
  conj_asm1_tac
  >- (rewrite_tac[c1321_mG_def, fagt_13_21_c2_aux_fld] >>
      irule fagt_13_21_c2_aux_tycomp >> simp[fagt_13_21_c2_aux_evV]) >>
  asm_rewrite_tac[fagt_13_14_def, fagt_13_21_c2_aux_types] >>
  conj_tac
  >- (pop_assum (SUBST1_TAC o SYM) >>
      qspecl_then [`c1321_sig`,`{0;1}`,`I`,`c137_TG`,`c137_I`,`{1}`,`c1321_L`,`c1321_T`,
                   `c1321_G 10`,`c1321_N`,`(c1321_mG,c1321_evh)`,
                   `c1321_ty (c1321_G 10) c1321_nC`] mp_tac fagt_13_11 >>
      simp[fagt_13_21_c2_aux_homs] >>
      qspec_then `10` mp_tac (el 4 (CONJUNCTS fagt_13_21_c2_aux_types)) >>
      simp[fagt_13_8_concrete_def]) >>
  simp[fagt_13_21_c2_aux_fld, c1321_ty_def, c1321_gr_def, c1321_nC_def, c1321_nA_def,
       c137_clan]
QED

(* aux for 13.21-c2: m is a consistent match *)
Theorem fagt_13_21_c2_aux_match:
  !Mp. fagt_13_18 c1321_sig {0;1} I c137_TG c137_I {1} Mp
    (c1321_L,c1321_T) (c1321_K,c1321_T) (c1321_R,c1321_T)
    (c1321_lG,c1321_idh) (c1321_lG,c1321_idh) (c1321_ty c1321_L c1321_nA) {}
    (c1321_G 10,c1321_N) (c1321_ty (c1321_G 10) c1321_nC) (c1321_mG,c1321_evh)
Proof
  gen_tac >> rewrite_tac[fagt_13_18_def, pairTheory.FST, pairTheory.SND, NOT_IN_EMPTY] >>
  conj_tac >| [ALL_TAC, rewrite_tac[fagt_13_21_c2_aux_ref] >> simp[c1321_K_def, c1321_gr_def]]
  >- (simp[fagt_9_8_def, fagt_13_21_c2_aux_homs] >>
      simp[ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def, dp_vg_def, dp_eg_def,
           gp_vg_def, gp_eg_def, gp_ena_def, gp_eea_def] >>
      simp[c1321_lG_def, c1321_mG_def, fagt_13_21_c2_aux_fld, c1321_gr_def, c1321_mg_def] >>
      rw[] >> gvs[])
QED

(* aux for 13.21-c2: the step G => H with the typing of H *)
Theorem fagt_13_21_c2_aux_step:
  !Mp. fagt_13_18_trans c1321_sig {0;1} I c137_TG c137_I {1} Mp
    (c1321_L,c1321_T) (c1321_K,c1321_T) (c1321_R,c1321_T)
    (c1321_lG,c1321_idh) (c1321_lG,c1321_idh)
    (c1321_ty c1321_L c1321_nA) (c1321_ty c1321_R c1321_nA) {}
    (c1321_G 10,c1321_N) (c1321_ty (c1321_G 10) c1321_nC) (c1321_mG,c1321_evh)
    (c1321_D,c1321_N) (c1321_G 60,c1321_N) (c1321_kG,c1321_evh)
    (c1321_dG,c1321_idh) (c1321_dG,c1321_idh) (c1321_nG,c1321_evh)
    (egmor_comp c1321_D (c1321_ty (c1321_G 10) c1321_nC) c1321_dG)
    (c1321_ty (c1321_G 60) c1321_nC)
Proof
  gen_tac >>
  simp[fagt_13_18_trans_def, fagt_13_21_c2_aux_match, fagt_13_21_c2_aux_po,
       fagt_13_21_c2_aux_types] >>
  `egmor_comp c1321_D (c1321_ty (c1321_G 10) c1321_nC) c1321_dG = c1321_ty c1321_D c1321_nC` by
    (rewrite_tac[c1321_dG_def, fagt_13_21_c2_aux_fld] >>
     irule fagt_13_21_c2_aux_tycomp >> simp[]) >>
  asm_rewrite_tac[] >>
  simp[c1321_dG_def, c1321_nG_def, fagt_13_21_c2_aux_fld, c1321_gr_def, c1321_mg_def,
       c1321_ty_def] >>
  rw[] >> gvs[]
QED

(* aux for 13.21-c2: the variables x1 = 0, y1 = 1, dx = 2, dy = 3 of sort nat *)
Definition c1321_X_def:
  c1321_X = (\s : num. if s = 0 then {0n; 1; 2; 3} else {})
End

(* aux for 13.21-c2: the code of a term in the copy *)
Definition c1321_enc_def:
  c1321_enc = ext_asg c1321_T (\(s : num) (x : num). x + 2)
End

(* aux for 13.21-c2: the terms over the variables *)
Theorem fagt_13_21_c2_aux_wft:
  !t. wf_term c1321_sig c1321_X t <=>
      (?v. t = TVar 0 v /\ v < 4) \/ t = TConst 0 0 \/ t = TConst 1 3 \/ t = TConst 1 4 \/
      (?a. t = TOp 0 1 [a] /\ wf_term c1321_sig c1321_X a /\ term_sort a = 0) \/
      (?a b. t = TOp 0 2 [a; b] /\ wf_term c1321_sig c1321_X a /\ term_sort a = 0 /\
             wf_term c1321_sig c1321_X b /\ term_sort b = 0)
Proof
  Cases >> simp[wf_term_def, fagt_13_21_c2_aux_ops]
  >- (simp[c1321_sig_def, c1321_X_def] >> rw[] >> gvs[])
  >- (simp[c1321_sig_def] >> metis_tac[])
  >> eq_tac
  >- (strip_tac >> gvs[]
      >- (Cases_on `l` >> gvs[])
      >> Cases_on `l` >> gvs[] >> Cases_on `t` >> gvs[] >>
      first_assum (qspec_then `0` mp_tac) >> first_x_assum (qspec_then `1` mp_tac) >>
      simp[])
  >> strip_tac >> gvs[] >> simp[c1321_sig_def] >> rpt strip_tac >>
  `i = 0 \/ i = 1` by decide_tac >> gvs[]
QED

(* aux for 13.21-c2: the code by cases *)
Theorem fagt_13_21_c2_aux_enc:
  (!v. c1321_enc (TVar 0 v) = v + 2) /\ c1321_enc (TConst 0 0) = 6 /\
  c1321_enc (TConst 1 3) = 1 /\ c1321_enc (TConst 1 4) = 0 /\
  (!a. 2 <= c1321_enc a ==> c1321_enc (TOp 0 1 [a]) = 2 * (c1321_enc a - 2) + 7) /\
  (!a b. 2 <= c1321_enc a /\ 2 <= c1321_enc b ==>
         c1321_enc (TOp 0 2 [a; b]) = c1321_add (c1321_enc a) (c1321_enc b))
Proof
  simp[c1321_enc_def, fagt_B_14_def, fagt_13_21_c2_aux_opfn]
QED

(* aux for 13.21-c2: the code of a term is an element of its sort *)
Theorem fagt_13_21_c2_aux_encin:
  !t. wf_term c1321_sig c1321_X t ==>
      c1321_enc t IN c1321_car (term_sort t) /\ (term_sort t = 0 \/ term_sort t = 1) /\
      (term_sort t = 0 ==> 2 <= c1321_enc t)
Proof
  gen_tac >> strip_tac >>
  qspecl_then [`c1321_sig`,`c1321_X`,`c1321_T`,`\(s : num) (x : num). x + 2`,`t`] mp_tac
    fagt_B_16_aux_ext_in >>
  impl_tac >- (simp[fagt_13_21_c2_aux_alg, c1321_X_def, c1321_car_def] >> rw[]) >>
  simp[GSYM c1321_enc_def, fagt_13_21_c2_aux_alg] >>
  imp_res_tac fagt_B_16_aux_sort >> fs[c1321_sig_def] >> simp[c1321_car_def]
QED

(* aux for 13.21-c2: codes of different shapes differ *)
Theorem fagt_13_21_c2_aux_mod:
  !a p q. 2 * a + 7 <> 2 * p + 8 /\ 2 * a + 7 <> 6 /\ 2 * p + 8 <> 6 /\
          (2 * a + 7 = 2 * q + 7 <=> a = q) /\ (2 * p + 8 = 2 * q + 8 <=> p = q)
Proof
  rpt gen_tac >> rpt conj_tac >> TRY decide_tac >> strip_tac >>
  pop_assum (mp_tac o AP_TERM ``\n. n MOD 2``) >> simp[]
QED

(* aux for 13.21-c2: the code is injective on terms *)
Theorem fagt_13_21_c2_aux_encinj:
  !t. wf_term c1321_sig c1321_X t ==>
      !u. wf_term c1321_sig c1321_X u /\ c1321_enc t = c1321_enc u ==> t = u
Proof
  measureInduct_on `c1321_enc t` >> strip_tac >> gen_tac >> strip_tac >>
  qpat_x_assum `wf_term _ _ t` (strip_assume_tac o ONCE_REWRITE_RULE [fagt_13_21_c2_aux_wft]) >>
  qpat_x_assum `wf_term _ _ u` (strip_assume_tac o ONCE_REWRITE_RULE [fagt_13_21_c2_aux_wft]) >>
  imp_res_tac fagt_13_21_c2_aux_encin >>
  gvs[fagt_13_21_c2_aux_enc, c1321_add_def, fagt_13_21_c2_aux_mod] >>
  TRY (conj_tac) >> first_x_assum irule >>
  simp[fagt_13_21_c2_aux_enc, c1321_add_def] >>
  TRY (`c1321_enc a - 2 <= (c1321_enc a - 2) *, (c1321_enc b - 2) /\
        c1321_enc b - 2 <= (c1321_enc a - 2) *, (c1321_enc b - 2)` by
         metis_tac[nfst_le, nsnd_le, nfst_npair, nsnd_npair]) >>
  TRY decide_tac >>
  `c1321_enc a - 2 = c1321_enc a' - 2 /\ c1321_enc b - 2 = c1321_enc b' - 2` by
    metis_tac[npair_11] >>
  `(c1321_enc a - 2) *, (c1321_enc b - 2) = (c1321_enc a' - 2) *, (c1321_enc b' - 2)` by
    asm_rewrite_tac[] >>
  decide_tac
QED

(* aux for 13.21-c2: every element is the code of a term of its sort *)
Theorem fagt_13_21_c2_aux_encsurj:
  !n. (2 <= n ==> ?t. wf_term c1321_sig c1321_X t /\ term_sort t = 0 /\ c1321_enc t = n) /\
      (n < 2 ==> ?t. wf_term c1321_sig c1321_X t /\ term_sort t = 1 /\ c1321_enc t = n)
Proof
  completeInduct_on `n` >> reverse conj_tac
  >- (strip_tac >> `n = 0 \/ n = 1` by decide_tac
      >- (qexists_tac `TConst 1 4` >>
          simp[fagt_13_21_c2_aux_enc, term_sort_def, Once fagt_13_21_c2_aux_wft])
      >> qexists_tac `TConst 1 3` >>
      simp[fagt_13_21_c2_aux_enc, term_sort_def, Once fagt_13_21_c2_aux_wft]) >>
  strip_tac >>
  Cases_on `n < 6`
  >- (qexists_tac `TVar 0 (n - 2)` >>
      simp[fagt_13_21_c2_aux_enc, term_sort_def, Once fagt_13_21_c2_aux_wft]) >>
  Cases_on `n = 6`
  >- (qexists_tac `TConst 0 0` >>
      simp[fagt_13_21_c2_aux_enc, term_sort_def, Once fagt_13_21_c2_aux_wft]) >>
  qabbrev_tac `q = (n - 7) DIV 2` >> qabbrev_tac `r = (n - 7) MOD 2` >>
  `n = 2 * q + r + 7 /\ r < 2` by
    (qspec_then `2` mp_tac DIVISION >> simp[] >>
     disch_then (qspec_then `n - 7` mp_tac) >> simp[Abbr `q`, Abbr `r`]) >>
  `nfst q <= q /\ nsnd q <= q` by simp[nfst_le, nsnd_le] >>
  `?a. wf_term c1321_sig c1321_X a /\ term_sort a = 0 /\ c1321_enc a = q + 2` by
    (first_x_assum (qspec_then `q + 2` mp_tac) >> simp[]) >>
  `?b. wf_term c1321_sig c1321_X b /\ term_sort b = 0 /\ c1321_enc b = nfst q + 2` by
    (first_x_assum (qspec_then `nfst q + 2` mp_tac) >> simp[]) >>
  `?c. wf_term c1321_sig c1321_X c /\ term_sort c = 0 /\ c1321_enc c = nsnd q + 2` by
    (first_x_assum (qspec_then `nsnd q + 2` mp_tac) >> simp[]) >>
  `r = 0 \/ r = 1` by decide_tac
  >- (qexists_tac `TOp 0 1 [a]` >>
      simp[fagt_13_21_c2_aux_enc, term_sort_def, Once fagt_13_21_c2_aux_wft])
  >> qexists_tac `TOp 0 2 [b; c]` >>
  simp[fagt_13_21_c2_aux_enc, term_sort_def, c1321_add_def, Once fagt_13_21_c2_aux_wft]
QED

(* aux for 13.21-c2: the copy is isomorphic to the term algebra over x1, y1, dx, dy, the variables being its elements 2, 3, 4, 5 *)
Theorem fagt_13_21_c2_aux_iso:
  ?iX. is_hom c1321_sig (term_alg c1321_sig c1321_X) c1321_T iX /\
       (!s. BIJ (iX s) ((term_alg c1321_sig c1321_X).carrier s) (c1321_T.carrier s)) /\
       (!v. v < 4 ==> iX 0 (TVar 0 v) = v + 2)
Proof
  qexists_tac `b16_bar c1321_sig c1321_X c1321_T (\s x. x + 2)` >> rpt conj_tac
  >- (irule fagt_B_16_aux_hom >>
      simp[fagt_13_21_c2_aux_sig, fagt_13_21_c2_aux_alg, c1321_X_def, c1321_car_def] >> rw[])
  >- (gen_tac >>
      simp[fagt_B_16_aux_car, fagt_B_13_def, b16_bar_def, fagt_13_21_c2_aux_alg,
           BIJ_DEF, INJ_DEF, SURJ_DEF, GSYM c1321_enc_def] >>
      rpt conj_tac
      >- metis_tac[fagt_13_21_c2_aux_encin]
      >- metis_tac[fagt_13_21_c2_aux_encinj]
      >- metis_tac[fagt_13_21_c2_aux_encin]
      >> simp[c1321_car_def] >> rw[] >> gvs[] >>
      metis_tac[fagt_13_21_c2_aux_encsurj, DECIDE ``(x = 0 \/ x = 1) ==> x < 2n``])
  >> simp[b16_bar_def, fagt_B_13_def, wf_term_def, term_sort_def, c1321_X_def,
          c1321_sig_def, fagt_B_14_def]
QED

(* Claim 13.21-c2 p277 l12 | deps: Def 13.18, Def 13.16, Def 13.14, Ex 13.3, Lem 13.20, Thm 13.22 | proof: own *)
Theorem fagt_13_21_c2:
  (* the ATGI of Ex 13.3 with A = {Figure}, Circle in the clan of Figure *)
  is_atgi c1321_sig {0;1} I c137_TG c137_I {1} /\ 2 IN clan c137_I 1 /\
  (* the data of G and H: the natural numbers (n is n + 2) and the truth values (true is 1) *)
  is_alg c1321_sig c1321_N /\ c1321_N.carrier 0 = {n + 2 | n IN univ(:num)} /\
  c1321_N.carrier 1 = {0; 1} /\ c1321_N.opfn 0 [] = 0 + 2 /\
  (!n. c1321_N.opfn 1 [n + 2] = (n + 1) + 2) /\
  (!n k. c1321_N.opfn 2 [n + 2; k + 2] = (n + k) + 2) /\
  c1321_N.opfn 3 [] = 1 /\ c1321_N.opfn 4 [] = 0 /\
  (* the data of L, K, R: a copy of the term algebra over x1, y1, dx, dy *)
  (?iX. is_hom c1321_sig (term_alg c1321_sig c1321_X) c1321_T iX /\
        (!s. BIJ (iX s) ((term_alg c1321_sig c1321_X).carrier s) (c1321_T.carrier s)) /\
        (!v. v < 4 ==> iX 0 (TVar 0 v) = v + 2)) /\
  c1321_T.opfn 3 [] = 1 /\ c1321_T.opfn 2 [2; 4] = c1321_add 2 4 /\
  c1321_T.opfn 2 [3; 5] = c1321_add 3 5 /\
  (* moveFigure is an abstract production with no NAC, its node typed by Figure *)
  fagt_13_16 c1321_sig {0;1} I c137_TG c137_I {1}
    (c1321_L,c1321_T) (c1321_K,c1321_T) (c1321_R,c1321_T)
    (c1321_lG,c1321_idh) (c1321_lG,c1321_idh)
    (c1321_ty c1321_L c1321_nA, c1321_ty c1321_K c1321_nA, c1321_ty c1321_R c1321_nA) {} /\
  (c1321_ty c1321_L c1321_nA).fVG 1 = 1 /\
  (* (G, type_G) is concretely typed: s is a Screen, c a Circle *)
  is_concrete_clan_morphism c1321_sig {0;1} I c137_TG c137_I {1} (c1321_G 10) c1321_N
    (c1321_ty (c1321_G 10) c1321_nC) /\
  (c1321_ty (c1321_G 10) c1321_nC).fVG 0 = 0 /\ (c1321_ty (c1321_G 10) c1321_nC).fVG 1 = 2 /\
  (* m sends 1 to c, x1 and y1 to 10, dx to 50, dy to 0 *)
  c1321_mG.fVG 1 = 1 /\ c1321_evh 0 2 = 10 + 2 /\ c1321_evh 0 3 = 10 + 2 /\
  c1321_evh 0 4 = 50 + 2 /\ c1321_evh 0 5 = 0 + 2 /\
  (* type_G o m <= type_L *)
  fagt_13_14 c1321_sig {0;1} I c137_TG c137_I {1} c1321_L c1321_T
    (egmor_comp c1321_L (c1321_ty (c1321_G 10) c1321_nC) c1321_mG) (c1321_ty c1321_L c1321_nA) /\
  (!Mp.
     (* m is a consistent match *)
     fagt_13_18 c1321_sig {0;1} I c137_TG c137_I {1} Mp
       (c1321_L,c1321_T) (c1321_K,c1321_T) (c1321_R,c1321_T)
       (c1321_lG,c1321_idh) (c1321_lG,c1321_idh) (c1321_ty c1321_L c1321_nA) {}
       (c1321_G 10,c1321_N) (c1321_ty (c1321_G 10) c1321_nC) (c1321_mG,c1321_evh) /\
     (* (G, type_G) => (H, type_H) *)
     fagt_13_18_trans c1321_sig {0;1} I c137_TG c137_I {1} Mp
       (c1321_L,c1321_T) (c1321_K,c1321_T) (c1321_R,c1321_T)
       (c1321_lG,c1321_idh) (c1321_lG,c1321_idh)
       (c1321_ty c1321_L c1321_nA) (c1321_ty c1321_R c1321_nA) {}
       (c1321_G 10,c1321_N) (c1321_ty (c1321_G 10) c1321_nC) (c1321_mG,c1321_evh)
       (c1321_D,c1321_N) (c1321_G 60,c1321_N) (c1321_kG,c1321_evh)
       (c1321_dG,c1321_idh) (c1321_dG,c1321_idh) (c1321_nG,c1321_evh)
       (egmor_comp c1321_D (c1321_ty (c1321_G 10) c1321_nC) c1321_dG)
       (c1321_ty (c1321_G 60) c1321_nC)) /\
  (* H is G except x = 60 at c, and c is still a Circle *)
  (c1321_G 10).targetNA 2 = 10 + 2 /\ (c1321_G 60).targetNA 2 = 60 + 2 /\
  (!v. c1321_G v = c1321_G 10 with targetNA := (\e. if e = 2 then v + 2 else (c1321_G 10).targetNA e)) /\
  (c1321_ty (c1321_G 60) c1321_nC).fVG 1 = 2
Proof
  rewrite_tac[fagt_13_21_c2_aux_atgi, fagt_13_21_c2_aux_alg, fagt_13_21_c2_aux_iso,
              fagt_13_21_c2_aux_prod, fagt_13_21_c2_aux_types, fagt_13_21_c2_aux_ref,
              fagt_13_21_c2_aux_match, fagt_13_21_c2_aux_step] >>
  simp[c137_clan, fagt_13_21_c2_aux_opfn, fagt_13_21_c2_aux_evV] >>
  rpt conj_tac
  >- (simp[c1321_car_def, EXTENSION] >> gen_tac >> eq_tac >> strip_tac >> simp[] >>
      qexists_tac `x - 2` >> simp[])
  >- simp[c1321_car_def]
  >- simp[c1321_L_def, c1321_ty_def, c1321_gr_def, c1321_nA_def]
  >- simp[c1321_G_def, c1321_ty_def, c1321_gr_def, c1321_nC_def]
  >- simp[c1321_G_def, c1321_ty_def, c1321_gr_def, c1321_nC_def]
  >- simp[c1321_mG_def, c1321_L_def, c1321_mg_def, c1321_gr_def]
  >- simp[c1321_G_def, c1321_gr_def, c1321_tG_def]
  >- simp[c1321_G_def, c1321_gr_def, c1321_tG_def]
  >- (simp[c1321_G_def, c1321_gr_def, egraph_component_equality, FUN_EQ_THM, c1321_tG_def] >>
      rw[])
  >> simp[c1321_G_def, c1321_ty_def, c1321_gr_def, c1321_nC_def]
QED
