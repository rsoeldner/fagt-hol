Theory agraph9_23b

Ancestors agraph9_23a agraph9_22c1 agraph9_17u1 agraph8_11c4 agraph8_11c1 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_14 algB_8 algB_7 algB_1 pred_set list

(* aux for 9.23: the representative x_d of the variables of sort s with value d *)
Definition f923_rep_def:
  f923_rep (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) (v : 's -> 'x1 + 'x2 -> 'a) s d =
    @y. y IN varsum X1 X2 s /\ v s y = d
End

(* aux for 9.23: the attribute target in AG^0 of a data node d of AG^3, the copy of x_d *)
Definition f923_tgt_def:
  f923_tgt Sd (D3 : ('a,'o,'s) alg) (i0 : 's -> ('o,'s,'x1 + 'x2) sigma_term -> 'a) X1 X2 v d =
    i0 (f923_srt Sd D3 d) (TVar (f923_srt Sd D3 d) (f923_rep X1 X2 v (f923_srt Sd D3 d) d))
End

(* aux for 9.23: AG^1, AG^2 are attributed by variables only *)
Definition f923_varattr_def:
  f923_varattr Sd (X : 's -> 'x set) (iX : 's -> ('o,'s,'x) sigma_term -> 'a) G <=>
    (!a. a IN G.ENA ==> ?s x. s IN Sd /\ x IN X s /\ G.targetNA a = iX s (TVar s x)) /\
    (!a. a IN G.EEA ==> ?s x. s IN Sd /\ x IN X s /\ G.targetEA a = iX s (TVar s x))
End

(* aux for 9.23: the E-graph of AG^0 *)
Definition f923_G0_def:
  f923_G0 Sd (D0 : ('a,'o,'s) alg) D3 i0 X1 X2 v G1 G2 G3 f1 f2 =
    <| VG := IMAGE f1.fVG G1.VG UNION IMAGE f2.fVG G2.VG ;
       EG := IMAGE f1.fEG G1.EG UNION IMAGE f2.fEG G2.EG ;
       VD := BIGUNION (IMAGE D0.carrier Sd) ;
       ENA := IMAGE f1.fENA G1.ENA UNION IMAGE f2.fENA G2.ENA ;
       EEA := IMAGE f1.fEEA G1.EEA UNION IMAGE f2.fEEA G2.EEA ;
       sourceG := G3.sourceG ; targetG := G3.targetG ;
       sourceNA := G3.sourceNA ;
       targetNA := (\a. f923_tgt Sd D3 i0 X1 X2 v (G3.targetNA a)) ;
       sourceEA := G3.sourceEA ;
       targetEA := (\a. f923_tgt Sd D3 i0 X1 X2 v (G3.targetEA a)) |>
End

(* aux for 9.23: the data part of e^i, a variable goes to its representative *)
Definition f923_eD_def:
  f923_eD SIG (X : 's -> 'x set) iX Di (D0 : ('a,'o,'s) alg) i0 X1 X2 v inj =
    f923_pull SIG X iX Di D0 (\s x. i0 s (TVar s (f923_rep X1 X2 v s (v s (inj x)))))
End

(* aux for 9.23: the morphism m, inclusion on graph items and evaluation on data *)
Definition f923_m_def:
  f923_m SIG Sd X1 X2 i0 (D0 : ('a,'o,'s) alg) D3 v G0 =
    f923_lift Sd G0 D0
      <| fVG := (\x. if x IN G0.VG then x else ARB) ; fVD := (\x : 'a. (ARB : 'a)) ;
         fEG := (\x. if x IN G0.EG then x else ARB) ;
         fENA := (\x. if x IN G0.ENA then x else ARB) ;
         fEEA := (\x. if x IN G0.EEA then x else ARB) |>
      (f923_pull SIG (varsum X1 X2) i0 D0 D3 v)
End

(* aux for 9.23: the representative has the value it represents *)
Theorem fagt_9_23_aux_rep:
  !X1 X2 v s d y. y IN varsum X1 X2 s /\ v s y = d ==>
    f923_rep X1 X2 v s d IN varsum X1 X2 s /\ v s (f923_rep X1 X2 v s d) = d
Proof
  rw[f923_rep_def] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for 9.23: a variable of a declared sort is a term of that sort *)
Theorem fagt_9_23_aux_tvar:
  !SIG (X : 's -> 'x set) s x. s IN SIG.sorts /\ x IN X s ==>
    TVar s x IN (term_alg SIG X).carrier s
Proof
  simp[fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def]
QED

(* aux for 9.23: the attribute target of a value reached by a variable *)
Theorem fagt_9_23_aux_tgt:
  !Sd (D3 : ('a,'o,'s) alg) i0 X1 X2 v s y d.
    s IN Sd /\ y IN varsum X1 X2 s /\ v s y = d /\ d IN D3.carrier s /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D3.carrier s1) (D3.carrier s2)) ==>
    f923_srt Sd D3 d = s /\
    f923_tgt Sd D3 i0 X1 X2 v d = i0 s (TVar s (f923_rep X1 X2 v s d)) /\
    f923_rep X1 X2 v s d IN varsum X1 X2 s /\ v s (f923_rep X1 X2 v s d) = d
Proof
  rpt gen_tac >> strip_tac >>
  `f923_srt Sd D3 d = s` by (irule fagt_9_23_aux_srt_eq >> metis_tac[]) >>
  simp[f923_tgt_def] >> irule fagt_9_23_aux_rep >> metis_tac[]
QED

(* aux for 9.23: the target in AG^3 of an attribute edge in the image of m^i is a variable's value *)
Theorem fagt_9_23_aux_wit:
  !SIG Sd (X : 's -> 'x set) iX Gi (Di : ('a,'o,'s) alg) G3 D3 fi hi X1 X2 v inj.
    is_attr_gmor SIG Sd Gi Di G3 D3 fi hi /\
    is_hom SIG (term_alg SIG X) Di iX /\ f923_varattr Sd X iX Gi /\
    (!s x. s IN SIG.sorts /\ x IN X s ==>
           inj x IN varsum X1 X2 s /\ v s (inj x) = hi s (iX s (TVar s x))) ==>
    (!a. a IN Gi.ENA ==>
         ?s y. s IN Sd /\ y IN varsum X1 X2 s /\ v s y = G3.targetNA (fi.fENA a) /\
               G3.targetNA (fi.fENA a) IN D3.carrier s) /\
    (!a. a IN Gi.EEA ==>
         ?s y. s IN Sd /\ y IN varsum X1 X2 s /\ v s y = G3.targetEA (fi.fEEA a) /\
               G3.targetEA (fi.fEEA a) IN D3.carrier s)
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_8_4_mor_def, f923_varattr_def] >>
  `Sd SUBSET SIG.sorts` by fs[fagt_8_4_def] >>
  conj_tac >> rpt strip_tac >> res_tac >>
  `s IN SIG.sorts` by fs[SUBSET_DEF] >>
  `TVar s x IN (term_alg SIG X).carrier s` by simp[fagt_9_23_aux_tvar] >>
  `iX s (TVar s x) IN Di.carrier s` by fs[fagt_B_8_def] >>
  `hi s (iX s (TVar s x)) IN D3.carrier s` by fs[fagt_B_8_def] >>
  fs[fagt_8_1_egmor_def] >> qexistsl_tac [`s`, `inj x`] >> rw[] >> metis_tac[]
QED
