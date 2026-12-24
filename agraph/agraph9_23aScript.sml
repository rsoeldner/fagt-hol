Theory agraph9_23a

Ancestors agraph9_22c1 agraph8_4 agraph8_1 agraph8_11c4 agraph8_11c1 agraph9_17u1 algB_16 algB_15 algB_14 algB_8 algB_7 algB_1 pred_set list

(* aux for 9.23: the homomorphism D -> A out of a copy D of T(X) that extends asg *)
Definition f923_pull_def:
  f923_pull SIG (X : 's -> 'x set) iX (D : ('d,'o,'s) alg) (A : ('a,'o,'s) alg) asg =
    \s x. if x IN D.carrier s
          then b16_bar SIG (c922_rv SIG X) A asg s (alg_inv (term_alg SIG X) D iX s x)
          else ARB
End

(* aux for 9.23: f923_pull is a homomorphism *)
Theorem fagt_9_23_aux_pull_hom:
  !SIG (X : 's -> 'x set) iX (D : ('d,'o,'s) alg) (A : ('a,'o,'s) alg) asg.
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) D iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (D.carrier s)) /\
    is_alg SIG A /\ (!s x. s IN SIG.sorts /\ x IN X s ==> asg s x IN A.carrier s) ==>
    is_hom SIG D A (f923_pull SIG X iX D A asg)
Proof
  rpt strip_tac >>
  `is_hom SIG D (term_alg SIG X) (alg_inv (term_alg SIG X) D iX)` by metis_tac[fagt_8_11_c4] >>
  `is_hom SIG (term_alg SIG X) A (b16_bar SIG (c922_rv SIG X) A asg)` by
    (`is_hom SIG (term_alg SIG (c922_rv SIG X)) A (b16_bar SIG (c922_rv SIG X) A asg)`
       suffices_by simp[fagt_9_22_c1_aux_rvt] >>
     irule fagt_B_16_aux_hom >> rw[c922_rv_def]) >>
  drule_all fagt_8_11_c1_aux_hom >> simp[f923_pull_def]
QED

(* aux for 9.23: f923_pull extends asg *)
Theorem fagt_9_23_aux_pull_var:
  !SIG (X : 's -> 'x set) iX (D : ('d,'o,'s) alg) (A : ('a,'o,'s) alg) asg s x.
    is_hom SIG (term_alg SIG X) D iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (D.carrier s)) /\
    s IN SIG.sorts /\ x IN X s ==>
    f923_pull SIG X iX D A asg s (iX s (TVar s x)) = asg s x
Proof
  rpt strip_tac >>
  `TVar s x IN (term_alg SIG X).carrier s` by
    simp[fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def] >>
  `iX s (TVar s x) IN D.carrier s` by fs[fagt_B_8_def] >>
  drule_then strip_assume_tac fagt_8_11_c4_aux_inv >>
  simp[f923_pull_def, b16_bar_def, fagt_B_13_def, wf_term_def, term_sort_def,
       c922_rv_def, fagt_B_14_def]
QED

(* aux for 9.23: a homomorphism out of the copy D of T(X) is determined by its values on variables *)
Theorem fagt_9_23_aux_pull_uniq:
  !SIG (X : 's -> 'x set) iX (D : ('d,'o,'s) alg) (A : ('a,'o,'s) alg) asg h.
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) D iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (D.carrier s)) /\
    is_hom SIG D A h /\
    (!s x. s IN SIG.sorts /\ x IN X s ==> h s (iX s (TVar s x)) = asg s x) ==>
    h = f923_pull SIG X iX D A asg
Proof
  rpt strip_tac >>
  qabbrev_tac `g = \s t. if t IN (term_alg SIG X).carrier s then h s (iX s t) else ARB` >>
  `is_hom SIG (term_alg SIG X) A g` by
    (simp[Abbr`g`] >> irule fagt_8_11_c1_aux_hom >> metis_tac[]) >>
  `g = b16_bar SIG (c922_rv SIG X) A asg` by
    (irule fagt_B_16_aux_uniq >> simp[fagt_9_22_c1_aux_rvt] >>
     rw[Abbr`g`, c922_rv_def] >> gvs[] >>
     fs[fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def]) >>
  drule_then strip_assume_tac fagt_8_11_c4_aux_inv >>
  simp[FUN_EQ_THM, f923_pull_def] >> rpt gen_tac >> rw[]
  >- (qpat_x_assum `g = _` (SUBST1_TAC o SYM) >> BETA_TAC >> metis_tac[])
  >> fs[fagt_B_8_def]
QED

(* aux for 9.23: the sort in Sd of a data node *)
Definition f923_srt_def:
  f923_srt Sd (D : ('a,'o,'s) alg) d = @s. s IN Sd /\ d IN D.carrier s
End

(* aux for 9.23: the sort of a data node is the one carrier holding it *)
Theorem fagt_9_23_aux_srt_eq:
  !Sd (D : ('a,'o,'s) alg) s d.
    s IN Sd /\ d IN D.carrier s /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D.carrier s1) (D.carrier s2)) ==>
    f923_srt Sd D d = s
Proof
  rw[f923_srt_def] >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  rw[] >> CCONTR_TAC >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 9.23: a data node lies in the carrier of its sort *)
Theorem fagt_9_23_aux_srt_in:
  !Sd (D : ('a,'o,'s) alg) d.
    d IN BIGUNION (IMAGE D.carrier Sd) ==>
    f923_srt Sd D d IN Sd /\ d IN D.carrier (f923_srt Sd D d)
Proof
  rw[f923_srt_def] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for 9.23: an E-graph morphism whose data-node map is replaced by a homomorphism, sortwise *)
Definition f923_lift_def:
  f923_lift Sd G (D : ('a,'o,'s) alg) f eD =
    ((f with fVD := \v. if v IN G.VD then eD (f923_srt Sd D v) v else ARB), eD)
End

(* aux for 9.23: when the lifted map is a morphism of attributed graphs *)
Theorem fagt_9_23_aux_lift:
  !SIG Sd G D G' D' f eD.
    is_attr_graph SIG Sd G D /\ is_attr_graph SIG Sd G' D' /\ is_hom SIG D D' eD /\
    (!v. v IN G.VG ==> f.fVG v IN G'.VG) /\ (!e. e IN G.EG ==> f.fEG e IN G'.EG) /\
    (!e. e IN G.ENA ==> f.fENA e IN G'.ENA) /\ (!e. e IN G.EEA ==> f.fEEA e IN G'.EEA) /\
    (!v. v NOTIN G.VG ==> f.fVG v = ARB) /\ (!e. e NOTIN G.EG ==> f.fEG e = ARB) /\
    (!e. e NOTIN G.ENA ==> f.fENA e = ARB) /\ (!e. e NOTIN G.EEA ==> f.fEEA e = ARB) /\
    (!e. e IN G.EG ==> f.fVG (G.sourceG e) = G'.sourceG (f.fEG e)) /\
    (!e. e IN G.EG ==> f.fVG (G.targetG e) = G'.targetG (f.fEG e)) /\
    (!e. e IN G.ENA ==> f.fVG (G.sourceNA e) = G'.sourceNA (f.fENA e)) /\
    (!e. e IN G.EEA ==> f.fEG (G.sourceEA e) = G'.sourceEA (f.fEEA e)) /\
    (!a s. a IN G.ENA /\ s IN Sd /\ G.targetNA a IN D.carrier s ==>
           eD s (G.targetNA a) = G'.targetNA (f.fENA a)) /\
    (!a s. a IN G.EEA /\ s IN Sd /\ G.targetEA a IN D.carrier s ==>
           eD s (G.targetEA a) = G'.targetEA (f.fEEA a)) ==>
    is_attr_gmor SIG Sd G D G' D' (FST (f923_lift Sd G D f eD)) (SND (f923_lift Sd G D f eD))
Proof
  rpt gen_tac >> strip_tac >>
  `!v. v IN G.VD ==> f923_srt Sd D v IN Sd /\ v IN D.carrier (f923_srt Sd D v)` by
    (fs[fagt_8_4_def] >> rpt gen_tac >> strip_tac >> irule fagt_9_23_aux_srt_in >>
     simp[PULL_EXISTS] >> metis_tac[]) >>
  `!s v. s IN Sd /\ v IN D.carrier s ==> f923_srt Sd D v = s /\ v IN G.VD` by
    (rpt gen_tac >> strip_tac >> fs[fagt_8_4_def] >> conj_tac
     >- (irule fagt_9_23_aux_srt_eq >> metis_tac[])
     >> simp[PULL_EXISTS] >> metis_tac[]) >>
  `!s v. s IN Sd /\ v IN D'.carrier s ==> v IN G'.VD` by
    (fs[fagt_8_4_def] >> simp[PULL_EXISTS] >> metis_tac[]) >>
  `wf_egraph G` by fs[fagt_8_4_def] >>
  `!s x. x IN D.carrier s ==> eD s x IN D'.carrier s` by fs[fagt_B_8_def] >>
  fs[fagt_8_1_def] >>
  simp[fagt_8_4_mor_def, f923_lift_def, fagt_8_1_egmor_def] >>
  rpt strip_tac >> rw[] >> metis_tac[]
QED
