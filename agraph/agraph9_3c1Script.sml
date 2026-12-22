Theory agraph9_3c1

Ancestors agraph9_2 agraph9_1 agraph8_8 agraph8_7 agraph8_6 agraph8_4 algB_16 algB_15 algB_14 algB_9 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 9.3-c1: a homomorphism out of T(X) is the extension of its values on X *)
Theorem fagt_9_3_c1_aux_det:
  !SIG X D mD.
    wf_sig SIG /\ is_alg SIG D /\ is_hom SIG (term_alg SIG X) D mD /\
    (!s v. v IN X s ==> mD s (TVar s v) IN D.carrier s) ==>
    mD = b16_bar SIG X D (\s x. if x IN X s then mD s (TVar s x) else ARB)
Proof
  rpt strip_tac >> drule fagt_B_16 >> strip_tac >>
  qabbrev_tac `asg = \s x. if x IN X s then mD s (TVar s x) else ARB` >>
  `!s x. x IN X s ==> asg s x IN D.carrier s` by simp[Abbr`asg`] >>
  qpat_x_assum `!X A asg. _` (qspecl_then [`X`,`D`,`asg`] mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >> pop_assum irule >> simp[Abbr`asg`]
QED

(* aux for 9.3-c1: the extension of an assignment is a homomorphism agreeing on X *)
Theorem fagt_9_3_c1_aux_ext:
  !SIG X D asg.
    wf_sig SIG /\ is_alg SIG D /\ (!s x. x IN X s ==> asg s x IN D.carrier s) ==>
    is_hom SIG (term_alg SIG X) D (b16_bar SIG X D asg) /\
    !s x. x IN X s ==> b16_bar SIG X D asg s (TVar s x) = asg s x
Proof
  rpt gen_tac >> strip_tac >> drule fagt_B_16 >> strip_tac >>
  first_x_assum (qspecl_then [`X`,`D`,`asg`] mp_tac) >> simp[]
QED

(* aux for 9.3-c1: asg |-> asg-bar is injective on assignments that are ARB off X *)
Theorem fagt_9_3_c1_aux_inj:
  !SIG X D asg asg'.
    wf_sig SIG /\ is_alg SIG D /\
    (!s x. x IN X s ==> asg s x IN D.carrier s) /\ (!s x. x NOTIN X s ==> asg s x = ARB) /\
    (!s x. x IN X s ==> asg' s x IN D.carrier s) /\ (!s x. x NOTIN X s ==> asg' s x = ARB) /\
    b16_bar SIG X D asg = b16_bar SIG X D asg' ==> asg = asg'
Proof
  rpt strip_tac >> simp[FUN_EQ_THM] >> qx_genl_tac [`s0`,`v0`] >>
  Cases_on `v0 IN X s0` >> simp[] >>
  `b16_bar SIG X D asg s0 (TVar s0 v0) = asg s0 v0 /\
   b16_bar SIG X D asg' s0 (TVar s0 v0) = asg' s0 v0` by metis_tac[fagt_9_3_c1_aux_ext] >>
  metis_tac[]
QED

(* m_D : T_DSIG(X) -> D^G is any DSIG-homomorphism; X is sorted over the sorts of DSIG *)
(* Claim 9.3-c1 p182 l53 | deps: Def 8.4, Def 9.1, Def 9.2, Def B.16 | proof: own *)
Theorem fagt_9_3_c1:
  !(SIG : ('o, 's) alg_sig) (X : 's -> 'v set) (D : ('a, 'o, 's) alg).
    wf_sig SIG /\ is_alg SIG D /\ (!s. X s <> EMPTY ==> s IN SIG.sorts) ==>
    (* asg |-> asg-bar is a bijection from assignments X -> D to homomorphisms T(X) -> D *)
    BIJ (\asg. b16_bar SIG X D asg)
      {asg | (!s x. x IN X s ==> asg s x IN D.carrier s) /\
             (!s x. x NOTIN X s ==> asg s x = ARB)}
      {h | is_hom SIG (term_alg SIG X) D h} /\
    (* so m_D is determined by m_D restricted to X *)
    (!mD. is_hom SIG (term_alg SIG X) D mD ==>
       mD = b16_bar SIG X D (\s x. if x IN X s then mD s (TVar s x) else ARB))
Proof
  rpt gen_tac >> strip_tac >>
  `!mD s v. is_hom SIG (term_alg SIG X) D mD /\ v IN X s ==>
            mD s (TVar s v) IN D.carrier s` by
    (rpt strip_tac >> fs[fagt_B_8_def] >> first_x_assum irule >>
     rw[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >>
     first_x_assum irule >> rw[GSYM MEMBER_NOT_EMPTY] >> metis_tac[]) >>
  `!mD. is_hom SIG (term_alg SIG X) D mD ==>
        mD = b16_bar SIG X D (\s x. if x IN X s then mD s (TVar s x) else ARB)` by
    metis_tac[fagt_9_3_c1_aux_det] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >> rpt conj_tac >> rpt strip_tac
  >- metis_tac[fagt_9_3_c1_aux_ext]
  >- metis_tac[fagt_9_3_c1_aux_inj]
  >- metis_tac[fagt_9_3_c1_aux_ext]
  >> qexists_tac `\s v. if v IN X s then x s (TVar s v) else ARB` >> simp[] >>
     metis_tac[]
QED
