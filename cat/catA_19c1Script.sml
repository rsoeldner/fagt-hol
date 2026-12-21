Theory catA_19c1

Ancestors catA_1 graph2_3 graph2_2 pred_set pair relation

(* aux for A.19-c1: the transitive closure of Kern(f) and Kern(g) on A *)
Definition setpo_sim_def:
  setpo_sim A (f : 'a -> 'a) (g : 'a -> 'a) =
    TC (\x y. x IN A /\ y IN A /\ (f x = f y \/ g x = g y))
End

(* aux for A.19-c1: the chosen representative of the class [a] *)
Definition setpo_cls_def:
  setpo_cls A f g a = @a'. setpo_sim A f g a a'
End

(* aux for A.19-c1: D = A/~ + B\f(A) + C\g(A), tagged into 'a by i *)
Definition setpo_obj_def:
  setpo_obj (i : 'a + 'a + 'a -> 'a) A B C f g =
    IMAGE (\a. i (INL (setpo_cls A f g a))) A UNION
    IMAGE (\b. i (INR (INL b))) (B DIFF IMAGE f A) UNION
    IMAGE (\c. i (INR (INR c))) (C DIFF IMAGE g A)
End

(* aux for A.19-c1: f' : C -> D *)
Definition setpo_left_def:
  setpo_left (i : 'a + 'a + 'a -> 'a) A C f g c =
    if c IN C then
      if ?a. a IN A /\ g a = c
      then i (INL (setpo_cls A f g (@a. a IN A /\ g a = c)))
      else i (INR (INR c))
    else ARB
End

(* aux for A.19-c1: g' : B -> D *)
Definition setpo_right_def:
  setpo_right (i : 'a + 'a + 'a -> 'a) A B f g b =
    if b IN B then
      if ?a. a IN A /\ f a = b
      then i (INL (setpo_cls A f g (@a. a IN A /\ f a = b)))
      else i (INR (INL b))
    else ARB
End

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_sim_in:
  !x y. setpo_sim A f g x y ==> x IN A /\ y IN A
Proof
  simp[setpo_sim_def] >> ho_match_mp_tac relationTheory.TC_INDUCT >> rw[]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_sim_base:
  x IN A /\ y IN A /\ (f x = f y \/ g x = g y) ==> setpo_sim A f g x y
Proof
  rw[setpo_sim_def] >> irule relationTheory.TC_SUBSET >> simp[]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_sim_sym:
  !x y. setpo_sim A f g x y ==> setpo_sim A f g y x
Proof
  simp[setpo_sim_def] >> ho_match_mp_tac relationTheory.TC_INDUCT >> rw[]
  >- (irule relationTheory.TC_SUBSET >> simp[])
  >- (irule relationTheory.TC_SUBSET >> simp[])
  >> metis_tac[relationTheory.TC_RULES]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_sim_trans:
  setpo_sim A f g x y /\ setpo_sim A f g y z ==> setpo_sim A f g x z
Proof
  metis_tac[setpo_sim_def, relationTheory.TC_RULES]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_cls:
  a IN A ==> setpo_sim A f g a (setpo_cls A f g a)
Proof
  rw[setpo_cls_def] >> SELECT_ELIM_TAC >> metis_tac[fagt_A_19_c1_aux_sim_base]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_cls_eq:
  a IN A /\ b IN A ==>
  (setpo_cls A f g a = setpo_cls A f g b <=> setpo_sim A f g a b)
Proof
  rw[EQ_IMP_THM]
  >- metis_tac[fagt_A_19_c1_aux_cls, fagt_A_19_c1_aux_sim_sym, fagt_A_19_c1_aux_sim_trans]
  >> rw[setpo_cls_def] >> AP_TERM_TAC >> rw[FUN_EQ_THM] >>
  metis_tac[fagt_A_19_c1_aux_sim_sym, fagt_A_19_c1_aux_sim_trans]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_link:
  a IN A ==> EQC (po_rel A f g) (INL (f a)) (INR (g a))
Proof
  rw[] >> irule relationTheory.EQC_R >> rw[po_rel_def] >> metis_tac[]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_sim_eqc:
  !x y. setpo_sim A f g x y ==> EQC (po_rel A f g) (INL (f x)) (INL (f y))
Proof
  simp[setpo_sim_def] >> ho_match_mp_tac relationTheory.TC_INDUCT >> rw[]
  >- simp[relationTheory.EQC_REFL]
  >- metis_tac[fagt_A_19_c1_aux_link, relationTheory.EQC_SYM, relationTheory.EQC_TRANS]
  >> metis_tac[relationTheory.EQC_TRANS]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_right:
  (!x. x IN A ==> f x IN B) /\ b IN B ==>
  (?a. a IN A /\ f a = b /\
       setpo_right i A B f g b = i (INL (setpo_cls A f g a))) \/
  ((!a. a IN A ==> f a <> b) /\ setpo_right i A B f g b = i (INR (INL b)))
Proof
  rw[setpo_right_def] >> metis_tac[]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_left:
  (!x. x IN A ==> g x IN C) /\ c IN C ==>
  (?a. a IN A /\ g a = c /\
       setpo_left i A C f g c = i (INL (setpo_cls A f g a))) \/
  ((!a. a IN A ==> g a <> c) /\ setpo_left i A C f g c = i (INR (INR c)))
Proof
  rw[setpo_left_def] >> metis_tac[]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_right_f:
  (!x. x IN A ==> f x IN B) /\ a IN A ==>
  setpo_right i A B f g (f a) = i (INL (setpo_cls A f g a))
Proof
  rw[setpo_right_def] >- (SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
    rw[] >> AP_TERM_TAC >> AP_TERM_TAC >>
    metis_tac[fagt_A_19_c1_aux_cls_eq, fagt_A_19_c1_aux_sim_base]) >>
  metis_tac[]
QED

(* aux for A.19-c1 *)
Theorem fagt_A_19_c1_aux_left_g:
  (!x. x IN A ==> g x IN C) /\ a IN A ==>
  setpo_left i A C f g (g a) = i (INL (setpo_cls A f g a))
Proof
  rw[setpo_left_def] >- (SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
    rw[] >> AP_TERM_TAC >> AP_TERM_TAC >>
    metis_tac[fagt_A_19_c1_aux_cls_eq, fagt_A_19_c1_aux_sim_base]) >>
  metis_tac[]
QED

(* aux for A.19-c1: every element of B + C has one of the three shapes *)
Theorem fagt_A_19_c1_aux_shape:
  (!x. x IN A ==> f x IN B) /\ (!x. x IN A ==> g x IN C) /\ po_ok B C u ==>
  (?a. a IN A /\ EQC (po_rel A f g) u (INL (f a)) /\
       po_val (setpo_left i A C f g) (setpo_right i A B f g) u =
       i (INL (setpo_cls A f g a))) \/
  (?b. u = INL b /\ b IN B /\ (!a. a IN A ==> f a <> b) /\
       po_val (setpo_left i A C f g) (setpo_right i A B f g) u = i (INR (INL b))) \/
  (?c. u = INR c /\ c IN C /\ (!a. a IN A ==> g a <> c) /\
       po_val (setpo_left i A C f g) (setpo_right i A B f g) u = i (INR (INR c)))
Proof
  Cases_on `u` >> rw[po_ok_def, po_val_def]
  >- (drule_all fagt_A_19_c1_aux_right >> rw[] >> metis_tac[relationTheory.EQC_REFL])
  >> qpat_x_assum `!x. x IN A ==> f x IN B` kall_tac >>
  drule_all fagt_A_19_c1_aux_left >> rw[] >>
  metis_tac[fagt_A_19_c1_aux_link, relationTheory.EQC_SYM]
QED

(* aux for A.19-c1: equal images in D come from related elements *)
Theorem fagt_A_19_c1_aux_fwd:
  (!x y. i x = i y ==> x = y) /\
  (!x. x IN A ==> f x IN B) /\ (!x. x IN A ==> g x IN C) /\
  po_ok B C u /\ po_ok B C v /\
  po_val (setpo_left i A C f g) (setpo_right i A B f g) u =
  po_val (setpo_left i A C f g) (setpo_right i A B f g) v ==>
  EQC (po_rel A f g) u v
Proof
  strip_tac >>
  qspecl_then [`v`,`i`,`g`,`f`,`C`,`B`,`A`] mp_tac
    (GEN_ALL fagt_A_19_c1_aux_shape) >>
  qspecl_then [`u`,`i`,`g`,`f`,`C`,`B`,`A`] mp_tac
    (GEN_ALL fagt_A_19_c1_aux_shape) >>
  ASM_REWRITE_TAC [] >> rpt strip_tac >> rfs[] >>
  res_tac >> fs[] >> rw[relationTheory.EQC_REFL] >>
  `a' IN A /\ a IN A` by simp[] >>
  `setpo_sim A f g a a'` by metis_tac[fagt_A_19_c1_aux_cls_eq] >>
  metis_tac[fagt_A_19_c1_aux_sim_eqc, relationTheory.EQC_SYM,
            relationTheory.EQC_TRANS]
QED

(* aux for A.19-c1: the stated D, f', g' satisfy the quotient description of Fact 2.17 *)
Theorem fagt_A_19_c1_aux_spo:
  (!x y. i x = i y ==> x = y) /\
  (!x. x IN A ==> f x IN B) /\ (!x. x IN A ==> g x IN C) ==>
  spo A B C f g (setpo_obj i A B C f g) (setpo_left i A C f g)
      (setpo_right i A B f g)
Proof
  strip_tac >> rw[spo_def]
  >- (drule_all fagt_A_19_c1_aux_left >> rw[setpo_obj_def] >> metis_tac[])
  >- (drule_all fagt_A_19_c1_aux_right >> rw[setpo_obj_def] >> metis_tac[])
  >- rw[setpo_left_def]
  >- rw[setpo_right_def]
  >- (fs[setpo_obj_def]
      >- (disj1_tac >> qexists_tac `f a` >> simp[fagt_A_19_c1_aux_right_f])
      >- (disj1_tac >> qexists_tac `b` >> rw[setpo_right_def] >> metis_tac[])
      >> disj2_tac >> qexists_tac `c` >> rw[setpo_left_def] >> metis_tac[])
  >> eq_tac
  >- metis_tac[fagt_A_19_c1_aux_fwd]
  >> metis_tac[spo_aux_1, fagt_A_19_c1_aux_right_f, fagt_A_19_c1_aux_left_g]
QED

(* aux for A.19-c1: a tagging of three copies of 'a into 'a *)
Theorem fagt_A_19_c1_aux_tag:
  INFINITE univ(:'a) ==> ?i : 'a + 'a + 'a -> 'a. !x y. i x = i y ==> x = y
Proof
  strip_tac >> drule fagt_2_17_aux_sum >> strip_tac >>
  qexists_tac `\u. case u of INL a => i (INL a) | INR v => i (INR (i v))` >>
  Cases >> Cases >> simp[] >>
  metis_tac[sumTheory.INR_neq_INL, sumTheory.INR_11, sumTheory.INL_11]
QED

(* representation of D: classes as CHOICE representatives, the three parts tagged into 'a by an injection i *)
(* Claim A.19-c1 p335 l8 | deps: Def A.17, Fact 2.17, Def 2.16 | proof: own *)
Theorem fagt_A_19_c1:
  !(i : 'a + 'a + 'a -> 'a) A B C f g.
    (!x y. i x = i y ==> x = y) /\
    f IN Sets.hom A B /\ g IN Sets.hom A C ==>
    (!x y. setpo_sim A f g x y <=>
           TC (\a1 a2. a1 IN A /\ a2 IN A /\ (f a1 = f a2 \/ g a1 = g a2)) x y) /\
    (!x. x IN A ==> setpo_sim A f g x x) /\
    (!x y. setpo_sim A f g x y ==> setpo_sim A f g y x) /\
    (!x y z. setpo_sim A f g x y /\ setpo_sim A f g y z ==> setpo_sim A f g x z) /\
    is_pushout Sets (A,B,C,setpo_obj i A B C f g) (f,g)
      (setpo_left i A C f g, setpo_right i A B f g)
Proof
  rpt gen_tac >> strip_tac >>
  `(!x. x IN A ==> f x IN B) /\ (!x. x IN A ==> g x IN C)` by fs[Sets_def] >>
  rpt conj_tac
  >- simp[setpo_sim_def]
  >- metis_tac[fagt_A_19_c1_aux_sim_base]
  >- metis_tac[fagt_A_19_c1_aux_sim_sym]
  >- metis_tac[fagt_A_19_c1_aux_sim_trans]
  >> irule spo_sets_pushout >> simp[] >>
  irule fagt_A_19_c1_aux_spo >> simp[]
QED

(* aux for A.19-c1: a suitable tagging exists for infinite 'a *)
Theorem fagt_A_19_c1_aux_exists:
  INFINITE univ(:'a) ==>
  ?i : 'a + 'a + 'a -> 'a.
    (!x y. i x = i y ==> x = y) /\
    !A B C f g. f IN Sets.hom A B /\ g IN Sets.hom A C ==>
      is_pushout Sets (A,B,C,setpo_obj i A B C f g) (f,g)
        (setpo_left i A C f g, setpo_right i A B f g)
Proof
  strip_tac >> drule fagt_A_19_c1_aux_tag >> strip_tac >>
  qexists_tac `i` >> metis_tac[fagt_A_19_c1]
QED
