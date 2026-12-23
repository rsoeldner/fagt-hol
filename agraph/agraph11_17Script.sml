Theory agraph11_17

Ancestors agraph11_11 agraph11_10 agraph11_9 agraph11_8 agraph11_7 agraph11_5 hlr6_1
  graph2_3b graph2_3 graph2_2b graph2_2 catA_3 catA_1 algB_11_2 algB_11_1 algB_9 algB_8 algB_7 algB_1
  pred_set list

(* aux for 11.17: X is a family of subcarriers of A closed under all operations of SIG *)
Definition f1117_closed_def:
  f1117_closed SIG A X <=>
    (!s. X s SUBSET A.carrier s) /\
    (!w s op args.
       op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN X (EL i w)) ==>
       A.opfn op args IN X s)
End

(* aux for 11.17: the intersection of a nonempty family of closed subcarriers is closed *)
Theorem fagt_11_17_aux_inter:
  !SIG A Fs. Fs <> {} /\ (!X. X IN Fs ==> f1117_closed SIG A X) ==>
    f1117_closed SIG A (\s. BIGINTER {X s | X IN Fs})
Proof
  rw[f1117_closed_def, SUBSET_DEF, PULL_EXISTS] >-
   (`?X. X IN Fs` by metis_tac[MEMBER_NOT_EMPTY] >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 11.17: A itself is closed when A is a SIG-algebra *)
Theorem fagt_11_17_aux_top:
  !SIG A. is_alg SIG A ==> f1117_closed SIG A A.carrier
Proof
  rw[f1117_closed_def, fagt_B_7_def] >> metis_tac[]
QED

(* aux for 11.17: the subalgebra of A on a closed family of subcarriers *)
Definition f1117_sub_def:
  f1117_sub (SIG : ('o,'s) alg_sig) (A : ('a,'o,'s) alg) X =
    <| carrier := X;
       opfn := (\op args.
         if ?w s. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
                  (!i. i < LENGTH w ==> EL i args IN X (EL i w))
         then A.opfn op args else ARB) |>
End

(* aux for 11.17: the inclusion of a family of subcarriers *)
Definition f1117_incl_def:
  f1117_incl X = (\s x. if x IN X s then x else ARB)
End

(* aux for 11.17: phi factored through the injective m *)
Definition f1117_lift_def:
  f1117_lift (P : ('b,'o,'s) alg) (D : ('a,'o,'s) alg) (m : 's -> 'a -> 'c) (phi : 's -> 'b -> 'c) =
    (\s x. if x IN P.carrier s
           then @d. d IN D.carrier s /\ m s d = phi s x else ARB)
End

(* aux for 11.17: the subalgebra is an algebra and its inclusion a homomorphism *)
Theorem fagt_11_17_aux_sub:
  !SIG A X. is_alg SIG A /\ f1117_closed SIG A X ==>
    is_alg SIG (f1117_sub SIG A X) /\
    is_hom SIG (f1117_sub SIG A X) A (f1117_incl X)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG (f1117_sub SIG A X)` by
    (fs[fagt_B_7_def, f1117_closed_def, f1117_sub_def, SUBSET_DEF] >>
     rpt strip_tac >> TRY (metis_tac[]) >>
     simp[EXTENSION] >> metis_tac[NOT_IN_EMPTY]) >>
  asm_rewrite_tac[fagt_B_8_def] >>
  fs[f1117_closed_def, f1117_sub_def, f1117_incl_def, SUBSET_DEF] >>
  rpt strip_tac >>
  `GENLIST (\i. if EL i args IN X (EL i w) then EL i args else ARB) (LENGTH w) = args` by
    simp[LIST_EQ_REWRITE] >>
  `A.opfn op args IN X s` by metis_tac[] >>
  simp[] >> metis_tac[]
QED

(* aux for 11.17: a homomorphism whose image lies in that of an injective one factors *)
Theorem fagt_11_17_aux_lift:
  !SIG P D Q m phi.
    is_hom SIG D Q m /\ is_hom SIG P Q phi /\
    (!s d d'. d IN D.carrier s /\ d' IN D.carrier s /\ m s d = m s d' ==> d = d') /\
    (!s x. x IN P.carrier s ==> ?d. d IN D.carrier s /\ m s d = phi s x) ==>
    is_hom SIG P D (f1117_lift P D m phi) /\
    (!s x. x IN P.carrier s ==>
           f1117_lift P D m phi s x IN D.carrier s /\
           m s (f1117_lift P D m phi s x) = phi s x) /\
    (!s x. x NOTIN P.carrier s ==> f1117_lift P D m phi s x = ARB)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `k = f1117_lift P D m phi` >>
  `!s x. x IN P.carrier s ==> k s x IN D.carrier s /\ m s (k s x) = phi s x` by
    (rpt gen_tac >> strip_tac >> simp[Abbr `k`, f1117_lift_def] >>
     SELECT_ELIM_TAC >> metis_tac[]) >>
  `!s x. x NOTIN P.carrier s ==> k s x = ARB` by
    simp[Abbr `k`, f1117_lift_def] >>
  asm_rewrite_tac[] >>
  `is_alg SIG P /\ is_alg SIG D` by fs[fagt_B_8_def] >>
  asm_rewrite_tac[fagt_B_8_def] >> rpt strip_tac
  >- metis_tac[] >>
  qabbrev_tac `ds = GENLIST (\i. k (EL i w) (EL i args)) (LENGTH w)` >>
  `LENGTH ds = LENGTH w /\
   !i. i < LENGTH w ==> EL i ds IN D.carrier (EL i w) /\
                        m (EL i w) (EL i ds) = phi (EL i w) (EL i args)` by
    simp[Abbr `ds`] >>
  `P.opfn op args IN P.carrier s /\ D.opfn op ds IN D.carrier s` by
    (fs[fagt_B_7_def] >> metis_tac[]) >>
  first_x_assum irule >> simp[] >>
  `m s (D.opfn op ds) =
   Q.opfn op (GENLIST (\i. m (EL i w) (EL i ds)) (LENGTH w))` by
    (qpat_x_assum `is_hom SIG D Q m` mp_tac >>
     rewrite_tac[fagt_B_8_def] >> strip_tac >> first_x_assum irule >> simp[]) >>
  `phi s (P.opfn op args) =
   Q.opfn op (GENLIST (\i. phi (EL i w) (EL i args)) (LENGTH w))` by
    (qpat_x_assum `is_hom SIG P Q phi` mp_tac >>
     rewrite_tac[fagt_B_8_def] >> strip_tac >> first_x_assum irule >> simp[]) >>
  `GENLIST (\i. m (EL i w) (EL i ds)) (LENGTH w) =
   GENLIST (\i. phi (EL i w) (EL i args)) (LENGTH w)` by
    simp[GENLIST_FUN_EQ] >>
  qexists_tac `s` >> simp[]
QED

(* aux for 11.17: the image of a homomorphism is closed *)
Theorem fagt_11_17_aux_img:
  !SIG D A m. is_hom SIG D A m ==>
    f1117_closed SIG A (\s. IMAGE (m s) (D.carrier s))
Proof
  rw[f1117_closed_def, SUBSET_DEF] >- (fs[fagt_B_8_def] >> metis_tac[]) >>
  qabbrev_tac `ds = GENLIST (\i. @d. d IN D.carrier (EL i w) /\
                                    m (EL i w) d = EL i args) (LENGTH w)` >>
  `LENGTH ds = LENGTH w /\
   !i. i < LENGTH w ==> EL i ds IN D.carrier (EL i w) /\
                        m (EL i w) (EL i ds) = EL i args` by
    (simp[Abbr `ds`] >> rpt strip_tac >> res_tac >> SELECT_ELIM_TAC >>
     metis_tac[]) >>
  qexists_tac `D.opfn op ds` >>
  `GENLIST (\i. m (EL i w) (EL i ds)) (LENGTH w) = args` by
    simp[LIST_EQ_REWRITE] >>
  `m s (D.opfn op ds) =
   A.opfn op (GENLIST (\i. m (EL i w) (EL i ds)) (LENGTH w))` by
    (qpat_x_assum `is_hom SIG D A m` mp_tac >>
     rewrite_tac[fagt_B_8_def] >> strip_tac >> first_x_assum irule >> simp[]) >>
  `D.opfn op ds IN D.carrier s` by (fs[fagt_B_8_def, fagt_B_7_def] >> metis_tac[]) >>
  fs[]
QED

(* aux for 11.17: the hom-sets of Sets *)
Theorem fagt_11_17_aux_shom:
  !(f : 'a -> 'a) A B. f IN Sets.hom A B <=>
    (!x. x IN A ==> f x IN B) /\ (!x. x NOTIN A ==> f x = ARB)
Proof
  simp[Sets_def]
QED

(* aux for 11.17: a criterion for pushouts in Sets *)
Theorem fagt_11_17_aux_sets:
  !(P : 'a set) D C E (m : 'a -> 'a) g n v.
    m IN Sets.hom P D /\ g IN Sets.hom P C /\ n IN Sets.hom C E /\
    v IN Sets.hom D E /\
    (!p. p IN P ==> v (m p) = n (g p)) /\
    (!c c'. c IN C /\ c' IN C /\ n c = n c' ==> c = c') /\
    (!p p'. p IN P /\ p' IN P /\ m p = m p' ==> p = p') /\
    (!e. e IN E ==> (?c. c IN C /\ n c = e) \/ (?d. d IN D /\ v d = e)) /\
    (!d c. d IN D /\ c IN C /\ v d = n c ==> ?p. p IN P /\ m p = d /\ g p = c) /\
    (!d d'. d IN D /\ d' IN D /\ d <> d' /\ v d = v d' ==> ?p. p IN P /\ m p = d) ==>
    is_pushout Sets (P,D,C,E) (m,g) (n,v)
Proof
  rpt strip_tac >>
  qpat_assum `m IN _` (strip_assume_tac o REWRITE_RULE [fagt_11_17_aux_shom]) >>
  qpat_assum `g IN _` (strip_assume_tac o REWRITE_RULE [fagt_11_17_aux_shom]) >>
  qpat_assum `n IN _` (strip_assume_tac o REWRITE_RULE [fagt_11_17_aux_shom]) >>
  qpat_assum `v IN _` (strip_assume_tac o REWRITE_RULE [fagt_11_17_aux_shom]) >>
  `is_pullback Sets (P,D,C,E) (n,v) (m,g) <=>
   !b c. b IN D /\ c IN C /\ v b = n c ==> ?!a. a IN P /\ m a = b /\ g a = c` by
    (irule pb_sets_sq >> simp[]) >>
  qspecl_then [`P`,`D`,`C`,`E`,`n`,`v`,`m`,`g`] mp_tac (cj 1 fagt_2_25_c2) >>
  impl_tac >- (
    rpt conj_tac
    >- (asm_rewrite_tac[] >> simp[EXISTS_UNIQUE_THM] >> metis_tac[])
    >- (simp[INJ_DEF] >> metis_tac[])
    >- (simp[INJ_DEF] >> metis_tac[])
    >- (simp[EXTENSION] >> metis_tac[]) >>
    simp[] >> metis_tac[]) >>
  simp[]
QED

(* aux for 11.17: elements identified by a pushout of an injection lie in its image *)
Theorem fagt_11_17_aux_ident:
  !(D : 'a set) A E A' (m : 'a -> 'a) v n f a1 a2.
    (?p q : 'a. p <> q) /\ is_pushout Sets (D,A,E,A') (m,v) (n,f) /\
    a1 IN A /\ a2 IN A /\ a1 <> a2 /\ f a1 = f a2 ==>
    ?d. d IN D /\ m d = a1
Proof
  rpt strip_tac >> spose_not_then assume_tac >>
  qpat_x_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_assum `m IN _` (strip_assume_tac o REWRITE_RULE [fagt_11_17_aux_shom]) >>
  qpat_assum `v IN _` (strip_assume_tac o REWRITE_RULE [fagt_11_17_aux_shom]) >>
  first_x_assum (qspecl_then [`UNIV`,
     `\z. if z IN A then (if z = a1 then q else p) else ARB`,
     `\z. if z IN E then p else ARB`] mp_tac) >>
  impl_tac >- (simp[Sets_def, FUN_EQ_THM] >> metis_tac[]) >>
  simp[EXISTS_UNIQUE_THM] >> disj1_tac >> rpt strip_tac >>
  qpat_x_assum `Sets.comp A A' _ x f = _` mp_tac >>
  simp[Sets_def, FUN_EQ_THM] >>
  Cases_on `x (f a2) = q` >| [qexists_tac `a2`, qexists_tac `a1`] >> gvs[]
QED
