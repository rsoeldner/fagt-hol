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

(* aux for 11.17: the critical elements A* *)
Definition f1117_star_def:
  f1117_star (GSIG : ('o,'s) alg_sig) (A : ('a,'o,'s) alg) (A' : ('a,'o,'s) alg)
             (f : 's -> 'a -> 'a) =
    (\s. {a | a IN A.carrier s /\
              ((?s' op a'. op IN GSIG.ops ([s'],s) /\ a' IN A'.carrier s' /\
                           a' NOTIN IMAGE (f s') (A.carrier s') /\
                           f s a = A'.opfn op [a']) \/
               (?a'. a' IN A.carrier s /\ a <> a' /\ f s a = f s a'))})
End

(* aux for 11.17: the subalgebras of A with full data part that contain A* *)
Definition f1117_fam_def:
  f1117_fam GSIG DSIG A A' f =
    {X | f1117_closed (agsig_union GSIG DSIG) A X /\
         (!s. s IN DSIG.sorts ==> X s = A.carrier s) /\
         (!s. f1117_star GSIG A A' f s SUBSET X s)}
End

(* aux for 11.17: the carriers of the boundary B *)
Definition f1117_Bc_def:
  f1117_Bc GSIG DSIG A A' f =
    (\s. BIGINTER {X s | X IN f1117_fam GSIG DSIG A A' f})
End

(* aux for 11.17: the carriers of the context C *)
Definition f1117_Cc_def:
  f1117_Cc GSIG DSIG A A' f =
    (\s. (A'.carrier s DIFF IMAGE (f s) (A.carrier s)) UNION
         IMAGE (f s) (f1117_Bc GSIG DSIG A A' f s))
End

(* aux for 11.17: B is the least member of the family *)
Theorem fagt_11_17_aux_B:
  !GSIG DSIG A A' f.
    is_alg (agsig_union GSIG DSIG) A ==>
    f1117_closed (agsig_union GSIG DSIG) A (f1117_Bc GSIG DSIG A A' f) /\
    (!s. s IN DSIG.sorts ==> f1117_Bc GSIG DSIG A A' f s = A.carrier s) /\
    (!s x. x IN f1117_star GSIG A A' f s ==> x IN f1117_Bc GSIG DSIG A A' f s) /\
    (!s x. x IN f1117_Bc GSIG DSIG A A' f s ==> x IN A.carrier s) /\
    (!X s x. X IN f1117_fam GSIG DSIG A A' f /\
             x IN f1117_Bc GSIG DSIG A A' f s ==> x IN X s)
Proof
  rpt gen_tac >> strip_tac >>
  `A.carrier IN f1117_fam GSIG DSIG A A' f` by
    simp[f1117_fam_def, fagt_11_17_aux_top, f1117_star_def, SUBSET_DEF] >>
  `!X. X IN f1117_fam GSIG DSIG A A' f ==>
       f1117_closed (agsig_union GSIG DSIG) A X /\
       (!s. s IN DSIG.sorts ==> X s = A.carrier s) /\
       (!s x. x IN f1117_star GSIG A A' f s ==> x IN X s)` by
    simp[f1117_fam_def, SUBSET_DEF] >>
  `!s x. x IN f1117_Bc GSIG DSIG A A' f s <=>
         !X. X IN f1117_fam GSIG DSIG A A' f ==> x IN X s` by
    (simp[f1117_Bc_def, PULL_EXISTS]) >>
  rpt conj_tac
  >- (rewrite_tac[f1117_Bc_def] >> irule fagt_11_17_aux_inter >>
      `f1117_fam GSIG DSIG A A' f <> {}` by
        (strip_tac >> qpat_x_assum `A.carrier IN _` mp_tac >>
         asm_rewrite_tac[NOT_IN_EMPTY]) >>
      asm_rewrite_tac[] >> rpt strip_tac >> res_tac)
  >- (rpt strip_tac >> simp[EXTENSION] >> metis_tac[])
  >- metis_tac[] >- metis_tac[] >> metis_tac[]
QED

(* aux for 11.17: unary operations under a homomorphism *)
Theorem fagt_11_17_aux_un:
  !SIG A A' f op s' s x.
    is_hom SIG A A' f /\ op IN SIG.ops ([s'],s) /\ x IN A.carrier s' ==>
    f s (A.opfn op [x]) = A'.opfn op [f s' x] /\ A.opfn op [x] IN A.carrier s
Proof
  rpt gen_tac >> strip_tac >>
  `GENLIST (\i. f (EL i [s']) (EL i [x])) (LENGTH [s']) = [f s' x]` by
    simp[LIST_EQ_REWRITE] >>
  `!i. i < LENGTH [s'] ==> EL i [x] IN A.carrier (EL i [s'])` by simp[] >>
  `LENGTH [x] = LENGTH [s']` by simp[] >>
  conj_tac
  >- (qpat_x_assum `is_hom _ _ _ _` mp_tac >> rewrite_tac[fagt_B_8_def] >>
      strip_tac >> first_x_assum drule_all >> asm_rewrite_tac[])
  >- (`is_alg SIG A` by fs[fagt_B_8_def] >>
      pop_assum mp_tac >> rewrite_tac[fagt_B_7_def] >> strip_tac >>
      first_x_assum drule_all >> simp[])
QED

(* aux for 11.17: unary operations on a closed family *)
Theorem fagt_11_17_aux_cl1:
  !SIG A X op s' s x.
    f1117_closed SIG A X /\ op IN SIG.ops ([s'],s) /\ x IN X s' ==>
    A.opfn op [x] IN X s
Proof
  rpt gen_tac >> rewrite_tac[f1117_closed_def] >> strip_tac >>
  first_x_assum (qspecl_then [`[s']`,`s`,`op`,`[x]`] mp_tac) >> simp[]
QED

(* aux for 11.17: C is closed in A', and how B and C sit in the square *)
Theorem fagt_11_17_aux_C:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) A' f.
    is_attr_graph_sig GSIG DSIG /\ is_hom (agsig_union GSIG DSIG) A A' f ==>
    f1117_closed (agsig_union GSIG DSIG) A' (f1117_Cc GSIG DSIG A A' f) /\
    (!s. s IN DSIG.sorts ==> f1117_Cc GSIG DSIG A A' f s = A'.carrier s) /\
    (!s x. x IN f1117_Cc GSIG DSIG A A' f s ==> x IN A'.carrier s) /\
    (!s a a'. a IN A.carrier s /\ a' IN A.carrier s /\ a <> a' /\
              f s a = f s a' ==> a IN f1117_Bc GSIG DSIG A A' f s) /\
    (!s a. a IN A.carrier s /\ f s a IN f1117_Cc GSIG DSIG A A' f s ==>
           a IN f1117_Bc GSIG DSIG A A' f s) /\
    (!s x. x IN A'.carrier s ==>
           x IN f1117_Cc GSIG DSIG A A' f s \/ ?a. a IN A.carrier s /\ f s a = x) /\
    (!s x. x IN f1117_Bc GSIG DSIG A A' f s ==>
           f s x IN f1117_Cc GSIG DSIG A A' f s)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg (agsig_union GSIG DSIG) A /\ is_alg (agsig_union GSIG DSIG) A'` by
    fs[fagt_B_8_def] >>
  drule fagt_11_9_aux_hom >> strip_tac >>
  qspecl_then [`GSIG`,`DSIG`,`A`,`A'`,`f`] mp_tac fagt_11_17_aux_B >>
  impl_tac >- first_assum ACCEPT_TAC >>
  qabbrev_tac `Bc = f1117_Bc GSIG DSIG A A' f` >> strip_tac >>
  `!s x. x IN f1117_Cc GSIG DSIG A A' f s <=>
         x IN A'.carrier s /\ (!a. a IN A.carrier s ==> f s a <> x) \/
         ?b. b IN Bc s /\ f s b = x` by
    (simp[f1117_Cc_def] >> metis_tac[]) >>
  qabbrev_tac `Cc = f1117_Cc GSIG DSIG A A' f` >>
  `!s a a'. a IN A.carrier s /\ a' IN A.carrier s /\ a <> a' /\
            f s a = f s a' ==> a IN Bc s` by
    (rpt strip_tac >>
     qpat_x_assum `!s x. x IN f1117_star _ _ _ _ _ ==> _` irule >>
     simp[f1117_star_def] >> metis_tac[]) >>
  `!s x. x IN Cc s ==> x IN A'.carrier s` by metis_tac[] >>
  `!s. s IN DSIG.sorts ==> Cc s = A'.carrier s` by
    (rpt strip_tac >> simp[EXTENSION] >> metis_tac[]) >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (rewrite_tac[f1117_closed_def, SUBSET_DEF] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rpt gen_tac >> strip_tac >>
      `A'.opfn op args IN A'.carrier s` by
        (qpat_x_assum `is_alg _ A'` mp_tac >> rewrite_tac[fagt_B_7_def] >>
         strip_tac >> first_x_assum irule >> metis_tac[]) >>
      `op IN GSIG.ops (w,s) \/ op IN DSIG.ops (w,s)` by fs[fagt_11_2_def]
      >- (`LENGTH w = 1` by (fs[fagt_11_1_attr_def, fagt_11_1_def] >> metis_tac[]) >>
          `?s'. w = [s']` by (Cases_on `w` >> fs[]) >>
          `?c. args = [c]` by
            (Cases_on `args` >> fs[] >> Cases_on `t` >> fs[]) >>
          `c IN Cc s'` by
            (first_x_assum (qspec_then `0` mp_tac) >> asm_simp_tac (srw_ss()) []) >>
          `op IN (agsig_union GSIG DSIG).ops ([s'],s)` by metis_tac[] >>
          Cases_on `?a. a IN A.carrier s /\ f s a = A'.opfn op [c]`
          >- (pop_assum strip_assume_tac >>
              Cases_on `?a0. a0 IN A.carrier s' /\ f s' a0 = c`
              >- (`?b. b IN Bc s' /\ f s' b = c` by metis_tac[] >>
                  `A.opfn op [b] IN Bc s` by metis_tac[fagt_11_17_aux_cl1] >>
                  `f s (A.opfn op [b]) = A'.opfn op [f s' b]` by
                    metis_tac[fagt_11_17_aux_un] >>
                  metis_tac[]) >>
              `a IN Bc s` suffices_by metis_tac[] >>
              qpat_x_assum `!s x. x IN f1117_star _ _ _ _ _ ==> _` irule >>
              simp[f1117_star_def] >> disj1_tac >>
              qexistsl_tac [`s'`,`op`,`c`] >>
              `op IN GSIG.ops ([s'],s)` by metis_tac[] >>
              `c IN A'.carrier s'` by metis_tac[] >>
              asm_rewrite_tac[] >> metis_tac[]) >>
          metis_tac[]) >>
      `s IN DSIG.sorts` by
        (fs[fagt_11_1_attr_def, fagt_B_1_def] >> metis_tac[NOT_IN_EMPTY]) >>
      metis_tac[])
  >- metis_tac[] >- metis_tac[] >> metis_tac[]
QED

(* aux for 11.17: the hom-sets of AGSIG-Alg *)
Theorem fagt_11_17_aux_hom:
  !GSIG DSIG X Y h. h IN (AGSIG_Alg GSIG DSIG).hom X Y <=>
                    is_hom (agsig_union GSIG DSIG) X Y h
Proof
  simp[fagt_11_2_cat_def, fagt_B_9_def]
QED

(* aux for 11.17: the square (1) on one sort *)
Theorem fagt_11_17_aux_sqs:
  !(Bc : 'a set) A Cc A' (b : 'a -> 'a) g c f.
    b IN Sets.hom Bc A /\ g IN Sets.hom Bc Cc /\ c IN Sets.hom Cc A' /\
    f IN Sets.hom A A' /\
    (!x. x IN Bc ==> x IN A /\ b x = x /\ g x = f x /\ f x IN Cc) /\
    (!x. x IN Cc ==> c x = x) /\
    (!a a'. a IN A /\ a' IN A /\ a <> a' /\ f a = f a' ==> a IN Bc) /\
    (!a. a IN A /\ f a IN Cc ==> a IN Bc) /\
    (!x. x IN A' ==> x IN Cc \/ ?a. a IN A /\ f a = x) ==>
    is_pushout Sets (Bc,A,Cc,A') (b,g) (c,f)
Proof
  rpt strip_tac >> irule fagt_11_17_aux_sets >> asm_rewrite_tac[] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 11.17: the square (1) is a pushout with b in M *)
Theorem fagt_11_17_aux_sq:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) A' f.
    is_attr_graph_sig GSIG DSIG /\ f IN (AGSIG_Alg GSIG DSIG).hom A A' ==>
    ?B C b g c.
      (!s. B.carrier s = f1117_Bc GSIG DSIG A A' f s) /\
      (!s. C.carrier s = f1117_Cc GSIG DSIG A A' f s) /\
      b IN (AGSIG_Alg GSIG DSIG).hom B A /\ g IN (AGSIG_Alg GSIG DSIG).hom B C /\
      c IN (AGSIG_Alg GSIG DSIG).hom C A' /\
      (!s x. x IN B.carrier s ==> b s x = x /\ g s x = f s x) /\
      (!s x. x IN C.carrier s ==> c s x = x) /\
      (B,(b,A)) IN agsig_M GSIG DSIG /\
      is_pushout (AGSIG_Alg GSIG DSIG) (B,A,C,A') (b,g) (c,f)
Proof
  rpt gen_tac >> strip_tac >>
  `is_hom (agsig_union GSIG DSIG) A A' f` by fs[fagt_11_17_aux_hom] >>
  drule_all fagt_11_17_aux_C >> strip_tac >>
  `is_alg (agsig_union GSIG DSIG) A /\ is_alg (agsig_union GSIG DSIG) A'` by
    fs[fagt_B_8_def] >>
  qspecl_then [`GSIG`,`DSIG`,`A`,`A'`,`f`] mp_tac fagt_11_17_aux_B >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qabbrev_tac `Bc = f1117_Bc GSIG DSIG A A' f` >>
  qabbrev_tac `Cc = f1117_Cc GSIG DSIG A A' f` >>
  qspecl_then [`agsig_union GSIG DSIG`,`A`,`Bc`] mp_tac fagt_11_17_aux_sub >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`agsig_union GSIG DSIG`,`A'`,`Cc`] mp_tac fagt_11_17_aux_sub >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `B = f1117_sub (agsig_union GSIG DSIG) A Bc` >>
  qabbrev_tac `C = f1117_sub (agsig_union GSIG DSIG) A' Cc` >>
  qabbrev_tac `b = f1117_incl Bc` >>
  qabbrev_tac `c = f1117_incl Cc` >>
  `B.carrier = Bc /\ C.carrier = Cc` by simp[Abbr `B`, Abbr `C`, f1117_sub_def] >>
  `(!s x. x IN Bc s ==> b s x = x) /\ (!s x. x IN Cc s ==> c s x = x)` by
    simp[Abbr `b`, Abbr `c`, f1117_incl_def] >>
  `b IN (AGSIG_Alg GSIG DSIG).hom B A /\ c IN (AGSIG_Alg GSIG DSIG).hom C A'` by
    asm_rewrite_tac[fagt_11_17_aux_hom] >>
  qspecl_then [`GSIG`,`DSIG`,`B`,`A`,`A'`,`f`,`b`] mp_tac fagt_11_7_aux_3 >>
  impl_tac >- asm_rewrite_tac[] >>
  qabbrev_tac `phi = (AGSIG_Alg GSIG DSIG).comp B A A' f b` >> strip_tac >>
  `!s x. x IN Bc s ==> phi s x = f s x` by
    (rpt strip_tac >> `x IN B.carrier s` by asm_rewrite_tac[] >>
     res_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  qspecl_then [`agsig_union GSIG DSIG`,`B`,`C`,`A'`,`c`,`phi`] mp_tac fagt_11_17_aux_lift >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- (qpat_x_assum `phi IN _` mp_tac >> simp[fagt_11_17_aux_hom])
      >- (asm_rewrite_tac[] >> metis_tac[])
      >- (asm_rewrite_tac[] >> rpt strip_tac >> qexists_tac `f s x` >>
          `f s x IN Cc s` by res_tac >> res_tac >> asm_rewrite_tac[])) >>
  qabbrev_tac `g = f1117_lift B C c phi` >> strip_tac >>
  `!s x. x IN Bc s ==> g s x = f s x /\ g s x IN Cc s` by
    (rpt gen_tac >> strip_tac >>
     first_x_assum (qspecl_then [`s`,`x`] mp_tac) >>
     asm_rewrite_tac[] >> strip_tac >> metis_tac[]) >>
  `g IN (AGSIG_Alg GSIG DSIG).hom B C` by asm_rewrite_tac[fagt_11_17_aux_hom] >>
  `(B,(b,A)) IN agsig_M GSIG DSIG` by
    (asm_rewrite_tac[fagt_11_7_aux_2] >> conj_tac
     >- (rpt strip_tac >> simp[INJ_DEF] >> metis_tac[]) >>
     rpt strip_tac >> `Bc s = A.carrier s` by res_tac >>
     simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]) >>
  qexistsl_tac [`B`,`C`,`b`,`g`,`c`] >> asm_rewrite_tac[] >>
  conj_tac >- metis_tac[] >>
  qspecl_then [`GSIG`,`DSIG`,`B`,`A`,`C`,`A'`,`b`,`g`,`c`,`f`] mp_tac
    (cj 2 fagt_11_8) >>
  impl_tac
  >- (asm_rewrite_tac[] >>
      `(AGSIG_Alg GSIG DSIG).comp B A A' f b = (AGSIG_Alg GSIG DSIG).comp B C A' c g <=>
       !s a. a IN B.carrier s ==> f s (b s a) = c s (g s a)` by
        (rewrite_tac[fagt_11_2_cat_def] >> irule fagt_11_9_aux_comm >>
         asm_rewrite_tac[]) >>
      pop_assum SUBST1_TAC >> asm_rewrite_tac[] >> rpt strip_tac >>
      res_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  strip_tac >> first_x_assum irule >> gen_tac >>
  irule fagt_11_17_aux_sqs >>
  `b s IN Sets.hom (B.carrier s) (A.carrier s) /\
   g s IN Sets.hom (B.carrier s) (C.carrier s) /\
   c s IN Sets.hom (C.carrier s) (A'.carrier s) /\
   f s IN Sets.hom (A.carrier s) (A'.carrier s)` by metis_tac[fagt_11_10_aux_2] >>
  rpt (qpat_x_assum `_ IN Sets.hom _ _` mp_tac) >> asm_rewrite_tac[] >>
  rpt strip_tac >> asm_rewrite_tac[] >> rpt conj_tac >>
  rpt strip_tac >> res_tac >> asm_rewrite_tac[]
QED
