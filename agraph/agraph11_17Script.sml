Theory agraph11_17

Ancestors agraph11_11 agraph11_10 agraph11_3 agraph11_3c0 agraph8_8 agraph8_14 hlr6_5c1 hlr6_4 hlr4_13 hlr4_4 agraph11_9 agraph11_8 agraph11_7 agraph11_5 hlr6_1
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
           f s x IN f1117_Cc GSIG DSIG A A' f s) /\
    (!s x. x IN f1117_Cc GSIG DSIG A A' f s ==>
           (!a. a IN A.carrier s ==> f s a <> x) \/
           ?b. b IN f1117_Bc GSIG DSIG A A' f s /\ f s b = x)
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
  >- metis_tac[] >- metis_tac[] >- metis_tac[] >> metis_tac[]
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

(* aux for 11.17: what a pushout of Sets along an injection gives *)
Theorem fagt_11_17_aux_pb:
  !(D : 'a set) A E A' (m : 'a -> 'a) v n f.
    INFINITE univ(:'a) /\ is_pushout Sets (D,A,E,A') (m,v) (n,f) /\ INJ m D A ==>
    (!d. d IN D ==> m d IN A /\ v d IN E /\ f (m d) = n (v d)) /\
    (!e. e IN E ==> n e IN A') /\
    (!a e. a IN A /\ e IN E /\ f a = n e ==> ?d. d IN D /\ m d = a /\ v d = e) /\
    (!x. x IN A' ==> (?a. a IN A /\ f a = x) \/ (?e. e IN E /\ n e = x)) /\
    (!a a'. a IN A /\ a' IN A /\ a <> a' /\ f a = f a' ==> ?d. d IN D /\ m d = a)
Proof
  rpt gen_tac >> strip_tac >>
  `?p q : 'a. p <> q` by
    (qspecl_then [`univ(:'a)`,`{ARB}`] mp_tac IN_INFINITE_NOT_FINITE >>
     simp[] >> metis_tac[]) >>
  `is_pullback Sets (D,A,E,A') (n,f) (m,v)` by
    (mp_tac (cj 1 fagt_2_25_c1) >> impl_tac >- metis_tac[] >>
     disch_then irule >> asm_rewrite_tac[]) >>
  qpat_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  `!d. d IN D ==> f (m d) = n (v d)` by
    (qpat_x_assum `Sets.comp _ _ _ _ _ = _` mp_tac >>
     simp[Sets_def, FUN_EQ_THM] >> metis_tac[]) >>
  qpat_x_assum `!X h k. _` kall_tac >>
  `is_pullback Sets (D,A,E,A') (n,f) (m,v) <=>
   !b c. b IN A /\ c IN E /\ f b = n c ==> ?!a. a IN D /\ m a = b /\ v a = c` by
    (irule pb_sets_sq >> asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `_ IN Sets.hom _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_11_17_aux_shom])) >>
  rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >- (rpt strip_tac >> `?!d. d IN D /\ m d = a /\ v d = e` by metis_tac[] >>
      pop_assum (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
      qexists_tac `d` >> asm_rewrite_tac[])
  >- (rpt strip_tac >> drule_all fagt_11_8_aux_5 >> metis_tac[]) >>
  rpt strip_tac >> irule fagt_11_17_aux_ident >> metis_tac[]
QED

(* aux for 11.17: the same for every sort *)
Theorem fagt_11_17_aux_pbf:
  !(Dc : 's -> 'a set) Ac Ec A'c (m : 's -> 'a -> 'a) v n f.
    INFINITE univ(:'a) /\
    (!s. is_pushout Sets (Dc s,Ac s,Ec s,A'c s) (m s,v s) (n s,f s)) /\
    (!s. INJ (m s) (Dc s) (Ac s)) ==>
    (!s d. d IN Dc s ==> m s d IN Ac s /\ v s d IN Ec s /\ f s (m s d) = n s (v s d)) /\
    (!s e. e IN Ec s ==> n s e IN A'c s) /\
    (!s a e. a IN Ac s /\ e IN Ec s /\ f s a = n s e ==>
             ?d. d IN Dc s /\ m s d = a /\ v s d = e) /\
    (!s x. x IN A'c s ==> (?a. a IN Ac s /\ f s a = x) \/ (?e. e IN Ec s /\ n s e = x)) /\
    (!s a a'. a IN Ac s /\ a' IN Ac s /\ a <> a' /\ f s a = f s a' ==>
              ?d. d IN Dc s /\ m s d = a)
Proof
  rpt gen_tac >> strip_tac >> rpt conj_tac >> gen_tac >>
  qspecl_then [`Dc s`,`Ac s`,`Ec s`,`A'c s`,`m s`,`v s`,`n s`,`f s`] mp_tac
    fagt_11_17_aux_pb >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >> first_assum ACCEPT_TAC
QED

(* aux for 11.17: the initiality square on one sort *)
Theorem fagt_11_17_aux_inis:
  !(Bc : 'a set) D Cc E A A' (bs : 'a -> 'a) g cs v m n f.
    bs IN Sets.hom Bc D /\ g IN Sets.hom Bc Cc /\ cs IN Sets.hom Cc E /\
    v IN Sets.hom D E /\
    (!d. d IN D ==> m d IN A /\ v d IN E /\ f (m d) = n (v d)) /\
    (!a e. a IN A /\ e IN E /\ f a = n e ==> ?d. d IN D /\ m d = a /\ v d = e) /\
    (!e. e IN E ==> n e IN A') /\
    (!d d'. d IN D /\ d' IN D /\ m d = m d' ==> d = d') /\
    (!e e'. e IN E /\ e' IN E /\ n e = n e' ==> e = e') /\
    (!x. x IN Bc ==> x IN A /\ bs x IN D /\ m (bs x) = x /\ g x = f x /\ f x IN Cc) /\
    (!x. x IN Cc ==> cs x IN E /\ n (cs x) = x) /\
    (!a a'. a IN A /\ a' IN A /\ a <> a' /\ f a = f a' ==> a IN Bc) /\
    (!a. a IN A /\ f a IN Cc ==> a IN Bc) /\
    (!x. x IN A' ==> x IN Cc \/ ?a. a IN A /\ f a = x) ==>
    is_pushout Sets (Bc,D,Cc,E) (bs,g) (cs,v)
Proof
  rpt strip_tac >>
  qspecl_then [`Bc`,`D`,`Cc`,`E`,`bs`,`g`,`cs`,`v`] mp_tac fagt_11_17_aux_sets >>
  impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
  asm_rewrite_tac[] >>
  `!x. x IN Bc ==> bs x IN D /\ m (bs x) = x /\ g x = f x /\ f x IN Cc /\ x IN A` by
    metis_tac[] >>
  `!d. d IN D /\ m d IN Bc ==> bs (m d) = d` by
    (rpt strip_tac >>
     qpat_assum `!d d'. d IN D /\ d' IN D /\ m d = m d' ==> d = d'` irule >>
     metis_tac[]) >>
  rpt conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!e e'. e IN E /\ e' IN E /\ n e = n e' ==> e = e'` irule >>
      `bs p IN D /\ m (bs p) = p /\ g p = f p /\ f p IN Cc` by metis_tac[] >>
      `f (m (bs p)) = n (v (bs p)) /\ v (bs p) IN E` by metis_tac[] >>
      `cs (g p) IN E /\ n (cs (g p)) = g p` by metis_tac[] >>
      metis_tac[])
  >- metis_tac[]
  >- metis_tac[]
  >- (rpt strip_tac >> `n e IN A'` by res_tac >>
      Cases_on `n e IN Cc`
      >- (disj1_tac >> qexists_tac `n e` >> asm_rewrite_tac[] >>
          qpat_assum `!e e'. e IN E /\ e' IN E /\ n e = n e' ==> e = e'` irule >>
          metis_tac[]) >>
      disj2_tac >> metis_tac[])
  >- (rpt strip_tac >>
      `m d IN A /\ f (m d) = n (v d)` by metis_tac[] >>
      `n (cs c) = c` by metis_tac[] >>
      `f (m d) IN Cc` by metis_tac[] >>
      `m d IN Bc` by metis_tac[] >>
      qexists_tac `m d` >> metis_tac[]) >>
  rpt strip_tac >>
  `m d IN A /\ m d' IN A /\ f (m d) = n (v d) /\ f (m d') = n (v d')` by
    metis_tac[] >>
  `m d <> m d'` by metis_tac[] >>
  `m d IN Bc` by metis_tac[] >>
  qexists_tac `m d` >> metis_tac[]
QED

(* aux for 11.17: homomorphisms that agree on the carriers are equal *)
Theorem fagt_11_17_aux_ext:
  !SIG X Y h k.
    is_hom SIG X Y h /\ is_hom SIG X Y k /\
    (!s x. x IN X.carrier s ==> h s x = k s x) ==> h = k
Proof
  rpt strip_tac >> imp_res_tac fagt_11_9_aux_hom >>
  simp[FUN_EQ_THM] >> metis_tac[]
QED

(* aux for 11.17: membership in A*, unfolded *)
Theorem fagt_11_17_aux_star:
  !GSIG A A' f s a. a IN f1117_star GSIG A A' f s <=>
    a IN A.carrier s /\
    ((?s' op a'. op IN GSIG.ops ([s'],s) /\ a' IN A'.carrier s' /\
                 (!a0. a0 IN A.carrier s' ==> f s' a0 <> a') /\
                 f s a = A'.opfn op [a']) \/
     (?a'. a' IN A.carrier s /\ a <> a' /\ f s a = f s a'))
Proof
  simp[f1117_star_def] >> metis_tac[]
QED

(* aux for 11.17: a section of m is injective, and bijective when m is *)
Theorem fagt_11_17_aux_sec:
  !(k : 'a -> 'a) (m : 'a -> 'a) Bs Ds As.
    (!x. x IN Bs ==> k x IN Ds /\ m (k x) = x) ==>
    INJ k Bs Ds /\ (BIJ m Ds As /\ Bs = As ==> BIJ k Bs Ds)
Proof
  rpt gen_tac >> strip_tac >> simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 11.17: injectivity, unfolded *)
Theorem fagt_11_17_aux_inj:
  !(m : 's -> 'a -> 'a) (Dc : 's -> 'a set) Ac.
    (!s. INJ (m s) (Dc s) (Ac s)) ==>
    !s d d'. d IN Dc s /\ d' IN Dc s /\ m s d = m s d' ==> d = d'
Proof
  rpt strip_tac >> `INJ (m s) (Dc s) (Ac s)` by asm_rewrite_tac[] >>
  pop_assum mp_tac >> rewrite_tac[INJ_DEF] >> metis_tac[]
QED

(* aux for 11.17: the square (1) is initial *)
Theorem fagt_11_17_aux_ini:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) A' f B C b g c D E m v n.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    f IN (AGSIG_Alg GSIG DSIG).hom A A' /\
    (!s. B.carrier s = f1117_Bc GSIG DSIG A A' f s) /\
    (!s. C.carrier s = f1117_Cc GSIG DSIG A A' f s) /\
    b IN (AGSIG_Alg GSIG DSIG).hom B A /\ g IN (AGSIG_Alg GSIG DSIG).hom B C /\
    c IN (AGSIG_Alg GSIG DSIG).hom C A' /\
    (!s x. x IN B.carrier s ==> b s x = x /\ g s x = f s x) /\
    (!s x. x IN C.carrier s ==> c s x = x) /\
    is_pushout (AGSIG_Alg GSIG DSIG) (D,A,E,A') (m,v) (n,f) /\
    (D,(m,A)) IN agsig_M GSIG DSIG ==>
    ?bs cs.
      bs IN (AGSIG_Alg GSIG DSIG).hom B D /\ cs IN (AGSIG_Alg GSIG DSIG).hom C E /\
      (B,(bs,D)) IN agsig_M GSIG DSIG /\ (C,(cs,E)) IN agsig_M GSIG DSIG /\
      (AGSIG_Alg GSIG DSIG).comp B D A m bs = b /\
      (AGSIG_Alg GSIG DSIG).comp C E A' n cs = c /\
      is_pushout (AGSIG_Alg GSIG DSIG) (B,D,C,E) (bs,g) (cs,v) /\
      (!bs'. bs' IN (AGSIG_Alg GSIG DSIG).hom B D /\
             (AGSIG_Alg GSIG DSIG).comp B D A m bs' = b ==> bs' = bs) /\
      (!cs'. cs' IN (AGSIG_Alg GSIG DSIG).hom C E /\
             (AGSIG_Alg GSIG DSIG).comp C E A' n cs' = c ==> cs' = cs)
Proof
  rpt gen_tac >> strip_tac >>
  `f1117_Bc GSIG DSIG A A' f = B.carrier /\
   f1117_Cc GSIG DSIG A A' f = C.carrier` by simp[FUN_EQ_THM] >>
  qpat_x_assum `!s. B.carrier s = _` kall_tac >>
  qpat_x_assum `!s. C.carrier s = _` kall_tac >>
  `is_hom (agsig_union GSIG DSIG) A A' f /\ is_hom (agsig_union GSIG DSIG) B A b /\
   is_hom (agsig_union GSIG DSIG) B C g /\ is_hom (agsig_union GSIG DSIG) C A' c` by
    (rpt (qpat_x_assum `_ IN (AGSIG_Alg _ _).hom _ _` mp_tac) >>
     rewrite_tac[fagt_11_17_aux_hom] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  `is_alg (agsig_union GSIG DSIG) A` by
    (qpat_x_assum `is_hom _ A A' f` mp_tac >> simp[fagt_B_8_def]) >>
  qspecl_then [`GSIG`,`DSIG`,`A`,`A'`,`f`] mp_tac fagt_11_17_aux_C >>
  impl_tac >- asm_rewrite_tac[] >> asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`GSIG`,`DSIG`,`A`,`A'`,`f`] mp_tac fagt_11_17_aux_B >>
  impl_tac >- asm_rewrite_tac[] >> asm_rewrite_tac[] >> strip_tac >>
  `(E,(n,A')) IN agsig_M GSIG DSIG` by
    (mp_tac (cj 3 fagt_11_8) >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`GSIG`,`DSIG`,`D`,`A`,`E`,`A'`,`m`,`v`,`n`,`f`] mp_tac) >>
     asm_rewrite_tac[]) >>
  qspecl_then [`GSIG`,`DSIG`,`D`,`A`,`m`] mp_tac fagt_11_8_aux_34 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `!w s op. _` kall_tac >>
  qspecl_then [`GSIG`,`DSIG`,`E`,`A'`,`n`] mp_tac fagt_11_8_aux_34 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `!w s op. _` kall_tac >>
  `(!s. s IN DSIG.sorts ==> BIJ (m s) (D.carrier s) (A.carrier s)) /\
   (!s. s IN DSIG.sorts ==> BIJ (n s) (E.carrier s) (A'.carrier s))` by
    (qpat_x_assum `(D,(m,A)) IN _` mp_tac >> qpat_x_assum `(E,(n,A')) IN _` mp_tac >>
     rewrite_tac[fagt_11_7_aux_2] >> rpt strip_tac >> res_tac) >>
  `v IN (AGSIG_Alg GSIG DSIG).hom D E` by
    (qpat_x_assum `is_pushout _ _ _ _` mp_tac >> rewrite_tac[fagt_2_16_def] >>
     strip_tac) >>
  `!s. is_pushout Sets (D.carrier s,A.carrier s,E.carrier s,A'.carrier s)
                       (m s,v s) (n s,f s)` by
    (irule fagt_11_10_aux_4 >> asm_rewrite_tac[] >> metis_tac[]) >>
  qspecl_then [`D.carrier`,`A.carrier`,`E.carrier`,`A'.carrier`,`m`,`v`,`n`,`f`]
    mp_tac fagt_11_17_aux_pbf >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `!s. INJ (m s) _ _` (assume_tac o MATCH_MP fagt_11_17_aux_inj) >>
  qpat_x_assum `!s. INJ (n s) _ _` (assume_tac o MATCH_MP fagt_11_17_aux_inj) >>
  `!s. s IN DSIG.sorts ==> IMAGE (m s) (D.carrier s) = A.carrier s` by
    (rpt strip_tac >> `BIJ (m s) (D.carrier s) (A.carrier s)` by res_tac >>
     pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
     simp[BIJ_DEF, SURJ_DEF, INJ_DEF, EXTENSION] >> metis_tac[]) >>
  `!s a. a IN f1117_star GSIG A A' f s ==> ?d. d IN D.carrier s /\ m s d = a` by
    (rewrite_tac[fagt_11_17_aux_star] >> rpt strip_tac
     >- (`?e. e IN E.carrier s' /\ n s' e = a'` by metis_tac[] >>
         `op IN (agsig_union GSIG DSIG).ops ([s'],s)` by
           (qpat_x_assum `op IN _` mp_tac >> simp[fagt_11_2_def]) >>
         qspecl_then [`agsig_union GSIG DSIG`,`E`,`A'`,`n`,`op`,`s'`,`s`,`e`]
           mp_tac fagt_11_17_aux_un >>
         impl_tac >- asm_rewrite_tac[] >> strip_tac >>
         qpat_x_assum `!s a e. a IN A.carrier s /\ e IN E.carrier s /\ _ ==> _`
           (qspecl_then [`s`,`a`,`E.opfn op [e]`] mp_tac) >>
         impl_tac >- asm_rewrite_tac[] >> metis_tac[]) >>
     qpat_x_assum `!s a a'. a IN A.carrier s /\ a' IN A.carrier s /\ _ ==> ?d. _`
       (qspecl_then [`s`,`a`,`a'`] mp_tac) >> asm_rewrite_tac[]) >>
  `!s x. x IN B.carrier s ==> ?d. d IN D.carrier s /\ m s d = x` by
    (rpt strip_tac >>
     qpat_x_assum `!X s x. X IN f1117_fam _ _ _ _ _ /\ _ ==> _`
       (qspecl_then [`\s. IMAGE (m s) (D.carrier s)`,`s`,`x`] mp_tac) >>
     impl_tac
     >- (asm_rewrite_tac[] >> simp[f1117_fam_def, SUBSET_DEF] >>
         conj_tac >- (irule fagt_11_17_aux_img >> asm_rewrite_tac[]) >>
         metis_tac[]) >>
     simp[] >> metis_tac[]) >>
  `!s x. x IN B.carrier s ==> b s x = x` by (rpt strip_tac >> res_tac) >>
  `!s x. x IN B.carrier s ==> g s x = f s x` by (rpt strip_tac >> res_tac) >>
  qspecl_then [`agsig_union GSIG DSIG`,`B`,`D`,`A`,`m`,`b`] mp_tac
    fagt_11_17_aux_lift >>
  impl_tac
  >- (asm_rewrite_tac[] >>
      rpt strip_tac >> `b s x = x` by res_tac >> asm_rewrite_tac[] >> res_tac >>
      metis_tac[]) >>
  qabbrev_tac `bs = f1117_lift B D m b` >> strip_tac >>
  `!s x. x IN C.carrier s ==> ?e. e IN E.carrier s /\ n s e = c s x` by
    (rpt strip_tac >> `c s x = x /\ x IN A'.carrier s` by metis_tac[] >>
     asm_rewrite_tac[] >>
     Cases_on `?a. a IN A.carrier s /\ f s a = x`
     >- (`?b0. b0 IN B.carrier s /\ f s b0 = x` by metis_tac[] >>
         `?d. d IN D.carrier s /\ m s d = b0` by metis_tac[] >>
         qexists_tac `v s d` >> metis_tac[]) >>
     metis_tac[]) >>
  qspecl_then [`agsig_union GSIG DSIG`,`C`,`E`,`A'`,`n`,`c`] mp_tac
    fagt_11_17_aux_lift >>
  impl_tac
  >- (asm_rewrite_tac[] >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `cs = f1117_lift C E n c` >> strip_tac >>
  `!s x. x IN B.carrier s ==>
         x IN A.carrier s /\ bs s x IN D.carrier s /\ m s (bs s x) = x /\
         g s x = f s x /\ f s x IN C.carrier s` by
    (rpt gen_tac >> strip_tac >> res_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  `!s x. x IN C.carrier s ==> cs s x IN E.carrier s /\ n s (cs s x) = x` by
    (rpt gen_tac >> strip_tac >> res_tac >> metis_tac[]) >>
  `bs IN (AGSIG_Alg GSIG DSIG).hom B D /\ cs IN (AGSIG_Alg GSIG DSIG).hom C E` by
    asm_rewrite_tac[fagt_11_17_aux_hom] >>
  `(B,(bs,D)) IN agsig_M GSIG DSIG` by
    (asm_rewrite_tac[fagt_11_7_aux_2] >> rpt strip_tac >>
     qspecl_then [`bs s`,`m s`,`B.carrier s`,`D.carrier s`,`A.carrier s`] mp_tac
       fagt_11_17_aux_sec >>
     (impl_tac >- metis_tac[]) >> strip_tac >> asm_rewrite_tac[] >>
     first_x_assum irule >> metis_tac[]) >>
  `(C,(cs,E)) IN agsig_M GSIG DSIG` by
    (asm_rewrite_tac[fagt_11_7_aux_2] >> rpt strip_tac >>
     qspecl_then [`cs s`,`n s`,`C.carrier s`,`E.carrier s`,`A'.carrier s`] mp_tac
       fagt_11_17_aux_sec >>
     (impl_tac >- metis_tac[]) >> strip_tac >> asm_rewrite_tac[] >>
     first_x_assum irule >> metis_tac[]) >>
  `!bs'. bs' IN (AGSIG_Alg GSIG DSIG).hom B D /\
         (AGSIG_Alg GSIG DSIG).comp B D A m bs' = b ==> bs' = bs` by
    (rpt strip_tac >>
     qspecl_then [`GSIG`,`DSIG`,`B`,`D`,`A`,`m`,`bs'`] mp_tac fagt_11_7_aux_3 >>
     impl_tac >- asm_rewrite_tac[fagt_11_17_aux_hom] >> asm_rewrite_tac[] >>
     strip_tac >>
     qspecl_then [`agsig_union GSIG DSIG`,`B`,`D`,`bs'`,`bs`] mp_tac
       fagt_11_17_aux_ext >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[] >>
     conj_tac >- (qpat_x_assum `bs' IN _` mp_tac >> simp[fagt_11_17_aux_hom]) >>
     rpt strip_tac >>
     qpat_x_assum `!s d d'. d IN D.carrier s /\ _ ==> d = d'` irule >>
     qexists_tac `s` >> metis_tac[]) >>
  `!cs'. cs' IN (AGSIG_Alg GSIG DSIG).hom C E /\
         (AGSIG_Alg GSIG DSIG).comp C E A' n cs' = c ==> cs' = cs` by
    (rpt strip_tac >>
     qspecl_then [`GSIG`,`DSIG`,`C`,`E`,`A'`,`n`,`cs'`] mp_tac fagt_11_7_aux_3 >>
     impl_tac >- asm_rewrite_tac[fagt_11_17_aux_hom] >> asm_rewrite_tac[] >>
     strip_tac >>
     qspecl_then [`agsig_union GSIG DSIG`,`C`,`E`,`cs'`,`cs`] mp_tac
       fagt_11_17_aux_ext >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[] >>
     conj_tac >- (qpat_x_assum `cs' IN _` mp_tac >> simp[fagt_11_17_aux_hom]) >>
     rpt strip_tac >>
     qpat_x_assum `!s d d'. d IN E.carrier s /\ _ ==> d = d'` irule >>
     qexists_tac `s` >> metis_tac[]) >>
  `(AGSIG_Alg GSIG DSIG).comp B D A m bs = b` by
    (qspecl_then [`GSIG`,`DSIG`,`B`,`D`,`A`,`m`,`bs`] mp_tac fagt_11_7_aux_3 >>
     impl_tac >- asm_rewrite_tac[fagt_11_17_aux_hom] >>
     rewrite_tac[fagt_11_17_aux_hom] >> strip_tac >>
     qspecl_then [`agsig_union GSIG DSIG`,`B`,`A`,`(AGSIG_Alg GSIG DSIG).comp B D A m bs`,`b`] mp_tac
       fagt_11_17_aux_ext >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[] >> rpt strip_tac >> res_tac >> asm_rewrite_tac[]) >>
  `(AGSIG_Alg GSIG DSIG).comp C E A' n cs = c` by
    (qspecl_then [`GSIG`,`DSIG`,`C`,`E`,`A'`,`n`,`cs`] mp_tac fagt_11_7_aux_3 >>
     impl_tac >- asm_rewrite_tac[fagt_11_17_aux_hom] >>
     rewrite_tac[fagt_11_17_aux_hom] >> strip_tac >>
     qspecl_then [`agsig_union GSIG DSIG`,`C`,`A'`,`(AGSIG_Alg GSIG DSIG).comp C E A' n cs`,`c`] mp_tac
       fagt_11_17_aux_ext >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[] >> rpt strip_tac >> res_tac >> asm_rewrite_tac[]) >>
  qexistsl_tac [`bs`,`cs`] >> asm_rewrite_tac[] >>
  qspecl_then [`GSIG`,`DSIG`,`B`,`D`,`C`,`E`,`bs`,`g`,`cs`,`v`] mp_tac
    (cj 2 fagt_11_8) >>
  impl_tac
  >- (asm_rewrite_tac[] >>
      `(AGSIG_Alg GSIG DSIG).comp B D E v bs = (AGSIG_Alg GSIG DSIG).comp B C E cs g <=>
       !s a. a IN B.carrier s ==> v s (bs s a) = cs s (g s a)` by
        (rewrite_tac[fagt_11_2_cat_def] >> irule fagt_11_9_aux_comm >>
         asm_rewrite_tac[] >>
         qpat_x_assum `v IN _` mp_tac >> simp[fagt_11_17_aux_hom]) >>
      pop_assum SUBST1_TAC >> rpt strip_tac >>
      qpat_x_assum `!s d d'. d IN E.carrier s /\ _ ==> d = d'` irule >>
      qexists_tac `s` >>
      `bs s a IN D.carrier s /\ m s (bs s a) = a /\ g s a = f s a /\
       f s a IN C.carrier s` by metis_tac[] >>
      `v s (bs s a) IN E.carrier s /\ f s (m s (bs s a)) = n s (v s (bs s a))` by
        metis_tac[] >>
      `cs s (f s a) IN E.carrier s /\ n s (cs s (f s a)) = f s a` by metis_tac[] >>
      metis_tac[]) >>
  strip_tac >> first_x_assum irule >> gen_tac >>
  `bs s IN Sets.hom (B.carrier s) (D.carrier s) /\
   g s IN Sets.hom (B.carrier s) (C.carrier s) /\
   cs s IN Sets.hom (C.carrier s) (E.carrier s) /\
   v s IN Sets.hom (D.carrier s) (E.carrier s)` by metis_tac[fagt_11_10_aux_2] >>
  qspecl_then [`B.carrier s`,`D.carrier s`,`C.carrier s`,`E.carrier s`,
               `A.carrier s`,`A'.carrier s`,`bs s`,`g s`,`cs s`,`v s`,
               `m s`,`n s`,`f s`] mp_tac fagt_11_17_aux_inis >>
  impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
  asm_rewrite_tac[] >> rpt conj_tac >> first_assum MATCH_ACCEPT_TAC
QED

(* aux for 11.17: uniqueness of a factor in the tagged category *)
Theorem fagt_11_17_aux_tagu:
  !(C : ('o,'m) cat) B D A m b q bs.
    q IN (tag_cat C).hom B D /\ (tag_cat C).comp B D A (D,(m,A)) q = (B,(b,A)) /\
    (!bs'. bs' IN C.hom B D /\ C.comp B D A m bs' = b ==> bs' = bs) ==>
    q = (B,(bs,D))
Proof
  simp[fagt_11_11_aux_1] >> rpt strip_tac >> gvs[]
QED

(* aux for 11.17: an initial pushout of the tagged category from its untagged data *)
Theorem fagt_11_17_aux_tag:
  !(C : ('o,'m) cat) M A A' f B Cc b u c.
    is_pushout C (B,A,Cc,A') (b,u) (c,f) /\ (B,(b,A)) IN M /\
    (!D E m v n.
       is_pushout C (D,A,E,A') (m,v) (n,f) /\ (D,(m,A)) IN M ==>
       ?bs cs.
         bs IN C.hom B D /\ cs IN C.hom Cc E /\
         (B,(bs,D)) IN M /\ (Cc,(cs,E)) IN M /\
         C.comp B D A m bs = b /\ C.comp Cc E A' n cs = c /\
         is_pushout C (B,D,Cc,E) (bs,u) (cs,v) /\
         (!bs'. bs' IN C.hom B D /\ C.comp B D A m bs' = b ==> bs' = bs) /\
         (!cs'. cs' IN C.hom Cc E /\ C.comp Cc E A' n cs' = c ==> cs' = cs)) ==>
    is_initial_pushout (tag_cat C) M A A' (A,(f,A')) B Cc
      (B,(b,A)) (B,(u,Cc)) (Cc,(c,A'))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `!X h k. _` kall_tac >>
  `(!X. X IN (tag_cat C).obj <=> X IN C.obj) /\
   (!X Y h. (X,(h,Y)) IN (tag_cat C).hom X Y <=> h IN C.hom X Y)` by
    simp[fagt_11_11_aux_1] >>
  asm_rewrite_tac[fagt_6_1_def, fagt_11_11_aux_6] >>
  rpt gen_tac >> strip_tac >>
  drule fagt_11_11_aux_10 >>
  disch_then (qx_choosel_then [`m`,`v0`,`n`,`f0`] strip_assume_tac) >>
  `f0 = f` by (qpat_x_assum `(A,(f,A')) = _` mp_tac >> simp[]) >>
  first_x_assum (qspecl_then [`D`,`E`,`m`,`v0`,`n`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qpat_x_assum `is_pushout (tag_cat C) _ _ _` kall_tac >>
  qpat_x_assum `b' IN (tag_cat C).hom _ _` kall_tac >>
  qpat_x_assum `v IN (tag_cat C).hom _ _` kall_tac >>
  qpat_x_assum `c' IN (tag_cat C).hom _ _` kall_tac >>
  asm_rewrite_tac[] >>
  `!p. FST p IN (tag_cat C).hom B D /\ SND p IN (tag_cat C).hom Cc E /\
       (tag_cat C).comp B D A (D,(m,A)) (FST p) = (B,(b,A)) /\
       (tag_cat C).comp Cc E A' (E,(n,A')) (SND p) = (Cc,(c,A')) ==>
       p = ((B,(bs,D)),(Cc,(cs,E)))` by
    (Cases >> rewrite_tac[pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ] >>
     strip_tac >> conj_tac >> irule fagt_11_17_aux_tagu >> metis_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM, LET_THM] >> conj_tac
  >- (qexists_tac `((B,(bs,D)),(Cc,(cs,E)))` >>
      asm_rewrite_tac[pairTheory.FST, pairTheory.SND, fagt_11_11_aux_6] >>
      rewrite_tac[fagt_11_11_aux_1, pairTheory.FST, pairTheory.SND] >>
      asm_rewrite_tac[]) >>
  rpt strip_tac >>
  `p = ((B,(bs,D)),(Cc,(cs,E))) /\ p' = ((B,(bs,D)),(Cc,(cs,E)))` suffices_by
    (strip_tac >> asm_rewrite_tac[]) >>
  conj_tac >> first_x_assum irule >> asm_rewrite_tac[]
QED

(* aux for 11.17: the AGSIG-Alg part, without well-structuredness *)
Theorem fagt_11_17_aux_p1:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) A' f.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    f IN (tag_cat (AGSIG_Alg GSIG DSIG)).hom A A' ==>
    ?B Cc b u c.
      is_initial_pushout (tag_cat (AGSIG_Alg GSIG DSIG)) (agsig_M GSIG DSIG)
        A A' f B Cc b u c
Proof
  rpt gen_tac >> rewrite_tac[fagt_11_11_aux_1] >> strip_tac >>
  drule_all fagt_11_17_aux_sq >> strip_tac >>
  qexistsl_tac [`B`,`C`,`(B,(b,A))`,`(B,(g,C))`,`(C,(c,A'))`] >>
  asm_rewrite_tac[] >> irule fagt_11_17_aux_tag >> asm_rewrite_tac[] >>
  rpt strip_tac >> irule fagt_11_17_aux_ini >> asm_rewrite_tac[] >>
  qexists_tac `f'` >> asm_rewrite_tac[] >>
  qpat_x_assum `!s x. x IN B.carrier s ==> _` mp_tac >> asm_rewrite_tac[]
QED

(* aux for 11.17: an initial pushout moved along isomorphisms of boundary and context *)
Theorem fagt_11_17_aux_isoB:
  !(D : ('o,'m) cat) N X X' f B0 C0 b0 u0 c0 B1 C1 i j.
    is_category D /\ is_weak_adhesive_hlr_category D N /\
    is_initial_pushout D N X X' f B0 C0 b0 u0 c0 /\
    iso D B1 B0 i /\ iso D C1 C0 j ==>
    ?b u c. is_initial_pushout D N X X' f B1 C1 b u c
Proof
  rpt strip_tac >>
  qspecl_then [`D`,`B1`,`B0`,`i`] mp_tac fagt_6_5_c1_aux_inv >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `pB` strip_assume_tac) >>
  qspecl_then [`D`,`C1`,`C0`,`j`] mp_tac fagt_6_5_c1_aux_inv >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `pC` strip_assume_tac) >>
  `X IN D.obj /\ X' IN D.obj /\ B0 IN D.obj /\ C0 IN D.obj /\
   b0 IN D.hom B0 X /\ u0 IN D.hom B0 C0 /\ c0 IN D.hom C0 X' /\
   is_pushout D (B0,X,C0,X') (b0,u0) (c0,f)` by
    (qpat_x_assum `is_initial_pushout _ _ _ _ _ _ _ _ _ _` mp_tac >>
     rewrite_tac[fagt_6_1_def] >> strip_tac >> asm_rewrite_tac[]) >>
  `B1 IN D.obj /\ i IN D.hom B1 B0` by
    (qpat_x_assum `iso D B1 B0 i` mp_tac >> rewrite_tac[fagt_A_9_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  `C1 IN D.obj /\ j IN D.hom C1 C0` by
    (qpat_x_assum `iso D C1 C0 j` mp_tac >> rewrite_tac[fagt_A_9_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  qabbrev_tac `u0i = D.comp B1 B0 C0 u0 i` >>
  `u0i IN D.hom B1 C0` by
    (qunabbrev_tac `u0i` >> irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  qabbrev_tac `u1 = D.comp B1 C0 C1 pC u0i` >>
  `u1 IN D.hom B1 C1` by
    (qunabbrev_tac `u1` >> irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  `D.comp B1 C1 C0 j u1 = u0i` by
    (qunabbrev_tac `u1` >> irule fagt_11_11_aux_24 >> asm_rewrite_tac[]) >>
  `is_pushout D (B1,B0,C1,C0) (i,u1) (j,u0)` by
    (irule fagt_6_5_c1_aux_isosq >> asm_rewrite_tac[] >>
     qunabbrev_tac `u0i` >> rewrite_tac[]) >>
  qspecl_then [`D`,`B1`,`B0`,`C1`,`C0`,`X`,`X'`,`i`,`u1`,`j`,`u0`,`b0`,`c0`,`f`]
    mp_tac (cj 2 fagt_2_20) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `D.comp B0 C0 C1 pC u0 IN D.hom B0 C1` by
    (irule fagt_8_14_aux_cat_comp >> asm_rewrite_tac[]) >>
  `u1 = D.comp B1 B0 C1 (D.comp B0 C0 C1 pC u0) i` by
    (qunabbrev_tac `u1` >> qunabbrev_tac `u0i` >>
     irule (GSYM fagt_8_14_aux_cat_assoc) >> asm_rewrite_tac[]) >>
  qexistsl_tac [`D.comp B1 B0 X b0 i`,`u1`,`D.comp C1 C0 X' c0 j`] >>
  qspecl_then [`D`,`N`,`X`,`X'`,`f`,`B0`,`C0`,`b0`,`u0`,`c0`,`B1`,`C1`,
               `D.comp B1 B0 X b0 i`,`u1`,`D.comp C1 C0 X' c0 j`,`pB`,`pC`]
    mp_tac fagt_6_5_c1 >>
  impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
  qpat_x_assum `Abbrev _` kall_tac >> qpat_x_assum `Abbrev _` kall_tac >>
  asm_rewrite_tac[] >> rpt conj_tac
  >> irule fagt_6_5_c1_aux_back >> asm_rewrite_tac[]
QED

(* aux for 11.17: the conditions on the comparison pair, across an equivalence *)
Theorem fagt_11_17_aux_cmp:
  !C D Fo Fm (M : 'm set) (N : 'n set) A A' B Cc b u c D0 E b1 v c1 bs cs.
    is_category C /\ is_category D /\ equiv_fun C D Fo Fm /\
    (!P Q h. P IN C.obj /\ Q IN C.obj /\ h IN C.hom P Q ==>
             (h IN M <=> Fm P Q h IN N)) /\
    A IN C.obj /\ A' IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    D0 IN C.obj /\ E IN C.obj /\
    b IN C.hom B A /\ u IN C.hom B Cc /\ c IN C.hom Cc A' /\
    b1 IN C.hom D0 A /\ v IN C.hom D0 E /\ c1 IN C.hom E A' /\
    bs IN C.hom B D0 /\ cs IN C.hom Cc E ==>
    (bs IN M /\ cs IN M /\ C.comp B D0 A b1 bs = b /\ C.comp Cc E A' c1 cs = c /\
     is_pushout C (B,D0,Cc,E) (bs,u) (cs,v) <=>
     Fm B D0 bs IN N /\ Fm Cc E cs IN N /\
     D.comp (Fo B) (Fo D0) (Fo A) (Fm D0 A b1) (Fm B D0 bs) = Fm B A b /\
     D.comp (Fo Cc) (Fo E) (Fo A') (Fm E A' c1) (Fm Cc E cs) = Fm Cc A' c /\
     is_pushout D (Fo B,Fo D0,Fo Cc,Fo E) (Fm B D0 bs,Fm B Cc u)
       (Fm Cc E cs,Fm D0 E v))
Proof
  rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_18 >> strip_tac >>
  `(bs IN M <=> Fm B D0 bs IN N) /\ (cs IN M <=> Fm Cc E cs IN N)` by
    (conj_tac >> first_x_assum irule >> asm_rewrite_tac[]) >>
  `(C.comp B D0 A b1 bs = b <=>
    D.comp (Fo B) (Fo D0) (Fo A) (Fm D0 A b1) (Fm B D0 bs) = Fm B A b)` by
    (eq_tac >> strip_tac
     >- (`Fm B A (C.comp B D0 A b1 bs) =
          D.comp (Fo B) (Fo D0) (Fo A) (Fm D0 A b1) (Fm B D0 bs)` by
           (first_x_assum irule >> asm_rewrite_tac[]) >> metis_tac[]) >>
     qspecl_then [`C`,`D`,`Fo`,`Fm`,`B`,`D0`,`A`,`bs`,`b1`,`b`] mp_tac
       fagt_11_11_aux_22 >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  `(C.comp Cc E A' c1 cs = c <=>
    D.comp (Fo Cc) (Fo E) (Fo A') (Fm E A' c1) (Fm Cc E cs) = Fm Cc A' c)` by
    (eq_tac >> strip_tac
     >- (`Fm Cc A' (C.comp Cc E A' c1 cs) =
          D.comp (Fo Cc) (Fo E) (Fo A') (Fm E A' c1) (Fm Cc E cs)` by
           (first_x_assum irule >> asm_rewrite_tac[]) >> metis_tac[]) >>
     qspecl_then [`C`,`D`,`Fo`,`Fm`,`Cc`,`E`,`A'`,`cs`,`c1`,`c`] mp_tac
       fagt_11_11_aux_22 >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  `(is_pushout C (B,D0,Cc,E) (bs,u) (cs,v) <=>
    is_pushout D (Fo B,Fo D0,Fo Cc,Fo E) (Fm B D0 bs,Fm B Cc u)
      (Fm Cc E cs,Fm D0 E v))` by
    (eq_tac >> strip_tac
     >- (qspecl_then [`C`,`D`,`Fo`,`Fm`,`B`,`D0`,`Cc`,`E`,`bs`,`u`,`cs`,`v`] mp_tac
           fagt_11_11_aux_25 >>
         impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
     qspecl_then [`C`,`D`,`Fo`,`Fm`,`B`,`D0`,`Cc`,`E`,`bs`,`u`,`cs`,`v`] mp_tac
       fagt_11_11_aux_23 >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  asm_rewrite_tac[]
QED

(* aux for 11.17: Def 6.1 with the comparison pair unfolded *)
Theorem fagt_11_17_aux_ipo:
  !(C : ('o,'m) cat) M A A' f B Cc b u c.
    is_initial_pushout C M A A' f B Cc b u c <=>
    A IN C.obj /\ A' IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A A' /\ b IN C.hom B A /\ u IN C.hom B Cc /\
    c IN C.hom Cc A' /\ b IN M /\
    is_pushout C (B,A,Cc,A') (b,u) (c,f) /\
    (!D E b' v c'.
       D IN C.obj /\ E IN C.obj /\
       b' IN C.hom D A /\ v IN C.hom D E /\ c' IN C.hom E A' /\
       b' IN M /\ is_pushout C (D,A,E,A') (b',v) (c',f) ==>
       (?bs cs.
          bs IN C.hom B D /\ cs IN C.hom Cc E /\
          (bs IN M /\ cs IN M /\
           C.comp B D A b' bs = b /\ C.comp Cc E A' c' cs = c /\
           is_pushout C (B,D,Cc,E) (bs,u) (cs,v))) /\
       (!bs cs bs' cs'.
          bs IN C.hom B D /\ cs IN C.hom Cc E /\
          (bs IN M /\ cs IN M /\
           C.comp B D A b' bs = b /\ C.comp Cc E A' c' cs = c /\
           is_pushout C (B,D,Cc,E) (bs,u) (cs,v)) /\
          bs' IN C.hom B D /\ cs' IN C.hom Cc E /\
          (bs' IN M /\ cs' IN M /\
           C.comp B D A b' bs' = b /\ C.comp Cc E A' c' cs' = c /\
           is_pushout C (B,D,Cc,E) (bs',u) (cs',v)) ==>
          bs = bs' /\ cs = cs'))
Proof
  rpt gen_tac >>
  simp_tac bool_ss [fagt_6_1_def, EXISTS_UNIQUE_THM, LET_THM,
                    pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD,
                    pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ] >>
  eq_tac >> strip_tac >> asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
  first_x_assum drule_all >> strip_tac >> conj_tac >> metis_tac[]
QED

(* aux for 11.17: initial pushouts go back along an equivalence compatible with M *)
Theorem fagt_11_17_aux_back:
  !C D Fo Fm (M : 'm set) (N : 'n set) A A' f.
    is_category C /\ is_category D /\ equiv_fun C D Fo Fm /\
    is_weak_adhesive_hlr_category D N /\
    (!P Q h. P IN C.obj /\ Q IN C.obj /\ h IN C.hom P Q ==>
             (h IN M <=> Fm P Q h IN N)) /\
    (!X X' k. X IN D.obj /\ X' IN D.obj /\ k IN D.hom X X' ==>
              ?B0 C0 b0 u0 c0. is_initial_pushout D N X X' k B0 C0 b0 u0 c0) /\
    A IN C.obj /\ A' IN C.obj /\ f IN C.hom A A' ==>
    ?B Cc b u c. is_initial_pushout C M A A' f B Cc b u c
Proof
  rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_18 >> strip_tac >>
  `Fo A IN D.obj /\ Fo A' IN D.obj /\ Fm A A' f IN D.hom (Fo A) (Fo A')` by
    metis_tac[] >>
  `?B0 C0 b0 u0 c0.
     is_initial_pushout D N (Fo A) (Fo A') (Fm A A' f) B0 C0 b0 u0 c0` by
    metis_tac[] >>
  `B0 IN D.obj /\ C0 IN D.obj` by
    (pop_assum mp_tac >> rewrite_tac[fagt_6_1_def] >> strip_tac >>
     asm_rewrite_tac[]) >>
  `?B i. B IN C.obj /\ iso D (Fo B) B0 i` by metis_tac[equiv_fun_def] >>
  `?Cc j. Cc IN C.obj /\ iso D (Fo Cc) C0 j` by metis_tac[equiv_fun_def] >>
  qspecl_then [`D`,`N`,`Fo A`,`Fo A'`,`Fm A A' f`,`B0`,`C0`,`b0`,`u0`,`c0`,
               `Fo B`,`Fo Cc`,`i`,`j`] mp_tac fagt_11_17_aux_isoB >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`b1`,`u1`,`c1`] mp_tac) >>
  rewrite_tac[fagt_11_17_aux_ipo] >> strip_tac >>
  `?b. b IN C.hom B A /\ Fm B A b = b1` by metis_tac[] >>
  `?u. u IN C.hom B Cc /\ Fm B Cc u = u1` by metis_tac[] >>
  `?c. c IN C.hom Cc A' /\ Fm Cc A' c = c1` by metis_tac[] >>
  qexistsl_tac [`B`,`Cc`,`b`,`u`,`c`] >>
  rewrite_tac[fagt_11_17_aux_ipo] >> asm_rewrite_tac[] >>
  conj_tac >- metis_tac[] >>
  conj_tac
  >- (qspecl_then [`C`,`D`,`Fo`,`Fm`,`B`,`A`,`Cc`,`A'`,`b`,`u`,`c`,`f`] mp_tac
        fagt_11_11_aux_23 >>
      impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  qx_genl_tac [`D0`,`E`,`m`,`v`,`n`] >> strip_tac >>
  `is_pushout D (Fo D0,Fo A,Fo E,Fo A') (Fm D0 A m,Fm D0 E v)
     (Fm E A' n,Fm A A' f)` by
    (qspecl_then [`C`,`D`,`Fo`,`Fm`,`D0`,`A`,`E`,`A'`,`m`,`v`,`n`,`f`] mp_tac
       fagt_11_11_aux_25 >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  first_x_assum (qspecl_then [`Fo D0`,`Fo E`,`Fm D0 A m`,`Fm D0 E v`,`Fm E A' n`]
                   mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `!x y. x IN C.hom B D0 /\ y IN C.hom Cc E ==>
         (x IN M /\ y IN M /\ C.comp B D0 A m x = b /\ C.comp Cc E A' n y = c /\
          is_pushout C (B,D0,Cc,E) (x,u) (y,v) <=>
          Fm B D0 x IN N /\ Fm Cc E y IN N /\
          D.comp (Fo B) (Fo D0) (Fo A) (Fm D0 A m) (Fm B D0 x) = Fm B A b /\
          D.comp (Fo Cc) (Fo E) (Fo A') (Fm E A' n) (Fm Cc E y) = Fm Cc A' c /\
          is_pushout D (Fo B,Fo D0,Fo Cc,Fo E) (Fm B D0 x,Fm B Cc u)
            (Fm Cc E y,Fm D0 E v))` by
    (rpt gen_tac >> strip_tac >>
     qspecl_then [`C`,`D`,`Fo`,`Fm`,`M`,`N`,`A`,`A'`,`B`,`Cc`,`b`,`u`,`c`,
                  `D0`,`E`,`m`,`v`,`n`,`x`,`y`] mp_tac fagt_11_17_aux_cmp >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  conj_tac
  >- (`?x. x IN C.hom B D0 /\ Fm B D0 x = bs` by metis_tac[] >>
      `?y. y IN C.hom Cc E /\ Fm Cc E y = cs` by metis_tac[] >>
      qexistsl_tac [`x`,`y`] >> asm_rewrite_tac[] >>
      first_x_assum (qspecl_then [`x`,`y`] mp_tac) >> asm_rewrite_tac[]) >>
  qx_genl_tac [`x`,`y`,`x'`,`y'`] >> strip_tac >>
  `Fm B D0 x = Fm B D0 x' /\ Fm Cc E y = Fm Cc E y'` by
    (first_x_assum irule >>
     `Fm B D0 x IN D.hom (Fo B) (Fo D0) /\ Fm B D0 x' IN D.hom (Fo B) (Fo D0) /\
      Fm Cc E y IN D.hom (Fo Cc) (Fo E) /\ Fm Cc E y' IN D.hom (Fo Cc) (Fo E)` by
       metis_tac[] >>
     asm_rewrite_tac[] >>
     first_assum (qspecl_then [`x`,`y`] mp_tac) >>
     first_x_assum (qspecl_then [`x'`,`y'`] mp_tac) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 11.17: an equivalence into C gives one into the tagged category *)
Theorem fagt_11_17_aux_teq:
  !C D Fo Fm. equiv_fun C D Fo Fm ==>
    equiv_fun C (tag_cat D) Fo (\P Q h. (Fo P,(Fm P Q h,Fo Q)))
Proof
  rpt gen_tac >> rewrite_tac[equiv_fun_def] >> strip_tac >>
  simp_tac (srw_ss()) [fagt_11_11_aux_1, fagt_11_11_aux_5, PULL_EXISTS] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[])
  >- (rpt strip_tac >>
      `BIJ (Fm A B) (C.hom A B) (D.hom (Fo A) (Fo B))` by
        (first_x_assum irule >> asm_rewrite_tac[]) >>
      pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
      simp[BIJ_DEF, INJ_DEF, SURJ_DEF, fagt_11_11_aux_1, PULL_EXISTS]) >>
  first_assum ACCEPT_TAC
QED

(* aux for 11.17: the AGraphs_ATG part *)
Theorem fagt_11_17_aux_p2:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph) A A' f.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    A IN (AGraphs_ATG DSIG Sd zc TG).obj /\ A' IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    f IN (AGraphs_ATG DSIG Sd zc TG).hom A A' ==>
    ?B Cc b u c.
      is_initial_pushout (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG)
        A A' f B Cc b u c
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG DSIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`] mp_tac fagt_11_11_aux_31 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule fagt_11_17_aux_teq >> strip_tac >>
  `is_attr_graph_sig (agsig_G TG : ('o + 's agsig_op, 's) alg_sig)
     (dsig_lift DSIG)` by metis_tac[fagt_11_3_c0] >>
  qabbrev_tac `D = tag_cat (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
                    ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)` >>
  `is_category D` by
    (qunabbrev_tac `D` >> irule fagt_11_11_aux_3 >>
     simp[fagt_11_2_cat_def, fagt_A_3_c6]) >>
  `is_weak_adhesive_hlr_category D (agsig_M (agsig_G TG) (dsig_lift DSIG))` by
    (irule fagt_6_4_aux_adh_weak >> qunabbrev_tac `D` >>
     irule fagt_11_11_aux_17 >> asm_rewrite_tac[]) >>
  qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`D`,`(ffun DSIG Sd zc TG).fobj`,
               `\P Q h. ((ffun DSIG Sd zc TG).fobj P,
                         ((ffun DSIG Sd zc TG).fmor P Q h,(ffun DSIG Sd zc TG).fobj Q))`,
               `agraphs_atg_M DSIG Sd zc TG`,
               `agsig_M (agsig_G TG : ('o + 's agsig_op, 's) alg_sig) (dsig_lift DSIG)`,
               `A`,`A'`,`f`] mp_tac fagt_11_17_aux_back >>
  impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
  asm_rewrite_tac[] >> conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`P`,`Q`,`h`] mp_tac fagt_11_11_aux_29 >>
      impl_tac >- asm_rewrite_tac[] >> disch_then SUBST1_TAC >>
      asm_simp_tac (srw_ss()) [ffun_def]) >>
  rpt strip_tac >> qunabbrev_tac `D` >>
  irule fagt_11_17_aux_p1 >> asm_rewrite_tac[]
QED

(* Lem 11.17 p235 l37 | deps: Def 6.1, Def 11.1, Def 11.2, Def 11.5, Thm 11.3, Thm 11.11, Lem 11.8, Claim 2.25-c1, Claim 2.25(2), Claim 6.5-c1 | proof: own *)
Theorem fagt_11_17:
  (!(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) A' f.
     INFINITE univ(:'a) /\
     is_attr_graph_sig GSIG DSIG /\ is_well_structured GSIG DSIG /\
     f IN (tag_cat (AGSIG_Alg GSIG DSIG)).hom A A' ==>
     ?B Cc b u c.
       is_initial_pushout (tag_cat (AGSIG_Alg GSIG DSIG)) (agsig_M GSIG DSIG)
         A A' f B Cc b u c) /\
  (!(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph) A A' f.
     INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
     (!s. s IN DSIG.sorts ==> zc s = s) /\
     DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
     DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
     DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
     A IN (AGraphs_ATG DSIG Sd zc TG).obj /\ A' IN (AGraphs_ATG DSIG Sd zc TG).obj /\
     f IN (AGraphs_ATG DSIG Sd zc TG).hom A A' ==>
     ?B Cc b u c.
       is_initial_pushout (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG)
         A A' f B Cc b u c)
Proof
  conj_tac
  >- (rpt strip_tac >> irule fagt_11_17_aux_p1 >> asm_rewrite_tac[]) >>
  rpt gen_tac >> strip_tac >> irule fagt_11_17_aux_p2 >> asm_rewrite_tac[]
QED
