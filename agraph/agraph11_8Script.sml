Theory agraph11_8

Ancestors agraph11_7 agraph11_5 catA_1b catA_3 hlr4_1b graph2_3 graph2_2 algB_11_2 algB_11_1 algB_9 algB_8 algB_7 algB_1 catA_1 pred_set list

(* aux for 11.8: an argument list of the right arity over a family of carriers *)
Definition agpo_args_def:
  agpo_args (Ac : 's -> 'a set) w (xs : 'a list) <=>
    LENGTH xs = LENGTH w /\ !i. i < LENGTH w ==> EL i xs IN Ac (EL i w)
End

(* aux for 11.8: a family of maps applied to an argument list *)
Definition agpo_map_def:
  agpo_map (h : 's -> 'a -> 'b) w (xs : 'a list) =
    GENLIST (\i. h (EL i w) (EL i xs)) (LENGTH w)
End

(* aux for 11.8: the graph of the operations of the pushout object *)
Definition agpo_rel_def:
  agpo_rel SIG (B : ('a,'o,'s) alg) (Cc : ('a,'o,'s) alg) n g op args d <=>
    (?w s cs. op IN SIG.ops (w,s) /\ agpo_args Cc.carrier w cs /\
              args = agpo_map n w cs /\ d = n s (Cc.opfn op cs)) \/
    (?w s bs. op IN SIG.ops (w,s) /\ agpo_args B.carrier w bs /\
              args = agpo_map g w bs /\ d = g s (B.opfn op bs))
End

(* aux for 11.8: the pushout object *)
Definition agpo_alg_def:
  agpo_alg SIG (B : ('a,'o,'s) alg) (Cc : ('a,'o,'s) alg) Dc n g =
    <| carrier := Dc ;
       opfn := (\op args. if ?d. agpo_rel SIG B Cc n g op args d
                          then @d. agpo_rel SIG B Cc n g op args d else ARB) |>
End

(* aux for 11.8: what the construction uses of the componentwise pushouts *)
Definition agpo_sq_def:
  agpo_sq (Ac : 's -> 'a set) Bc Cc Dc (m : 's -> 'a -> 'a) (f : 's -> 'a -> 'a)
          (n : 's -> 'a -> 'a) (g : 's -> 'a -> 'a) <=>
    (!s a. a IN Ac s ==> m s a IN Bc s) /\
    (!s a. a IN Ac s ==> f s a IN Cc s) /\
    (!s c. c IN Cc s ==> n s c IN Dc s) /\
    (!s b. b IN Bc s ==> g s b IN Dc s) /\
    (!s c. c NOTIN Cc s ==> n s c = ARB) /\
    (!s b. b NOTIN Bc s ==> g s b = ARB) /\
    (!s a. a IN Ac s ==> g s (m s a) = n s (f s a)) /\
    (!s c c'. c IN Cc s /\ c' IN Cc s /\ n s c = n s c' ==> c = c') /\
    (!s z. z IN Dc s ==> (?b. b IN Bc s /\ g s b = z) \/ (?c. c IN Cc s /\ n s c = z)) /\
    (!s b c. b IN Bc s /\ c IN Cc s /\ g s b = n s c ==>
             ?a. a IN Ac s /\ m s a = b /\ f s a = c) /\
    (!s b b'. b IN Bc s /\ b' IN Bc s /\ g s b = g s b' /\ b <> b' ==>
              ?a. a IN Ac s /\ m s a = b)
End

(* aux for 11.8: a homomorphism on an operation *)
Theorem fagt_11_8_aux_1:
  !SIG (A : ('a,'o,'s) alg) (B : ('a,'o,'s) alg) h op w s xs.
    is_hom SIG A B h /\ op IN SIG.ops (w,s) /\ agpo_args A.carrier w xs ==>
    h s (A.opfn op xs) = B.opfn op (agpo_map h w xs) /\
    A.opfn op xs IN A.carrier s /\
    agpo_args B.carrier w (agpo_map h w xs)
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_B_8_def, agpo_args_def, agpo_map_def, EL_GENLIST] >>
  qpat_x_assum `is_alg SIG A` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
  metis_tac[]
QED

(* aux for 11.8: an algebra is closed under its operations *)
Theorem fagt_11_8_aux_2:
  !SIG (A : ('a,'o,'s) alg) op w s xs.
    is_alg SIG A /\ op IN SIG.ops (w,s) /\ agpo_args A.carrier w xs ==>
    A.opfn op xs IN A.carrier s
Proof
  rw[fagt_B_7_def, agpo_args_def] >> metis_tac[]
QED

(* aux for 11.8: componentwise preimages give a preimage list *)
Theorem fagt_11_8_aux_3:
  !(Ac : 's -> 'a set) (m : 's -> 'a -> 'a) (f : 's -> 'a -> 'a) w bs cs.
    LENGTH bs = LENGTH w /\ LENGTH cs = LENGTH w /\
    (!i. i < LENGTH w ==>
         ?a. a IN Ac (EL i w) /\ m (EL i w) a = EL i bs /\ f (EL i w) a = EL i cs) ==>
    ?xs. agpo_args Ac w xs /\ bs = agpo_map m w xs /\ cs = agpo_map f w xs
Proof
  rpt strip_tac >>
  fs[GSYM RIGHT_EXISTS_IMP_THM, SKOLEM_THM] >>
  qexists_tac `GENLIST f' (LENGTH w)` >>
  simp[agpo_args_def, agpo_map_def, LIST_EQ_REWRITE, EL_GENLIST]
QED

(* aux for 11.8: mapping twice *)
Theorem fagt_11_8_aux_4:
  !(Ac : 's -> 'a set) (h : 's -> 'a -> 'a) (y : 's -> 'a -> 'a) (z : 's -> 'a -> 'a) w xs.
    agpo_args Ac w xs /\ (!s a. a IN Ac s ==> y s (h s a) = z s a) ==>
    agpo_map y w (agpo_map h w xs) = agpo_map z w xs
Proof
  rw[agpo_args_def, agpo_map_def, LIST_EQ_REWRITE, EL_GENLIST]
QED

(* aux for 11.8: mapping keeps argument lists *)
Theorem fagt_11_8_aux_15:
  !(Ac : 's -> 'a set) (h : 's -> 'a -> 'a) (Bc : 's -> 'a set) w xs.
    agpo_args Ac w xs /\ (!s a. a IN Ac s ==> h s a IN Bc s) ==>
    agpo_args Bc w (agpo_map h w xs)
Proof
  rw[agpo_args_def, agpo_map_def, LIST_EQ_REWRITE, EL_GENLIST]
QED

(* aux for 11.8: the induced map of a pushout in Sets, pointwise *)
Theorem fagt_11_8_aux_8:
  !(A : 'a set) B C D (m : 'a -> 'a) f (n : 'a -> 'a) g X (k : 'a -> 'a) (l : 'a -> 'a).
    is_pushout Sets (A,B,C,D) (m,f) (n,g) /\
    (!b. b IN B ==> k b IN X) /\ (!c. c IN C ==> l c IN X) /\
    (!a. a IN A ==> k (m a) = l (f a)) ==>
    ?x. (!d. d IN D ==> x d IN X) /\ (!d. d NOTIN D ==> x d = ARB) /\
        (!b. b IN B ==> x (g b) = k b) /\ (!c. c IN C ==> x (n c) = l c)
Proof
  rpt strip_tac >>
  drule fagt_4_2_aux_po >> strip_tac >>
  `(!a. a IN A ==> m a IN B) /\ (!a. a IN A ==> f a IN C) /\
   (!b. b IN B ==> g b IN D) /\ (!c. c IN C ==> n c IN D)` by
    metis_tac[fagt_4_2_aux_hom_in] >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_x_assum (qspecl_then [`X`, `\b. if b IN B then k b else ARB`,
                              `\c. if c IN C then l c else ARB`] mp_tac) >>
  impl_tac >- (simp[Sets_def, FUN_EQ_THM] >> rw[]) >>
  disch_then (strip_assume_tac o CONJUNCT1 o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  qexists_tac `x` >>
  rpt (qpat_x_assum `Sets.comp _ _ _ x _ = _` mp_tac) >>
  qpat_x_assum `x IN _` mp_tac >>
  rpt (qpat_x_assum `_ IN Sets.hom _ _` kall_tac) >>
  rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = _` kall_tac) >>
  simp[Sets_def, FUN_EQ_THM] >> metis_tac[]
QED

(* aux for 11.8: two maps out of a pushout in Sets that agree on B and C agree *)
Theorem fagt_11_8_aux_13:
  !(A : 'a set) B C D (m : 'a -> 'a) f (n : 'a -> 'a) g X (x : 'a -> 'a) (y : 'a -> 'a).
    is_pushout Sets (A,B,C,D) (m,f) (n,g) /\
    (!d. d IN D ==> x d IN X) /\ (!d. d IN D ==> y d IN X) /\
    (!b. b IN B ==> x (g b) = y (g b)) /\ (!c. c IN C ==> x (n c) = y (n c)) ==>
    !d. d IN D ==> x d = y d
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_4_2_aux_po >> strip_tac >>
  `(!a. a IN A ==> m a IN B) /\ (!a. a IN A ==> f a IN C) /\
   (!b. b IN B ==> g b IN D) /\ (!c. c IN C ==> n c IN D)` by
    metis_tac[fagt_4_2_aux_hom_in] >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_x_assum (qspecl_then [`X`, `\b. if b IN B then x (g b) else ARB`,
                              `\c. if c IN C then x (n c) else ARB`] mp_tac) >>
  impl_tac >- (simp[Sets_def, FUN_EQ_THM] >> rw[]) >>
  disch_then (assume_tac o CONJUNCT2 o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  first_x_assum (qspecl_then [`\d. if d IN D then x d else ARB`,
                              `\d. if d IN D then y d else ARB`] mp_tac) >>
  rpt (qpat_x_assum `_ IN Sets.hom _ _` kall_tac) >>
  rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = _` kall_tac) >>
  impl_tac >- (simp[Sets_def, FUN_EQ_THM] >> rw[]) >>
  simp[FUN_EQ_THM] >> metis_tac[]
QED

(* aux for 11.8: a pushout in Sets is jointly surjective *)
Theorem fagt_11_8_aux_5:
  !(A : 'a set) B C D (m : 'a -> 'a) f (n : 'a -> 'a) g z.
    is_pushout Sets (A,B,C,D) (m,f) (n,g) /\ z IN D ==>
    (?b. b IN B /\ g b = z) \/ (?c. c IN C /\ n c = z)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_4_2_aux_po >> strip_tac >>
  `(!b. b IN B ==> g b IN D) /\ (!c. c IN C ==> n c IN D)` by
    metis_tac[fagt_4_2_aux_hom_in] >>
  qabbrev_tac `D' = {z | z IN D /\ ((?b. b IN B /\ g b = z) \/ (?c. c IN C /\ n c = z))}` >>
  qspecl_then [`A`,`B`,`C`,`D`,`m`,`f`,`n`,`g`,`D'`,`g`,`n`] mp_tac fagt_11_8_aux_8 >>
  impl_tac >- (simp[Abbr `D'`] >> metis_tac[]) >> strip_tac >>
  `!d. d IN D' ==> d IN D` by simp[Abbr `D'`] >>
  qspecl_then [`A`,`B`,`C`,`D`,`m`,`f`,`n`,`g`,`D`,`x`,`\d. d`] mp_tac fagt_11_8_aux_13 >>
  impl_tac >- simp[] >>
  disch_then (qspec_then `z` mp_tac) >> simp[] >> strip_tac >>
  `z IN D'` by metis_tac[] >>
  pop_assum mp_tac >> simp[Abbr `D'`]
QED

(* aux for 11.8: a pushout in Sets of an injective map is injective *)
Theorem fagt_11_8_aux_6:
  !(A : 'a set) B C D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    is_pushout Sets (A,B,C,D) (m,f) (n,g) /\ INJ m A B ==> INJ n C D
Proof
  rpt strip_tac >>
  drule fagt_4_2_aux_po >> strip_tac >>
  `(!c. c IN C ==> n c IN D) /\ (!a. a IN A ==> f a IN C)` by
    metis_tac[fagt_4_2_aux_hom_in] >>
  simp[INJ_DEF] >> rpt strip_tac >>
  rename1 `n c1 = n c2` >>
  qabbrev_tac `k0 = \b. if ?a. a IN A /\ m a = b then f (@a. a IN A /\ m a = b) else c1` >>
  `!a. a IN A ==> k0 (m a) = f a` by
    (rw[Abbr `k0`] >- (SELECT_ELIM_TAC >> fs[INJ_DEF] >> metis_tac[]) >> metis_tac[]) >>
  `!b. k0 b IN C` by
    (rw[Abbr `k0`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  qpat_x_assum `Abbrev _` kall_tac >>
  qspecl_then [`A`,`B`,`C`,`D`,`m`,`f`,`n`,`g`,`C`,`k0`,`\c. c`] mp_tac fagt_11_8_aux_8 >>
  simp[] >> strip_tac >> metis_tac[]
QED

(* aux for 11.8: a pushout in Sets of a bijective map is bijective *)
Theorem fagt_11_8_aux_7:
  !(A : 'a set) B C D (m : 'a -> 'a) f (n : 'a -> 'a) g.
    is_pushout Sets (A,B,C,D) (m,f) (n,g) /\ BIJ m A B ==> BIJ n C D
Proof
  rpt strip_tac >>
  `INJ n C D` by metis_tac[fagt_11_8_aux_6, BIJ_DEF] >>
  drule fagt_4_2_aux_po >> strip_tac >>
  `!a. a IN A ==> f a IN C` by metis_tac[fagt_4_2_aux_hom_in] >>
  simp[BIJ_DEF, SURJ_DEF] >> conj_tac >- fs[INJ_DEF] >>
  rpt strip_tac >>
  `(?b. b IN B /\ g b = x) \/ (?c. c IN C /\ n c = x)` by
    (irule fagt_11_8_aux_5 >> metis_tac[])
  >- (`?a. a IN A /\ m a = b` by (fs[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
      metis_tac[]) >>
  metis_tac[]
QED

(* aux for 11.8: every argument list over D comes from C or from B *)
Theorem fagt_11_8_aux_9:
  !(Bc : 's -> 'a set) Cc Dc (n : 's -> 'a -> 'a) (g : 's -> 'a -> 'a) w args.
    (!s z. z IN Dc s ==>
           (?b. b IN Bc s /\ g s b = z) \/ (?c. c IN Cc s /\ n s c = z)) /\
    (LENGTH w = 1 \/
     !i z. i < LENGTH w /\ z IN Dc (EL i w) ==> ?c. c IN Cc (EL i w) /\ n (EL i w) c = z) /\
    agpo_args Dc w args ==>
    (?cs. agpo_args Cc w cs /\ args = agpo_map n w cs) \/
    (?bs. agpo_args Bc w bs /\ args = agpo_map g w bs)
Proof
  rpt gen_tac >> disch_tac >>
  `(!i. i < LENGTH w ==>
        ?c. c IN Cc (EL i w) /\ n (EL i w) c = EL i args /\ n (EL i w) c = EL i args) \/
   (!i. i < LENGTH w ==>
        ?b. b IN Bc (EL i w) /\ g (EL i w) b = EL i args /\ g (EL i w) b = EL i args)` by
    (fs[agpo_args_def]
     >- (`EL 0 args IN Dc (EL 0 w)` by simp[] >>
         simp[DECIDE ``i < 1 <=> i = 0n``] >> fs[] >> metis_tac[]) >>
     disj1_tac >> metis_tac[]) >>
  `LENGTH args = LENGTH w` by fs[agpo_args_def]
  >- (disj1_tac >>
      qspecl_then [`Cc`,`n`,`n`,`w`,`args`,`args`] mp_tac fagt_11_8_aux_3 >>
      simp[] >> metis_tac[]) >>
  disj2_tac >>
  qspecl_then [`Bc`,`g`,`g`,`w`,`args`,`args`] mp_tac fagt_11_8_aux_3 >>
  simp[] >> metis_tac[]
QED

(* aux for 11.8: composition and hom-sets of Alg, pointwise *)
Theorem fagt_11_8_aux_10:
  !SIG (B : ('a,'o,'s) alg) (D : ('a,'o,'s) alg) (X : ('a,'o,'s) alg) x g h.
    is_hom SIG B X h ==>
    ((Alg SIG).comp B D X x g = h <=>
     !s b. b IN B.carrier s ==> x s (g s b) = h s b)
Proof
  rw[fagt_B_9_def, FUN_EQ_THM, fagt_B_8_def] >> eq_tac >> rw[]
  >- (first_x_assum (qspecl_then [`s`,`b`] mp_tac) >> simp[]) >>
  rw[]
QED

(* aux for 11.8: commutation in Alg, pointwise *)
Theorem fagt_11_8_aux_14:
  !SIG (A : ('a,'o,'s) alg) (B : ('a,'o,'s) alg) (Cc : ('a,'o,'s) alg)
     (D : ('a,'o,'s) alg) m f n g.
    ((Alg SIG).comp A Cc D n f = (Alg SIG).comp A B D g m <=>
     !s a. a IN A.carrier s ==> g s (m s a) = n s (f s a))
Proof
  rw[fagt_B_9_def, FUN_EQ_THM] >> eq_tac >> rw[] >>
  first_x_assum (qspecl_then [`s`,`a`] mp_tac) >> simp[]
QED

(* aux for 11.8: a pushout of Alg from its pointwise description *)
Theorem fagt_11_8_aux_11:
  !SIG (A : ('a,'o,'s) alg) B Cc D m f n g.
    is_hom SIG A B m /\ is_hom SIG A Cc f /\ is_hom SIG B D g /\ is_hom SIG Cc D n /\
    (!s a. a IN A.carrier s ==> g s (m s a) = n s (f s a)) /\
    (!s z. z IN D.carrier s ==>
           (?b. b IN B.carrier s /\ g s b = z) \/ (?c. c IN Cc.carrier s /\ n s c = z)) /\
    (!(X : ('a,'o,'s) alg) h k. is_hom SIG B X h /\ is_hom SIG Cc X k /\
             (!s a. a IN A.carrier s ==> h s (m s a) = k s (f s a)) ==>
             ?x. is_hom SIG D X x /\
                 (!s b. b IN B.carrier s ==> x s (g s b) = h s b) /\
                 (!s c. c IN Cc.carrier s ==> x s (n s c) = k s c)) ==>
    is_pushout (Alg SIG) (A,B,Cc,D) (m,f) (n,g)
Proof
  rpt strip_tac >>
  `is_alg SIG A /\ is_alg SIG B /\ is_alg SIG Cc /\ is_alg SIG D` by fs[fagt_B_8_def] >>
  `!(P : ('a,'o,'s) alg) Q h. (P IN (Alg SIG).obj <=> is_alg SIG P) /\
           (h IN (Alg SIG).hom P Q <=> is_hom SIG P Q h)` by simp[fagt_B_9_def] >>
  asm_simp_tac bool_ss [fagt_2_16_def] >>
  conj_tac >- simp[fagt_11_8_aux_14] >>
  rpt strip_tac >>
  `!s a. a IN A.carrier s ==> h s (m s a) = k s (f s a)` by fs[fagt_11_8_aux_14] >>
  qpat_x_assum `!X h k. _` (qspecl_then [`X`,`h`,`k`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `x` >> simp[fagt_11_8_aux_10]) >>
  qx_genl_tac [`y`,`y'`] >> strip_tac >>
  `(!s b. b IN B.carrier s ==> y s (g s b) = h s b) /\
   (!s b. b IN B.carrier s ==> y' s (g s b) = h s b) /\
   (!s c. c IN Cc.carrier s ==> y s (n s c) = k s c) /\
   (!s c. c IN Cc.carrier s ==> y' s (n s c) = k s c)` by metis_tac[fagt_11_8_aux_10] >>
  simp[FUN_EQ_THM] >> qx_genl_tac [`s`,`d`] >>
  Cases_on `d IN D.carrier s`
  >- (first_x_assum drule >> strip_tac >> metis_tac[]) >>
  fs[fagt_B_8_def]
QED

(* aux for 11.8: steps 1-4, componentwise pushouts give a pushout *)
Theorem fagt_11_8_aux_12:
  !SIG (A : ('a,'o,'s) alg) B Cc D m f n g.
    is_hom SIG A B m /\ is_hom SIG A Cc f /\ is_hom SIG B D g /\ is_hom SIG Cc D n /\
    (!s. is_pushout Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                         (m s, f s) (n s, g s)) /\
    (!w s op. op IN SIG.ops (w,s) ==>
              LENGTH w = 1 \/
              !i. i < LENGTH w ==>
                  BIJ (m (EL i w)) (A.carrier (EL i w)) (B.carrier (EL i w))) ==>
    is_pushout (Alg SIG) (A,B,Cc,D) (m,f) (n,g)
Proof
  rpt strip_tac >>
  `is_alg SIG A /\ is_alg SIG B /\ is_alg SIG Cc /\ is_alg SIG D` by fs[fagt_B_8_def] >>
  (* 1 *)
  `!s a. a IN A.carrier s ==> g s (m s a) = n s (f s a)` by metis_tac[fagt_4_2_aux_po] >>
  `!s z. z IN D.carrier s ==>
         (?b. b IN B.carrier s /\ g s b = z) \/ (?c. c IN Cc.carrier s /\ n s c = z)` by
    metis_tac[fagt_11_8_aux_5] >>
  `!w s op args. op IN SIG.ops (w,s) /\ agpo_args D.carrier w args ==>
      (?cs. agpo_args Cc.carrier w cs /\ args = agpo_map n w cs) \/
      (?bs. agpo_args B.carrier w bs /\ args = agpo_map g w bs)` by
    (rpt strip_tac >>
     qspecl_then [`B.carrier`,`Cc.carrier`,`D.carrier`,`n`,`g`,`w`,`args`] mp_tac
       fagt_11_8_aux_9 >>
     impl_tac >- (
       simp[] >> first_x_assum drule >> strip_tac >> simp[] >> disj2_tac >>
       rpt strip_tac >>
       `BIJ (n (EL i w)) (Cc.carrier (EL i w)) (D.carrier (EL i w))` by
         metis_tac[fagt_11_8_aux_7] >>
       fs[BIJ_DEF, SURJ_DEF]) >>
     simp[]) >>
  match_mp_tac fagt_11_8_aux_11 >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `?x. !s. (!d. d IN D.carrier s ==> x s d IN X.carrier s) /\
           (!d. d NOTIN D.carrier s ==> x s d = ARB) /\
           (!b. b IN B.carrier s ==> x s (g s b) = h s b) /\
           (!c. c IN Cc.carrier s ==> x s (n s c) = k s c)` by
    (simp[GSYM SKOLEM_THM] >> gen_tac >>
     qspecl_then [`A.carrier s`,`B.carrier s`,`Cc.carrier s`,`D.carrier s`,
                  `m s`,`f s`,`n s`,`g s`,`X.carrier s`,`h s`,`k s`] mp_tac
       fagt_11_8_aux_8 >>
     impl_tac >- fs[fagt_B_8_def] >>
     strip_tac >> qexists_tac `x` >> simp[]) >>
  qexists_tac `x` >> simp[] >>
  (* 2, 3 *)
  `is_alg SIG X` by fs[fagt_B_8_def] >>
  simp[fagt_B_8_def] >> rpt strip_tac >>
  `agpo_args D.carrier w args` by simp[agpo_args_def] >>
  REWRITE_TAC [GSYM agpo_map_def] >>
  first_x_assum drule_all >> strip_tac
  >- (`n s (Cc.opfn op cs) = D.opfn op (agpo_map n w cs) /\
       Cc.opfn op cs IN Cc.carrier s` by metis_tac[fagt_11_8_aux_1] >>
      `k s (Cc.opfn op cs) = X.opfn op (agpo_map k w cs)` by metis_tac[fagt_11_8_aux_1] >>
      `agpo_map x w (agpo_map n w cs) = agpo_map k w cs` by
        (irule fagt_11_8_aux_4 >> qexists_tac `Cc.carrier` >> simp[]) >>
      metis_tac[]) >>
  `g s (B.opfn op bs) = D.opfn op (agpo_map g w bs) /\
   B.opfn op bs IN B.carrier s` by metis_tac[fagt_11_8_aux_1] >>
  `h s (B.opfn op bs) = X.opfn op (agpo_map h w bs)` by metis_tac[fagt_11_8_aux_1] >>
  `agpo_map x w (agpo_map g w bs) = agpo_map h w bs` by
    (irule fagt_11_8_aux_4 >> qexists_tac `B.carrier` >> simp[]) >>
  metis_tac[]
QED

(* aux for 11.8: an operation symbol has one arity *)
Theorem fagt_11_8_aux_16:
  !(SIG : ('o,'s) alg_sig) op w s w' s'.
    wf_sig SIG /\ op IN SIG.ops (w,s) /\ op IN SIG.ops (w',s') ==> w' = w /\ s' = s
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_B_1_def] >>
  first_x_assum (qspecl_then [`w`,`s`,`w'`,`s'`] mp_tac) >>
  simp[DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.8: a family of injective maps is injective on argument lists *)
Theorem fagt_11_8_aux_17:
  !(Cc : 's -> 'a set) (n : 's -> 'a -> 'a) w cs cs'.
    (!s c c'. c IN Cc s /\ c' IN Cc s /\ n s c = n s c' ==> c = c') /\
    agpo_args Cc w cs /\ agpo_args Cc w cs' /\ agpo_map n w cs = agpo_map n w cs' ==>
    cs = cs'
Proof
  rw[agpo_args_def, agpo_map_def, LIST_EQ_REWRITE, EL_GENLIST] >> metis_tac[]
QED

(* aux for 11.8: the two ways round the square agree on operations of A *)
Theorem fagt_11_8_aux_18:
  !SIG (A : ('a,'o,'s) alg) (B : ('a,'o,'s) alg) (Cc : ('a,'o,'s) alg) m f
     (n : 's -> 'a -> 'a) (g : 's -> 'a -> 'a) op w s xs.
    is_hom SIG A B m /\ is_hom SIG A Cc f /\
    (!s a. a IN A.carrier s ==> g s (m s a) = n s (f s a)) /\
    op IN SIG.ops (w,s) /\ agpo_args A.carrier w xs ==>
    g s (B.opfn op (agpo_map m w xs)) = n s (Cc.opfn op (agpo_map f w xs))
Proof
  rpt strip_tac >>
  `m s (A.opfn op xs) = B.opfn op (agpo_map m w xs) /\ A.opfn op xs IN A.carrier s` by
    metis_tac[fagt_11_8_aux_1] >>
  `f s (A.opfn op xs) = Cc.opfn op (agpo_map f w xs)` by metis_tac[fagt_11_8_aux_1] >>
  metis_tac[]
QED

(* aux for 11.8: argument lists over B and C that agree in D come from A *)
Theorem fagt_11_8_aux_19:
  !(Ac : 's -> 'a set) Bc Cc (m : 's -> 'a -> 'a) (f : 's -> 'a -> 'a)
     (n : 's -> 'a -> 'a) (g : 's -> 'a -> 'a) w bs cs.
    (!s b c. b IN Bc s /\ c IN Cc s /\ g s b = n s c ==>
             ?a. a IN Ac s /\ m s a = b /\ f s a = c) /\
    agpo_args Bc w bs /\ agpo_args Cc w cs /\ agpo_map g w bs = agpo_map n w cs ==>
    ?xs. agpo_args Ac w xs /\ bs = agpo_map m w xs /\ cs = agpo_map f w xs
Proof
  rpt strip_tac >> match_mp_tac fagt_11_8_aux_3 >>
  fs[agpo_args_def, agpo_map_def, LIST_EQ_REWRITE, EL_GENLIST]
QED

(* aux for 11.8: two different argument lists over B that agree in D come from A *)
Theorem fagt_11_8_aux_20:
  !(Ac : 's -> 'a set) Bc (m : 's -> 'a -> 'a) (g : 's -> 'a -> 'a) w bs bs'.
    (!s b b'. b IN Bc s /\ b' IN Bc s /\ g s b = g s b' /\ b <> b' ==>
              ?a. a IN Ac s /\ m s a = b) /\
    (LENGTH w = 1 \/
     !i. i < LENGTH w ==> BIJ (m (EL i w)) (Ac (EL i w)) (Bc (EL i w))) /\
    agpo_args Bc w bs /\ agpo_args Bc w bs' /\
    agpo_map g w bs = agpo_map g w bs' /\ bs <> bs' ==>
    ?xs. agpo_args Ac w xs /\ bs = agpo_map m w xs
Proof
  rpt gen_tac >> strip_tac >>
  (`LENGTH bs = LENGTH w` by fs[agpo_args_def] >>
   `!i. i < LENGTH w ==>
       ?a. a IN Ac (EL i w) /\ m (EL i w) a = EL i bs /\ m (EL i w) a = EL i bs`
    suffices_by (
      strip_tac >>
      qspecl_then [`Ac`,`m`,`m`,`w`,`bs`,`bs`] mp_tac fagt_11_8_aux_3 >>
      impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> metis_tac[]))
  >- (fs[agpo_args_def, agpo_map_def, LIST_EQ_REWRITE, EL_GENLIST,
         DECIDE ``i < 1 <=> i = 0n``] >> rfs[] >> metis_tac[]) >>
  rpt strip_tac >>
  `EL i bs IN Bc (EL i w)` by fs[agpo_args_def] >>
  `BIJ (m (EL i w)) (Ac (EL i w)) (Bc (EL i w))` by simp[] >>
  fs[BIJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 11.8: the hypotheses of the construction *)
Definition agpo_hyp_def:
  agpo_hyp SIG (A : ('a,'o,'s) alg) (B : ('a,'o,'s) alg) (Cc : ('a,'o,'s) alg)
           Dc m f n g <=>
    wf_sig SIG /\ is_hom SIG A B m /\ is_hom SIG A Cc f /\
    agpo_sq A.carrier B.carrier Cc.carrier Dc m f n g /\
    (!w s op. op IN SIG.ops (w,s) ==>
              LENGTH w = 1 \/
              !i. i < LENGTH w ==>
                  BIJ (m (EL i w)) (A.carrier (EL i w)) (B.carrier (EL i w)))
End

(* aux for 11.8: step 7, an argument list from B and from C *)
Theorem fagt_11_8_aux_21:
  !SIG (A : ('a,'o,'s) alg) B Cc Dc m f n g op w s bs cs.
    agpo_hyp SIG A B Cc Dc m f n g /\ op IN SIG.ops (w,s) /\
    agpo_args B.carrier w bs /\ agpo_args Cc.carrier w cs /\
    agpo_map g w bs = agpo_map n w cs ==>
    g s (B.opfn op bs) = n s (Cc.opfn op cs)
Proof
  rpt strip_tac >> fs[agpo_hyp_def, agpo_sq_def] >>
  qspecl_then [`A.carrier`,`B.carrier`,`Cc.carrier`,`m`,`f`,`n`,`g`,`w`,`bs`,`cs`]
    mp_tac fagt_11_8_aux_19 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> rw[] >>
  irule fagt_11_8_aux_18 >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

(* aux for 11.8: step 7, two argument lists from B *)
Theorem fagt_11_8_aux_22:
  !SIG (A : ('a,'o,'s) alg) B Cc Dc m f n g op w s bs bs'.
    agpo_hyp SIG A B Cc Dc m f n g /\ op IN SIG.ops (w,s) /\
    agpo_args B.carrier w bs /\ agpo_args B.carrier w bs' /\
    agpo_map g w bs = agpo_map g w bs' ==>
    g s (B.opfn op bs) = g s (B.opfn op bs')
Proof
  rpt strip_tac >> Cases_on `bs = bs'` >- simp[] >>
  fs[agpo_hyp_def, agpo_sq_def] >>
  `LENGTH w = 1 \/
   !i. i < LENGTH w ==> BIJ (m (EL i w)) (A.carrier (EL i w)) (B.carrier (EL i w))` by
    metis_tac[] >>
  (qspecl_then [`A.carrier`,`B.carrier`,`m`,`g`,`w`,`bs`,`bs'`] mp_tac fagt_11_8_aux_20 >>
   impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
   qspecl_then [`A.carrier`,`B.carrier`,`m`,`g`,`w`,`bs'`,`bs`] mp_tac fagt_11_8_aux_20 >>
   impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
   rpt strip_tac >>
   rename1 `bs' = agpo_map m w ys` >>
   rename1 `bs = agpo_map m w xs` >>
   `!(zs : 'a list). agpo_args A.carrier w zs ==>
       agpo_map g w (agpo_map m w zs) = agpo_map n w (agpo_map f w zs) /\
       agpo_args Cc.carrier w (agpo_map f w zs)` by
     (rpt strip_tac
      >- (`agpo_map g w (agpo_map m w zs) = agpo_map (\s a. g s (m s a)) w zs /\
           agpo_map n w (agpo_map f w zs) = agpo_map (\s a. g s (m s a)) w zs`
            suffices_by simp[] >>
          conj_tac >> irule fagt_11_8_aux_4 >> qexists_tac `A.carrier` >> simp[]) >>
      irule fagt_11_8_aux_15 >> qexists_tac `A.carrier` >> simp[]) >>
   `agpo_map f w xs = agpo_map f w ys` by
     (irule fagt_11_8_aux_17 >> qexistsl_tac [`Cc.carrier`,`n`,`w`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
   `g s (B.opfn op (agpo_map m w xs)) = n s (Cc.opfn op (agpo_map f w xs)) /\
    g s (B.opfn op (agpo_map m w ys)) = n s (Cc.opfn op (agpo_map f w ys))` by
     (conj_tac >> irule fagt_11_8_aux_18 >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
   metis_tac[])
QED

(* aux for 11.8: step 7, the operations of the pushout object are well defined *)
Theorem fagt_11_8_aux_23:
  !SIG (A : ('a,'o,'s) alg) B Cc Dc m f n g op args d d'.
    agpo_hyp SIG A B Cc Dc m f n g /\
    agpo_rel SIG B Cc n g op args d /\ agpo_rel SIG B Cc n g op args d' ==> d = d'
Proof
  rpt gen_tac >> strip_tac >>
  `wf_sig SIG /\
   !s c c'. c IN Cc.carrier s /\ c' IN Cc.carrier s /\ n s c = n s c' ==> c = c'` by
    (fs[agpo_hyp_def, agpo_sq_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[agpo_rel_def] >>
  `w' = w /\ s' = s` by metis_tac[fagt_11_8_aux_16] >> rw[]
  >- (`cs = cs'` suffices_by simp[] >>
      irule fagt_11_8_aux_17 >> qexistsl_tac [`Cc.carrier`,`n`,`w`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[])
  >- (irule EQ_SYM >> irule fagt_11_8_aux_21 >> metis_tac[])
  >- (irule fagt_11_8_aux_21 >> metis_tac[])
  >> irule fagt_11_8_aux_22 >> metis_tac[]
QED

(* aux for 11.8: the operations of the pushout object on lists from C and from B *)
Theorem fagt_11_8_aux_24:
  !SIG (A : ('a,'o,'s) alg) B Cc Dc m f n g op w s.
    agpo_hyp SIG A B Cc Dc m f n g /\ op IN SIG.ops (w,s) ==>
    (!cs. agpo_args Cc.carrier w cs ==>
          (agpo_alg SIG B Cc Dc n g).opfn op (agpo_map n w cs) = n s (Cc.opfn op cs)) /\
    (!bs. agpo_args B.carrier w bs ==>
          (agpo_alg SIG B Cc Dc n g).opfn op (agpo_map g w bs) = g s (B.opfn op bs))
Proof
  rpt gen_tac >> strip_tac >> conj_tac >> rpt strip_tac
  >- (`agpo_rel SIG B Cc n g op (agpo_map n w cs) (n s (Cc.opfn op cs))` by
        (simp[agpo_rel_def] >> metis_tac[]) >>
      simp[agpo_alg_def] >> IF_CASES_TAC
      >- (SELECT_ELIM_TAC >> metis_tac[fagt_11_8_aux_23]) >>
      metis_tac[]) >>
  `agpo_rel SIG B Cc n g op (agpo_map g w bs) (g s (B.opfn op bs))` by
    (simp[agpo_rel_def] >> metis_tac[]) >>
  simp[agpo_alg_def] >> IF_CASES_TAC
  >- (SELECT_ELIM_TAC >> metis_tac[fagt_11_8_aux_23]) >>
  metis_tac[]
QED

(* aux for 11.8: the operations of the pushout object are defined on lists over D only *)
Theorem fagt_11_8_aux_25:
  !SIG (A : ('a,'o,'s) alg) B Cc Dc m f n g op args d.
    agpo_hyp SIG A B Cc Dc m f n g /\ agpo_rel SIG B Cc n g op args d ==>
    ?w s. op IN SIG.ops (w,s) /\ agpo_args Dc w args
Proof
  rpt gen_tac >> strip_tac >>
  `(!s c. c IN Cc.carrier s ==> n s c IN Dc s) /\
   (!s b. b IN B.carrier s ==> g s b IN Dc s)` by
    (fs[agpo_hyp_def, agpo_sq_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[agpo_rel_def] >> qexistsl_tac [`w`,`s`] >> simp[] >>
  irule fagt_11_8_aux_15 >> metis_tac[]
QED

(* aux for 11.8: every argument list over D comes from C or from B, for the construction *)
Theorem fagt_11_8_aux_26:
  !SIG (A : ('a,'o,'s) alg) B Cc Dc m f n g op w s args.
    agpo_hyp SIG A B Cc Dc m f n g /\ op IN SIG.ops (w,s) /\ agpo_args Dc w args ==>
    (?cs. agpo_args Cc.carrier w cs /\ args = agpo_map n w cs) \/
    (?bs. agpo_args B.carrier w bs /\ args = agpo_map g w bs)
Proof
  rpt gen_tac >> strip_tac >>
  match_mp_tac fagt_11_8_aux_9 >> qexists_tac `Dc` >>
  fs[agpo_hyp_def, agpo_sq_def] >>
  first_x_assum drule >> strip_tac >> simp[] >> disj2_tac >>
  rpt strip_tac >>
  `BIJ (m (EL i w)) (A.carrier (EL i w)) (B.carrier (EL i w))` by simp[] >>
  `(?b. b IN B.carrier (EL i w) /\ g (EL i w) b = z) \/
   (?c. c IN Cc.carrier (EL i w) /\ n (EL i w) c = z)` by metis_tac[]
  >- (`?a. a IN A.carrier (EL i w) /\ m (EL i w) a = b` by
        (fs[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
      metis_tac[]) >>
  metis_tac[]
QED

(* aux for 11.8: steps 6-7, the pushout object is an algebra *)
Theorem fagt_11_8_aux_27:
  !SIG (A : ('a,'o,'s) alg) B Cc Dc m f n g.
    agpo_hyp SIG A B Cc Dc m f n g ==> is_alg SIG (agpo_alg SIG B Cc Dc n g)
Proof
  rpt strip_tac >>
  `(agpo_alg SIG B Cc Dc n g).carrier = Dc` by simp[agpo_alg_def] >>
  `is_alg SIG B /\ is_alg SIG Cc` by fs[agpo_hyp_def, fagt_B_8_def] >>
  `(!s c. c IN Cc.carrier s ==> n s c IN Dc s) /\
   (!s b. b IN B.carrier s ==> g s b IN Dc s) /\
   (!s z. z IN Dc s ==> (?b. b IN B.carrier s /\ g s b = z) \/
                        (?c. c IN Cc.carrier s /\ n s c = z))` by
    (fs[agpo_hyp_def, agpo_sq_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [fagt_B_7_def] >> rpt conj_tac
  >- (rpt strip_tac >> simp[EXTENSION] >> rpt strip_tac >>
      `B.carrier s = {} /\ Cc.carrier s = {}` by fs[fagt_B_7_def] >>
      CCONTR_TAC >> fs[] >> res_tac >> rfs[])
  >- (rpt strip_tac >>
      `agpo_args Dc w args` by simp[agpo_args_def] >>
      drule_all fagt_11_8_aux_26 >> strip_tac
      >- (`(agpo_alg SIG B Cc Dc n g).opfn op (agpo_map n w cs) = n s (Cc.opfn op cs)` by
            metis_tac[fagt_11_8_aux_24] >>
          `Cc.opfn op cs IN Cc.carrier s` by metis_tac[fagt_11_8_aux_2] >>
          metis_tac[]) >>
      `(agpo_alg SIG B Cc Dc n g).opfn op (agpo_map g w bs) = g s (B.opfn op bs)` by
        metis_tac[fagt_11_8_aux_24] >>
      `B.opfn op bs IN B.carrier s` by metis_tac[fagt_11_8_aux_2] >>
      metis_tac[]) >>
  rpt strip_tac >> simp[agpo_alg_def] >>
  IF_CASES_TAC >> simp[] >> fs[] >>
  drule_all fagt_11_8_aux_25 >> simp[agpo_args_def] >> metis_tac[]
QED

(* aux for 11.8: steps 8-9, n and g are homomorphisms into the pushout object *)
Theorem fagt_11_8_aux_28:
  !SIG (A : ('a,'o,'s) alg) B Cc Dc m f n g.
    agpo_hyp SIG A B Cc Dc m f n g ==>
    is_hom SIG Cc (agpo_alg SIG B Cc Dc n g) n /\
    is_hom SIG B (agpo_alg SIG B Cc Dc n g) g
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_11_8_aux_27 >> strip_tac >>
  `(agpo_alg SIG B Cc Dc n g).carrier = Dc` by simp[agpo_alg_def] >>
  `is_alg SIG B /\ is_alg SIG Cc` by fs[agpo_hyp_def, fagt_B_8_def] >>
  `(!s c. c IN Cc.carrier s ==> n s c IN Dc s) /\
   (!s b. b IN B.carrier s ==> g s b IN Dc s) /\
   (!s c. c NOTIN Cc.carrier s ==> n s c = ARB) /\
   (!s b. b NOTIN B.carrier s ==> g s b = ARB)` by
    (fs[agpo_hyp_def, agpo_sq_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [fagt_B_8_def, GSYM agpo_map_def] >>
  rpt strip_tac >>
  TRY (`agpo_args Cc.carrier w args` by simp[agpo_args_def] >>
       metis_tac[fagt_11_8_aux_24] >> NO_TAC) >>
  `agpo_args B.carrier w args` by simp[agpo_args_def] >>
  metis_tac[fagt_11_8_aux_24]
QED

(* aux for 11.8: the facts about a pushout in Sets along an injective map *)
Theorem fagt_11_8_aux_29:
  !SIG (A : ('a,'o,'s) alg) B Cc Dc m f n g.
    INFINITE univ(:'a) /\ wf_sig SIG /\ is_hom SIG A B m /\ is_hom SIG A Cc f /\
    (!s. INJ (m s) (A.carrier s) (B.carrier s)) /\
    (!w s op. op IN SIG.ops (w,s) ==>
              LENGTH w = 1 \/
              !i. i < LENGTH w ==>
                  BIJ (m (EL i w)) (A.carrier (EL i w)) (B.carrier (EL i w))) /\
    (!s. is_pushout Sets (A.carrier s, B.carrier s, Cc.carrier s, Dc s)
                         (m s, f s) (n s, g s)) ==>
    agpo_hyp SIG A B Cc Dc m f n g
Proof
  rpt strip_tac >> simp[agpo_hyp_def] >>
  `!s. INJ (n s) (Cc.carrier s) (Dc s) /\
       (!z. z IN Dc s ==> (?b. b IN B.carrier s /\ g s b = z) \/
                          (?c. c IN Cc.carrier s /\ n s c = z)) /\
       (!b c. b IN B.carrier s /\ c IN Cc.carrier s /\ g s b = n s c ==>
              ?!a. a IN A.carrier s /\ m s a = b /\ f s a = c) /\
       (!b1 b2. b1 IN B.carrier s /\ b2 IN B.carrier s /\ b1 <> b2 /\ g s b1 = g s b2 ==>
                b1 IN IMAGE (m s) (A.carrier s) /\ b2 IN IMAGE (m s) (A.carrier s))` by
    (gen_tac >> match_mp_tac fagt_4_2_aux_mpo >> simp[]) >>
  `!s. m s IN Sets.hom (A.carrier s) (B.carrier s) /\
       f s IN Sets.hom (A.carrier s) (Cc.carrier s) /\
       n s IN Sets.hom (Cc.carrier s) (Dc s) /\
       g s IN Sets.hom (B.carrier s) (Dc s) /\
       (!a. a IN A.carrier s ==> g s (m s a) = n s (f s a))` by
    (gen_tac >> match_mp_tac fagt_4_2_aux_po >> simp[]) >>
  qpat_x_assum `!s. is_pushout _ _ _ _` kall_tac >>
  fs[Sets_def, FORALL_AND_THM] >>
  simp[agpo_sq_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (fs[INJ_DEF] >> metis_tac[])
  >- (rpt strip_tac >>
      qpat_x_assum `!s b c. _ ==> ?!a. _` (qspecl_then [`s`,`b`,`c`] mp_tac) >>
      simp[EXISTS_UNIQUE_THM] >> metis_tac[])
  >> rpt strip_tac >>
  qpat_x_assum `!s b1 b2. _` (qspecl_then [`s`,`b`,`b'`] mp_tac) >>
  simp[] >> metis_tac[]
QED

(* aux for 11.8: steps 5-10, the construction *)
Theorem fagt_11_8_aux_30:
  !SIG (A : ('a,'o,'s) alg) B Cc m f.
    INFINITE univ(:'a) /\ wf_sig SIG /\ is_hom SIG A B m /\ is_hom SIG A Cc f /\
    (!s. INJ (m s) (A.carrier s) (B.carrier s)) /\
    (!w s op. op IN SIG.ops (w,s) ==>
              LENGTH w = 1 \/
              !i. i < LENGTH w ==>
                  BIJ (m (EL i w)) (A.carrier (EL i w)) (B.carrier (EL i w))) ==>
    ?D n g. is_pushout (Alg SIG) (A,B,Cc,D) (m,f) (n,g) /\
            !s. is_pushout Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                                (m s, f s) (n s, g s)
Proof
  rpt strip_tac >>
  (* 5, 6 *)
  `?Dc n g. !s. is_pushout Sets (A.carrier s, B.carrier s, Cc.carrier s, Dc s)
                                (m s, f s) (n s, g s)` by
    (simp[GSYM SKOLEM_THM] >> gen_tac >>
     `m s IN Sets.hom (A.carrier s) (B.carrier s) /\
      f s IN Sets.hom (A.carrier s) (Cc.carrier s)` by fs[fagt_B_8_def, Sets_def] >>
     `?D f' g'. spo (A.carrier s) (B.carrier s) (Cc.carrier s) (m s) (f s) D f' g'` by
       metis_tac[fagt_2_17_aux_sets] >>
     metis_tac[spo_sets_pushout]) >>
  (* 7, 8, 9 *)
  `agpo_hyp SIG A B Cc Dc m f n g` by
    (match_mp_tac fagt_11_8_aux_29 >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule fagt_11_8_aux_28 >> strip_tac >>
  qexistsl_tac [`agpo_alg SIG B Cc Dc n g`,`n`,`g`] >>
  `(agpo_alg SIG B Cc Dc n g).carrier = Dc` by simp[agpo_alg_def] >>
  (* 10 *)
  conj_tac >- (match_mp_tac fagt_11_8_aux_12 >> asm_simp_tac bool_ss [] >>
               first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss []
QED

(* aux for 11.8: an isomorphism of algebras is bijective on every carrier *)
Theorem fagt_11_8_aux_31:
  !SIG (A : ('a,'o,'s) alg) (B : ('a,'o,'s) alg) i.
    iso (Alg SIG) A B i ==>
    is_hom SIG A B i /\ !s. BIJ (i s) (A.carrier s) (B.carrier s)
Proof
  rw[fagt_A_9_def, fagt_B_9_def] >>
  fs[FUN_EQ_THM] >>
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> fs[fagt_B_8_def] >> metis_tac[]
QED

(* aux for 11.8: step 11, a pushout along such m is a componentwise pushout *)
Theorem fagt_11_8_aux_32:
  !SIG (A : ('a,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'a) /\ wf_sig SIG /\
    (!s. INJ (m s) (A.carrier s) (B.carrier s)) /\
    (!w s op. op IN SIG.ops (w,s) ==>
              LENGTH w = 1 \/
              !i. i < LENGTH w ==>
                  BIJ (m (EL i w)) (A.carrier (EL i w)) (B.carrier (EL i w))) /\
    is_pushout (Alg SIG) (A,B,Cc,D) (m,f) (n,g) ==>
    !s. is_pushout Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                        (m s, f s) (n s, g s)
Proof
  rpt strip_tac >>
  `is_hom SIG A B m /\ is_hom SIG A Cc f` by fs[fagt_2_16_def, fagt_B_9_def] >>
  qspecl_then [`SIG`,`A`,`B`,`Cc`,`m`,`f`] mp_tac fagt_11_8_aux_30 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`D0`,`n0`,`g0`] strip_assume_tac) >>
  qspecl_then [`Alg SIG`,`A`,`B`,`Cc`,`D0`,`D`,`m`,`f`,`n0`,`g0`,`n`,`g`] mp_tac
    (CONJUNCT1 fagt_A_18_c1) >>
  impl_tac >- simp[fagt_A_3_c6] >>
  disch_then (strip_assume_tac o CONJUNCT1 o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  drule fagt_11_8_aux_31 >> strip_tac >>
  `x s IN Sets.hom (D0.carrier s) (D.carrier s)` by fs[fagt_B_8_def, Sets_def] >>
  `iso Sets (D0.carrier s) (D.carrier s) (x s)` by simp[fagt_A_11_c1] >>
  qspecl_then [`Sets`,`A.carrier s`,`B.carrier s`,`Cc.carrier s`,`D0.carrier s`,
               `D.carrier s`,`m s`,`f s`,`n0 s`,`g0 s`,`x s`] mp_tac
    (CONJUNCT2 fagt_A_18_c1) >>
  impl_tac >- simp[fagt_2_12_c1] >>
  `Sets.comp (Cc.carrier s) (D0.carrier s) (D.carrier s) (x s) (n0 s) = n s /\
   Sets.comp (B.carrier s) (D0.carrier s) (D.carrier s) (x s) (g0 s) = g s` by
    (rpt (qpat_x_assum `(Alg SIG).comp _ _ _ _ _ = _` (SUBST1_TAC o SYM)) >>
     simp[fagt_B_9_def, Sets_def]) >>
  simp[]
QED

(* aux for 11.8: the union of an attributed graph structure signature is a signature *)
Theorem fagt_11_8_aux_33:
  !(GSIG : ('o,'s) alg_sig) DSIG.
    is_attr_graph_sig GSIG DSIG ==> wf_sig (agsig_union GSIG DSIG)
Proof
  rw[fagt_11_1_attr_def, fagt_11_1_def, fagt_B_1_def, fagt_11_2_def,
     fagt_B_1_ops_def] >>
  fs[DISJOINT_DEF, EXTENSION, SUBSET_DEF] >> metis_tac[]
QED

(* aux for 11.8: what m in M gives the construction *)
Theorem fagt_11_8_aux_34:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B m.
    is_attr_graph_sig GSIG DSIG /\ (A,(m,B)) IN agsig_M GSIG DSIG ==>
    is_hom (agsig_union GSIG DSIG) A B m /\
    (!s. INJ (m s) (A.carrier s) (B.carrier s)) /\
    (!w s op. op IN (agsig_union GSIG DSIG).ops (w,s) ==>
              LENGTH w = 1 \/
              !i. i < LENGTH w ==>
                  BIJ (m (EL i w)) (A.carrier (EL i w)) (B.carrier (EL i w)))
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_11_7_aux_2, fagt_11_2_cat_def, fagt_B_9_def] >> rpt conj_tac
  >- (gen_tac >> Cases_on `s IN GSIG.sorts` >- simp[] >>
      Cases_on `s IN DSIG.sorts` >- fs[BIJ_DEF] >>
      `A.carrier s = {}` by fs[fagt_B_8_def, fagt_B_7_def, fagt_11_2_def] >>
      simp[INJ_EMPTY]) >>
  simp[fagt_11_2_def] >> rpt strip_tac
  >- (fs[fagt_11_1_attr_def, fagt_11_1_def] >> metis_tac[]) >>
  disj2_tac >> rpt strip_tac >>
  `set w SUBSET DSIG.sorts` by
    (fs[fagt_11_1_attr_def, fagt_B_1_def] >> metis_tac[NOT_IN_EMPTY]) >>
  `EL i w IN DSIG.sorts` by (fs[SUBSET_DEF, MEM_EL] >> metis_tac[]) >>
  simp[]
QED

(* Lem 11.8 p226 l30 | deps: Def 11.5, Def 11.1, Def 11.2, Fact 2.17, Fact 2.20, Lem 11.7, Def A.17 | proof: book *)
Theorem fagt_11_8:
  (INFINITE univ(:'a) ==>
   !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc m f.
     is_attr_graph_sig GSIG DSIG /\
     (A,(m,B)) IN agsig_M GSIG DSIG /\ f IN (AGSIG_Alg GSIG DSIG).hom A Cc ==>
     ?D n g. is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g) /\
             (Cc,(n,D)) IN agsig_M GSIG DSIG) /\
  (!(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g.
     is_attr_graph_sig GSIG DSIG /\ (A,(m,B)) IN agsig_M GSIG DSIG /\
     f IN (AGSIG_Alg GSIG DSIG).hom A Cc /\
     g IN (AGSIG_Alg GSIG DSIG).hom B D /\ n IN (AGSIG_Alg GSIG DSIG).hom Cc D /\
     (AGSIG_Alg GSIG DSIG).comp A B D g m = (AGSIG_Alg GSIG DSIG).comp A Cc D n f ==>
     ((!s. is_pushout Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                           (m s, f s) (n s, g s)) ==>
      is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g)) /\
     (INFINITE univ(:'a) /\ is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g) ==>
      !s. is_pushout Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                          (m s, f s) (n s, g s))) /\
  (INFINITE univ(:'a) ==>
   !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g.
     is_attr_graph_sig GSIG DSIG /\
     is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g) /\
     (A,(m,B)) IN agsig_M GSIG DSIG ==>
     (Cc,(n,D)) IN agsig_M GSIG DSIG)
Proof
  `!(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g.
     is_attr_graph_sig GSIG DSIG /\ (A,(m,B)) IN agsig_M GSIG DSIG /\
     n IN (AGSIG_Alg GSIG DSIG).hom Cc D /\
     (!s. is_pushout Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                          (m s, f s) (n s, g s)) ==>
     (Cc,(n,D)) IN agsig_M GSIG DSIG` by
    (rpt strip_tac >> drule_all fagt_11_8_aux_34 >> strip_tac >>
     fs[fagt_11_7_aux_2] >>
     metis_tac[fagt_11_8_aux_6, fagt_11_8_aux_7]) >>
  rpt conj_tac >> rpt strip_tac
  >- ((* 5-10 *)
      drule_all fagt_11_8_aux_34 >> strip_tac >>
      drule fagt_11_8_aux_33 >> strip_tac >>
      qspecl_then [`agsig_union GSIG DSIG`,`A`,`B`,`Cc`,`m`,`f`] mp_tac
        fagt_11_8_aux_30 >>
      impl_tac >- (fs[fagt_11_2_cat_def, fagt_B_9_def] >> first_assum ACCEPT_TAC) >>
      strip_tac >> qexistsl_tac [`D`,`n`,`g`] >>
      conj_tac >- simp[fagt_11_2_cat_def] >>
      first_x_assum match_mp_tac >> qexistsl_tac [`A`,`B`,`m`,`f`,`g`] >>
      fs[fagt_2_16_def, fagt_11_2_cat_def])
  >- ((* 1-4 *)
      drule_all fagt_11_8_aux_34 >> strip_tac >>
      simp[fagt_11_2_cat_def] >> match_mp_tac fagt_11_8_aux_12 >>
      fs[fagt_11_2_cat_def, fagt_B_9_def] >> first_assum ACCEPT_TAC)
  >- ((* 11 *)
      drule_all fagt_11_8_aux_34 >> strip_tac >>
      drule fagt_11_8_aux_33 >> strip_tac >>
      qspecl_then [`agsig_union GSIG DSIG`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac
        fagt_11_8_aux_32 >>
      impl_tac >- (fs[fagt_11_2_cat_def] >> first_assum ACCEPT_TAC) >>
      simp[]) >>
  (* 11 *)
  drule_all fagt_11_8_aux_34 >> strip_tac >>
  drule fagt_11_8_aux_33 >> strip_tac >>
  qspecl_then [`agsig_union GSIG DSIG`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac
    fagt_11_8_aux_32 >>
  impl_tac >- (fs[fagt_11_2_cat_def] >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  first_x_assum match_mp_tac >> qexistsl_tac [`A`,`B`,`m`,`f`,`g`] >>
  fs[fagt_2_16_def]
QED
