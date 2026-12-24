Theory hlr4_21h

Ancestors hlr4_21b hlr4_20 hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 4.21: a net with constant predomain and empty postdomain *)
Definition ptx_net_def:
  ptx_net (P : 'p set) (Tr : 't set) (S : 'p -> num) =
    <| places := P ; trans := Tr ; pre := (\t. S) ; post := (\t p. 0) |>
End

(* aux for 4.21: a morphism given on places, constant on transitions *)
Definition ptx_mor_def:
  ptx_mor (P : 'p set) (h : 'p -> 'p) =
    (<| fP := restrict P h ; fT := (\t. ARB) |> : ('p,'p,'t,'t) ptmor)
End

(* aux for 4.21: pushforward of the empty multiset and along a restriction *)
Theorem fagt_4_21_aux_64:
  (!(P : 'a set) (h : 'a -> 'b). ms_push P h (\p. 0) = (\p. 0)) /\
  (!(P : 'a set) (h : 'a -> 'b). ms_push P (restrict P h) = ms_push P h) /\
  (!(P : 'a set). fcm_multiset P (\p. 0)) /\
  (!(P : 'a set) S. fcm_multiset P S ==> ms_push P (\p. p) S = S)
Proof
  rpt conj_tac >> rpt strip_tac
  >- simp[ms_push_def, FUN_EQ_THM, SUM_IMAGE_THM]
  >- (irule fagt_4_21_aux_3 >> simp[restrict_def])
  >- simp[fcm_multiset_def]
  >> irule fagt_4_21_aux_2 >> simp[]
QED

(* aux for 4.21: such nets and morphisms are well formed *)
Theorem fagt_4_21_aux_53:
  (!(P : 'p set) (Tr : 't set) S.
     wf_ptnet (ptx_net P Tr S) <=> Tr = {} \/ fcm_multiset P S) /\
  (!(P : 'p set) (T1 : 't set) S1 Q (T2 : 't set) S2 h.
     is_ptmor (ptx_net P T1 S1) (ptx_net Q T2 S2) (ptx_mor P h) <=>
     (!p. p IN P ==> h p IN Q) /\
     (T1 <> {} ==> ARB IN T2 /\ S2 = ms_push P h S1))
Proof
  simp[ptx_net_def, ptx_mor_def, fagt_4_21_u1_def, fagt_4_21_u1_ptmor_def,
       fagt_4_21_aux_64] >>
  simp[restrict_def, EXTENSION] >> metis_tac[]
QED

(* aux for 4.21: adding one transition to a discrete net, along a place map:
   the square is a pushout *)
Theorem fagt_4_21_aux_54:
  !(P : 'p set) Q S phi.
    (!p. p IN P ==> phi p IN Q) /\ fcm_multiset P S ==>
    is_pushout (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
      (ptx_net P {} (\p. 0), ptx_net P {ARB} S, ptx_net Q {} (\p. 0),
       ptx_net Q {ARB} (ms_push P phi S))
      (ptx_mor P (\p. p), ptx_mor P phi) (ptx_mor Q (\p. p), ptx_mor P phi)
Proof
  rpt strip_tac >>
  simp[fagt_2_16_def, fagt_4_21_aux_51, fagt_4_21_aux_53, fagt_4_21_aux_52] >>
  `fcm_multiset Q (ms_push P phi S')` by
    (irule fagt_4_21_aux_mem >> metis_tac[]) >>
  `ms_push Q (\p. p) (ms_push P phi S') = ms_push P phi S' /\
   ms_push P (\p. p) S' = S'` by simp[fagt_4_21_aux_64] >>
  asm_simp_tac bool_ss [] >>
  conj_tac >- simp[ptx_net_def, ptx_mor_def, restrict_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!x. x IN _ ==> _.fP _ = _`
    (assume_tac o SIMP_RULE (srw_ss()) [ptx_net_def, ptx_mor_def, restrict_def]) >>
  qpat_x_assum `!t. t IN _ ==> _.fT _ = _` kall_tac >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fP := k.fP ; fT := (\t. if t = ARB then h.fT ARB else ARB) |>` >>
      `is_ptmor (ptx_net Q {ARB} (ms_push P phi S')) X
         <| fP := k.fP ; fT := (\t. if t = ARB then h.fT ARB else ARB) |>` by
        (fs[fagt_4_21_u1_ptmor_def, ptx_net_def, ptx_mor_def,
            fagt_4_21_aux_64] >>
         irule (GSYM fagt_4_21_aux_25) >> asm_rewrite_tac[] >> metis_tac[]) >>
      asm_simp_tac bool_ss [] >>
      simp_tac (srw_ss()) [fagt_4_21_aux_57, ptx_net_def, ptx_mor_def, restrict_def] >>
      fs[fagt_4_21_u1_ptmor_def, ptx_net_def] >> rw[] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  ntac 4 (qpat_x_assum `ptmor_comp _ _ _ = _` mp_tac) >>
  simp_tac (srw_ss()) [fagt_4_21_aux_57, ptx_net_def, ptx_mor_def, restrict_def] >>
  rpt strip_tac >>
  fs[fagt_4_21_u1_ptmor_def, ptx_net_def] >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 4.21: the same square is a pullback *)
Theorem fagt_4_21_aux_55:
  !(P : 'p set) Q S phi.
    (!p. p IN P ==> phi p IN Q) /\ fcm_multiset P S ==>
    is_pullback (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
      (ptx_net P {} (\p. 0), ptx_net P {ARB} S, ptx_net Q {} (\p. 0),
       ptx_net Q {ARB} (ms_push P phi S))
      (ptx_mor Q (\p. p), ptx_mor P phi) (ptx_mor P (\p. p), ptx_mor P phi)
Proof
  rpt strip_tac >>
  simp[fagt_2_22_def, fagt_4_21_aux_51, fagt_4_21_aux_53, fagt_4_21_aux_52] >>
  `fcm_multiset Q (ms_push P phi S')` by
    (irule fagt_4_21_aux_mem >> metis_tac[]) >>
  `ms_push Q (\p. p) (ms_push P phi S') = ms_push P phi S' /\
   ms_push P (\p. p) S' = S'` by simp[fagt_4_21_aux_64] >>
  asm_simp_tac bool_ss [] >>
  conj_tac >- simp[ptx_net_def, ptx_mor_def, restrict_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!x. x IN _ ==> _.fP _ = _`
    (assume_tac o SIMP_RULE (srw_ss()) [ptx_net_def, ptx_mor_def, restrict_def]) >>
  qpat_x_assum `!t. t IN _ ==> _.fT _ = _` kall_tac >>
  `X.trans = {}` by
    (fs[fagt_4_21_u1_ptmor_def, ptx_net_def, EXTENSION] >> metis_tac[]) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `h` >>
      `is_ptmor X (ptx_net P {} (\p. 0)) h` by
        (fs[fagt_4_21_u1_ptmor_def, ptx_net_def]) >>
      asm_simp_tac bool_ss [] >>
      simp_tac (srw_ss()) [fagt_4_21_aux_57, ptx_net_def, ptx_mor_def, restrict_def] >>
      fs[fagt_4_21_u1_ptmor_def, ptx_net_def] >> rw[] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  ntac 4 (qpat_x_assum `ptmor_comp _ _ _ = _` mp_tac) >>
  simp_tac (srw_ss()) [fagt_4_21_aux_57, ptx_net_def, ptx_mor_def, restrict_def] >>
  rpt strip_tac >>
  fs[fagt_4_21_u1_ptmor_def, ptx_net_def] >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 4.21: a pullback of discrete nets from a pullback of places *)
Theorem fagt_4_21_aux_56:
  !(A : 'p set) B Cc D f g f' g'.
    (!c. c IN Cc ==> f c IN D) /\ (!b. b IN B ==> g b IN D) /\
    (!a. a IN A ==> f' a IN B /\ g' a IN Cc /\ g (f' a) = f (g' a)) /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2) /\
    (!b c. b IN B /\ c IN Cc /\ g b = f c ==> ?a. a IN A /\ f' a = b /\ g' a = c) ==>
    is_pullback (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
      (ptx_net A {} (\p. 0), ptx_net B {} (\p. 0), ptx_net Cc {} (\p. 0), ptx_net D {} (\p. 0))
      (ptx_mor Cc f, ptx_mor B g) (ptx_mor A f', ptx_mor A g')
Proof
  rpt strip_tac >>
  simp_tac (srw_ss()) [fagt_2_22_def, fagt_4_21_aux_51, fagt_4_21_aux_53, fagt_4_21_aux_52] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (res_tac >> NO_TAC) >>
  TRY (simp_tac (srw_ss()) [ptx_net_def, ptx_mor_def, restrict_def] >>
       rpt strip_tac >>
       qpat_x_assum `!a. a IN A ==> _` (drule_then strip_assume_tac) >>
       asm_rewrite_tac[] >> NO_TAC) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!x. x IN _ ==> _.fP _ = _`
    (assume_tac o SIMP_RULE (srw_ss()) [ptx_net_def, ptx_mor_def, restrict_def]) >>
  qpat_x_assum `!t. t IN _ ==> _.fT _ = _` kall_tac >>
  `X.trans = {}` by
    (fs[fagt_4_21_u1_ptmor_def, ptx_net_def, EXTENSION] >> metis_tac[]) >>
  `!p. p IN X.places ==> h.fP p IN B /\ k.fP p IN Cc` by
    fs[fagt_4_21_u1_ptmor_def, ptx_net_def] >>
  `!p. p IN X.places ==> g (h.fP p) = f (k.fP p)` by
    (rpt strip_tac >> res_tac >> fs[]) >>
  qpat_x_assum `!x. x IN _ ==> (if _ then _ else _) = _` kall_tac >>
  `?xp. !p. p IN X.places ==>
            xp p IN A /\ f' (xp p) = h.fP p /\ g' (xp p) = k.fP p` by
    (qexists_tac `\p. @a. a IN A /\ f' a = h.fP p /\ g' a = k.fP p` >>
     gen_tac >> strip_tac >> BETA_TAC >> SELECT_ELIM_TAC >>
     conj_tac >- (first_x_assum irule >> res_tac >> asm_rewrite_tac[]) >>
     rpt strip_tac >> asm_rewrite_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fP := restrict X.places xp ; fT := (\t:'t. ARB:'t) |>` >>
      `is_ptmor X (ptx_net A {} (\p. 0)) <| fP := restrict X.places xp ; fT := (\t:'t. ARB:'t) |>` by
        (simp_tac (srw_ss()) [fagt_4_21_u1_ptmor_def, ptx_net_def, restrict_def] >>
         metis_tac[NOT_IN_EMPTY]) >>
      asm_simp_tac bool_ss [] >>
      simp_tac (srw_ss()) [fagt_4_21_aux_57, ptx_net_def, ptx_mor_def, restrict_def] >>
      fs[fagt_4_21_u1_ptmor_def, ptx_net_def] >> rw[] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  ntac 4 (qpat_x_assum `ptmor_comp _ _ _ = _` mp_tac) >>
  simp_tac (srw_ss()) [fagt_4_21_aux_57, ptx_net_def, ptx_mor_def, restrict_def] >>
  rpt strip_tac >>
  fs[fagt_4_21_u1_ptmor_def, ptx_net_def] >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 4.21: pushforward of a multiset with two different elements *)
Theorem fagt_4_21_aux_65:
  !(P : 'a set) (h : 'a -> 'b) x y.
    x IN P /\ y IN P /\ x <> y ==>
    ms_push P h (\p. if p = x \/ p = y then 1 else 0) =
    (\q. (if h x = q then 1 else 0) + (if h y = q then 1 else 0))
Proof
  rpt strip_tac >> simp[ms_push_def, FUN_EQ_THM] >> qx_gen_tac `q` >>
  `{a | a IN P /\ (if a = x \/ a = y then 1 else 0n) <> 0 /\ h a = q} =
   (if h x = q then {x} else {}) UNION (if h y = q then {y} else {})` by
    (simp[EXTENSION] >> gen_tac >> rw[] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >> rw[] >>
  simp[SUM_IMAGE_THM, SUM_IMAGE_SING, INSERT_UNION_EQ, DELETE_NON_ELEMENT_RWT]
QED

(* aux for 4.21: the multiset with two different elements *)
Theorem fagt_4_21_aux_66:
  !(P : 'a set) x y. x IN P /\ y IN P ==>
    fcm_multiset P (\p. if p = x \/ p = y then 1 else 0)
Proof
  rw[fcm_multiset_def] >> TRY (metis_tac[] >> NO_TAC) >>
  irule SUBSET_FINITE >> qexists_tac `{x;y}` >> rw[SUBSET_DEF] >>
  pop_assum mp_tac >> rw[]
QED

(* aux for 4.21: a pushout along an injective morphism that is not a van
   Kampen square: K is a pullback of phi with itself, Sd and Sa are two
   different multisets on K with the same two pushforwards *)
Theorem fagt_4_21_aux_59:
  !(KP : 'p set) P2 Q phi pr1 pr2 Sd Sa S1 S2 SQ.
    (!p. p IN P2 ==> phi p IN Q) /\
    (!a. a IN KP ==> pr1 a IN P2 /\ pr2 a IN P2 /\ phi (pr1 a) = phi (pr2 a)) /\
    (!a1 a2. a1 IN KP /\ a2 IN KP /\ pr1 a1 = pr1 a2 /\ pr2 a1 = pr2 a2 ==>
             a1 = a2) /\
    (!b c. b IN P2 /\ c IN P2 /\ phi b = phi c ==>
           ?a. a IN KP /\ pr1 a = b /\ pr2 a = c) /\
    fcm_multiset KP Sd /\ fcm_multiset KP Sa /\ Sd <> Sa /\
    ms_push KP pr1 Sd = S1 /\ ms_push KP pr1 Sa = S1 /\
    ms_push KP pr2 Sd = S2 /\ ms_push KP pr2 Sa = S2 /\
    ms_push P2 phi S1 = SQ /\ ms_push P2 phi S2 = SQ ==>
    ~is_van_kampen_square
       (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
       (ptx_net P2 {} (\p. 0)) (ptx_net P2 {ARB} S1) (ptx_net Q {} (\p. 0))
       (ptx_net Q {ARB} SQ)
       (ptx_mor P2 (\p. p)) (ptx_mor P2 phi) (ptx_mor P2 phi) (ptx_mor Q (\p. p))
Proof
  rpt strip_tac >>
  `fcm_multiset P2 S1 /\ fcm_multiset P2 S2` by
    (rpt (qpat_x_assum `ms_push KP _ _ = _` (SUBST_ALL_TAC o SYM)) >>
     conj_tac >> irule fagt_4_21_aux_mem >> metis_tac[]) >>
  `is_pushout (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
     (ptx_net KP {} (\p. 0),ptx_net KP {ARB} Sd,ptx_net P2 {} (\p. 0),ptx_net P2 {ARB} S2)
     (ptx_mor KP (\p. p),ptx_mor KP pr2) (ptx_mor P2 (\p. p),ptx_mor KP pr2)` by
    (qspecl_then [`KP`,`P2`,`Sd`,`pr2`] mp_tac fagt_4_21_aux_54 >>
     asm_simp_tac bool_ss []) >>
  `is_pullback (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
     (ptx_net KP {} (\p. 0),ptx_net P2 {} (\p. 0),ptx_net P2 {} (\p. 0),ptx_net Q {} (\p. 0))
     (ptx_mor P2 phi,ptx_mor P2 phi) (ptx_mor KP pr2,ptx_mor KP pr1)` by
    (irule fagt_4_21_aux_56 >> asm_simp_tac bool_ss [] >> metis_tac[]) >>
  `is_pullback (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
     (ptx_net KP {} (\p. 0),ptx_net KP {ARB} Sd,ptx_net P2 {} (\p. 0),ptx_net P2 {ARB} S1)
     (ptx_mor P2 (\p. p),ptx_mor KP pr1) (ptx_mor KP (\p. p),ptx_mor KP pr1)` by
    (qspecl_then [`KP`,`P2`,`Sd`,`pr1`] mp_tac fagt_4_21_aux_55 >>
     asm_simp_tac bool_ss []) >>
  `is_pullback (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
     (ptx_net P2 {} (\p. 0),ptx_net P2 {ARB} S2,ptx_net Q {} (\p. 0),ptx_net Q {ARB} SQ)
     (ptx_mor Q (\p. p),ptx_mor P2 phi) (ptx_mor P2 (\p. p),ptx_mor P2 phi)` by
    (qspecl_then [`P2`,`Q`,`S2`,`phi`] mp_tac fagt_4_21_aux_55 >>
     asm_simp_tac bool_ss []) >>
  `is_pushout (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
     (ptx_net P2 {} (\p. 0),ptx_net P2 {ARB} S1,ptx_net Q {} (\p. 0),ptx_net Q {ARB} SQ)
     (ptx_mor P2 (\p. p),ptx_mor P2 phi) (ptx_mor Q (\p. p),ptx_mor P2 phi)` by
    (qspecl_then [`P2`,`Q`,`S1`,`phi`] mp_tac fagt_4_21_aux_54 >>
     asm_simp_tac bool_ss []) >>
  `!a. a IN KP ==> phi (pr2 a) = phi (pr1 a) /\ pr1 a IN P2 /\ pr2 a IN P2` by
    metis_tac[] >>
  `PTNets.comp (ptx_net KP {ARB} Sd) (ptx_net P2 {ARB} S2) (ptx_net Q {ARB} SQ)
     (ptx_mor P2 phi) (ptx_mor KP pr2 : ('p,'p,'t,'t) ptmor) =
   PTNets.comp (ptx_net KP {ARB} Sd) (ptx_net P2 {ARB} S1) (ptx_net Q {ARB} SQ)
     (ptx_mor P2 phi) (ptx_mor KP pr1)` by
    (simp_tac (srw_ss()) [fagt_4_21_aux_51, fagt_4_21_aux_52, ptx_net_def,
                          ptx_mor_def, restrict_def] >>
     rpt strip_tac >>
     qpat_x_assum `!a. a IN KP ==> _ /\ _ /\ _`
       (drule_then strip_assume_tac) >>
     asm_rewrite_tac[]) >>
  `~is_pullback (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
     (ptx_net KP {ARB} Sd,ptx_net P2 {ARB} S2,ptx_net P2 {ARB} S1,
      ptx_net Q {ARB} SQ)
     (ptx_mor P2 phi,ptx_mor P2 phi) (ptx_mor KP pr2,ptx_mor KP pr1)` by
    (rpt (qpat_x_assum `is_pullback _ _ _ _` kall_tac) >>
     rpt (qpat_x_assum `is_pushout _ _ _ _` kall_tac) >>
     qpat_x_assum `is_van_kampen_square _ _ _ _ _ _ _ _ _` kall_tac >>
     qpat_x_assum `PTNets.comp _ _ _ _ _ = _` kall_tac >>
     disch_then (mp_tac o last o CONJUNCTS o REWRITE_RULE [fagt_2_22_def]) >>
     disch_then (qspecl_then
       [`ptx_net KP {ARB} Sa`,`ptx_mor KP pr2`,`ptx_mor KP pr1`] mp_tac) >>
     simp_tac bool_ss [EXISTS_UNIQUE_THM, fagt_4_21_aux_51, fagt_4_21_aux_53] >>
     asm_simp_tac (srw_ss()) [] >>
     `ptmor_comp (ptx_net KP {ARB} Sa) (ptx_mor P2 phi)
        (ptx_mor KP pr1 : ('p,'p,'t,'t) ptmor) =
      ptmor_comp (ptx_net KP {ARB} Sa) (ptx_mor P2 phi) (ptx_mor KP pr2)` by
       (simp_tac (srw_ss()) [fagt_4_21_aux_52, ptx_net_def, ptx_mor_def,
                             restrict_def] >>
        rpt strip_tac >>
        qpat_x_assum `!a. a IN KP ==> _ /\ _ /\ _`
          (drule_then strip_assume_tac) >>
        asm_rewrite_tac[]) >>
     `!p. p IN KP ==> pr1 p IN P2 /\ pr2 p IN P2` by
       (rpt strip_tac >> res_tac) >>
     asm_simp_tac bool_ss [] >>
     DISJ1_TAC >> rpt strip_tac >>
     `!a. a IN KP ==> x.fP a = a` by
       (rpt strip_tac >>
        ntac 2 (qpat_x_assum `ptmor_comp _ _ _ = ptx_mor _ _` mp_tac) >>
        simp_tac (srw_ss()) [fagt_4_21_aux_57, ptx_net_def, ptx_mor_def,
                             restrict_def] >>
        rpt strip_tac >>
        `x.fP a IN KP` by
          (qpat_x_assum `is_ptmor _ _ x` mp_tac >>
           simp[fagt_4_21_u1_ptmor_def, ptx_net_def]) >>
        qpat_x_assum `!a1 a2. _ ==> a1 = a2` irule >>
        asm_simp_tac bool_ss [] >> metis_tac[]) >>
     `Sd = ms_push KP x.fP Sa` by
       (qpat_x_assum `is_ptmor _ _ x` mp_tac >>
        simp[fagt_4_21_u1_ptmor_def, ptx_net_def]) >>
     `ms_push KP x.fP Sa = Sa` by
       (irule fagt_4_21_aux_2 >> asm_rewrite_tac[]) >>
     metis_tac[]) >>
  qpat_x_assum `is_van_kampen_square _ _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fagt_4_1_def]) >>
  disch_then (qspecl_then
    [`ptx_net KP {} (\p. 0)`,`ptx_net KP {ARB} Sd`,`ptx_net P2 {} (\p. 0)`,
     `ptx_net P2 {ARB} S2`,
     `ptx_mor KP pr1`,`ptx_mor KP pr1`,`ptx_mor P2 phi`,`ptx_mor P2 phi`,
     `ptx_mor KP (\p. p)`,`ptx_mor KP pr2`,`ptx_mor KP pr2`,`ptx_mor P2 (\p. p)`]
    mp_tac) >>
  imp_res_tac fagt_4_20_aux_8 >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.21: in PTNets a pushout along an injective morphism need not
   be a van Kampen square *)
Theorem fagt_4_21_aux_62:
  (?(a:'p) b c d. a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d) ==>
  ?(A : ('p,'t) ptnet) B Cc D m f n g.
    is_pushout PTNets (A,B,Cc,D) (m,f) (n,g) /\ inj_ptmor A B m /\
    ~is_van_kampen_square PTNets A B Cc D m f g n
Proof
  strip_tac >>
  qabbrev_tac `pr1 = \x:'p. if x = a \/ x = b then a else b` >>
  qabbrev_tac `pr2 = \x:'p. if x = a \/ x = c then a else b` >>
  qexistsl_tac [`ptx_net {a;b} {} (\p. 0)`,`ptx_net {a;b} {ARB} (\p. if p = a \/ p = b then 1 else 0)`,
                `ptx_net {a} {} (\p. 0)`,`ptx_net {a} {ARB} (\p. if p = a then 2 else 0)`,
                `ptx_mor {a;b} (\p. p)`,`ptx_mor {a;b} (\p. a)`,
                `ptx_mor {a} (\p. p)`,`ptx_mor {a;b} (\p. a)`] >>
  `ms_push {a;b} (\p:'p. a) (\p. if p = a \/ p = b then 1 else 0) =
   (\p. if p = a then 2 else 0)` by
    (simp[fagt_4_21_aux_65, FUN_EQ_THM] >> rw[] >> fs[]) >>
  rpt conj_tac
  >- (qspecl_then [`{a;b}`,`{a}`,`\p. if p = a \/ p = b then 1 else 0`,`\p. a`]
        mp_tac fagt_4_21_aux_54 >>
      asm_simp_tac bool_ss [] >> disch_then irule >> simp[fagt_4_21_aux_66])
  >- (simp[fagt_4_21_u1_inj_def, fagt_4_21_aux_53, fagt_4_21_aux_64,
           fagt_4_21_aux_66] >>
      simp[ptx_net_def, ptx_mor_def, restrict_def] >> rw[] >> fs[])
  >> qspecl_then [`{a;b;c;d}`,`{a;b}`,`{a}`,`\p. a`,`pr1`,`pr2`,
                  `\p. if p = a \/ p = d then 1 else 0`,
                  `\p. if p = b \/ p = c then 1 else 0`,
                  `\p. if p = a \/ p = b then 1 else 0`,
                  `\p. if p = a \/ p = b then 1 else 0`,
                  `\p. if p = a then 2 else 0`] mp_tac fagt_4_21_aux_59 >>
  impl_tac
  >- (asm_simp_tac bool_ss [] >>
      simp[fagt_4_21_aux_65, fagt_4_21_aux_66] >>
      simp[Abbr `pr1`, Abbr `pr2`, FUN_EQ_THM] >> rpt conj_tac
      >- (rpt strip_tac >> gvs[])
      >- (rpt strip_tac >> gvs[])
      >- (rpt strip_tac >> gvs[]
          >- (qexists_tac `a` >> simp[])
          >- (qexists_tac `b` >> simp[])
          >- (qexists_tac `c` >> simp[])
          >> qexists_tac `d` >> simp[])
      >- (qexists_tac `a` >> simp[])
      >> gen_tac >> Cases_on `p = a` >> Cases_on `p = b` >> gvs[]) >>
  simp_tac bool_ss []
QED
(* aux for 4.21: with full van Kampen squares (Def 4.9) the fact fails *)
Theorem fagt_4_21_aux_63:
  (?(a:'p) b c d. a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d) ==>
  ~is_adhesive_hlr_category
     (tag_cat (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat))
     ptnets_M
Proof
  strip_tac >> rewrite_tac[fagt_4_9_def] >>
  disch_then (assume_tac o last o CONJUNCTS) >>
  `?(A : ('p,'t) ptnet) B Cc D m f n g.
     is_pushout PTNets (A,B,Cc,D) (m,f) (n,g) /\ inj_ptmor A B m /\
     ~is_van_kampen_square PTNets A B Cc D m f g n` by
    (irule fagt_4_21_aux_62 >> metis_tac[]) >>
  first_x_assum (qspecl_then [`A`,`B`,`Cc`,`D`,`(A,(m,B))`,`(A,(f,Cc))`,
                              `(B,(g,D))`,`(Cc,(n,D))`] mp_tac) >>
  simp[fagt_11_11_aux_6, ptnets_M_def] >>
  conj_tac
  >- (DISJ1_TAC >> fs[fagt_2_16_def, fagt_4_21_aux_51])
  >> metis_tac[fagt_4_20_aux_10]
QED
