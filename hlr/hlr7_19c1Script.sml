Theory hlr7_19c1

Ancestors hlr7_19c1a hlr7_15c1 hlr7_15c1a hlr4_21h hlr4_21c hlr7_18c1 hlr7_16 hlr7_6 hlr6_4 hlr6_3 hlr6_29u1 hlr5_1 hlr4_21 hlr4_21g hlr4_21e hlr4_21b hlr4_21a hlr4_21u1 hlr4_13 agraph11_11 catA_4 catA_1b catA_1 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 7.19-c1: K, places p1 = 1 and p2 = 2, no transitions *)
Definition c719_K_def:
  c719_K = (<| places := {1n; 2n}; trans := ({} : num set);
               pre := (\t p. 0n); post := (\t p. 0n) |> : (num,num) ptnet)
End

(* aux for 7.19-c1: L = K plus t1 = 2, t2 = 3, each with pre = p1 and post = p2 *)
Definition c719_L_def:
  c719_L = (<| places := {1n; 2n}; trans := {2n; 3n};
               pre := (\t p. if p = 1n then 1n else 0);
               post := (\t p. if p = 2n then 1n else 0) |> : (num,num) ptnet)
End

(* aux for 7.19-c1: Z, the one place pi = 1 *)
Definition c719_Z_def:
  c719_Z = (<| places := {1n}; trans := ({} : num set);
               pre := (\t p. 0n); post := (\t p. 0n) |> : (num,num) ptnet)
End

(* aux for 7.19-c1: Y, place pi = 1 and t1 = 2, t2 = 3 with pre = post = pi *)
Definition c719_Y_def:
  c719_Y = (<| places := {1n}; trans := {2n; 3n};
               pre := (\t p. if p = 1n then 1n else 0);
               post := (\t p. if p = 1n then 1n else 0) |> : (num,num) ptnet)
End

(* aux for 7.19-c1: the morphism K -> Z merging p1 and p2 *)
Definition c719_k_def:
  c719_k = (<| fP := restrict {1n; 2n} (\p. 1n); fT := restrict ({} : num set) (\t. t) |>
            : (num,num,num,num) ptmor)
End

(* aux for 7.19-c1: the quotient y : L -> Y merging p1 and p2 *)
Definition c719_y_def:
  c719_y = (<| fP := restrict {1n; 2n} (\p. 1n); fT := restrict {2n; 3n} (\t. t) |>
            : (num,num,num,num) ptmor)
End

(* aux for 7.19-c1: an inclusion of nets agreeing on pre and post is a morphism *)
Theorem c719_aux_incl:
  !(N0 : (num,num) ptnet) N.
    wf_ptnet N0 /\ N0.places SUBSET N.places /\ N0.trans SUBSET N.trans /\
    (!t. t IN N0.trans ==> N.pre t = N0.pre t /\ N.post t = N0.post t) ==>
    is_ptmor N0 N (c715_incl N0) /\ inj_ptmor N0 N (c715_incl N0)
Proof
  rpt gen_tac >> strip_tac >>
  `is_ptmor N0 N (c715_incl N0)` by
    (simp_tac (srw_ss()) [fagt_4_21_u1_ptmor_def, c715_incl_def, restrict_def] >>
     `ms_push N0.places (\p. if p IN N0.places then p else ARB) = ms_push N0.places (\p. p)` by
       (mp_tac (ISPECL [``(N0 : (num,num) ptnet).places``, ``\p:num. p``]
                  (CONJUNCT1 (CONJUNCT2 fagt_4_21_aux_64))) >>
        simp_tac bool_ss [restrict_def]) >>
     fs[SUBSET_DEF, fagt_4_21_u1_def] >> rw[] >> fs[fagt_4_21_aux_64]) >>
  asm_rewrite_tac[fagt_4_21_u1_inj_def] >> rw[c715_incl_def, restrict_def]
QED

(* aux for 7.19-c1: the example nets are nets *)
Theorem c719_aux_wf:
  wf_ptnet c719_K /\ wf_ptnet c719_L /\ wf_ptnet c719_Z /\ wf_ptnet c719_Y /\
  wf_ptnet c715_R /\ wf_ptnet c715_S2 /\
  wf_ptnet (c715_add c715_S2 1) /\ wf_ptnet (c715_add c719_Y 1) /\ wf_ptnet (c715_add c719_Z 1)
Proof
  `!n:num. {x | (if x = n then 1n else 0) <> 0} = {n}` by rw[EXTENSION] >>
  `wf_ptnet c719_K /\ wf_ptnet c719_L /\ wf_ptnet c719_Z /\ wf_ptnet c719_Y /\
   wf_ptnet c715_R /\ wf_ptnet c715_S2` by
    rw[fagt_4_21_u1_def, c719_K_def, c719_L_def, c719_Z_def, c719_Y_def, c715_R_def,
       c715_S2_def, fcm_multiset_def] >>
  asm_rewrite_tac[] >> rpt conj_tac >> irule (cj 1 c715_aux_17) >>
  simp[c715_S2_def, c719_Y_def, c719_Z_def]
QED

(* aux for 7.19-c1: in Sets, the pushout along an inclusion A SUBSET B is C plus B DIFF A *)
Theorem c719_aux_spo:
  !(A : 'a set) B Cc D f g f' g'.
    A SUBSET B /\ DISJOINT Cc (B DIFF A) /\ D = Cc UNION (B DIFF A) /\
    (!a. a IN A ==> g a IN Cc) /\ (!a. a NOTIN A ==> g a = ARB) /\
    (!x. f x = if x IN A then x else ARB) /\ (!x. f' x = if x IN Cc then x else ARB) /\
    (!x. g' x = if x IN A then g x else if x IN B then x else ARB) ==>
    is_pushout Sets (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt strip_tac >> BasicProvers.VAR_EQ_TAC >>
  `f = (\x. if x IN A then x else ARB) /\ f' = (\x. if x IN Cc then x else ARB) /\
   g' = (\x. if x IN A then g x else if x IN B then x else ARB)` by simp[FUN_EQ_THM] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  fs[SUBSET_DEF, IN_DISJOINT] >>
  simp[fagt_2_16_def, Sets_def] >>
  rpt strip_tac >> fs[FUN_EQ_THM] >>
  (fn (asl,w) => if is_exists1 w then ALL_TAC (asl,w)
                 else (rw[] >> fs[] >> metis_tac[]) (asl,w)) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `\y. if y IN Cc then k y else if y IN B /\ y NOTIN A then h y else ARB` >>
      simp[] >> rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> metis_tac[])
  >> rpt strip_tac >> simp[FUN_EQ_THM] >> qx_gen_tac `z` >>
  Cases_on `z IN Cc` >- metis_tac[] >>
  Cases_on `z IN B /\ z NOTIN A` >- metis_tac[] >>
  metis_tac[]
QED

(* aux for 7.19-c1: Z plus u = 1 with pre(u) = pi, post(u) = 0 *)
Definition c719_Zi_def:
  c719_Zi = c715_add c719_Z 1
End

(* aux for 7.19-c1: D, Y plus u = 1 with pre(u) = pi, post(u) = 0 *)
Definition c719_D_def:
  c719_D = c715_add c719_Y 1
End

(* aux for 7.19-c1: the explicit nets added to *)
Theorem c719_aux_nets:
  c715_U 2 1 = <| places := {1n}; trans := {1n; 0n};
                  pre := (\t p. if p = 1n then 1n else 0);
                  post := (\t p. if t = 1n then 0n else if p = 1n then 1n else 0) |> /\
  c719_Zi = <| places := {1n}; trans := {1n};
               pre := (\t p. if t = 1n then (if p = 1n then 1n else 0) else 0n);
               post := (\t p. 0n) |> /\
  c719_D = <| places := {1n}; trans := {1n; 2n; 3n};
              pre := (\t p. if p = 1n then 1n else 0);
              post := (\t p. if t = 1n then 0n else if p = 1n then 1n else 0) |> /\
  c715_S 2 = c715_S2
Proof
  rw[c715_U_def, c715_S_def, c715_add_def, c719_Zi_def, c719_D_def, c719_Z_def, c719_Y_def,
     c715_S2_def, FUN_EQ_THM] >> rw[]
QED

(* aux for 7.19-c1: the morphisms of the example are morphisms; the inclusions are injective *)
Theorem c719_aux_mor:
  is_ptmor c719_K c719_Z c719_k /\ is_ptmor c719_L c719_Y c719_y /\
  is_ptmor c715_R c715_S2 (c715_s 2) /\
  inj_ptmor c719_K c715_R (c715_incl c719_K) /\ inj_ptmor c719_K c719_L (c715_incl c719_K) /\
  inj_ptmor c719_Z c715_S2 (c715_incl c719_Z) /\ inj_ptmor c719_Z c719_Y (c715_incl c719_Z) /\
  inj_ptmor c719_Z c719_Zi (c715_incl c719_Z) /\
  inj_ptmor c719_Zi (c715_U 2 1) (c715_incl c719_Zi) /\
  inj_ptmor c719_Zi c719_D (c715_incl c719_Zi) /\
  inj_ptmor c715_S2 (c715_U 2 1) (c715_incl c715_S2) /\
  inj_ptmor c719_Y c719_D (c715_incl c719_Y)
Proof
  strip_assume_tac c719_aux_wf >>
  `wf_ptnet c719_Zi /\ wf_ptnet (c715_U 2 1) /\ wf_ptnet c719_D` by
    fs[c719_Zi_def, c719_D_def, c715_U_def, c715_S_def] >>
  rpt conj_tac >>
  TRY (irule (cj 2 c719_aux_incl) >> asm_rewrite_tac[c719_aux_nets] >>
       simp[c719_K_def, c719_L_def, c719_Z_def, c719_Y_def, c715_R_def, c715_S2_def,
            c719_aux_nets] >> NO_TAC)
  >- (rw[fagt_4_21_u1_ptmor_def, c719_K_def, c719_Z_def, c719_k_def, restrict_def])
  >- (rw[fagt_4_21_u1_ptmor_def, c719_L_def, c719_Y_def, c719_y_def, restrict_def] >>
      `{1n; 2n} = {1; 2}` by simp[] >>
      `1n IN {1n; 2n} /\ 2n IN {1n; 2n}` by simp[] >>
      `ms_push {1n; 2n} (\p. if p IN {1n; 2n} then 1n else ARB) (\p. if p = 1 then 1 else 0) =
       (\q. if q = 1 then 1 else 0)` by
        (qspecl_then [`{1n; 2n}`, `\p. if p IN {1n; 2n} then 1n else ARB`, `1`] mp_tac c715_aux_5 >>
         simp[]) >>
      `ms_push {1n; 2n} (\p. if p IN {1n; 2n} then 1n else ARB) (\p. if p = 2 then 1 else 0) =
       (\q. if q = 1 then 1 else 0)` by
        (qspecl_then [`{1n; 2n}`, `\p. if p IN {1n; 2n} then 1n else ARB`, `2`] mp_tac c715_aux_5 >>
         simp[]) >>
      fs[])
  >> metis_tac[c715_aux_16, c715_S_def, DECIDE ``2n <> 1``]
QED

(* aux for 7.19-c1: a square of nets whose top leg is an inclusion and whose place and transition squares are pushouts of sets along it *)
Theorem c719_aux_po:
  !(A : (num,num) ptnet) B Cc D (g : (num,num,num,num) ptmor) g'.
    wf_ptnet A /\ wf_ptnet B /\ wf_ptnet Cc /\ wf_ptnet D /\
    is_ptmor A B (c715_incl A) /\ is_ptmor A Cc g /\ is_ptmor Cc D (c715_incl Cc) /\
    is_ptmor B D g' /\
    A.places SUBSET B.places /\ A.trans SUBSET B.trans /\
    DISJOINT Cc.places (B.places DIFF A.places) /\ DISJOINT Cc.trans (B.trans DIFF A.trans) /\
    D.places = Cc.places UNION (B.places DIFF A.places) /\
    D.trans = Cc.trans UNION (B.trans DIFF A.trans) /\
    (!x. g'.fP x = if x IN A.places then g.fP x else if x IN B.places then x else ARB) /\
    (!x. g'.fT x = if x IN A.trans then g.fT x else if x IN B.trans then x else ARB) ==>
    is_pushout PTNets (A,B,Cc,D) (c715_incl A,g) (c715_incl Cc,g')
Proof
  rpt strip_tac >>
  `INFINITE univ(:num)` by simp[INFINITE_NUM_UNIV] >>
  irule fagt_4_21_aux_30 >> asm_rewrite_tac[] >>
  `(!a. a IN A.places ==> g.fP a IN Cc.places) /\ (!a. a NOTIN A.places ==> g.fP a = ARB) /\
   (!a. a IN A.trans ==> g.fT a IN Cc.trans) /\ (!a. a NOTIN A.trans ==> g.fT a = ARB)` by
    fs[fagt_4_21_u1_ptmor_def] >>
  rpt conj_tac
  >- (rw[fagt_4_21_aux_57, c715_incl_def, restrict_def, ptmor_comp_def] >> fs[SUBSET_DEF])
  >> irule c719_aux_spo >> simp[c715_incl_def, restrict_def]
QED

(* aux for 7.19-c1: the squares (1)-(4) are pushouts in PTNets *)
Theorem c719_aux_pos:
  is_pushout PTNets (c719_K,c715_R,c719_Z,c715_S2) (c715_incl c719_K,c719_k)
    (c715_incl c719_Z,c715_s 2) /\
  is_pushout PTNets (c719_K,c719_L,c719_Z,c719_Y) (c715_incl c719_K,c719_k)
    (c715_incl c719_Z,c719_y) /\
  is_pushout PTNets (c719_Z,c715_S2,c719_Zi,c715_U 2 1) (c715_incl c719_Z,c715_incl c719_Z)
    (c715_incl c719_Zi,c715_incl c715_S2) /\
  is_pushout PTNets (c719_Z,c719_Y,c719_Zi,c719_D) (c715_incl c719_Z,c715_incl c719_Z)
    (c715_incl c719_Zi,c715_incl c719_Y)
Proof
  strip_assume_tac c719_aux_wf >> strip_assume_tac c719_aux_mor >>
  `wf_ptnet c719_Zi /\ wf_ptnet (c715_U 2 1) /\ wf_ptnet c719_D` by
    fs[c719_Zi_def, c719_D_def, c715_U_def, c715_S_def] >>
  `!(A : (num,num) ptnet) (B : (num,num) ptnet) f. inj_ptmor A B f ==> is_ptmor A B f` by
    rw[fagt_4_21_u1_inj_def] >>
  rpt conj_tac >> irule c719_aux_po >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> TRY (res_tac >> NO_TAC) >>
  simp_tac (srw_ss()) [c719_aux_nets] >>
  simp_tac (srw_ss()) [c719_K_def, c719_L_def, c719_Z_def, c719_Y_def, c715_R_def, c715_S2_def,
       c719_k_def, c719_y_def, c715_s_def, c715_incl_def, restrict_def, EXTENSION,
       SUBSET_DEF, IN_DISJOINT, ptmor_id_def] >>
  rw[] >> rw[]
QED
