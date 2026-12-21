Theory hlr6_25c1

Ancestors hlr5_4 hlr5_2 hlr5_1 catA_1 catA_1b

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_assoc:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A B D (C.comp B Cc D h g) f =
    C.comp A Cc D h (C.comp A B Cc g f)
Proof
  rw[fagt_2_10_def]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_hom_comp:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    g IN C.hom B Cc /\ f IN C.hom A B ==>
    C.comp A B Cc g f IN C.hom A Cc
Proof
  rw[fagt_2_10_def]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_id_l:
  !(C : ('o,'m) cat) A B f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    C.comp A A B f (C.id A) = f
Proof
  rw[fagt_2_10_def]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_id_r:
  !(C : ('o,'m) cat) A B f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    C.comp A B B (C.id B) f = f
Proof
  rw[fagt_2_10_def]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_comp_iso1:
  !(C : ('o,'m) cat) B G G' X x i j g.
    is_category C /\
    B IN C.obj /\ G IN C.obj /\ G' IN C.obj /\ X IN C.obj /\
    x IN C.hom G X /\ i IN C.hom G G' /\ j IN C.hom G' G /\
    g IN C.hom B G /\
    C.comp G G' G j i = C.id G /\
    C.comp G' G G' i j = C.id G' ==>
    C.comp B G' X (C.comp G' G X x j) (C.comp B G G' i g) =
    C.comp B G X x g
Proof
  rpt strip_tac >>
  `C.comp G' G X x j IN C.hom G' X` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp G G' X (C.comp G' G X x j) i IN C.hom G X` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B G' X (C.comp G' G X x j) (C.comp B G G' i g) =
   C.comp B G X (C.comp G G' X (C.comp G' G X x j) i) g` by
    metis_tac[fagt_6_25_c1_aux_assoc, fagt_6_25_c1_aux_hom_comp] >>
  `C.comp G G' X (C.comp G' G X x j) i = x` by
    metis_tac[fagt_6_25_c1_aux_assoc, fagt_6_25_c1_aux_id_l,
              fagt_6_25_c1_aux_hom_comp] >>
  metis_tac[]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_comp_iso2:
  !(C : ('o,'m) cat) G G' X x i j.
    is_category C /\ G IN C.obj /\ G' IN C.obj /\ X IN C.obj /\
    x IN C.hom G' X /\ i IN C.hom G G' /\ j IN C.hom G' G /\
    C.comp G G' G j i = C.id G /\
    C.comp G' G G' i j = C.id G' ==>
    x = C.comp G' G X (C.comp G G' X x i) j
Proof
  rpt strip_tac >>
  `C.comp G G' X x i IN C.hom G X` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp G' G X (C.comp G G' X x i) j IN C.hom G' X` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp G' G X (C.comp G G' X x i) j =
   C.comp G' G' X x (C.comp G' G G' i j)` by
    metis_tac[fagt_6_25_c1_aux_assoc, fagt_6_25_c1_aux_hom_comp] >>
  `C.comp G' G G' i j = C.id G'` by metis_tac[] >>
  `C.comp G' G' X x (C.id G') = x` by
    metis_tac[fagt_6_25_c1_aux_id_l] >>
  metis_tac[]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_iso_refl:
  !(C : ('o,'m) cat) G.
    is_category C /\ G IN C.obj ==> objs_iso C G G
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.id G IN C.hom G G` by metis_tac[] >>
  `C.comp G G G (C.id G) (C.id G) = C.id G` by metis_tac[] >>
  rw[fagt_5_2_iso_def] >> qexistsl_tac [`C.id G`, `C.id G`] >> metis_tac[]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_iso_trans:
  !(C : ('o,'m) cat) G H K0.
    is_category C /\ G IN C.obj /\ H IN C.obj /\ K0 IN C.obj /\
    objs_iso C G H /\ objs_iso C H K0 ==> objs_iso C G K0
Proof
  rpt strip_tac >>
  qpat_x_assum `objs_iso C G H`
    (strip_assume_tac o REWRITE_RULE [fagt_5_2_iso_def]) >>
  qpat_x_assum `objs_iso C H K0`
    (strip_assume_tac o REWRITE_RULE [fagt_5_2_iso_def]) >>
  `C.comp G H K0 i' i IN C.hom G K0` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp K0 H G j j' IN C.hom K0 G` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp G K0 G (C.comp K0 H G j j') (C.comp G H K0 i' i) =
   C.id G` by
    metis_tac[fagt_6_25_c1_aux_assoc, fagt_6_25_c1_aux_id_l,
              fagt_6_25_c1_aux_hom_comp] >>
  `C.comp K0 G K0 (C.comp G H K0 i' i) (C.comp K0 H G j j') =
   C.id K0` by
    metis_tac[fagt_6_25_c1_aux_assoc, fagt_6_25_c1_aux_id_r,
              fagt_6_25_c1_aux_hom_comp] >>
  rw[fagt_5_2_iso_def] >>
  qexistsl_tac [`C.comp G H K0 i' i`, `C.comp K0 H G j j'`] >>
  metis_tac[]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_iso_sym:
  !(C : ('o,'m) cat) G H.
    is_category C /\ G IN C.obj /\ H IN C.obj /\
    objs_iso C G H ==> objs_iso C H G
Proof
  rpt strip_tac >>
  qpat_x_assum `objs_iso C G H`
    (strip_assume_tac o REWRITE_RULE [fagt_5_2_iso_def]) >>
  rw[fagt_5_2_iso_def] >> qexistsl_tac [`j`, `i`] >> metis_tac[]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_pushout_tgt_wit:
  !(C : ('o,'m) cat) B Cc G G' X x0 i j f' g' h k.
    is_category C /\
    B IN C.obj /\ Cc IN C.obj /\ G IN C.obj /\ G' IN C.obj /\ X IN C.obj /\
    x0 IN C.hom G X /\ i IN C.hom G G' /\ j IN C.hom G' G /\
    f' IN C.hom Cc G /\ g' IN C.hom B G /\
    C.comp G G' G j i = C.id G /\
    C.comp G' G G' i j = C.id G' /\
    C.comp B G X x0 g' = h /\ C.comp Cc G X x0 f' = k ==>
    C.comp G' G X x0 j IN C.hom G' X /\
    C.comp B G' X (C.comp G' G X x0 j) (C.comp B G G' i g') = h /\
    C.comp Cc G' X (C.comp G' G X x0 j) (C.comp Cc G G' i f') = k
Proof
  rpt strip_tac >>
  `C.comp G' G X x0 j IN C.hom G' X` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B G' X (C.comp G' G X x0 j) (C.comp B G G' i g') =
   C.comp B G X x0 g'` by
    metis_tac[fagt_6_25_c1_aux_comp_iso1] >>
  `C.comp Cc G' X (C.comp G' G X x0 j) (C.comp Cc G G' i f') =
   C.comp Cc G X x0 f'` by
    metis_tac[fagt_6_25_c1_aux_comp_iso1] >>
  metis_tac[]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_preimage_old:
  !(C : ('o,'m) cat) B G G' X x i j g h.
    is_category C /\
    B IN C.obj /\ G IN C.obj /\ G' IN C.obj /\ X IN C.obj /\
    x IN C.hom G' X /\ i IN C.hom G G' /\ j IN C.hom G' G /\
    g IN C.hom B G /\
    C.comp G G' G j i = C.id G /\
    C.comp G' G G' i j = C.id G' /\
    C.comp B G' X x (C.comp B G G' i g) = h ==>
    C.comp G G' X x i IN C.hom G X /\
    C.comp B G X (C.comp G G' X x i) g = h
Proof
  rpt strip_tac >>
  `C.comp G G' X x i IN C.hom G X` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B G X (C.comp G G' X x i) g =
   C.comp B G' X x (C.comp B G G' i g)` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  metis_tac[]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_pushout_tgt_uniq:
  !(C : ('o,'m) cat) B Cc G G' X x y x0 i j f' g' h k.
    is_category C /\
    B IN C.obj /\ Cc IN C.obj /\ G IN C.obj /\ G' IN C.obj /\ X IN C.obj /\
    x IN C.hom G' X /\ y IN C.hom G' X /\
    i IN C.hom G G' /\ j IN C.hom G' G /\
    f' IN C.hom Cc G /\ g' IN C.hom B G /\
    C.comp G G' G j i = C.id G /\
    C.comp G' G G' i j = C.id G' /\
    (!z. z IN C.hom G X /\ C.comp B G X z g' = h /\
         C.comp Cc G X z f' = k ==> z = x0) /\
    C.comp B G' X x (C.comp B G G' i g') = h /\
    C.comp Cc G' X x (C.comp Cc G G' i f') = k /\
    C.comp B G' X y (C.comp B G G' i g') = h /\
    C.comp Cc G' X y (C.comp Cc G G' i f') = k ==>
    x = y
Proof
  rpt strip_tac >>
  `C.comp G G' X x i IN C.hom G X` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B G X (C.comp G G' X x i) g' = h` by
    metis_tac[fagt_6_25_c1_aux_preimage_old] >>
  `C.comp Cc G X (C.comp G G' X x i) f' = k` by
    metis_tac[fagt_6_25_c1_aux_preimage_old] >>
  `C.comp G G' X y i IN C.hom G X` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B G X (C.comp G G' X y i) g' = h` by
    metis_tac[fagt_6_25_c1_aux_preimage_old] >>
  `C.comp Cc G X (C.comp G G' X y i) f' = k` by
    metis_tac[fagt_6_25_c1_aux_preimage_old] >>
  `C.comp G G' X x i = x0` by metis_tac[] >>
  `C.comp G G' X y i = x0` by metis_tac[] >>
  `x = C.comp G' G X x0 j` by metis_tac[fagt_6_25_c1_aux_comp_iso2] >>
  `y = C.comp G' G X x0 j` by metis_tac[fagt_6_25_c1_aux_comp_iso2] >>
  metis_tac[]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_pushout_tgt:
  !(C : ('o,'m) cat) A B Cc G G' f g f' g' i j.
    is_category C /\
    is_pushout C (A,B,Cc,G) (f,g) (f',g') /\
    G' IN C.obj /\
    i IN C.hom G G' /\ j IN C.hom G' G /\
    C.comp G G' G j i = C.id G /\
    C.comp G' G G' i j = C.id G' ==>
    is_pushout C (A,B,Cc,G') (f,g)
      (C.comp Cc G G' i f', C.comp B G G' i g')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout C (A,B,Cc,G) (f,g) (f',g')`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  `C.comp Cc G G' i f' IN C.hom Cc G'` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B G G' i g' IN C.hom B G'` by
    metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp A Cc G' (C.comp Cc G G' i f') g =
   C.comp A B G' (C.comp B G G' i g') f` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  rw[fagt_A_17_def] >>
  rpt strip_tac >>
  `?!x0. x0 IN C.hom G X /\
        C.comp B G X x0 g' = h /\
        C.comp Cc G X x0 f' = k` by
    (qpat_assum
      `!X' h' k'. X' IN C.obj /\ h' IN C.hom B X' /\ k' IN C.hom Cc X' /\
             C.comp A Cc X' k' g = C.comp A B X' h' f ==>
             ?!x. x IN C.hom G X' /\ C.comp B G X' x g' = h' /\
                  C.comp Cc G X' x f' = k'`
      (fn th => qspecl_then [`X`, `h`, `k`] mp_tac th) >>
     impl_tac >- metis_tac[] >>
     strip_tac >> metis_tac[]) >>
  qpat_x_assum
    `?!x0. x0 IN C.hom G X /\
          C.comp B G X x0 g' = h /\
          C.comp Cc G X x0 f' = k`
    (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qpat_x_assum
    `!X' h' k'. X' IN C.obj /\ h' IN C.hom B X' /\ k' IN C.hom Cc X' /\
           C.comp A Cc X' k' g = C.comp A B X' h' f ==>
           ?!x. x IN C.hom G X' /\ C.comp B G X' x g' = h' /\
                C.comp Cc G X' x f' = k'`
    kall_tac >>
  `!z. z IN C.hom G X /\ C.comp B G X z g' = h /\
       C.comp Cc G X z f' = k ==> z = x0` by metis_tac[] >>
  qpat_x_assum `!x0 x0'. _` kall_tac >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >>
  conj_tac
  >- (qexists_tac `C.comp G' G X x0 j` >>
      irule fagt_6_25_c1_aux_pushout_tgt_wit >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >>
  rpt strip_tac >>
  irule fagt_6_25_c1_aux_pushout_tgt_uniq >>
  qexistsl_tac [`B`, `C`, `Cc`, `G`, `G'`, `X`, `f'`, `g'`, `h`,
                `i`, `j`, `k`, `x0`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_direct_iso:
  !(C : ('o,'m) cat) M L K0 R l r G G' D H m k n f g i j.
    is_category C /\
    is_direct_trans C M (L,K0,R,l,r) (G,D,H) (m,k,n,f,g) /\
    G' IN C.obj /\
    i IN C.hom G G' /\ j IN C.hom G' G /\
    C.comp G G' G j i = C.id G /\
    C.comp G' G G' i j = C.id G' ==>
    is_direct_trans C M (L,K0,R,l,r) (G',D,H)
      (C.comp L G G' i m, k, n, C.comp D G G' i f, g)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_direct_trans C M _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_2_def]) >>
  `L IN C.obj /\ K0 IN C.obj /\ R IN C.obj /\
   l IN C.hom K0 L /\ r IN C.hom K0 R` by
    metis_tac[fagt_5_1_def] >>
  `is_pushout C (K0,L,D,G') (l,k)
     (C.comp D G G' i f, C.comp L G G' i m)` by
    (qspecl_then [`C`,`K0`,`L`,`D`,`G`,`G'`,`l`,`k`,`f`,`m`,`i`,`j`] mp_tac
       fagt_6_25_c1_aux_pushout_tgt >> metis_tac[]) >>
  rw[fagt_5_2_def] >>
  metis_tac[fagt_6_25_c1_aux_hom_comp]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_dt_obj:
  !(C : ('o,'m) cat) M p G D H d.
    is_direct_trans C M p (G,D,H) d ==> G IN C.obj /\ D IN C.obj /\ H IN C.obj
Proof
  rpt strip_tac >>
  PairCases_on `p` >>
  PairCases_on `d` >>
  fs[fagt_5_2_def]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_direct_iso_objs:
  !(C : ('o,'m) cat) M p G G' D H d.
    is_category C /\
    is_direct_trans C M p (G,D,H) d /\
    G IN C.obj /\ G' IN C.obj /\ objs_iso C G G' ==>
    ?d'. is_direct_trans C M p (G',D,H) d'
Proof
  rpt strip_tac >>
  PairCases_on `p` >>
  PairCases_on `d` >>
  qpat_x_assum `objs_iso C G G'`
    (strip_assume_tac o REWRITE_RULE [fagt_5_2_iso_def]) >>
  qexists_tac `(C.comp p0 G G' i d0, d1, d2, C.comp D G G' i d3, d4)` >>
  metis_tac[fagt_6_25_c1_aux_direct_iso]
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_T_direct_right_clauses:
  (∀C M P G G'.
     G IN C.obj ∧ G' IN C.obj ∧ objs_iso C G G' ⇒
     is_category C ∧ is_ahs C M P ⇒
     ∀Tgt p0 D0 d0. p0 IN P ∧
       is_direct_trans C M p0 (G',D0,Tgt) d0 ⇒
       is_transformation_P C M P G Tgt) ∧
  (∀C M P G H H' p D d.
     p IN P ∧ is_direct_trans C M p (G,D,H) d ∧
     (is_category C ∧ is_ahs C M P ⇒
      ∀Tgt p0 D0 d0. p0 IN P ∧
        is_direct_trans C M p0 (H',D0,Tgt) d0 ⇒
        is_transformation_P C M P H Tgt) ⇒
     is_category C ∧ is_ahs C M P ⇒
     ∀Tgt p0 D0 d0. p0 IN P ∧
       is_direct_trans C M p0 (H',D0,Tgt) d0 ⇒
       is_transformation_P C M P G Tgt)
Proof
  rpt conj_tac
  >- (rpt strip_tac >>
      `objs_iso C G' G` by metis_tac[fagt_6_25_c1_aux_iso_sym] >>
      `?d'. is_direct_trans C M p0 (G,D0,Tgt) d'` by
        metis_tac[fagt_6_25_c1_aux_direct_iso_objs] >>
      `Tgt IN C.obj` by metis_tac[fagt_6_25_c1_aux_dt_obj] >>
      `objs_iso C Tgt Tgt` by metis_tac[fagt_6_25_c1_aux_iso_refl] >>
      `is_transformation_P C M P Tgt Tgt` by
        metis_tac[is_transformation_P_rules] >>
      metis_tac[is_transformation_P_rules])
  >- (rpt strip_tac >> metis_tac[is_transformation_P_rules])
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_T_direct_right:
  !(C : ('o,'m) cat) M P G H H' p D d.
    is_category C /\ is_ahs C M P /\
    is_transformation_P C M P G H /\
    p IN P /\ is_direct_trans C M p (H,D,H') d ==>
    is_transformation_P C M P G H'
Proof
  rpt strip_tac >>
  qpat_x_assum `is_transformation_P C M P G H` mp_tac >>
  rpt strip_tac >>
  ASSUM_LIST (fn thms =>
    let
      val ind_th = SIMP_RULE bool_ss []
        (Q.SPEC
          `\C0 M0 P0 G0 H0. is_category C0 /\ is_ahs C0 M0 P0 ==>
              !Tgt p0 D0 d0. p0 IN P0 /\
                is_direct_trans C0 M0 p0 (H0,D0,Tgt) d0 ==>
                is_transformation_P C0 M0 P0 G0 Tgt`
          is_transformation_P_ind)
      val cl_th = fagt_6_25_c1_aux_T_direct_right_clauses
      val (_, tysub) =
        match_term (concl cl_th) (fst (dest_imp (concl ind_th)))
      val cl_th' = INST_TYPE tysub cl_th
      val U = MP ind_th cl_th'
      val tGH = List.nth (thms, 0)
      val ahs = List.nth (thms, 3)
      val cat = List.nth (thms, 4)
    in
      fn (asl, w) =>
        let
          val (_, [C, M, P, G, H']) = strip_comb w
          val (_, [_, _, _, _, H]) = strip_comb (concl tGH)
          val (v0, _) = dest_forall (concl U)
          fun collect (t, t') =
            if is_vartype t then [{redex = t, residue = t'}]
            else
              let
                val (_, args1) = dest_type t
                val (_, args2) = dest_type t'
              in
                List.concat (ListPair.map collect (args1, args2))
              end
          val U_inst = INST_TYPE (collect (type_of v0, type_of C)) U
          val U' = SPECL [C, M, P, G, H] U_inst
          val th1 = MP U' tGH
          val th2 = MP th1 (CONJ cat ahs)
        in
          metis_tac[th2] (asl, w)
        end
    end)
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_T_iso_right_clauses:
  (∀C M P G G'.
     G IN C.obj ∧ G' IN C.obj ∧ objs_iso C G G' ⇒
     is_category C ∧ is_ahs C M P ⇒
     ∀K00. K00 IN C.obj ∧ objs_iso C G' K00 ⇒
       is_transformation_P C M P G K00) ∧
  (∀C M P G H H' p D d.
     p IN P ∧ is_direct_trans C M p (G,D,H) d ∧
     (is_category C ∧ is_ahs C M P ∧ H' IN C.obj ⇒
      ∀K00. K00 IN C.obj ∧ objs_iso C H' K00 ⇒
        is_transformation_P C M P H K00) ⇒
     is_category C ∧ is_ahs C M P ∧ H' IN C.obj ⇒
     ∀K00. K00 IN C.obj ∧ objs_iso C H' K00 ⇒
       is_transformation_P C M P G K00)
Proof
  rpt conj_tac
  >- (rpt strip_tac >>
      metis_tac[is_transformation_P_rules,
                fagt_6_25_c1_aux_iso_trans])
  >- (rpt strip_tac >> metis_tac[is_transformation_P_rules])
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_T_iso_right:
  !(C : ('o,'m) cat) M P G H K0.
    is_category C /\ is_ahs C M P /\
    is_transformation_P C M P G H /\
    H IN C.obj /\ K0 IN C.obj /\ objs_iso C H K0 ==>
    is_transformation_P C M P G K0
Proof
  rpt strip_tac >>
  qpat_x_assum `is_transformation_P C M P G H` mp_tac >>
  rpt strip_tac >>
  ASSUM_LIST (fn thms =>
    let
      val ind_th = SIMP_RULE bool_ss []
        (Q.SPEC
          `\C0 M0 P0 G0 H0. is_category C0 /\ is_ahs C0 M0 P0 /\
              H0 IN C0.obj ==>
              !K00. K00 IN C0.obj /\ objs_iso C0 H0 K00 ==>
                    is_transformation_P C0 M0 P0 G0 K00`
          is_transformation_P_ind)
      val cl_th = fagt_6_25_c1_aux_T_iso_right_clauses
      val (_, tysub) =
        match_term (concl cl_th) (fst (dest_imp (concl ind_th)))
      val cl_th' = INST_TYPE tysub cl_th
      val U = MP ind_th cl_th'
      val tGH = List.nth (thms, 0)
      val iso = List.nth (thms, 1)
      val kobj = List.nth (thms, 2)
      val hobj = List.nth (thms, 3)
      val ahs = List.nth (thms, 4)
      val cat = List.nth (thms, 5)
    in
      fn (asl, w) =>
        let
          val (_, [C, M, P, G, K0]) = strip_comb w
          val (_, [_, _, _, _, H]) = strip_comb (concl tGH)
          val (v0, _) = dest_forall (concl U)
          fun collect (t, t') =
            if is_vartype t then [{redex = t, residue = t'}]
            else
              let
                val (op1, args1) = dest_type t
                val (_, args2) = dest_type t'
              in
                List.concat (ListPair.map collect (args1, args2))
              end
          val U_inst = INST_TYPE (collect (type_of v0, type_of C)) U
          val U' = SPECL [C, M, P, G, H] U_inst
          val th1 = MP U' tGH
          val th2 = MP th1 (CONJ cat (CONJ ahs hobj))
          val th3 = SPECL [K0] th2
          val th4 = MP th3 (CONJ kobj iso)
        in
          ACCEPT_TAC th4 (asl, w)
        end
    end)
QED

(* aux for 6.25-c1 *)
Theorem fagt_6_25_c1_aux_main_clauses:
  (∀C M P G G'.
     G IN C.obj ∧ G' IN C.obj ∧ objs_iso C G G' ⇒
     is_category C ∧ is_ahs C M P ⇒
     ∀G0. is_transformation_P C M P G0 G ⇒
           is_transformation_P C M P G0 G') ∧
  (∀C M P G H H' p D d.
     p IN P ∧ is_direct_trans C M p (G,D,H) d ∧
     (is_category C ∧ is_ahs C M P ⇒
      ∀G0. is_transformation_P C M P G0 H ⇒
            is_transformation_P C M P G0 H') ⇒
     is_category C ∧ is_ahs C M P ⇒
     ∀G0. is_transformation_P C M P G0 G ⇒
           is_transformation_P C M P G0 H')
Proof
  rpt conj_tac
  >- (rpt strip_tac >> rpt strip_tac >>
      ASSUM_LIST (fn thms =>
        let
          val tGHb = List.nth (thms, 0)
          val ahs = List.nth (thms, 1)
          val cat = List.nth (thms, 2)
          val iso = List.nth (thms, 3)
          val kobj = List.nth (thms, 4)
          val hobj = List.nth (thms, 5)
        in
          fn (asl, w) =>
            let
              val (_, [C', M', P', G0, G'']) = strip_comb w
              val (_, [_, _, _, _, G']) =
                strip_comb (concl tGHb)
              val (v0, _) =
                dest_forall (concl fagt_6_25_c1_aux_T_iso_right)
              fun collect (t, t') =
                if is_vartype t then [{redex = t, residue = t'}]
                else
                  let
                    val (_, args1) = dest_type t
                    val (_, args2) = dest_type t'
                  in
                    List.concat (ListPair.map collect (args1, args2))
                  end
              val th_i = INST_TYPE
                (collect (type_of v0, type_of C'))
                fagt_6_25_c1_aux_T_iso_right
              val th_s = SPECL [C', M', P', G0, G', G''] th_i
              val prems = CONJ cat
                (CONJ ahs
                  (CONJ tGHb
                    (CONJ hobj (CONJ kobj iso))))
              val th_r = MP th_s prems
            in
              ACCEPT_TAC th_r (asl, w)
            end
        end))
  >- (rpt strip_tac >> rpt strip_tac >>
      ASSUM_LIST (fn thms =>
        let
          val tGHb = List.nth (thms, 0)
          val ahs = List.nth (thms, 1)
          val cat = List.nth (thms, 2)
          val ih = List.nth (thms, 3)
          val dir = List.nth (thms, 4)
          val pin = List.nth (thms, 5)
        in
          fn (asl, w) =>
            let
              val (_, [C', M', P', G0, H'']) = strip_comb w
              val (_, [_, _, _, _, G']) =
                strip_comb (concl tGHb)
              val (_, dargs) = strip_comb (concl dir)
              val pterm = List.nth (dargs, 2)
              val tup = List.nth (dargs, 3)
              val dterm = List.nth (dargs, 4)
              val (_, [_, rest]) = strip_comb tup
              val (_, [Dterm, H'term]) = strip_comb rest
              val (v0, _) =
                dest_forall (concl fagt_6_25_c1_aux_T_direct_right)
              fun collect (t, t') =
                if is_vartype t then [{redex = t, residue = t'}]
                else
                  let
                    val (_, args1) = dest_type t
                    val (_, args2) = dest_type t'
                  in
                    List.concat (ListPair.map collect (args1, args2))
                  end
              val th_i = INST_TYPE
                (collect (type_of v0, type_of C'))
                fagt_6_25_c1_aux_T_direct_right
              val th_s = SPECL
                [C', M', P', G0, G', H'term, pterm, Dterm, dterm]
                th_i
              val prems = CONJ cat
                (CONJ ahs (CONJ tGHb (CONJ pin dir)))
              val th_mid = MP th_s prems
              val ih_all = MP ih (CONJ cat ahs)
              val ih_g = SPECL [G0] ih_all
              val th_r = MP ih_g th_mid
            in
              ACCEPT_TAC th_r (asl, w)
            end
        end))
QED

(* Claim 6.25-c1 p144 l48 | deps: Def 5.2, Def 5.4 | proof: own *)
Theorem fagt_6_25_c1:
  !(C : ('o,'m) cat) M P G H K0.
    is_category C /\ is_ahs C M P /\
    is_transformation_P C M P G H /\
    is_transformation_P C M P H K0 ==>
    is_transformation_P C M P G K0
Proof
  rpt strip_tac >>
  qpat_x_assum `is_transformation_P C M P H K0` mp_tac >>
  rpt strip_tac >>
  ASSUM_LIST (fn thms =>
    let
      val ind_th = CONV_RULE (DEPTH_CONV BETA_CONV)
        (Q.SPEC
          `\C0 M0 P0 H0 K00. is_category C0 /\ is_ahs C0 M0 P0 ==>
              !G0. is_transformation_P C0 M0 P0 G0 H0 ==>
                   is_transformation_P C0 M0 P0 G0 K00`
          is_transformation_P_ind)
      val cl_th = fagt_6_25_c1_aux_main_clauses
      val (_, tysub) =
        match_term (concl cl_th) (fst (dest_imp (concl ind_th)))
      val cl_th' = INST_TYPE tysub cl_th
      val U = MP ind_th cl_th'
      val tHK = List.nth (thms, 0)
      val tGH = List.nth (thms, 1)
      val ahs = List.nth (thms, 2)
      val cat = List.nth (thms, 3)
    in
      fn (asl, w) =>
        let
          val (_, [C, M, P, G, K0]) = strip_comb w
          val (_, [_, _, _, H, _]) = strip_comb (concl tHK)
          val (v0, _) = dest_forall (concl U)
          fun collect (t, t') =
            if is_vartype t then [{redex = t, residue = t'}]
            else
              let
                val (_, args1) = dest_type t
                val (_, args2) = dest_type t'
              in
                List.concat (ListPair.map collect (args1, args2))
              end
          val U_inst = INST_TYPE (collect (type_of v0, type_of C)) U
          val U' = SPECL [C, M, P, H, K0] U_inst
          val th1 = MP U' tHK
          val th2 = MP th1 (CONJ cat ahs)
          val th3 = SPECL [G] th2
          val th4 = MP th3 tGH
        in
          ACCEPT_TAC th4 (asl, w)
        end
    end)
QED
