Theory hlr7_17c3

Ancestors hlr7_17c2 hlr7_16 hlr7_6 hlr6_29u1 hlr6_19c1 hlr6_5c1 hlr6_4 hlr5_27 hlr5_2 hlr5_1 hlr4_26 hlr4_26c1 hlr4_13 catA_1b catA_1 graph2_2 pred_set

(* aux for 7.17-c3: the inner complements of Def 7.16 are chosen like the outer one *)
Theorem fagt_7_17_c3_aux_ipc:
  !(C : ('o,'m) cat) Z X Ci rs xi.
    lp_ipc_ex C Z X Ci rs xi = lp_pc_ex C Z X Ci rs xi /\
    lp_ipc_Zi C Z X Ci rs xi = lp_pc_Z C Z X Ci rs xi /\
    lp_ipc_zi C Z X Ci rs xi = lp_pc_m C Z X Ci rs xi
Proof
  simp[lp_ipc_ex_def, lp_pc_ex_def, lp_ipc_Zi_def, lp_pc_Z_def, lp_ipc_zi_def,
       lp_pc_m_def, lp_ipc_def, lp_pc_def]
QED

(* aux for 7.17-c3: the pushouts (4) of Def 7.16 are chosen like pushout (2) *)
Theorem fagt_7_17_c3_aux_po4:
  !(C : ('o,'m) cat) Z Y Zi ls zi.
    lp_po4_D C Z Y Zi ls zi = lp_po2_Y C Z Y Zi ls zi /\
    lp_po4_yi C Z Y Zi ls zi = lp_po2_y C Z Y Zi ls zi
Proof
  simp[lp_po4_D_def, lp_po2_Y_def, lp_po4_yi_def, lp_po2_y_def, lp_po4_def,
       lp_po2_def]
QED

(* aux for 7.17-c3: 7.17-c2's core, also giving the middle square split into two pushouts *)
Theorem fagt_7_17_c3_aux_core:
  !(C : ('o,'m) cat) M Mp L K' R l r G D H m k n f g X x Z m0 rs Y ls y p.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    mprime_pushpull_closed_along_M C M Mp /\
    has_M_Mprime_po_pb_decomp C M Mp /\
    is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) /\
    is_pushout C (K',R,Z,X) (r,m0) (rs,x) /\
    is_pushout C (K',L,Z,Y) (l,m0) (ls,y) /\
    p IN C.hom X H /\ p IN Mp /\ C.comp R X H p x = n ==>
    ?q e. q IN C.hom Y G /\ q IN Mp /\ C.comp L Y G q y = m /\
          e IN C.hom Z D /\
          is_pushout C (Z,Y,D,G) (ls,e) (f,q) /\
          is_pushout C (Z,X,D,H) (rs,e) (g,p)
Proof
  rpt strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `is_pushout C (K',L,D,G) (l,k) (f,m) /\ is_pushout C (K',R,D,H) (r,k) (g,n) /\
   l IN M /\ r IN M` by fs[fagt_5_2_def, fagt_5_1_def] >>
  `is_direct_trans C M (R,K',L,r,l) (H,D,G) (n,k,m,g,f)` by
    fs[fagt_5_2_def, fagt_5_1_def] >>
  `K' IN C.obj /\ L IN C.obj /\ R IN C.obj /\ D IN C.obj /\ G IN C.obj /\
   H IN C.obj /\ X IN C.obj /\ Y IN C.obj /\ Z IN C.obj /\
   l IN C.hom K' L /\ r IN C.hom K' R /\ k IN C.hom K' D /\ f IN C.hom D G /\
   g IN C.hom D H /\ m IN C.hom L G /\ n IN C.hom R H /\
   m0 IN C.hom K' Z /\ rs IN C.hom Z X /\ x IN C.hom R X /\
   ls IN C.hom Z Y /\ y IN C.hom L Y /\
   C.comp K' D G f k = C.comp K' L G m l` by fs[fagt_2_16_def] >>
  qspecl_then [`C`,`M`,`Mp`,`R`,`K'`,`L`,`r`,`l`,`H`,`D`,`G`,`n`,`k`,`m`,
               `g`,`f`,`p`,`X`,`x`] mp_tac fagt_6_19_c1 >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`H0`,`D0`,`k0`,`n0`,`f0`,`g0`,`d`,`h`]
                strip_assume_tac) >>
  `is_pushout C (K',R,D0,X) (r,k0) (f0,x)` by fs[fagt_5_2_def] >>
  `D0 IN C.obj /\ k0 IN C.hom K' D0 /\ f0 IN C.hom D0 X` by fs[fagt_2_16_def] >>
  `d IN C.hom D0 D` by fs[fagt_A_22_def] >>
  `g IN M /\ rs IN M /\ f0 IN M /\ ls IN M` by
    metis_tac[fagt_6_19_c1_aux_po_M] >>
  `d IN Mp` by (fs[fagt_6_29_u1_pp_def] >> metis_tac[]) >>
  qspecl_then [`C`,`M`,`K'`,`R`,`Z`,`D0`,`X`,`r`,`m0`,`x`,`rs`,`k0`,`f0`]
    mp_tac (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 fagt_4_26))) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  qpat_assum `iso C Z D0 i`
    (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  `C.comp D0 Z X rs j = f0` by
    (qpat_x_assum `C.comp Z D0 X f0 i = rs` (SUBST1_TAC o SYM) >>
     `C.comp D0 Z X (C.comp Z D0 X f0 i) j =
      C.comp D0 D0 X f0 (C.comp D0 Z D0 i j)` by simp[] >>
     simp[]) >>
  `j IN M` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
        REWRITE_RULE [fagt_4_13_def]) >>
     disch_then (qspecl_then [`D0`,`Z`,`X`,`j`,`rs`] mp_tac) >> simp[]) >>
  `iso C D0 Z j` by (simp[fagt_A_9_def] >> qexists_tac `i` >> simp[]) >>
  `iso C D D (C.id D)` by
    (simp[fagt_A_9_def] >> qexists_tac `C.id D` >> metis_tac[]) >>
  `iso C Z D0 i` by (simp[fagt_A_9_def] >> qexists_tac `j` >> simp[]) >>
  qabbrev_tac `e = C.comp Z D0 D d i` >>
  `e IN C.hom Z D` by simp[Abbr `e`] >>
  `C.comp D0 Z D e j = C.comp D0 D D (C.id D) d` by
    (simp[Abbr `e`] >> metis_tac[]) >>
  `is_pushout C (D0,Z,D,D) (j,d) (C.id D,e)` by
    (irule fagt_6_5_c1_aux_isosq >> simp[]) >>
  `e IN Mp` by (fs[fagt_6_29_u1_pp_def] >> metis_tac[]) >>
  `C.comp K' Z D e m0 = k` by (simp[Abbr `e`] >> metis_tac[]) >>
  (* the X-side square: pushout (D0,X,D,H) precomposed with the iso i *)
  `C.comp Z D0 D d i = C.comp Z D D (C.id D) e` by simp[Abbr `e`] >>
  `is_pushout C (Z,D0,D,D) (i,e) (C.id D,d)` by
    (irule fagt_6_5_c1_aux_isosq >> simp[]) >>
  `is_pushout C (Z,X,D,H) (rs,e) (g,p)` by
    (qspecl_then [`C`,`Z`,`D0`,`D`,`D`,`X`,`H`,`i`,`e`,`C.id D`,`d`,`f0`,`g`,
                  `p`] mp_tac (CONJUNCT1 fagt_A_21) >>
     simp[]) >>
  `C.comp K' Z G (C.comp Z D G f e) m0 = C.comp K' L G m l` by
    (`C.comp K' Z G (C.comp Z D G f e) m0 =
      C.comp K' D G f (C.comp K' Z D e m0)` by simp[] >>
     pop_assum SUBST1_TAC >> simp[]) >>
  `?q. q IN C.hom Y G /\ C.comp L Y G q y = m /\
       C.comp Z Y G q ls = C.comp Z D G f e` by
    (qpat_assum `is_pushout C (K',L,Z,Y) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
     first_x_assum (qspecl_then [`G`,`m`,`C.comp Z D G f e`] mp_tac) >>
     impl_tac >- simp[] >>
     simp[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `is_pushout C (K',Z,L,Y) (m0,l) (y,ls)` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (K',D,L,G) (k,l) (m,f)` by metis_tac[fagt_4_26_c1] >>
  qspecl_then [`C`,`K'`,`Z`,`L`,`Y`,`D`,`G`,`m0`,`l`,`y`,`ls`,`e`,`q`,`f`]
    mp_tac fagt_6_4_aux_po_decomp >>
  impl_tac >- simp[] >> strip_tac >>
  `is_pushout C (Z,Y,D,G) (ls,e) (f,q)` by metis_tac[fagt_4_26_c1] >>
  `q IN Mp` by (fs[fagt_6_29_u1_pp_def] >> metis_tac[]) >>
  qexistsl_tac [`q`,`e`] >> simp[]
QED

(* aux for 7.17-c3: the chosen pushout complement of Def 7.16 is one *)
Theorem fagt_7_17_c3_aux_pc:
  !(C : ('o,'m) cat) K0 R X r x.
    lp_pc_ex C K0 R X r x ==>
    is_pushout C (K0,R,lp_pc_Z C K0 R X r x,X) (r,lp_pc_m C K0 R X r x)
      (lp_pc_g C K0 R X r x,x)
Proof
  rw[lp_pc_ex_def, lp_pc_Z_def, lp_pc_m_def, lp_pc_g_def, lp_pc_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `(Z,m,g)` >> simp[])
  >> fs[fagt_A_20_def]
QED

(* aux for 7.17-c3: the chosen inner pushout complement of Def 7.16 is one *)
Theorem fagt_7_17_c3_aux_ipcpo:
  !(C : ('o,'m) cat) Z X Ci rs xi.
    lp_ipc_ex C Z X Ci rs xi ==>
    ?ziC. is_pushout C (Z,X,lp_ipc_Zi C Z X Ci rs xi,Ci)
            (rs,lp_ipc_zi C Z X Ci rs xi) (ziC,xi)
Proof
  rw[lp_ipc_ex_def, lp_ipc_Zi_def, lp_ipc_zi_def, lp_ipc_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `(Zi,zi,ziC)` >> simp[])
  >> rw[fagt_A_20_def] >> metis_tac[]
QED

(* aux for 7.17-c3: a chosen pushout of Def 7.16 is one when some pushout exists *)
Theorem fagt_7_17_c3_aux_po:
  !(C : ('o,'m) cat) K0 L Z l m.
    (?D a b. is_pushout C (K0,L,Z,D) (l,m) (a,b)) ==>
    is_pushout C (K0,L,Z,lp_po2_Y C K0 L Z l m) (l,m)
      (lp_po2_lstar C K0 L Z l m,lp_po2_y C K0 L Z l m) /\
    ?a. is_pushout C (K0,L,Z,lp_po4_D C K0 L Z l m) (l,m)
          (a,lp_po4_yi C K0 L Z l m)
Proof
  rpt gen_tac >> strip_tac >>
  simp[lp_po2_Y_def, lp_po2_lstar_def, lp_po2_y_def, lp_po2_def,
       lp_po4_D_def, lp_po4_yi_def, lp_po4_def] >>
  `?t. is_pushout C (K0,L,Z,FST t) (l,m) (SND t)` by
    (qexists_tac `(D,a,b)` >> simp[]) >>
  SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> PairCases_on `x` >> fs[] >> metis_tac[]
QED

(* aux for 7.17-c3: a match of an inner pushout (4) object gives one of the matching C_i *)
Theorem fagt_7_17_c3_aux_inner:
  !(C : ('o,'m) cat) M Mp Z Y X D G H Zi Di Ci ls rs e f q g p zi zD yi
    q1 ziC xi.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    mprime_pushpull_closed_along_M C M Mp /\
    has_M_Mprime_po_pb_decomp C M Mp /\
    is_pushout C (Z,Y,D,G) (ls,e) (f,q) /\
    is_pushout C (Z,X,D,H) (rs,e) (g,p) /\
    ls IN M /\ rs IN M /\ f IN M /\
    is_pushout C (Z,Y,Zi,Di) (ls,zi) (zD,yi) /\
    q1 IN C.hom Di G /\ q1 IN Mp /\ C.comp Y Di G q1 yi = q /\
    is_pushout C (Z,X,Zi,Ci) (rs,zi) (ziC,xi) ==>
    ?q2. q2 IN C.hom Ci H /\ q2 IN Mp /\ C.comp X Ci H q2 xi = p
Proof
  rpt strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `Z IN C.obj /\ Y IN C.obj /\ X IN C.obj /\ D IN C.obj /\ G IN C.obj /\
   H IN C.obj /\ Zi IN C.obj /\ Di IN C.obj /\ Ci IN C.obj /\
   ls IN C.hom Z Y /\ rs IN C.hom Z X /\ e IN C.hom Z D /\
   f IN C.hom D G /\ q IN C.hom Y G /\ g IN C.hom D H /\ p IN C.hom X H /\
   zi IN C.hom Z Zi /\ zD IN C.hom Zi Di /\ yi IN C.hom Y Di /\
   ziC IN C.hom Zi Ci /\ xi IN C.hom X Ci /\
   C.comp Z D G f e = C.comp Z Y G q ls /\
   C.comp Z D H g e = C.comp Z X H p rs /\
   C.comp Z Zi Di zD zi = C.comp Z Y Di yi ls /\
   C.comp Z Zi Ci ziC zi = C.comp Z X Ci xi rs` by fs[fagt_2_16_def] >>
  `?P z1 r1. is_pullback C (P,Di,D,G) (f,q1) (z1,r1)` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 6 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     disch_then (qspecl_then [`Di`,`D`,`G`,`f`,`q1`] mp_tac) >> simp[]) >>
  `P IN C.obj /\ z1 IN C.hom P Di /\ r1 IN C.hom P D /\
   C.comp P Di G q1 z1 = C.comp P D G f r1` by fs[fagt_2_22_def] >>
  `r1 IN Mp` by (fs[fagt_6_29_u1_pp_def] >> metis_tac[]) >>
  `C.comp Z Di G q1 (C.comp Z Y Di yi ls) = C.comp Z Y G q ls` by
    (`C.comp Z Di G q1 (C.comp Z Y Di yi ls) =
      C.comp Z Y G (C.comp Y Di G q1 yi) ls` by simp[] >>
     metis_tac[]) >>
  `?kk. kk IN C.hom Z P /\ C.comp Z P Di z1 kk = C.comp Z Y Di yi ls /\
        C.comp Z P D r1 kk = e` by
    (qpat_assum `is_pullback C (P,Di,D,G) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
     first_x_assum (qspecl_then [`Z`,`C.comp Z Y Di yi ls`,`e`] mp_tac) >>
     impl_tac >- simp[] >>
     simp[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  qpat_assum `has_M_Mprime_po_pb_decomp C M Mp`
    (mp_tac o REWRITE_RULE [fagt_5_27_def]) >>
  disch_then (qspecl_then [`Z`,`P`,`Y`,`Di`,`D`,`G`,`kk`,`ls`,`r1`,`z1`,
                           `yi`,`f`,`q1`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[fagt_4_26_c1]) >> strip_tac >>
  `is_pushout C (Z,Y,P,Di) (ls,kk) (z1,yi)` by metis_tac[fagt_4_26_c1] >>
  `z1 IN M /\ zD IN M /\ ziC IN M` by metis_tac[fagt_6_19_c1_aux_po_M] >>
  qspecl_then [`C`,`M`,`Z`,`Y`,`P`,`Zi`,`Di`,`ls`,`kk`,`yi`,`z1`,`zi`,`zD`]
    mp_tac (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 fagt_4_26))) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `h` strip_assume_tac) >>
  qpat_assum `iso C P Zi h` (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  `h IN M` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 4 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     disch_then (qspecl_then [`P`,`Zi`,`Di`,`h`,`zD`] mp_tac) >> simp[]) >>
  qabbrev_tac `r2 = C.comp Zi P D r1 j` >>
  `r2 IN C.hom Zi D` by simp[Abbr `r2`] >>
  `C.comp P Zi D r2 h = C.comp P D D (C.id D) r1` by
    (simp[Abbr `r2`] >>
     `C.comp P Zi D (C.comp Zi P D r1 j) h =
      C.comp P P D r1 (C.comp P Zi P j h)` by simp[] >>
     simp[]) >>
  `iso C D D (C.id D)` by
    (simp[fagt_A_9_def] >> qexists_tac `C.id D` >> simp[]) >>
  `is_pushout C (P,Zi,D,D) (h,r1) (C.id D,r2)` by
    (irule fagt_6_5_c1_aux_isosq >> simp[]) >>
  `r2 IN Mp` by (fs[fagt_6_29_u1_pp_def] >> metis_tac[]) >>
  `C.comp Z Zi D r2 zi = e` by
    (qpat_x_assum `C.comp Z P Zi h kk = zi` (SUBST1_TAC o SYM) >>
     simp[Abbr `r2`] >>
     `C.comp Z Zi P j (C.comp Z P Zi h kk) = kk` by metis_tac[] >>
     `C.comp Z Zi D (C.comp Zi P D r1 j) (C.comp Z P Zi h kk) =
      C.comp Z P D r1 (C.comp Z Zi P j (C.comp Z P Zi h kk))` by simp[] >>
     pop_assum SUBST1_TAC >> asm_rewrite_tac[]) >>
  `C.comp Z Zi H (C.comp Zi D H g r2) zi = C.comp Z X H p rs` by
    (`C.comp Z Zi H (C.comp Zi D H g r2) zi =
      C.comp Z D H g (C.comp Z Zi D r2 zi)` by simp[] >>
     simp[]) >>
  `?q2. q2 IN C.hom Ci H /\ C.comp X Ci H q2 xi = p /\
        C.comp Zi Ci H q2 ziC = C.comp Zi D H g r2` by
    (qpat_assum `is_pushout C (Z,X,Zi,Ci) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
     first_x_assum (qspecl_then [`H`,`p`,`C.comp Zi D H g r2`] mp_tac) >>
     impl_tac >- simp[] >>
     simp[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  qexists_tac `q2` >> simp[] >>
  `is_pushout C (Z,Zi,X,Ci) (zi,rs) (xi,ziC)` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (Z,D,X,H) (C.comp Z Zi D r2 zi,rs)
     (C.comp X Ci H q2 xi,g)` by (simp[] >> metis_tac[fagt_4_26_c1]) >>
  `is_pushout C (Zi,D,Ci,H) (r2,ziC) (q2,g)` by
    (qspecl_then [`C`,`Z`,`Zi`,`X`,`Ci`,`D`,`H`,`zi`,`rs`,`xi`,`ziC`,`r2`,
                  `q2`,`g`] mp_tac (CONJUNCT2 fagt_A_21) >>
     simp[]) >>
  `is_pushout C (Zi,Ci,D,H) (ziC,r2) (g,q2)` by metis_tac[fagt_4_26_c1] >>
  fs[fagt_6_29_u1_pp_def] >> metis_tac[]
QED

(* Claim 7.17-c3 p161 l20 | deps: Def 7.16, Def 7.6, Def 5.27, Thm 6.18, Rem 6.19, Thm 4.26, Claim 7.17-c2 | proof: own *)
Theorem fagt_7_17_c3:
  !(C : ('o,'m) cat) M Mp L K' R l r G D H m k n f g (Is : 'i set) X x Cf xif.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    mprime_pushpull_closed_along_M C M Mp /\ mprime_po_pb_decomp C M Mp /\
    is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) /\
    X IN C.obj /\ x IN C.hom R X /\
    (!i. i IN Is ==> Cf i IN C.obj /\ xif i IN C.hom X (Cf i)) /\
    Is <> {} /\ lp_pc_ex C K' R X r x ==>
    acon_sat C Mp L G m (lp_acon C M Mp L K' R l r (acon_atom Is X x Cf xif)) ==>
    acon_sat C Mp R H n (acon_atom Is X x Cf xif)
Proof
  rpt gen_tac >>
  `(is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) <=>
   is_weak_adhesive_hlr_category C M` by metis_tac[fagt_6_4_aux_adh_weak] >>
  pop_assum SUBST1_TAC >> strip_tac >>
  `has_M_Mprime_po_pb_decomp C M Mp` by fs[fagt_6_29_u1_popb_def] >>
  qabbrev_tac `Z = lp_pc_Z C K' R X r x` >>
  qabbrev_tac `m0 = lp_pc_m C K' R X r x` >>
  qabbrev_tac `rs = lp_pc_g C K' R X r x` >>
  `is_pushout C (K',R,Z,X) (r,m0) (rs,x)` by
    (unabbrev_all_tac >> metis_tac[fagt_7_17_c3_aux_pc]) >>
  `L IN C.obj /\ K' IN C.obj /\ l IN C.hom K' L /\ l IN M /\ r IN M /\
   R IN C.obj /\ H IN C.obj /\ G IN C.obj /\ n IN C.hom R H /\
   m IN C.hom L G` by fs[fagt_5_2_def, fagt_5_1_def] >>
  `Z IN C.obj /\ m0 IN C.hom K' Z` by fs[fagt_2_16_def] >>
  `?D0 a b. is_pushout C (K',L,Z,D0) (l,m0) (a,b)` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     disch_then (qspecl_then [`K'`,`L`,`Z`,`l`,`m0`] mp_tac) >> simp[]) >>
  qabbrev_tac `Y = lp_po2_Y C K' L Z l m0` >>
  qabbrev_tac `ls = lp_po2_lstar C K' L Z l m0` >>
  qabbrev_tac `y = lp_po2_y C K' L Z l m0` >>
  `is_pushout C (K',L,Z,Y) (l,m0) (ls,y)` by
    (unabbrev_all_tac >> metis_tac[fagt_7_17_c3_aux_po]) >>
  simp[fagt_7_16_def, fagt_7_6_def] >> strip_tac >>
  rpt strip_tac >>
  qspecl_then [`C`,`M`,`Mp`,`L`,`K'`,`R`,`l`,`r`,`G`,`D`,`H`,`m`,`k`,`n`,
               `f`,`g`,`X`,`x`,`Z`,`m0`,`rs`,`Y`,`ls`,`y`,`p`]
    mp_tac fagt_7_17_c3_aux_core >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`q`,`e`] strip_assume_tac) >>
  first_x_assum (qspec_then `q` mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`i`,`q1`] strip_assume_tac) >>
  qexists_tac `i` >> simp[] >>
  qabbrev_tac `Zi = lp_ipc_Zi C Z X (Cf i) rs (xif i)` >>
  qabbrev_tac `zi = lp_ipc_zi C Z X (Cf i) rs (xif i)` >>
  `?ziC. is_pushout C (Z,X,Zi,Cf i) (rs,zi) (ziC,xif i)` by
    (unabbrev_all_tac >> metis_tac[fagt_7_17_c3_aux_ipcpo]) >>
  `ls IN M /\ rs IN M` by metis_tac[fagt_6_19_c1_aux_po_M] >>
  `Zi IN C.obj /\ zi IN C.hom Z Zi /\ ls IN C.hom Z Y /\ Y IN C.obj` by
    fs[fagt_2_16_def] >>
  `?D1 a1 b1. is_pushout C (Z,Y,Zi,D1) (ls,zi) (a1,b1)` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     disch_then (qspecl_then [`Z`,`Y`,`Zi`,`ls`,`zi`] mp_tac) >> simp[]) >>
  `?zD. is_pushout C (Z,Y,Zi,lp_po4_D C Z Y Zi ls zi) (ls,zi)
          (zD,lp_po4_yi C Z Y Zi ls zi)` by
    metis_tac[fagt_7_17_c3_aux_po] >>
  `f IN M` by
    (`is_pushout C (K',L,D,G) (l,k) (f,m)` by fs[fagt_5_2_def] >>
     metis_tac[fagt_6_19_c1_aux_po_M]) >>
  qspecl_then [`C`,`M`,`Mp`,`Z`,`Y`,`X`,`D`,`G`,`H`,`Zi`,
               `lp_po4_D C Z Y Zi ls zi`,`Cf i`,`ls`,`rs`,`e`,`f`,`q`,`g`,
               `p`,`zi`,`zD`,`lp_po4_yi C Z Y Zi ls zi`,`q1`,`ziC`,`xif i`]
    mp_tac fagt_7_17_c3_aux_inner >>
  impl_tac >- (rfs[] >> metis_tac[]) >>
  metis_tac[]
QED
