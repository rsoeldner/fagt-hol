Theory hlr7_17c2

Ancestors hlr7_16 hlr7_6 hlr6_29u1 hlr6_19c1 hlr6_5c1 hlr6_4 hlr5_27 hlr5_2 hlr5_1 hlr4_26 hlr4_26c1 hlr4_13 catA_1b catA_1 graph2_2 pred_set

(* aux for 7.17-c2: the chosen complement of Def 7.16 is a pushout *)
Theorem fagt_7_17_c2_aux_pc:
  !(C : ('o,'m) cat) K' R X r x.
    lp_pc_ex C K' R X r x ==>
    is_pushout C (K',R,lp_pc_Z C K' R X r x,X) (r,lp_pc_m C K' R X r x)
      (lp_pc_g C K' R X r x,x)
Proof
  rw[lp_pc_ex_def, lp_pc_Z_def, lp_pc_m_def, lp_pc_g_def, lp_pc_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `(Z,m,g)` >> simp[])
  >> simp[fagt_A_20_def]
QED

(* aux for 7.17-c2: the chosen pushout (2) of Def 7.16 is a pushout *)
Theorem fagt_7_17_c2_aux_po2:
  !(C : ('o,'m) cat) M K' L Z l m0.
    is_weak_adhesive_hlr_category C M /\
    K' IN C.obj /\ L IN C.obj /\ Z IN C.obj /\
    l IN C.hom K' L /\ m0 IN C.hom K' Z /\ l IN M ==>
    is_pushout C (K',L,Z,lp_po2_Y C K' L Z l m0) (l,m0)
      (lp_po2_lstar C K' L Z l m0, lp_po2_y C K' L Z l m0)
Proof
  rpt strip_tac >>
  `?D f' g'. is_pushout C (K',L,Z,D) (l,m0) (f',g')` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
     metis_tac[]) >>
  rw[lp_po2_Y_def, lp_po2_lstar_def, lp_po2_y_def, lp_po2_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `(D,f',g')` >> simp[])
  >> simp[]
QED

(* aux for 7.17-c2: an M'-match of X in H gives an M'-match of Y in G *)
Theorem fagt_7_17_c2_aux_core:
  !(C : ('o,'m) cat) M Mp L K' R l r G D H m k n f g X x Z m0 rs Y ls y p.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    mprime_pushpull_closed_along_M C M Mp /\
    has_M_Mprime_po_pb_decomp C M Mp /\
    is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) /\
    is_pushout C (K',R,Z,X) (r,m0) (rs,x) /\
    is_pushout C (K',L,Z,Y) (l,m0) (ls,y) /\
    p IN C.hom X H /\ p IN Mp /\ C.comp R X H p x = n ==>
    ?q. q IN C.hom Y G /\ q IN Mp /\ C.comp L Y G q y = m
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
  (* 1: restrict the inverse step along p (Rem 6.19) *)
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
  (* 2: the two complements of (r,x) agree up to iso (Thm 4.26 item 4) *)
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
  (* 3: d o i : Z -> D is in M' *)
  qabbrev_tac `e = C.comp Z D0 D d i` >>
  `e IN C.hom Z D` by simp[Abbr `e`] >>
  `C.comp D0 Z D e j = C.comp D0 D D (C.id D) d` by
    (simp[Abbr `e`] >> metis_tac[]) >>
  `is_pushout C (D0,Z,D,D) (j,d) (C.id D,e)` by
    (irule fagt_6_5_c1_aux_isosq >> simp[]) >>
  `e IN Mp` by (fs[fagt_6_29_u1_pp_def] >> metis_tac[]) >>
  `C.comp K' Z D e m0 = k` by (simp[Abbr `e`] >> metis_tac[]) >>
  (* 4: the mediating q : Y -> G of pushout (2) *)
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
  qexists_tac `q` >> simp[] >>
  (* 5: q is in M' by pushout decomposition and closure along M *)
  `is_pushout C (K',Z,L,Y) (m0,l) (y,ls)` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (K',D,L,G) (k,l) (m,f)` by metis_tac[fagt_4_26_c1] >>
  qspecl_then [`C`,`K'`,`Z`,`L`,`Y`,`D`,`G`,`m0`,`l`,`y`,`ls`,`e`,`q`,`f`]
    mp_tac fagt_6_4_aux_po_decomp >>
  impl_tac >- simp[] >> strip_tac >>
  `is_pushout C (Z,Y,D,G) (ls,e) (f,q)` by metis_tac[fagt_4_26_c1] >>
  fs[fagt_6_29_u1_pp_def] >> metis_tac[]
QED

(* Claim 7.17-c2 p161 l20 | deps: Def 7.16, Def 7.6, Def 5.27, Thm 6.18, Rem 6.19, Thm 4.26 | proof: own *)
Theorem fagt_7_17_c2:
  !(C : ('o,'m) cat) M Mp L K' R l r G D H m k n f g X x Cf xif.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    mprime_pushpull_closed_along_M C M Mp /\ mprime_po_pb_decomp C M Mp /\
    is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) /\
    X IN C.obj /\ x IN C.hom R X /\ lp_pc_ex C K' R X r x ==>
    (?Y y. lp_acon C M Mp L K' R l r (acon_atom {} X x Cf xif) =
           acon_atom {} Y y (\i. ARB) (\i. ARB)) /\
    (acon_sat C Mp L G m (lp_acon C M Mp L K' R l r (acon_atom {} X x Cf xif)) <=>
     acon_sat C Mp R H n (acon_atom {} X x Cf xif))
Proof
  rpt gen_tac >> strip_tac >>
  `is_weak_adhesive_hlr_category C M` by metis_tac[fagt_6_4_aux_adh_weak] >>
  `has_M_Mprime_po_pb_decomp C M Mp` by fs[fagt_6_29_u1_popb_def] >>
  drule fagt_7_17_c2_aux_pc >> strip_tac >>
  simp[fagt_7_16_def] >>
  qabbrev_tac `Z = lp_pc_Z C K' R X r x` >>
  qabbrev_tac `m0 = lp_pc_m C K' R X r x` >>
  qabbrev_tac `rs = lp_pc_g C K' R X r x` >>
  `K' IN C.obj /\ L IN C.obj /\ Z IN C.obj /\ l IN C.hom K' L /\
   m0 IN C.hom K' Z /\ l IN M` by fs[fagt_2_16_def, fagt_5_2_def, fagt_5_1_def] >>
  `is_pushout C (K',L,Z,lp_po2_Y C K' L Z l m0) (l,m0)
     (lp_po2_lstar C K' L Z l m0, lp_po2_y C K' L Z l m0)` by
    metis_tac[fagt_7_17_c2_aux_po2] >>
  qabbrev_tac `Y = lp_po2_Y C K' L Z l m0` >>
  qabbrev_tac `ls = lp_po2_lstar C K' L Z l m0` >>
  qabbrev_tac `y = lp_po2_y C K' L Z l m0` >>
  `is_direct_trans C M (R,K',L,r,l) (H,D,G) (n,k,m,g,f)` by
    fs[fagt_5_2_def, fagt_5_1_def] >>
  `G IN C.obj /\ H IN C.obj /\ R IN C.obj /\ Y IN C.obj /\
   m IN C.hom L G /\ n IN C.hom R H /\ y IN C.hom L Y` by
    fs[fagt_2_16_def, fagt_5_2_def] >>
  (* n has an M'-extension along x iff m has one along y *)
  `!p. p IN C.hom X H /\ p IN Mp /\ C.comp R X H p x = n ==>
       ?q. q IN C.hom Y G /\ q IN Mp /\ C.comp L Y G q y = m` by
    (rpt strip_tac >>
     qspecl_then [`C`,`M`,`Mp`,`L`,`K'`,`R`,`l`,`r`,`G`,`D`,`H`,`m`,`k`,`n`,
                  `f`,`g`,`X`,`x`,`Z`,`m0`,`rs`,`Y`,`ls`,`y`,`p`] mp_tac
       fagt_7_17_c2_aux_core >>
     impl_tac >- simp[] >> simp[]) >>
  `!q. q IN C.hom Y G /\ q IN Mp /\ C.comp L Y G q y = m ==>
       ?p. p IN C.hom X H /\ p IN Mp /\ C.comp R X H p x = n` by
    (rpt strip_tac >>
     qspecl_then [`C`,`M`,`Mp`,`R`,`K'`,`L`,`r`,`l`,`H`,`D`,`G`,`n`,`k`,`m`,
                  `g`,`f`,`Y`,`y`,`Z`,`m0`,`ls`,`X`,`rs`,`x`,`q`] mp_tac
       fagt_7_17_c2_aux_core >>
     impl_tac >- simp[] >> simp[]) >>
  simp[fagt_7_6_def] >> metis_tac[]
QED
