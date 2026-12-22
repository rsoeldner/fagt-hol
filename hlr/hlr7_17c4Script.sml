Theory hlr7_17c4

Ancestors hlr7_17c3 hlr7_17c2 hlr7_16 hlr7_6 hlr6_29u1 hlr6_19c1 hlr6_5c1 hlr6_4 hlr5_27 hlr5_2 hlr5_1 hlr4_26 hlr4_26c1 hlr4_13 catA_1b catA_1 graph2_2 pred_set

(* aux for 7.17-c4: an M'-match of C_i into H gives a pushout complement of r* and x_i *)
Theorem fagt_7_17_c4_aux_ex:
  !(C : ('o,'m) cat) M Mp Z X D H Ci rs e g p q2 xi.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    mprime_pushpull_closed_along_M C M Mp /\
    has_M_Mprime_po_pb_decomp C M Mp /\
    is_pushout C (Z,X,D,H) (rs,e) (g,p) /\ rs IN M /\ g IN M /\
    Ci IN C.obj /\ xi IN C.hom X Ci /\
    q2 IN C.hom Ci H /\ q2 IN Mp /\ C.comp X Ci H q2 xi = p ==>
    ?Zi zi ziC. is_pushout C (Z,X,Zi,Ci) (rs,zi) (ziC,xi)
Proof
  rpt strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `Z IN C.obj /\ X IN C.obj /\ D IN C.obj /\ H IN C.obj /\
   rs IN C.hom Z X /\ e IN C.hom Z D /\ g IN C.hom D H /\ p IN C.hom X H /\
   C.comp Z D H g e = C.comp Z X H p rs` by fs[fagt_2_16_def] >>
  `?P z1 r1. is_pullback C (P,Ci,D,H) (g,q2) (z1,r1)` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 6 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     disch_then (qspecl_then [`Ci`,`D`,`H`,`g`,`q2`] mp_tac) >> simp[]) >>
  `P IN C.obj /\ z1 IN C.hom P Ci /\ r1 IN C.hom P D /\
   C.comp P Ci H q2 z1 = C.comp P D H g r1` by fs[fagt_2_22_def] >>
  `C.comp Z Ci H q2 (C.comp Z X Ci xi rs) = C.comp Z D H g e` by
    (`C.comp Z Ci H q2 (C.comp Z X Ci xi rs) =
      C.comp Z X H (C.comp X Ci H q2 xi) rs` by simp[] >>
     metis_tac[]) >>
  `?kk. kk IN C.hom Z P /\ C.comp Z P Ci z1 kk = C.comp Z X Ci xi rs /\
        C.comp Z P D r1 kk = e` by
    (qpat_assum `is_pullback C (P,Ci,D,H) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
     first_x_assum (qspecl_then [`Z`,`C.comp Z X Ci xi rs`,`e`] mp_tac) >>
     impl_tac >- simp[] >>
     simp[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  qpat_assum `has_M_Mprime_po_pb_decomp C M Mp`
    (mp_tac o REWRITE_RULE [fagt_5_27_def]) >>
  disch_then (qspecl_then [`Z`,`P`,`X`,`Ci`,`D`,`H`,`kk`,`rs`,`r1`,`z1`,
                           `xi`,`g`,`q2`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[fagt_4_26_c1]) >> strip_tac >>
  qexistsl_tac [`P`,`kk`,`z1`] >> metis_tac[fagt_4_26_c1]
QED

(* Claim 7.17-c4 p161 l20 | deps: Def 7.16, Def 7.6, Def 5.27, Thm 6.18, Rem 6.19, Thm 4.26, Claim 7.17-c3 | proof: own *)
Theorem fagt_7_17_c4:
  !(C : ('o,'m) cat) M Mp L K' R l r G D H m k n f g (Is : 'i set) X x Cf xif.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    mprime_pushpull_closed_along_M C M Mp /\ mprime_po_pb_decomp C M Mp /\
    is_direct_trans C M (L,K',R,l,r) (G,D,H) (m,k,n,f,g) /\
    X IN C.obj /\ x IN C.hom R X /\
    (!i. i IN Is ==> Cf i IN C.obj /\ xif i IN C.hom X (Cf i)) /\
    Is <> {} /\ lp_pc_ex C K' R X r x ==>
    acon_sat C Mp R H n (acon_atom Is X x Cf xif) ==>
    acon_sat C Mp L G m (lp_acon C M Mp L K' R l r (acon_atom Is X x Cf xif))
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
   m IN C.hom L G /\ D IN C.obj /\ f IN C.hom D G /\ g IN C.hom D H /\
   is_pushout C (K',L,D,G) (l,k) (f,m) /\
   is_pushout C (K',R,D,H) (r,k) (g,n)` by fs[fagt_5_2_def, fagt_5_1_def] >>
  `Z IN C.obj /\ m0 IN C.hom K' Z /\ rs IN C.hom Z X` by fs[fagt_2_16_def] >>
  `?D0 a b. is_pushout C (K',L,Z,D0) (l,m0) (a,b)` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     disch_then (qspecl_then [`K'`,`L`,`Z`,`l`,`m0`] mp_tac) >> simp[]) >>
  qabbrev_tac `Y = lp_po2_Y C K' L Z l m0` >>
  qabbrev_tac `ls = lp_po2_lstar C K' L Z l m0` >>
  qabbrev_tac `y = lp_po2_y C K' L Z l m0` >>
  `is_pushout C (K',L,Z,Y) (l,m0) (ls,y)` by
    (unabbrev_all_tac >> metis_tac[fagt_7_17_c3_aux_po]) >>
  `Y IN C.obj /\ y IN C.hom L Y /\ ls IN C.hom Z Y` by fs[fagt_2_16_def] >>
  `ls IN M /\ rs IN M` by metis_tac[fagt_6_19_c1_aux_po_M] >>
  `f IN M /\ g IN M` by metis_tac[fagt_6_19_c1_aux_po_M] >>
  (* every i of the new index set has its pushout (4) *)
  `!i. lp_ipc_ex C Z X (Cf i) rs (xif i) ==>
       ?zD ziC.
         is_pushout C (Z,X,lp_ipc_Zi C Z X (Cf i) rs (xif i),Cf i)
           (rs,lp_ipc_zi C Z X (Cf i) rs (xif i)) (ziC,xif i) /\
         is_pushout C (Z,Y,lp_ipc_Zi C Z X (Cf i) rs (xif i),
                       lp_po4_D C Z Y (lp_ipc_Zi C Z X (Cf i) rs (xif i)) ls
                         (lp_ipc_zi C Z X (Cf i) rs (xif i)))
           (ls,lp_ipc_zi C Z X (Cf i) rs (xif i))
           (zD,lp_po4_yi C Z Y (lp_ipc_Zi C Z X (Cf i) rs (xif i)) ls
                 (lp_ipc_zi C Z X (Cf i) rs (xif i)))` by
    (rpt strip_tac >>
     qabbrev_tac `Zi = lp_ipc_Zi C Z X (Cf i) rs (xif i)` >>
     qabbrev_tac `zi = lp_ipc_zi C Z X (Cf i) rs (xif i)` >>
     `?ziC. is_pushout C (Z,X,Zi,Cf i) (rs,zi) (ziC,xif i)` by
       (unabbrev_all_tac >> metis_tac[fagt_7_17_c3_aux_ipcpo]) >>
     `Zi IN C.obj /\ zi IN C.hom Z Zi` by fs[fagt_2_16_def] >>
     `?D1 a1 b1. is_pushout C (Z,Y,Zi,D1) (ls,zi) (a1,b1)` by
       (qpat_assum `is_weak_adhesive_hlr_category C M`
          (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
        disch_then (qspecl_then [`Z`,`Y`,`Zi`,`ls`,`zi`] mp_tac) >> simp[]) >>
     metis_tac[fagt_7_17_c3_aux_po]) >>
  simp[fagt_7_16_def, fagt_7_6_def] >> strip_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
      fs[fagt_2_16_def]) >>
  rpt strip_tac >>
  `is_direct_trans C M (R,K',L,r,l) (H,D,G) (n,k,m,g,f)` by
    fs[fagt_5_2_def, fagt_5_1_def] >>
  qspecl_then [`C`,`M`,`Mp`,`R`,`K'`,`L`,`r`,`l`,`H`,`D`,`G`,`n`,`k`,`m`,
               `g`,`f`,`Y`,`y`,`Z`,`m0`,`ls`,`X`,`rs`,`x`,`p`]
    mp_tac fagt_7_17_c3_aux_core >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`q`,`e`] strip_assume_tac) >>
  first_x_assum (qspec_then `q` mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`i`,`q2`] strip_assume_tac) >>
  `Cf i IN C.obj /\ xif i IN C.hom X (Cf i)` by metis_tac[] >>
  `lp_ipc_ex C Z X (Cf i) rs (xif i)` by
    (simp[lp_ipc_ex_def, fagt_A_20_def] >>
     irule fagt_7_17_c4_aux_ex >> simp[] >> metis_tac[]) >>
  first_x_assum drule >>
  disch_then (qx_choosel_then [`zD`,`ziC`] strip_assume_tac) >>
  qspecl_then [`C`,`M`,`Mp`,`Z`,`X`,`Y`,`D`,`H`,`G`,
               `lp_ipc_Zi C Z X (Cf i) rs (xif i)`,`Cf i`,
               `lp_po4_D C Z Y (lp_ipc_Zi C Z X (Cf i) rs (xif i)) ls
                  (lp_ipc_zi C Z X (Cf i) rs (xif i))`,
               `rs`,`ls`,`e`,`g`,`q`,`f`,`p`,
               `lp_ipc_zi C Z X (Cf i) rs (xif i)`,`ziC`,`xif i`,`q2`,`zD`,
               `lp_po4_yi C Z Y (lp_ipc_Zi C Z X (Cf i) rs (xif i)) ls
                  (lp_ipc_zi C Z X (Cf i) rs (xif i))`]
    mp_tac fagt_7_17_c3_aux_inner >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `q3` strip_assume_tac) >>
  qexistsl_tac [`i`,`q3`] >> simp[]
QED
