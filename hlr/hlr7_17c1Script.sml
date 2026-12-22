Theory hlr7_17c1

Ancestors hlr7_16 hlr7_6 hlr6_19c1 hlr6_29u1 hlr5_27 hlr5_2 hlr5_1 hlr4_4 catA_1b catA_1 pred_set

(* aux for 7.17-c1: a direct transformation read backwards along the inverse production *)
Theorem fagt_7_17_c1_aux_inv:
  !C M L K0 R l r G D H m k n f g.
    is_direct_trans C M (L,K0,R,l,r) (G,D,H) (m,k,n,f,g) ==>
    is_direct_trans C M (R,K0,L,r,l) (H,D,G) (n,k,m,g,f)
Proof
  rw[fagt_5_2_def, fagt_5_1_def]
QED

(* aux for 7.17-c1: an M'-morphism p : X -> H with p o x = n gives a pushout complement of (r,x) *)
Theorem fagt_7_17_c1_aux_pc:
  !C M Mp L K0 R l r G D H m k n f g X x p.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    has_M_Mprime_po_pb_decomp C M Mp /\
    is_direct_trans C M (L,K0,R,l,r) (G,D,H) (m,k,n,f,g) /\
    X IN C.obj /\ x IN C.hom R X /\
    p IN C.hom X H /\ p IN Mp /\ C.comp R X H p x = n ==>
    lp_pc_ex C K0 R X r x
Proof
  rpt strip_tac >>
  drule fagt_7_17_c1_aux_inv >> strip_tac >>
  qspecl_then [`C`,`M`,`Mp`,`R`,`K0`,`L`,`r`,`l`,`H`,`D`,`G`,`n`,`k`,`m`,
               `g`,`f`,`p`,`X`,`x`] mp_tac fagt_6_19_c1 >>
  simp[] >> strip_tac >>
  fs[lp_pc_ex_def, fagt_A_20_def, fagt_5_2_def] >> metis_tac[]
QED

(* Claim 7.17-c1 p161 l20 | deps: Def 7.16, Def 7.6, Def 5.27, Thm 6.18, Rem 6.19, Thm 4.26 | proof: own *)
Theorem fagt_7_17_c1:
  !(C : ('o,'m) cat) M Mp L K0 R l r (Is : 'i set) X x Cf xif.
    ~lp_pc_ex C K0 R X r x ==>
    lp_acon C M Mp L K0 R l r (acon_atom Is X x Cf xif) = acon_true /\
    (!G D H m k n f g.
       is_category C /\
       (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
       has_M_Mprime_po_pb_decomp C M Mp /\
       is_direct_trans C M (L,K0,R,l,r) (G,D,H) (m,k,n,f,g) /\
       X IN C.obj /\ x IN C.hom R X /\
       (!i. i IN Is ==> Cf i IN C.obj /\ xif i IN C.hom X (Cf i)) ==>
       acon_sat C Mp L G m (lp_acon C M Mp L K0 R l r (acon_atom Is X x Cf xif)) /\
       acon_sat C Mp R H n (acon_atom Is X x Cf xif))
Proof
  rpt gen_tac >> strip_tac >>
  `lp_acon C M Mp L K0 R l r (acon_atom Is X x Cf xif) = acon_true` by
    simp[fagt_7_16_def] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `L IN C.obj /\ G IN C.obj /\ m IN C.hom L G /\ R IN C.obj /\ H IN C.obj /\
   n IN C.hom R H` by fs[fagt_5_2_def, fagt_5_1_def] >>
  simp[fagt_7_6_def] >> rpt strip_tac >>
  metis_tac[fagt_7_17_c1_aux_pc]
QED
