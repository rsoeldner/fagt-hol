Theory hlr6_19c1

Ancestors hlr6_18 hlr6_4 hlr5_27 hlr6_7 hlr5_2 hlr5_1 hlr4_13 hlr4_4 hlr4_1 catA_1b catA_1 pred_set

(* aux for 6.19-c1 *)
Theorem fagt_6_19_c1_aux_po_M:
  !(C : ('o,'m) cat) M A B Cc D m f n g.
    is_weak_adhesive_hlr_category C M /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ m IN M ==> n IN M
Proof
  rpt strip_tac >> metis_tac[fagt_4_13_def]
QED

(* aux for 6.19-c1 *)
Theorem fagt_6_19_c1_aux_po_pb_decomp:
  !(C : ('o,'m) cat) M M' A B Cc D E F1 k l r s u v w.
    is_category C /\
    has_M_Mprime_po_pb_decomp C M M' /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    E IN C.obj /\ F1 IN C.obj /\
    k IN C.hom A B /\ l IN C.hom A Cc /\ r IN C.hom B E /\
    s IN C.hom B D /\ u IN C.hom Cc D /\ v IN C.hom E F1 /\
    w IN C.hom D F1 /\
    C.comp A B D s k = C.comp A Cc D u l /\
    C.comp B E F1 v r = C.comp B D F1 w s /\
    l IN M /\ w IN M' /\
    is_pushout C (A,E,Cc,F1)
      (C.comp A B E r k, l)
      (C.comp Cc D F1 w u, v) /\
    is_pullback C (B,E,D,F1) (w,v) (r,s) ==>
    is_pushout C (A,B,Cc,D) (k,l) (u,s) /\
    is_pushout C (B,E,D,F1) (r,s) (w,v)
Proof
  rpt strip_tac >>
  `is_pushout C (A,B,Cc,D) (k,l) (u,s) /\
   is_pushout C (B,E,D,F1) (r,s) (w,v) /\
   is_pullback C (A,B,Cc,D) (u,s) (k,l) /\
   is_pullback C (B,E,D,F1) (w,v) (r,s)` by
    (qpat_x_assum `has_M_Mprime_po_pb_decomp C M M'`
       (fn th =>
          qspecl_then [`A`,`B`,`Cc`,`D`,`E`,`F1`,
                        `k`,`l`,`r`,`s`,`u`,`v`,`w`]
            mp_tac (REWRITE_RULE [fagt_5_27_def] th)) >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  fs[]
QED

(* aux for 6.19-c1 *)
Theorem fagt_6_19_c1_aux:
  !(C : ('o,'m) cat) M M'
    L K0 R l r G' D' H' m' k' n' f' g' s G m.
    is_category C /\
    is_weak_adhesive_hlr_category C M /\
    has_M_Mprime_po_pb_decomp C M M' /\
    is_direct_trans C M (L,K0,R,l,r) (G',D',H') (m',k',n',f',g') /\
    G IN C.obj /\ s IN C.hom G G' /\ s IN M' /\
    m IN C.hom L G /\
    C.comp L G G' s m = m' ==>
    ?H D k n f g d h.
      is_direct_trans C M (L,K0,R,l,r) (G,D,H) (m,k,n,f,g) /\
      is_pullback C (D,G,D',G') (f',s) (f,d) /\
      is_pushout C (D,G,D',G') (f,d) (f',s) /\
      is_pushout C (D,H,D',H') (g,d) (g',h) /\
      C.comp K0 D D' d k = k' /\
      C.comp R H H' h n = n' /\
      C.comp D H H' h g = C.comp D D' H' g' d /\
      is_extension_diagram C M [(L,K0,R,l,r)] G G' s H H' h
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  qpat_x_assum `is_direct_trans C M (L,K0,R,l,r) (G',D',H') (m',k',n',f',g')`
    (fn th => assume_tac th >>
       strip_assume_tac (REWRITE_RULE [fagt_5_2_def, fagt_5_1_def] th)) >>
  `is_production C M L K0 R l r` by metis_tac[fagt_5_1_def] >>
  `f' IN M` by
    (qspecl_then [`C`,`M`,`K0`,`L`,`D'`,`G'`,`l`,`k'`,`f'`,`m'`] mp_tac
       fagt_6_19_c1_aux_po_M >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `?D f d. is_pullback C (D,G,D',G') (f',s) (f,d)` by
    (qspecl_then [`C`,`M`,`G`,`D'`,`G'`,`f'`,`s`] mp_tac
       fagt_6_18_aux_weak_pullback >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `is_pullback C (D,G,D',G') (f',s) (f,d)`
    (fn th => assume_tac th >>
       strip_assume_tac (REWRITE_RULE [fagt_A_22_def] th)) >>
  `C.comp K0 L G m l IN C.hom K0 G` by
    (qspecl_then [`C`,`K0`,`L`,`G`,`m`,`l`] mp_tac
       fagt_6_4_aux_hom_comp >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `C.comp K0 D' G' f' k' = C.comp K0 L G' m' l` by
    metis_tac[fagt_6_4_aux_po_comm] >>
  `C.comp K0 G G' s (C.comp K0 L G m l) =
   C.comp K0 L G' m' l` by
    (`C.comp K0 L G' (C.comp L G G' s m) l =
      C.comp K0 G G' s (C.comp K0 L G m l)` by
       (qspecl_then [`C`,`K0`,`L`,`G`,`G'`,`l`,`m`,`s`] mp_tac
          fagt_6_4_aux_assoc >>
        impl_tac >- (rpt conj_tac >> fs[]) >>
        simp[]) >>
     metis_tac[]) >>
  `C.comp K0 D' G' f' k' =
   C.comp K0 G G' s (C.comp K0 L G m l)` by
    metis_tac[] >>
  `?k. k IN C.hom K0 D /\
       C.comp K0 D G f k = C.comp K0 L G m l /\
       C.comp K0 D D' d k = k'` by
    (qspecl_then [`C`,`D`,`G`,`D'`,`G'`,`K0`,`f'`,`s`,`f`,`d`,
                  `C.comp K0 L G m l`,`k'`] mp_tac
       fagt_6_18_aux_pullback_med >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `C.comp K0 D D' d k IN C.hom K0 D'` by
    (qspecl_then [`C`,`K0`,`D`,`D'`,`d`,`k`] mp_tac
       fagt_6_4_aux_hom_comp >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `is_pushout C (K0,D',L,G') (k',l) (m',f')` by
    metis_tac[fagt_6_18_aux_po_trans] >>
  `is_pullback C (D,D',G,G') (s,f') (d,f)` by
    metis_tac[fagt_6_18_aux_pb_trans] >>
  `is_pushout C (K0,D',L,G')
     (C.comp K0 D D' d k, l)
     (C.comp L G G' s m, f')` by
    metis_tac[] >>
  `C.comp D D' G' f' d = C.comp D G G' s f` by
    metis_tac[] >>
  `is_pushout C (K0,D,L,G) (k,l) (m,f) /\
   is_pushout C (D,D',G,G') (d,f) (s,f')` by
    (qspecl_then [`C`,`M`,`M'`,`K0`,`D`,`L`,`G`,`D'`,`G'`,
                  `k`,`l`,`d`,`f`,`m`,`f'`,`s`] mp_tac
       fagt_6_19_c1_aux_po_pb_decomp >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `is_pushout C (K0,L,D,G) (l,k) (f,m)` by
    metis_tac[fagt_6_18_aux_po_trans] >>
  `is_pushout C (D,G,D',G') (f,d) (f',s)` by
    metis_tac[fagt_6_18_aux_po_trans] >>
  `?H g n. is_pushout C (K0,R,D,H) (r,k) (g,n)` by
    (qspecl_then [`C`,`M`,`K0`,`R`,`D`,`r`,`k`] mp_tac
       fagt_6_4_aux_weak_pushout >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `is_pushout C (K0,R,D,H) (r,k) (g,n)`
    (fn th => assume_tac th >>
       strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  `C.comp K0 D' H' g' k' = C.comp K0 R H' n' r` by
    metis_tac[fagt_6_4_aux_po_comm] >>
  `C.comp K0 D H' (C.comp D D' H' g' d) k =
   C.comp K0 R H' n' r` by
    (`C.comp K0 D H' (C.comp D D' H' g' d) k =
      C.comp K0 D' H' g' (C.comp K0 D D' d k)` by
       (qspecl_then [`C`,`K0`,`D`,`D'`,`H'`,`k`,`d`,`g'`] mp_tac
          fagt_6_4_aux_assoc >>
        impl_tac >- (rpt conj_tac >> fs[]) >>
        simp[]) >>
     metis_tac[]) >>
  `C.comp D D' H' g' d IN C.hom D H'` by
    (qspecl_then [`C`,`D`,`D'`,`H'`,`g'`,`d`] mp_tac
       fagt_6_4_aux_hom_comp >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `?h. h IN C.hom H H' /\
        C.comp R H H' h n = n' /\
        C.comp D H H' h g = C.comp D D' H' g' d` by
    (qspecl_then [`C`,`K0`,`R`,`D`,`H`,`H'`,`r`,`k`,`g`,`n`,
                   `n'`,`C.comp D D' H' g' d`] mp_tac
       fagt_6_4_aux_pushout_med >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `is_pushout C (K0,D,R,H) (k,r) (n,g)` by
    metis_tac[fagt_6_18_aux_po_trans] >>
  `is_pushout C (K0,D',R,H') (k',r) (n',g')` by
    metis_tac[fagt_6_18_aux_po_trans] >>
  `C.comp D D' H' g' d = C.comp D H H' h g` by
    metis_tac[] >>
  `is_pushout C (D,D',H,H') (d,g) (h,g')` by
    (qspecl_then [`C`,`K0`,`D`,`R`,`H`,`D'`,`H'`,
                   `k`,`r`,`n`,`g`,`d`,`h`,`g'`] mp_tac
       fagt_6_4_aux_po_decomp >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `is_pushout C (D,H,D',H') (g,d) (g',h)` by
    metis_tac[fagt_6_18_aux_po_trans] >>
  `is_direct_trans C M (L,K0,R,l,r) (G,D,H) (m,k,n,f,g)` by
    (rw[fagt_5_2_def] >> fs[]) >>
  `is_extension_diagram C M [] H H' h H H' h` by
    (qspecl_then [`C`,`M`,`H`,`H'`,`h`] mp_tac
       (CONJUNCT1 fagt_6_7_rules) >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `is_extension_diagram C M [(L,K0,R,l,r)] G G' s H H' h` by
    (qspecl_then [`C`,`M`,`L`,`K0`,`R`,`l`,`r`,`[]`,
                  `G`,`D`,`H`,`G'`,`D'`,`H'`,`s`,`h`,`d`,
                  `m`,`k`,`n`,`f`,`g`,`f'`,`g'`,`H`,`H'`,`h`]
       mp_tac (CONJUNCT2 (CONJUNCT2 fagt_6_7_rules)) >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  qexistsl_tac [`H`,`D`,`k`,`n`,`f`,`g`,`d`,`h`] >> fs[]
QED

(* Claim 6.19-c1 p140 l13 | deps: Thm 6.18, Def 5.27, Def 6.7 | proof: book *)
Theorem fagt_6_19_c1:
  !(C : ('o,'m) cat) M M'
    L K R l r G' D' H' m' k' n' f' g' s G m.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    has_M_Mprime_po_pb_decomp C M M' /\
    is_direct_trans C M (L,K,R,l,r) (G',D',H') (m',k',n',f',g') /\
    G IN C.obj /\ s IN C.hom G G' /\ s IN M' /\
    m IN C.hom L G /\
    C.comp L G G' s m = m' ==>
    ?H D k n f g d h.
      is_direct_trans C M (L,K,R,l,r) (G,D,H) (m,k,n,f,g) /\
      is_pullback C (D,G,D',G') (f',s) (f,d) /\
      is_pushout C (D,G,D',G') (f,d) (f',s) /\
      is_pushout C (D,H,D',H') (g,d) (g',h) /\
      C.comp K D D' d k = k' /\
      C.comp R H H' h n = n' /\
      C.comp D H H' h g = C.comp D D' H' g' d /\
      is_extension_diagram C M [(L,K,R,l,r)] G G' s H H' h
Proof
  rpt gen_tac >> disch_tac >>
  `is_weak_adhesive_hlr_category C M` by
    metis_tac[fagt_6_4_aux_adh_weak] >>
  qspecl_then [`C`,`M`,`M'`,`L`,`K'`,`R`,`l`,`r`,`G'`,`D'`,`H'`,
                `m'`,`k'`,`n'`,`f'`,`g'`,`s`,`G`,`m`] mp_tac
    fagt_6_19_c1_aux >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  simp[]
QED
