Theory hlr7_1c2

Ancestors hlr4_4 hlr4_13 hlr4_26 hlr5_27 hlr6_4 catA_1 pred_set

(* aux for 7.1-c2: M-M PO-PB decomposition *)
Theorem e71_aux_decomp:
  !(C : ('o,'m) cat) M.
    is_category C /\ is_weak_adhesive_hlr_category C M ==>
    has_M_Mprime_po_pb_decomp C M M
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC [fagt_5_27_def] >>
  rpt gen_tac >>
  disch_tac >>
  qspecl_then [`C`,`M`,`A`,`B`,`Cc`,`D`,`E`,`F'`,
                `k`,`l`,`s`,`u`,`r`,`v`,`w`] mp_tac
    (CONJUNCT1 (CONJUNCT2 fagt_4_26)) >>
  impl_tac >- (rpt conj_tac >> fs[]) >>
  simp[]
QED

(* Claim 7.1-c2 p152 l23 | deps: Def 4.9, Def 4.13, Thm 4.26, Def 5.27 | proof: book *)
Theorem fagt_7_1_c2:
  !(C : ('o,'m) cat) M.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) ==>
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ f IN M /\ g IN M ==>
       C.comp A B Cc g f IN M) /\
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\
       C.comp A B Cc g f IN M /\ g IN M ==> f IN M) /\
    (!A B Cc D m f n g.
       is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ (m IN M \/ f IN M) ==>
       (m IN M ==> n IN M) /\ (f IN M ==> g IN M)) /\
    (!A B Cc D f g f' g'.
       is_pullback C (A,B,Cc,D) (f,g) (f',g') /\ (f IN M \/ g IN M) ==>
       (f IN M ==> f' IN M) /\ (g IN M ==> g' IN M)) /\
    has_M_Mprime_po_pb_decomp C M M
Proof
  rpt strip_tac >>
  `is_weak_adhesive_hlr_category C M` by
    metis_tac[fagt_6_4_aux_adh_weak] >>
  qpat_x_assum `is_weak_adhesive_hlr_category C M`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_4_13_def] th)) >>
  `!A B Cc f g.
     A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
     f IN C.hom A B /\ g IN C.hom B Cc /\ f IN M /\ g IN M ==>
     C.comp A B Cc g f IN M` by
    (rpt gen_tac >> rpt strip_tac >> metis_tac[]) >>
  `!A B Cc f g.
     A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
     f IN C.hom A B /\ g IN C.hom B Cc /\
     C.comp A B Cc g f IN M /\ g IN M ==> f IN M` by
    (rpt gen_tac >> rpt strip_tac >> metis_tac[]) >>
  `!A B Cc D m f n g.
     is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ (m IN M \/ f IN M) ==>
     (m IN M ==> n IN M) /\ (f IN M ==> g IN M)` by
    (rpt gen_tac >> rpt strip_tac >> metis_tac[]) >>
  `!A B Cc D f g f' g'.
     is_pullback C (A,B,Cc,D) (f,g) (f',g') /\ (f IN M \/ g IN M) ==>
     (f IN M ==> f' IN M) /\ (g IN M ==> g' IN M)` by
    (rpt gen_tac >> rpt strip_tac >> metis_tac[]) >>
  `has_M_Mprime_po_pb_decomp C M M` by
    metis_tac[e71_aux_decomp] >>
  rpt conj_tac >> metis_tac[]
QED
