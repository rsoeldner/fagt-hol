Theory hlr4_26c5

Ancestors catA_1 catA_1b graph2_2 hlr4_13 hlr4_1 pred_set

(* Claim 4.26-c5 p96 l5 | deps: Def 4.13, Def 4.1 | proof: book *)
Theorem fagt_4_26_c5:
  !(C : ('o,'m) cat) M A B Cc D m f g n
    pp qq rr ss aa bb cc dd uu vv ww zz.
    is_weak_adhesive_hlr_category C M /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
    m IN M /\
    pp IN C.obj /\ qq IN C.obj /\ rr IN C.obj /\ ss IN C.obj /\
    aa IN C.hom pp A /\ bb IN C.hom qq B /\
    cc IN C.hom rr Cc /\ dd IN C.hom ss D /\
    uu IN C.hom pp qq /\ vv IN C.hom pp rr /\
    ww IN C.hom qq ss /\ zz IN C.hom rr ss /\
    C.comp pp A Cc f aa = C.comp pp rr Cc cc vv /\
    C.comp pp A B m aa = C.comp pp qq B bb uu /\
    C.comp pp qq ss ww uu = C.comp pp rr ss zz vv /\
    C.comp rr ss D dd zz = C.comp rr Cc D n cc /\
    C.comp qq ss D dd ww = C.comp qq B D g bb /\
    C.comp A B D g m = C.comp A Cc D n f /\
    is_pullback C (pp,rr,A,Cc) (f,cc) (vv,aa) /\
    is_pullback C (pp,qq,A,B) (m,bb) (uu,aa) /\
    (f IN M \/ (bb IN M /\ cc IN M /\ dd IN M)) ==>
    (is_pushout C (pp,qq,rr,ss) (uu,vv) (zz,ww) <=>
     is_pullback C (rr,ss,Cc,D) (n,dd) (zz,cc) /\
     is_pullback C (qq,ss,B,D) (g,dd) (ww,bb))
Proof
  rpt strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  qpat_x_assum
    `!A B Cc D m f g n.
       is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ m IN M ==>
       is_weak_vk_square C M A B Cc D m f g n`
    (qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`g`,`n`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_4_13_wvk_def]) >>
  metis_tac[]
QED
