Theory hlr4_26c1

Ancestors catA_1 catA_1b graph2_2 hlr4_26c3 pred_set

(* aux for 4.26-c1 *)
Theorem fagt_4_26_c1_aux_1:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_pullback C (A,B,Cc,D) (f,g) (f',g') ==>
    is_pullback C (A,Cc,B,D) (g,f) (g',f')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pullback C (A,B,Cc,D) (f,g) (f',g')`
    (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  PURE_REWRITE_TAC [fagt_A_22_def] >>
  rpt conj_tac >- fs[] >- fs[] >- fs[] >- fs[] >- fs[] >- fs[] >- fs[] >- fs[]
  >- fs[]
  >- (rpt strip_tac >>
      qpat_x_assum
        `!X h k. X IN C.obj /\ h IN C.hom X B /\ k IN C.hom X Cc /\
           C.comp X Cc D f k = C.comp X B D g h ==> ?!x. x IN C.hom X A /\
           C.comp X A B f' x = h /\ C.comp X A Cc g' x = k`
        (qspecl_then [`X`,`k`,`h`] mp_tac) >>
      impl_tac >- fs[] >>
      strip_tac >>
      metis_tac[EXISTS_UNIQUE_THM])
QED

(* Claim 4.26-c1 p96 l5 | deps: Def A.17, Def A.22 | proof: book *)
Theorem fagt_4_26_c1:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_category C ==>
    (is_pushout C (A,B,Cc,D) (f,g) (f',g') <=>
     is_pushout C (A,Cc,B,D) (g,f) (g',f')) /\
    (is_pullback C (A,B,Cc,D) (f,g) (f',g') <=>
     is_pullback C (A,Cc,B,D) (g,f) (g',f'))
Proof
  rpt strip_tac >>
  metis_tac[fagt_4_26_c3_aux_1, fagt_4_26_c1_aux_1]
QED
