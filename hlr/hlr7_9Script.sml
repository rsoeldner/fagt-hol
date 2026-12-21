Theory hlr7_9

Ancestors hlr7_6 hlr7_8 hlr6_29u1 catA_1

(* Fact 7.9 p155 l32 | deps: Def 7.6, Def 7.8, Assum 6.29-u1 | proof: book *)
Theorem fagt_7_9:
  !(C : ('o,'m) cat) Mp.
    is_category C /\ mprime_comp_decomp_closed C Mp ==>
    (!L X x G m.
       L IN C.obj /\ G IN C.obj /\ X IN C.obj /\
       x IN C.hom L X /\ m IN C.hom L G ==>
       (nac_sat C Mp L G m X x <=>
        acon_sat C Mp L G m
          (acon_atom ({} : 'i set) X x (\i. ARB) (\i. ARB)))) /\
    (!L X x I Cf xif G m.
       L IN C.obj /\ G IN C.obj /\ X IN C.obj /\
       x IN C.hom L X /\ m IN C.hom L G /\
       (!i. i IN I ==> Cf i IN C.obj /\ xif i IN C.hom X (Cf i)) ==>
       (nacon_sat C Mp L G m X x I Cf xif <=>
        acon_sat C Mp L G m
          (acon_conj {i | i IN I /\ xif i IN Mp}
            (\i. acon_atom ({} : 'i set) (Cf i)
                   (C.comp L X (Cf i) (xif i) x) (\i. ARB) (\i. ARB)))))
Proof
  rpt strip_tac >>
  rpt conj_tac
  >- (rpt strip_tac >> simp[fagt_7_6_def, fagt_7_8_nac_def] >> metis_tac[])
  >- (rpt gen_tac >>
      simp[fagt_7_6_def, fagt_7_8_def] >>
      metis_tac[fagt_2_10_def, fagt_6_29_u1_comp_def])
QED
