Theory hlr7_12c2

Ancestors hlr4_4 hlr4_13 hlr6_4 catA_1

(* Claim 7.12-c2 p157 l28 | deps: Def 7.11, Def 4.9, Def 4.13 | proof: book *)
Theorem fagt_7_12_c2:
  !(C : ('o,'m) cat) M.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) ==>
    (!P Cc S a p.
       P IN C.obj /\ Cc IN C.obj /\ S IN C.obj /\
       a IN C.hom P Cc /\ p IN C.hom P S /\ a IN M ==>
       ?D f' g'. is_pushout C (P,S,Cc,D) (p,a) (f',g')) /\
    (!P Cc S a p.
       P IN C.obj /\ Cc IN C.obj /\ S IN C.obj /\
       a IN C.hom P Cc /\ p IN C.hom P S /\ p IN M ==>
       ?D f' g'. is_pushout C (P,S,Cc,D) (p,a) (f',g'))
Proof
  rpt strip_tac >>
  `is_weak_adhesive_hlr_category C M` by
    metis_tac[fagt_6_4_aux_adh_weak] >>
  rpt conj_tac >> rpt strip_tac >>
  metis_tac[fagt_6_4_aux_weak_pushout]
QED
