Theory hlr4_26c3

Ancestors catA_1 catA_1b graph2_2 pred_set

(* aux for 4.26-c3 *)
Theorem fagt_4_26_c3_aux_1:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_pushout C (A,B,Cc,D) (f,g) (f',g') ==>
    is_pushout C (A,Cc,B,D) (g,f) (g',f')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout C (A,B,Cc,D) (f,g) (f',g')`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  PURE_REWRITE_TAC [fagt_A_17_def] >>
  rpt conj_tac >- fs[] >- fs[] >- fs[] >- fs[] >- fs[] >- fs[] >- fs[] >- fs[]
  >- fs[]
  >- (rpt strip_tac >>
      qpat_x_assum
        `!X h k. X IN C.obj /\ h IN C.hom B X /\ k IN C.hom Cc X /\
           C.comp A Cc X k g = C.comp A B X h f ==> ?!x. x IN C.hom D X /\
           C.comp B D X x g' = h /\ C.comp Cc D X x f' = k`
        (qspecl_then [`X`,`k`,`h`] mp_tac) >>
      impl_tac >- fs[] >>
      strip_tac >>
      metis_tac[EXISTS_UNIQUE_THM])
QED

(* aux for 4.26-c3 *)
Theorem fagt_4_26_c3_aux_2:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_category C /\
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    iso C A B f ==>
    iso C Cc D f'
Proof
  rpt strip_tac >>
  qpat_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_assum `is_pushout C (A,B,Cc,D) (f,g) (f',g')`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  qpat_assum `iso C A B f`
    (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  `C.comp B A Cc g j IN C.hom B Cc` by metis_tac[] >>
  `C.comp A Cc Cc (C.id Cc) g = C.comp A B Cc (C.comp B A Cc g j) f` by
    metis_tac[] >>
  `?x. x IN C.hom D Cc /\
       C.comp B D Cc x g' = C.comp B A Cc g j /\
       C.comp Cc D Cc x f' = C.id Cc` by
    (qspecl_then [`C`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`,`Cc`,
       `C.comp B A Cc g j`, `C.id Cc`] mp_tac fagt_2_20_aux_2 >>
     impl_tac >- fs[] >>
     strip_tac >> qexists_tac `x` >> fs[]) >>
  pop_assum strip_assume_tac >>
  `C.comp D Cc D f' x IN C.hom D D` by metis_tac[] >>
  `C.comp B D D (C.comp D Cc D f' x) g' =
   C.comp B D D (C.id D) g'` by metis_tac[] >>
  `C.comp Cc D D (C.comp D Cc D f' x) f' =
   C.comp Cc D D (C.id D) f'` by metis_tac[] >>
  `C.comp D Cc D f' x = C.id D` by
    (qspecl_then [`C`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`,`D`,
       `C.comp D Cc D f' x`, `C.id D`] mp_tac fagt_2_20_aux_1 >>
     impl_tac >- fs[] >>
     strip_tac >> fs[]) >>
  `Cc IN C.obj /\ D IN C.obj /\ f' IN C.hom Cc D` by metis_tac[] >>
  rewrite_tac [fagt_A_9_def] >>
  rpt conj_tac >- fs[] >- fs[] >- fs[] >>
  qexists_tac `x` >> fs[]
QED

(* Claim 4.26-c3 p96 l5 | deps: Def A.17 | proof: book *)
Theorem fagt_4_26_c3:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_category C /\
    is_pushout C (A,B,Cc,D) (f,g) (f',g') ==>
    (iso C A B f ==> iso C Cc D f') /\
    (iso C A Cc g ==> iso C B D g')
Proof
  rpt strip_tac >>
  `is_pushout C (A,Cc,B,D) (g,f) (g',f')` by
    metis_tac[fagt_4_26_c3_aux_1] >>
  metis_tac[fagt_4_26_c3_aux_2]
QED
