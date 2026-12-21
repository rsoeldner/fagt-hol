Theory hlr7_3c2

Ancestors hlr7_2 hlr7_2u1 hlr7_3c1 hlr6_29u1 catA_1 catA_4

(* aux for 7.3-c2: the chosen initial morphism *)
Definition c73_init_def:
  c73_init (C : ('o,'m) cat) O0 A = @f. f IN C.hom O0 A
End

(* aux for 7.3-c2: the chosen initial morphism has the initial property *)
Theorem fagt_7_3_c2_aux_init:
  !(C : ('o,'m) cat) O0 A.
    is_initial C O0 /\ A IN C.obj ==>
    c73_init C O0 A IN C.hom O0 A /\
    (!f. f IN C.hom O0 A ==> f = c73_init C O0 A)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_initial C O0`
    (strip_assume_tac o REWRITE_RULE [fagt_A_30_def]) >>
  `?!f. f IN C.hom O0 A` by metis_tac[] >>
  fs[c73_init_def, boolTheory.EXISTS_UNIQUE_THM] >>
  REPEAT (SELECT_ELIM_TAC >> metis_tac[])
QED

(* aux for 7.3-c2: decomposition closure *)
Theorem fagt_7_3_c2_aux_decomp:
  !(C : ('o,'m) cat) Mp A B Cc f g.
    mprime_comp_decomp_closed C Mp /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\
    C.comp A B Cc g f IN Mp /\ g IN Mp ==>
    f IN Mp
Proof
  rw[fagt_6_29_u1_comp_def] >> metis_tac[]
QED

(* aux for 7.3-c2: PC(P) holds iff there is an M'-morphism P -> G *)
Theorem fagt_7_3_c2_aux_PC:
  !(C : ('o,'m) cat) Mp O0 P G.
    is_category C /\ is_initial C O0 /\
    (!G f. G IN C.obj /\ f IN C.hom O0 G ==> f IN Mp) /\
    P IN C.obj /\ G IN C.obj ==>
    (con_sat C Mp G (con_pc C O0 P) <=> (?p. p IN C.hom P G /\ p IN Mp))
Proof
  rpt strip_tac >>
  `is_initial C O0` by metis_tac[] >>
  qpat_x_assum `is_initial C O0`
    (strip_assume_tac o REWRITE_RULE [fagt_A_30_def]) >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `O0 IN C.obj` by fs[] >>
  `c73_init C O0 P IN C.hom O0 P /\
   (!f. f IN C.hom O0 P ==> f = c73_init C O0 P)` by
    (irule fagt_7_3_c2_aux_init >> fs[fagt_A_30_def]) >>
  `c73_init C O0 G IN C.hom O0 G /\
   (!f. f IN C.hom O0 G ==> f = c73_init C O0 G)` by
    (irule fagt_7_3_c2_aux_init >> fs[fagt_A_30_def]) >>
  `c73_init C O0 G IN Mp` by
    (qpat_x_assum `!G f. G IN C.obj /\ f IN C.hom O0 G ==> f IN Mp`
       (fn th => qspecl_then [`G`, `c73_init C O0 G`] mp_tac th) >>
     disch_then irule >> fs[]) >>
  PURE_REWRITE_TAC[fagt_7_2_u1_def, fagt_7_2_def] >>
  REWRITE_TAC[GSYM c73_init_def] >>
  metis_tac[]
QED

(* aux for 7.3-c2: PC(a) holds iff there is no M'-morphism P -> G *)
Theorem fagt_7_3_c2_aux_PCa:
  !(C : ('o,'m) cat) Mp P Cc G a.
    mprime_comp_decomp_closed C Mp /\
    P IN C.obj /\ Cc IN C.obj /\ G IN C.obj /\
    a IN C.hom P Cc /\ ~(a IN Mp) ==>
    (con_sat C Mp G (con_atom P Cc a) <=>
     ~(?p. p IN C.hom P G /\ p IN Mp))
Proof
  rpt strip_tac >>
  `mprime_comp_decomp_closed C Mp` by metis_tac[] >>
  qpat_x_assum `mprime_comp_decomp_closed C Mp`
    (strip_assume_tac o REWRITE_RULE [fagt_6_29_u1_comp_def]) >>
  PURE_REWRITE_TAC[fagt_7_2_def] >>
  metis_tac[]
QED

(* aux for 7.3-c2: propositional step *)
Theorem fagt_7_3_c2_aux_iff_neg:
  !(A : bool) (B : bool) (E : bool).
    (A <=> ~E) /\ (B <=> E) ==> (A <=> ~B)
Proof
  rpt strip_tac >> Cases_on `A` >> Cases_on `B` >> Cases_on `E` >> fs[]
QED

(* aux for 7.3-c2: contradiction between the universal statement and a witness *)
Theorem fagt_7_3_c2_aux_contra:
  !(C : ('o,'m) cat) Mp P G p.
    (!q. q ∉ C.hom P G ∨ q ∉ Mp) /\
    p ∈ C.hom P G /\ p ∈ Mp ==> F
Proof
  rpt strip_tac >>
  qpat_assum `!q. q ∉ C.hom P G ∨ q ∉ Mp`
    (fn th => assume_tac (Q.SPEC `p` th)) >>
  metis_tac[]
QED

(* Claim 7.3-c2 p153 l32 | deps: Assum 6.29-u1, Def 7.2, Def 7.2-u1, Rem 3.42, Def A.30 | proof: book *)
Theorem fagt_7_3_c2:
  !(C : ('o,'m) cat) Mp O0 P Cc G a.
    is_category C /\ is_initial C O0 /\
    mprime_comp_decomp_closed C Mp /\
    (!G f. G IN C.obj /\ f IN C.hom O0 G ==> f IN Mp) /\
    P IN C.obj /\ Cc IN C.obj /\ G IN C.obj /\
    a IN C.hom P Cc /\ ~(a IN Mp) ==>
    (con_sat C Mp G (con_atom P Cc a) <=>
     ~con_sat C Mp G (con_pc C O0 P))
Proof
  rpt strip_tac >>
  irule fagt_7_3_c2_aux_iff_neg >>
  qexists_tac `(?p. p IN C.hom P G /\ p IN Mp)` >>
  rpt conj_tac
  >- (irule fagt_7_3_c2_aux_PCa >> metis_tac[])
  >- (irule fagt_7_3_c2_aux_PC >> metis_tac[])
QED
