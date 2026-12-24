Theory hlr4_20

Ancestors agraph11_11 hlr4_6 hlr4_4 hlr4_1 graph2_2 graph2_1 catA_1 pred_set

(* aux for 4.20: identity net morphism *)
Definition enmor_id_def:
  enmor_id (N : ('p,'t) enet) =
    <| fP := restrict N.places (\p. p) ; fT := restrict N.trans (\t. t) |>
End

(* aux for 4.20: composition of net morphisms *)
Definition enmor_comp_def:
  enmor_comp (N1 : ('p,'t) enet) (g : ('p,'p,'t,'t) enmor) f =
    <| fP := restrict N1.places (\p. g.fP (f.fP p)) ;
       fT := restrict N1.trans (\t. g.fT (f.fT t)) |>
End

(* aux for 4.20: the category ElemNets *)
Definition ElemNets_def:
  ElemNets =
    <| obj := {N : ('p,'t) enet | wf_enet N} ;
       hom := \N1 N2. {f | is_enmor N1 N2 f} ;
       id := \N. enmor_id N ;
       comp := \N1 N2 N3 g f. enmor_comp N1 g f |>
End

(* aux for 4.20: ElemNets is a category *)
Theorem fagt_4_20_aux_cat:
  is_category (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
Proof
  rw[fagt_2_10_def, ElemNets_def]
  >- (rw[fagt_4_20_u1_enmor_def, enmor_id_def, restrict_def] >>
      fs[fagt_4_20_u1_def, SUBSET_DEF, EXTENSION] >> metis_tac[])
  >- (fs[fagt_4_20_u1_enmor_def, enmor_comp_def, restrict_def] >>
      rw[] >> fs[fagt_4_20_u1_def]
      >- (`IMAGE (\p. if p IN A.places then g.fP (f.fP p) else ARB) (A.pre tr) =
           IMAGE g.fP (IMAGE f.fP (A.pre tr))` suffices_by metis_tac[] >>
          rw[EXTENSION] >> metis_tac[SUBSET_DEF])
      >> `IMAGE (\p. if p IN A.places then g.fP (f.fP p) else ARB) (A.post tr) =
          IMAGE g.fP (IMAGE f.fP (A.post tr))` suffices_by metis_tac[] >>
      rw[EXTENSION] >> metis_tac[SUBSET_DEF])
  >- (fs[fagt_4_20_u1_enmor_def] >>
      rw[enmor_comp_def, restrict_def, FUN_EQ_THM] >> rw[])
  >- (fs[fagt_4_20_u1_enmor_def] >>
      rw[enmor_comp_def, enmor_id_def, restrict_def, FUN_EQ_THM,
         fetch "hlr4_6" "enmor_component_equality"] >> rw[] >> metis_tac[])
  >> fs[fagt_4_20_u1_enmor_def, fagt_4_20_u1_def] >>
  rw[enmor_comp_def, enmor_id_def, restrict_def, FUN_EQ_THM,
     fetch "hlr4_6" "enmor_component_equality"] >> rw[] >> metis_tac[]
QED

(* aux for 4.20: objects, morphisms and composition of ElemNets *)
Theorem fagt_4_20_aux_1:
  (!N. N IN ElemNets.obj <=> wf_enet N) /\
  (!A B f. f IN ElemNets.hom A B <=> is_enmor A B f) /\
  (!X Y Z q p. ElemNets.comp X Y Z q p = enmor_comp X q p)
Proof
  simp[ElemNets_def]
QED

(* aux for 4.20: equal composites, elementwise *)
Theorem fagt_4_20_aux_2:
  (!X q p q' p'.
     enmor_comp X q p = enmor_comp X q' p' <=>
     (!x. x IN X.places ==> q.fP (p.fP x) = q'.fP (p'.fP x)) /\
     (!t. t IN X.trans ==> q.fT (p.fT t) = q'.fT (p'.fT t))) /\
  (!X W r.
     is_enmor X W r ==>
     !q p.
     (enmor_comp X q p = r <=>
      (!x. x IN X.places ==> q.fP (p.fP x) = r.fP x) /\
      (!t. t IN X.trans ==> q.fT (p.fT t) = r.fT t)))
Proof
  rw[enmor_comp_def, fetch "hlr4_6" "enmor_component_equality", FUN_EQ_THM,
     fagt_4_20_u1_enmor_def, restrict_def] >> eq_tac >> rw[] >>
  TRY (first_x_assum (qspec_then `x` mp_tac) >> rw[] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `t` mp_tac) >> rw[] >> NO_TAC) >>
  rw[] >> metis_tac[]
QED

(* aux for 4.20: a net with constant predomain and empty postdomain *)
Definition cx_net_def:
  cx_net (P : 'p set) (Tr : 't set) (S : 'p set) =
    <| places := P ; trans := Tr ; pre := (\t. S) ; post := (\t. {}) |>
End

(* aux for 4.20: a morphism given on places, constant on transitions *)
Definition cx_mor_def:
  cx_mor (P : 'p set) (h : 'p -> 'p) =
    (<| fP := restrict P h ; fT := (\t. ARB) |> : ('p,'p,'t,'t) enmor)
End

(* aux for 4.20: such nets and morphisms are well formed *)
Theorem fagt_4_20_aux_3:
  (!(P : 'p set) (Tr : 't set) S.
     wf_enet (cx_net P Tr S) <=> Tr = {} \/ S SUBSET P) /\
  (!(P : 'p set) (T1 : 't set) S1 Q (T2 : 't set) S2 h.
     is_enmor (cx_net P T1 S1) (cx_net Q T2 S2) (cx_mor P h) <=>
     (!p. p IN P ==> h p IN Q) /\
     (T1 <> {} ==> ARB IN T2 /\ IMAGE (restrict P h) S1 = S2))
Proof
  rw[cx_net_def, cx_mor_def, fagt_4_20_u1_def, fagt_4_20_u1_enmor_def,
     restrict_def, EXTENSION] >> metis_tac[]
QED

(* aux for 4.20: a composite equal to a given morphism, elementwise *)
Theorem fagt_4_20_aux_7:
  !(X : ('p,'t) enet) (q : ('p,'p,'t,'t) enmor) (p : ('p,'p,'t,'t) enmor) r.
    enmor_comp X q p = r <=>
    (!x. x IN X.places ==> q.fP (p.fP x) = r.fP x) /\
    (!t. t IN X.trans ==> q.fT (p.fT t) = r.fT t) /\
    (!x. x NOTIN X.places ==> r.fP x = ARB) /\
    (!t. t NOTIN X.trans ==> r.fT t = ARB)
Proof
  rw[enmor_comp_def, fetch "hlr4_6" "enmor_component_equality", FUN_EQ_THM,
     restrict_def] >> eq_tac >> rw[] >> rw[] >> metis_tac[]
QED

(* aux for 4.20: adding one transition to a discrete net, along a place map:
   the square is a pushout *)
Theorem fagt_4_20_aux_4:
  !(P : 'p set) Q S phi.
    (!p. p IN P ==> phi p IN Q) /\ S SUBSET P ==>
    is_pushout (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
      (cx_net P {} {}, cx_net P {ARB} S, cx_net Q {} {},
       cx_net Q {ARB} (IMAGE phi S))
      (cx_mor P (\p. p), cx_mor P phi) (cx_mor Q (\p. p), cx_mor P phi)
Proof
  rpt strip_tac >>
  simp[fagt_2_16_def, fagt_4_20_aux_1, fagt_4_20_aux_3, fagt_4_20_aux_2] >>
  `IMAGE (restrict P phi) S' = IMAGE phi S' /\ IMAGE phi S' SUBSET Q` by
    (fs[EXTENSION, SUBSET_DEF, restrict_def] >> metis_tac[]) >>
  asm_simp_tac bool_ss [] >>
  conj_tac >- simp[cx_net_def, cx_mor_def, restrict_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!x. x IN _ ==> _.fP _ = _`
    (assume_tac o SIMP_RULE (srw_ss()) [cx_net_def, cx_mor_def, restrict_def]) >>
  qpat_x_assum `!t. t IN _ ==> _.fT _ = _` kall_tac >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fP := k.fP ; fT := (\t. if t = ARB then h.fT ARB else ARB) |>` >>
      `is_enmor (cx_net Q {ARB} (IMAGE phi S')) X
         <| fP := k.fP ; fT := (\t. if t = ARB then h.fT ARB else ARB) |>` by
        (fs[fagt_4_20_u1_enmor_def, cx_net_def, cx_mor_def] >>
         qpat_x_assum `_ = X.pre _` (SUBST1_TAC o SYM) >>
         simp[EXTENSION] >> metis_tac[SUBSET_DEF]) >>
      asm_simp_tac bool_ss [] >>
      simp_tac (srw_ss()) [fagt_4_20_aux_7, cx_net_def, cx_mor_def, restrict_def] >>
      fs[fagt_4_20_u1_enmor_def, cx_net_def] >> rw[] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  ntac 4 (qpat_x_assum `enmor_comp _ _ _ = _` mp_tac) >>
  simp_tac (srw_ss()) [fagt_4_20_aux_7, cx_net_def, cx_mor_def, restrict_def] >>
  rpt strip_tac >>
  fs[fagt_4_20_u1_enmor_def, cx_net_def] >>
  simp[fetch "hlr4_6" "enmor_component_equality", FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 4.20: the same square is a pullback *)
Theorem fagt_4_20_aux_5:
  !(P : 'p set) Q S phi.
    (!p. p IN P ==> phi p IN Q) /\ S SUBSET P ==>
    is_pullback (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
      (cx_net P {} {}, cx_net P {ARB} S, cx_net Q {} {},
       cx_net Q {ARB} (IMAGE phi S))
      (cx_mor Q (\p. p), cx_mor P phi) (cx_mor P (\p. p), cx_mor P phi)
Proof
  rpt strip_tac >>
  simp[fagt_2_22_def, fagt_4_20_aux_1, fagt_4_20_aux_3, fagt_4_20_aux_2] >>
  `IMAGE (restrict P phi) S' = IMAGE phi S' /\ IMAGE phi S' SUBSET Q` by
    (fs[EXTENSION, SUBSET_DEF, restrict_def] >> metis_tac[]) >>
  asm_simp_tac bool_ss [] >>
  conj_tac >- simp[cx_net_def, cx_mor_def, restrict_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!x. x IN _ ==> _.fP _ = _`
    (assume_tac o SIMP_RULE (srw_ss()) [cx_net_def, cx_mor_def, restrict_def]) >>
  qpat_x_assum `!t. t IN _ ==> _.fT _ = _` kall_tac >>
  `X.trans = {}` by
    (fs[fagt_4_20_u1_enmor_def, cx_net_def, EXTENSION] >> metis_tac[]) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `h` >>
      `is_enmor X (cx_net P {} {}) h` by
        (fs[fagt_4_20_u1_enmor_def, cx_net_def]) >>
      asm_simp_tac bool_ss [] >>
      simp_tac (srw_ss()) [fagt_4_20_aux_7, cx_net_def, cx_mor_def, restrict_def] >>
      fs[fagt_4_20_u1_enmor_def, cx_net_def] >> rw[] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  ntac 4 (qpat_x_assum `enmor_comp _ _ _ = _` mp_tac) >>
  simp_tac (srw_ss()) [fagt_4_20_aux_7, cx_net_def, cx_mor_def, restrict_def] >>
  rpt strip_tac >>
  fs[fagt_4_20_u1_enmor_def, cx_net_def] >>
  simp[fetch "hlr4_6" "enmor_component_equality", FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 4.20: a pullback of discrete nets from a pullback of places *)
Theorem fagt_4_20_aux_6:
  !(A : 'p set) B Cc D f g f' g'.
    (!c. c IN Cc ==> f c IN D) /\ (!b. b IN B ==> g b IN D) /\
    (!a. a IN A ==> f' a IN B /\ g' a IN Cc /\ g (f' a) = f (g' a)) /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2) /\
    (!b c. b IN B /\ c IN Cc /\ g b = f c ==> ?a. a IN A /\ f' a = b /\ g' a = c) ==>
    is_pullback (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
      (cx_net A {} {}, cx_net B {} {}, cx_net Cc {} {}, cx_net D {} {})
      (cx_mor Cc f, cx_mor B g) (cx_mor A f', cx_mor A g')
Proof
  rpt strip_tac >>
  simp_tac (srw_ss()) [fagt_2_22_def, fagt_4_20_aux_1, fagt_4_20_aux_3, fagt_4_20_aux_2] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (res_tac >> NO_TAC) >>
  TRY (simp_tac (srw_ss()) [cx_net_def, cx_mor_def, restrict_def] >>
       rpt strip_tac >>
       qpat_x_assum `!a. a IN A ==> _` (drule_then strip_assume_tac) >>
       asm_rewrite_tac[] >> NO_TAC) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!x. x IN _ ==> _.fP _ = _`
    (assume_tac o SIMP_RULE (srw_ss()) [cx_net_def, cx_mor_def, restrict_def]) >>
  qpat_x_assum `!t. t IN _ ==> _.fT _ = _` kall_tac >>
  `X.trans = {}` by
    (fs[fagt_4_20_u1_enmor_def, cx_net_def, EXTENSION] >> metis_tac[]) >>
  `!p. p IN X.places ==> h.fP p IN B /\ k.fP p IN Cc` by
    fs[fagt_4_20_u1_enmor_def, cx_net_def] >>
  `!p. p IN X.places ==> g (h.fP p) = f (k.fP p)` by
    (rpt strip_tac >> res_tac >> fs[]) >>
  qpat_x_assum `!x. x IN _ ==> (if _ then _ else _) = _` kall_tac >>
  `?xp. !p. p IN X.places ==>
            xp p IN A /\ f' (xp p) = h.fP p /\ g' (xp p) = k.fP p` by
    (qexists_tac `\p. @a. a IN A /\ f' a = h.fP p /\ g' a = k.fP p` >>
     gen_tac >> strip_tac >> BETA_TAC >> SELECT_ELIM_TAC >>
     conj_tac >- (first_x_assum irule >> res_tac >> asm_rewrite_tac[]) >>
     rpt strip_tac >> asm_rewrite_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `<| fP := restrict X.places xp ; fT := (\t:'t. ARB:'t) |>` >>
      `is_enmor X (cx_net A {} {}) <| fP := restrict X.places xp ; fT := (\t:'t. ARB:'t) |>` by
        (fs[fagt_4_20_u1_enmor_def, cx_net_def, restrict_def]) >>
      asm_simp_tac bool_ss [] >>
      simp_tac (srw_ss()) [fagt_4_20_aux_7, cx_net_def, cx_mor_def, restrict_def] >>
      fs[fagt_4_20_u1_enmor_def, cx_net_def] >> rw[] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  ntac 4 (qpat_x_assum `enmor_comp _ _ _ = _` mp_tac) >>
  simp_tac (srw_ss()) [fagt_4_20_aux_7, cx_net_def, cx_mor_def, restrict_def] >>
  rpt strip_tac >>
  fs[fagt_4_20_u1_enmor_def, cx_net_def] >>
  simp[fetch "hlr4_6" "enmor_component_equality", FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 4.20: sides of a pushout and of a pullback *)
Theorem fagt_4_20_aux_8:
  (!C A B Cc D f g f' g'.
     is_pushout C (A,B,Cc,D) (f,g) (f',g') ==>
     A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
     f IN C.hom A B /\ g IN C.hom A Cc /\ f' IN C.hom Cc D /\ g' IN C.hom B D /\
     C.comp A Cc D f' g = C.comp A B D g' f) /\
  (!C A B Cc D f g f' g'.
     is_pullback C (A,B,Cc,D) (f,g) (f',g') ==>
     A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
     f IN C.hom Cc D /\ g IN C.hom B D /\ f' IN C.hom A B /\ g' IN C.hom A Cc /\
     C.comp A B D g f' = C.comp A Cc D f g')
Proof
  simp[fagt_2_16_def, fagt_2_22_def]
QED

(* aux for 4.20: a pushout along an injective morphism that is not a van
   Kampen square: K is a pullback of phi with itself, Sd and Sa are two
   different subsets of K with the same two projections *)
Theorem fagt_4_20_aux_9:
  !(KP : 'p set) P2 Q phi pr1 pr2 Sd Sa S1 S2 SQ.
    (!p. p IN P2 ==> phi p IN Q) /\
    (!a. a IN KP ==> pr1 a IN P2 /\ pr2 a IN P2 /\ phi (pr1 a) = phi (pr2 a)) /\
    (!a1 a2. a1 IN KP /\ a2 IN KP /\ pr1 a1 = pr1 a2 /\ pr2 a1 = pr2 a2 ==>
             a1 = a2) /\
    (!b c. b IN P2 /\ c IN P2 /\ phi b = phi c ==>
           ?a. a IN KP /\ pr1 a = b /\ pr2 a = c) /\
    Sd SUBSET KP /\ Sa SUBSET KP /\ Sd <> Sa /\
    IMAGE pr1 Sd = S1 /\ IMAGE pr1 Sa = S1 /\
    IMAGE pr2 Sd = S2 /\ IMAGE pr2 Sa = S2 /\
    IMAGE phi S1 = SQ /\ IMAGE phi S2 = SQ ==>
    ~is_van_kampen_square
       (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
       (cx_net P2 {} {}) (cx_net P2 {ARB} S1) (cx_net Q {} {})
       (cx_net Q {ARB} SQ)
       (cx_mor P2 (\p. p)) (cx_mor P2 phi) (cx_mor P2 phi) (cx_mor Q (\p. p))
Proof
  rpt strip_tac >>
  `S1 SUBSET P2 /\ S2 SUBSET P2` by
    (rpt (qpat_x_assum `IMAGE _ _ = _` (SUBST_ALL_TAC o SYM)) >>
     fs[SUBSET_DEF] >> metis_tac[]) >>
  `is_pushout (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
     (cx_net KP {} {},cx_net KP {ARB} Sd,cx_net P2 {} {},cx_net P2 {ARB} S2)
     (cx_mor KP (\p. p),cx_mor KP pr2) (cx_mor P2 (\p. p),cx_mor KP pr2)` by
    (qspecl_then [`KP`,`P2`,`Sd`,`pr2`] mp_tac fagt_4_20_aux_4 >>
     asm_simp_tac bool_ss []) >>
  `is_pullback (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
     (cx_net KP {} {},cx_net P2 {} {},cx_net P2 {} {},cx_net Q {} {})
     (cx_mor P2 phi,cx_mor P2 phi) (cx_mor KP pr2,cx_mor KP pr1)` by
    (irule fagt_4_20_aux_6 >> asm_simp_tac bool_ss [] >> metis_tac[]) >>
  `is_pullback (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
     (cx_net KP {} {},cx_net KP {ARB} Sd,cx_net P2 {} {},cx_net P2 {ARB} S1)
     (cx_mor P2 (\p. p),cx_mor KP pr1) (cx_mor KP (\p. p),cx_mor KP pr1)` by
    (qspecl_then [`KP`,`P2`,`Sd`,`pr1`] mp_tac fagt_4_20_aux_5 >>
     asm_simp_tac bool_ss []) >>
  `is_pullback (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
     (cx_net P2 {} {},cx_net P2 {ARB} S2,cx_net Q {} {},cx_net Q {ARB} SQ)
     (cx_mor Q (\p. p),cx_mor P2 phi) (cx_mor P2 (\p. p),cx_mor P2 phi)` by
    (qspecl_then [`P2`,`Q`,`S2`,`phi`] mp_tac fagt_4_20_aux_5 >>
     asm_simp_tac bool_ss []) >>
  `is_pushout (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
     (cx_net P2 {} {},cx_net P2 {ARB} S1,cx_net Q {} {},cx_net Q {ARB} SQ)
     (cx_mor P2 (\p. p),cx_mor P2 phi) (cx_mor Q (\p. p),cx_mor P2 phi)` by
    (qspecl_then [`P2`,`Q`,`S1`,`phi`] mp_tac fagt_4_20_aux_4 >>
     asm_simp_tac bool_ss []) >>
  `!a. a IN KP ==> phi (pr2 a) = phi (pr1 a) /\ pr1 a IN P2 /\ pr2 a IN P2` by
    metis_tac[] >>
  `ElemNets.comp (cx_net KP {ARB} Sd) (cx_net P2 {ARB} S2) (cx_net Q {ARB} SQ)
     (cx_mor P2 phi) (cx_mor KP pr2 : ('p,'p,'t,'t) enmor) =
   ElemNets.comp (cx_net KP {ARB} Sd) (cx_net P2 {ARB} S1) (cx_net Q {ARB} SQ)
     (cx_mor P2 phi) (cx_mor KP pr1)` by
    (simp_tac (srw_ss()) [fagt_4_20_aux_1, fagt_4_20_aux_2, cx_net_def,
                          cx_mor_def, restrict_def] >>
     rpt strip_tac >>
     qpat_x_assum `!a. a IN KP ==> _ /\ _ /\ _`
       (drule_then strip_assume_tac) >>
     asm_rewrite_tac[]) >>
  `~is_pullback (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
     (cx_net KP {ARB} Sd,cx_net P2 {ARB} S2,cx_net P2 {ARB} S1,
      cx_net Q {ARB} SQ)
     (cx_mor P2 phi,cx_mor P2 phi) (cx_mor KP pr2,cx_mor KP pr1)` by
    (rpt (qpat_x_assum `is_pullback _ _ _ _` kall_tac) >>
     rpt (qpat_x_assum `is_pushout _ _ _ _` kall_tac) >>
     qpat_x_assum `is_van_kampen_square _ _ _ _ _ _ _ _ _` kall_tac >>
     qpat_x_assum `ElemNets.comp _ _ _ _ _ = _` kall_tac >>
     `IMAGE (restrict KP pr1) Sa = S1 /\ IMAGE (restrict KP pr2) Sa = S2` by
       (`!h : 'p -> 'p. IMAGE (restrict KP h) Sa = IMAGE h Sa` suffices_by
          asm_simp_tac bool_ss [] >>
        gen_tac >> irule IMAGE_CONG >>
        fs[SUBSET_DEF, restrict_def]) >>
     disch_then (mp_tac o last o CONJUNCTS o REWRITE_RULE [fagt_2_22_def]) >>
     disch_then (qspecl_then
       [`cx_net KP {ARB} Sa`,`cx_mor KP pr2`,`cx_mor KP pr1`] mp_tac) >>
     simp_tac bool_ss [EXISTS_UNIQUE_THM, fagt_4_20_aux_1, fagt_4_20_aux_3] >>
     asm_simp_tac (srw_ss()) [] >>
     `enmor_comp (cx_net KP {ARB} Sa) (cx_mor P2 phi)
        (cx_mor KP pr1 : ('p,'p,'t,'t) enmor) =
      enmor_comp (cx_net KP {ARB} Sa) (cx_mor P2 phi) (cx_mor KP pr2)` by
       (simp_tac (srw_ss()) [fagt_4_20_aux_2, cx_net_def, cx_mor_def,
                             restrict_def] >>
        rpt strip_tac >>
        qpat_x_assum `!a. a IN KP ==> _ /\ _ /\ _`
          (drule_then strip_assume_tac) >>
        asm_rewrite_tac[]) >>
     `!p. p IN KP ==> pr1 p IN P2 /\ pr2 p IN P2` by
       (rpt strip_tac >> res_tac) >>
     asm_simp_tac bool_ss [] >>
     DISJ1_TAC >> rpt strip_tac >>
     `!a. a IN KP ==> x.fP a = a` by
       (rpt strip_tac >>
        ntac 2 (qpat_x_assum `enmor_comp _ _ _ = cx_mor _ _` mp_tac) >>
        simp_tac (srw_ss()) [fagt_4_20_aux_7, cx_net_def, cx_mor_def,
                             restrict_def] >>
        rpt strip_tac >>
        `x.fP a IN KP` by
          (qpat_x_assum `is_enmor _ _ x` mp_tac >>
           simp[fagt_4_20_u1_enmor_def, cx_net_def]) >>
        qpat_x_assum `!a1 a2. _ ==> a1 = a2` irule >>
        asm_simp_tac bool_ss [] >> metis_tac[]) >>
     `IMAGE x.fP Sa = Sd` by
       (qpat_x_assum `is_enmor _ _ x` mp_tac >>
        simp[fagt_4_20_u1_enmor_def, cx_net_def]) >>
     `IMAGE x.fP Sa = Sa` by
       (simp[EXTENSION] >> metis_tac[SUBSET_DEF]) >>
     metis_tac[]) >>
  qpat_x_assum `is_van_kampen_square _ _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fagt_4_1_def]) >>
  disch_then (qspecl_then
    [`cx_net KP {} {}`,`cx_net KP {ARB} Sd`,`cx_net P2 {} {}`,
     `cx_net P2 {ARB} S2`,
     `cx_mor KP pr1`,`cx_mor KP pr1`,`cx_mor P2 phi`,`cx_mor P2 phi`,
     `cx_mor KP (\p. p)`,`cx_mor KP pr2`,`cx_mor KP pr2`,`cx_mor P2 (\p. p)`]
    mp_tac) >>
  imp_res_tac fagt_4_20_aux_8 >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.20: the class M of injective net morphisms, each with its domain
   and codomain (morphisms of the tagged category) *)
Definition enets_M_def:
  enets_M =
    {h | ?N1 N2 f. h = (N1,(f,N2)) /\ wf_enet N1 /\ wf_enet N2 /\
                   inj_enmor N1 N2 f}
End

(* aux for 4.20: a van Kampen square of the tagged category is one of C *)
Theorem fagt_4_20_aux_10:
  !C A B Cc D m f g n.
    is_van_kampen_square (tag_cat C) A B Cc D (A,(m,B)) (A,(f,Cc)) (B,(g,D))
      (Cc,(n,D)) ==>
    is_van_kampen_square C A B Cc D m f g n
Proof
  rpt gen_tac >> simp[fagt_4_1_def, fagt_11_11_aux_6] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`A'`,`B'`,`Cc'`,`D'`,`(A',(a,A))`,`(B',(b,B))`,
    `(Cc',(c,Cc))`,`(D',(d,D))`,`(A',(m',B'))`,`(A',(f',Cc'))`,`(B',(g',D'))`,
    `(Cc',(n',D'))`] mp_tac) >>
  simp[fagt_11_11_aux_1, fagt_11_11_aux_6, fagt_11_11_aux_7]
QED

(* aux for 4.20: four different elements of an infinite type *)
Theorem fagt_4_20_aux_11:
  INFINITE univ(:'p) ==>
  ?(a:'p) b c d. a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d
Proof
  strip_tac >>
  `?b:'p. b NOTIN {ARB}` by
    metis_tac[IN_INFINITE_NOT_FINITE, FINITE_SING, IN_UNIV] >>
  `?c:'p. c NOTIN {ARB; b}` by
    metis_tac[IN_INFINITE_NOT_FINITE, FINITE_INSERT, FINITE_EMPTY, IN_UNIV] >>
  `?d:'p. d NOTIN {ARB; b; c}` by
    metis_tac[IN_INFINITE_NOT_FINITE, FINITE_INSERT, FINITE_EMPTY, IN_UNIV] >>
  qexistsl_tac [`ARB`,`b`,`c`,`d`] >> fs[]
QED

(* aux for 4.20: in ElemNets a pushout along an injective morphism need not
   be a van Kampen square *)
Theorem fagt_4_20_aux_12:
  (?(a:'p) b c d. a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d) ==>
  ?(A : ('p,'t) enet) B Cc D m f n g.
    is_pushout ElemNets (A,B,Cc,D) (m,f) (n,g) /\ inj_enmor A B m /\
    ~is_van_kampen_square ElemNets A B Cc D m f g n
Proof
  strip_tac >>
  qabbrev_tac `pr1 = \x:'p. if x = a \/ x = b then a else b` >>
  qabbrev_tac `pr2 = \x:'p. if x = a \/ x = c then a else b` >>
  qexistsl_tac [`cx_net {a;b} {} {}`,`cx_net {a;b} {ARB} {a;b}`,
                `cx_net {a} {} {}`,`cx_net {a} {ARB} {a}`,
                `cx_mor {a;b} (\p. p)`,`cx_mor {a;b} (\p. a)`,
                `cx_mor {a} (\p. p)`,`cx_mor {a;b} (\p. a)`] >>
  rpt conj_tac
  >- (qspecl_then [`{a;b}`,`{a}`,`{a;b}`,`\p. a`] mp_tac fagt_4_20_aux_4 >>
      simp[] >>
      `IMAGE (\p:'p. a) {a;b} = {a}` by (simp[EXTENSION] >> metis_tac[]) >>
      simp[])
  >- (simp[fagt_4_20_u1_inj_def, fagt_4_20_aux_3] >>
      simp[cx_net_def, cx_mor_def, restrict_def] >> rw[] >> fs[])
  >> qspecl_then [`{a;b;c;d}`,`{a;b}`,`{a}`,`\p. a`,`pr1`,`pr2`,`{a;d}`,
                  `{b;c}`,`{a;b}`,`{a;b}`,`{a}`] mp_tac fagt_4_20_aux_9 >>
  disch_then irule >>
  simp[Abbr `pr1`, Abbr `pr2`, EXTENSION] >> metis_tac[]
QED

(* aux for 4.20: with full van Kampen squares (Def 4.9) the fact fails *)
Theorem fagt_4_20_aux_13:
  (?(a:'p) b c d. a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d) ==>
  ~is_adhesive_hlr_category
     (tag_cat (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat))
     enets_M
Proof
  strip_tac >> rewrite_tac[fagt_4_9_def] >>
  disch_then (assume_tac o last o CONJUNCTS) >>
  `?(A : ('p,'t) enet) B Cc D m f n g.
     is_pushout ElemNets (A,B,Cc,D) (m,f) (n,g) /\ inj_enmor A B m /\
     ~is_van_kampen_square ElemNets A B Cc D m f g n` by
    (irule fagt_4_20_aux_12 >> metis_tac[]) >>
  first_x_assum (qspecl_then [`A`,`B`,`Cc`,`D`,`(A,(m,B))`,`(A,(f,Cc))`,
                              `(B,(g,D))`,`(Cc,(n,D))`] mp_tac) >>
  simp[fagt_11_11_aux_6, enets_M_def] >>
  conj_tac
  >- (DISJ1_TAC >> fs[fagt_2_16_def, fagt_4_20_aux_1])
  >> metis_tac[fagt_4_20_aux_10]
QED
