Theory hlr6_4

Ancestors hlr6_3 hlr6_1 hlr5_4 hlr5_1 hlr4_26 hlr4_13 hlr4_4 hlr4_1 catA_1b catA_1 pred_set

(* aux for 6.4 *)
Theorem fagt_6_4_aux_vk_weakvk:
  !(C : ('o,'m) cat) M A B Cc D m f g n.
    is_van_kampen_square C A B Cc D m f g n ==>
    is_weak_vk_square C M A B Cc D m f g n
Proof
  rw[fagt_4_13_wvk_def, fagt_4_1_def] >> metis_tac[]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_adh_weak:
  !(C : ('o,'m) cat) M.
    is_adhesive_hlr_category C M ==> is_weak_adhesive_hlr_category C M
Proof
  rpt strip_tac >>
  qpat_x_assum `is_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_9_def]) >>
  PURE_REWRITE_TAC [fagt_4_13_def] >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  metis_tac[fagt_6_4_aux_vk_weakvk]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_weak_pushout:
  !(C : ('o,'m) cat) M A B Cc m f.
    is_weak_adhesive_hlr_category C M /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    m IN C.hom A B /\ f IN C.hom A Cc /\ (m IN M \/ f IN M) ==>
    ?D f' g'. is_pushout C (A,B,Cc,D) (m,f) (f',g')
Proof
  rpt strip_tac >> metis_tac[fagt_4_13_def]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_weak_decomp_left:
  !(C : ('o,'m) cat) M A B Cc f g.
    is_weak_adhesive_hlr_category C M /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\
    C.comp A B Cc g f IN M /\ g IN M ==> f IN M
Proof
  rpt strip_tac >> metis_tac[fagt_4_13_def]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_pushout_med:
  !(C : ('o,'m) cat) A B Cc D X f g f' g' h k.
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    X IN C.obj /\ h IN C.hom B X /\ k IN C.hom Cc X /\
    C.comp A Cc X k g = C.comp A B X h f ==>
    ?x. x IN C.hom D X /\
        C.comp B D X x g' = h /\
        C.comp Cc D X x f' = k
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout C (A,B,Cc,D) (f,g) (f',g')`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  first_x_assum (qspecl_then [`X`,`h`,`k`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> fs[]) >>
  strip_tac >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  metis_tac[]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_init_med:
  !(C : ('o,'m) cat) M A A' f B Cc b u c D E b' v c'.
    is_initial_pushout C M A A' f B Cc b u c /\
    D IN C.obj /\ E IN C.obj /\
    b' IN C.hom D A /\ v IN C.hom D E /\ c' IN C.hom E A' /\
    b' IN M /\
    is_pushout C (D,A,E,A') (b',v) (c',f) ==>
    ?bs cs.
      bs IN C.hom B D /\ cs IN C.hom Cc E /\ bs IN M /\ cs IN M /\
      C.comp B D A b' bs = b /\
      C.comp Cc E A' c' cs = c /\
      is_pushout C (B,D,Cc,E) (bs,u) (cs,v)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_initial_pushout C M A A' f B Cc b u c`
    (mp_tac o REWRITE_RULE [fagt_6_1_def]) >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`D`,`E`,`b'`,`v`,`c'`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> fs[]) >>
  strip_tac >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qexistsl_tac [`FST p`,`SND p`] >> fs[]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_po_decomp:
  !(C : ('o,'m) cat) A B Cc D E F f g f' g' e e' e''.
    is_category C /\
    e IN C.hom B E /\ e' IN C.hom D F /\ e'' IN C.hom E F /\
    C.comp B E F e'' e = C.comp B D F e' g' /\
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    is_pushout C (A,E,Cc,F)
      (C.comp A B E e f, g)
      (C.comp Cc D F e' f', e'') ==>
    is_pushout C (B,E,D,F) (e,g') (e',e'')
Proof
  rpt strip_tac >> metis_tac[fagt_A_21]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_unique:
  !(C : ('o,'m) cat) M A B Cc C' D k l s u l' u'.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ C' IN C.obj /\
    D IN C.obj /\
    k IN C.hom A B /\ l IN C.hom A Cc /\ s IN C.hom B D /\
    u IN C.hom Cc D /\ l' IN C.hom A C' /\ u' IN C.hom C' D /\
    is_pushout C (A,B,Cc,D) (k,l) (u,s) /\
    is_pushout C (A,B,C',D) (k,l') (u',s) /\
    k IN M ==>
    ?i. iso C Cc C' i /\
        C.comp A Cc C' i l = l' /\
        C.comp Cc C' D u' i = u
Proof
  rpt strip_tac >>
  qspecl_then [`C`,`M`,`A`,`B`,`Cc`,`C'`,`D`,`k`,`l`,`s`,`u`,`l'`,`u'`]
    mp_tac (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 fagt_4_26))) >>
  impl_tac >- (rpt conj_tac >> fs[]) >>
  simp[]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_po_comm:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_pushout C (A,B,Cc,D) (f,g) (f',g') ==>
    C.comp A Cc D f' g = C.comp A B D g' f
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout C (A,B,Cc,D) (f,g) (f',g')`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  fs[]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_assoc:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A B D (C.comp B Cc D h g) f =
    C.comp A Cc D h (C.comp A B Cc g f)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  metis_tac[]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_hom_comp:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    g IN C.hom B Cc /\ f IN C.hom A B ==>
    C.comp A B Cc g f IN C.hom A Cc
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  fs[]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_to_context:
  !(C : ('o,'m) cat) M L K0 R l r G m.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    gluing_condition C M (L,K0,R,l,r) G m ==>
    ?D k f. is_pushout C (K0,L,D,G) (l,k) (f,m)
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  qpat_x_assum `gluing_condition C M (L,K0,R,l,r) G m`
    (strip_assume_tac o REWRITE_RULE [fagt_6_3_def]) >>
  qpat_x_assum `is_initial_pushout C M L G m B Cc b u c`
    (strip_assume_tac o REWRITE_RULE [fagt_6_1_def]) >>
  `bs IN M` by
    (metis_tac[fagt_6_4_aux_weak_decomp_left, fagt_5_1_def]) >>
  `?D cstar k. is_pushout C (B,K0,Cc,D) (bs,u) (cstar,k)` by
    (qspecl_then [`C`,`M`,`B`,`K0`,`Cc`,`bs`,`u`] mp_tac
       fagt_6_4_aux_weak_pushout >>
     impl_tac >- (rpt conj_tac >> fs[fagt_5_1_def]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `C.comp B Cc G c u = C.comp B L G m b` by
    metis_tac[fagt_6_4_aux_po_comm] >>
  `C.comp B K0 G (C.comp K0 L G m l) bs = C.comp B L G m b` by
    (qspecl_then [`C`,`B`,`K0`,`L`,`G`,`bs`,`l`,`m`] mp_tac
       fagt_6_4_aux_assoc >>
     impl_tac >- (rpt conj_tac >> fs[fagt_5_1_def]) >>
     simp[]) >>
  `C.comp B Cc G c u = C.comp B K0 G (C.comp K0 L G m l) bs` by
    metis_tac[] >>
  `C.comp K0 L G m l IN C.hom K0 G` by
    (qspecl_then [`C`,`K0`,`L`,`G`,`m`,`l`] mp_tac
       fagt_6_4_aux_hom_comp >>
     impl_tac >- (rpt conj_tac >>
                  fs[fagt_5_1_def, fagt_6_1_def, fagt_A_17_def]) >>
     simp[]) >>
  `?f. f IN C.hom D G /\
        C.comp K0 D G f k = C.comp K0 L G m l /\
        C.comp Cc D G f cstar = c` by
    (qspecl_then [`C`,`B`,`K0`,`Cc`,`D`,`G`,`bs`,`u`,`cstar`,`k`,
                  `C.comp K0 L G m l`,`c`] mp_tac
       fagt_6_4_aux_pushout_med >>
     impl_tac >- (rpt conj_tac >>
                  fs[fagt_A_17_def, fagt_6_1_def, fagt_5_1_def]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `is_pushout C (K0,L,D,G) (l,k) (f,m)` by
    (qspecl_then [`C`,`B`,`K0`,`Cc`,`D`,`L`,`G`,
                   `bs`,`u`,`cstar`,`k`,`l`,`f`,`m`] mp_tac
       fagt_6_4_aux_po_decomp >>
     impl_tac >- (rpt conj_tac >>
                  fs[fagt_5_1_def, fagt_A_17_def, fagt_6_1_def]) >>
     simp[]) >>
  qexistsl_tac [`D`,`k`,`f`] >> simp[]
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_from_context:
  !(C : ('o,'m) cat) M L K0 R l r G m.
    is_production C M L K0 R l r /\
    (!A A' f.
       A IN C.obj /\ A' IN C.obj /\ f IN C.hom A A' ==>
       ?B Cc b u c. is_initial_pushout C M A A' f B Cc b u c) /\
    (?D k f. is_pushout C (K0,L,D,G) (l,k) (f,m)) ==>
    gluing_condition C M (L,K0,R,l,r) G m
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  qpat_x_assum `is_pushout C (K0,L,D,G) (l,k) (f,m)`
    (fn th => assume_tac th >>
       strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  `?B Cc b u c. is_initial_pushout C M L G m B Cc b u c` by
    (qpat_x_assum `!A A' f. _`
       (qspecl_then [`L`,`G`,`m`] mp_tac) >>
     impl_tac >- (fs[]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `?bs cs. bs IN C.hom B K0 /\ cs IN C.hom Cc D /\
            bs IN M /\ cs IN M /\
            C.comp B K0 L l bs = b /\
            C.comp Cc D G f cs = c /\
            is_pushout C (B,K0,Cc,D) (bs,u) (cs,k)` by
    (qspecl_then [`C`,`M`,`L`,`G`,`m`,`B`,`Cc`,`b`,`u`,`c`,
                  `K0`,`D`,`l`,`k`,`f`] mp_tac
       fagt_6_4_aux_init_med >>
     impl_tac >- (rpt conj_tac >>
                  fs[fagt_5_1_def, fagt_A_17_def]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  rewrite_tac[fagt_6_3_def] >>
  rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- (qexistsl_tac [`B`,`Cc`,`b`,`u`,`c`] >>
      conj_tac >- metis_tac[] >>
      qexists_tac `bs` >> metis_tac[])
QED

(* aux for 6.4 *)
Theorem fagt_6_4_aux_unique_context:
  !(C : ('o,'m) cat) M L K0 R l r G m.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_production C M L K0 R l r ==>
    !D k f D' k' f'.
      is_pushout C (K0,L,D,G) (l,k) (f,m) /\
      is_pushout C (K0,L,D',G) (l,k') (f',m) ==>
      ?i. iso C D D' i /\
          C.comp K0 D D' i k = k' /\
          C.comp D D' G f' i = f
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  qpat_x_assum `is_pushout C (K0,L,D,G) (l,k) (f,m)`
    (fn th => assume_tac th >>
       strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  qpat_x_assum `is_pushout C (K0,L,D',G) (l,k') (f',m)`
    (fn th => assume_tac th >>
       strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  `l IN M` by metis_tac[fagt_5_1_def] >>
  qspecl_then [`C`,`M`,`K0`,`L`,`D`,`D'`,`G`,
                `l`,`k`,`m`,`f`,`k'`,`f'`] mp_tac
    fagt_6_4_aux_unique >>
  impl_tac >- (rpt conj_tac >> fs[fagt_5_1_def, fagt_A_17_def]) >>
  simp[]
QED

(* Thm 6.4 p127 l16 | deps: Def 6.3, Def 6.1, Thm 4.26, Lem A.21, Def 5.1, Def 5.4, Def 4.9, Def 4.13, Def A.17, Def A.20 | proof: book *)
Theorem fagt_6_4:
  !(C : ('o,'m) cat) M P L K R l r G m.
    is_category C /\ is_ahs C M P /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    (L,K,R,l,r) IN P /\
    (!A A' f.
       A IN C.obj /\ A' IN C.obj /\ f IN C.hom A A' ==>
       ?B Cc b u c. is_initial_pushout C M A A' f B Cc b u c) ==>
    (gluing_condition C M (L,K,R,l,r) G m <=>
       ?D k f. is_pushout C (K,L,D,G) (l,k) (f,m)) /\
    (!D k f D' k' f'.
       is_pushout C (K,L,D,G) (l,k) (f,m) /\
       is_pushout C (K,L,D',G) (l,k') (f',m) ==>
       ?i. iso C D D' i /\
           C.comp K D D' i k = k' /\
           C.comp D D' G f' i = f)
Proof
  rpt gen_tac >> disch_tac >>
  conj_tac
  >- (eq_tac
      >- (strip_tac >>
          metis_tac[fagt_6_4_aux_to_context, fagt_5_4_ahs_def,
                    fagt_6_4_aux_adh_weak])
      >- (strip_tac >>
          metis_tac[fagt_6_4_aux_from_context, fagt_5_4_ahs_def]))
  >- (rpt strip_tac >>
      metis_tac[fagt_6_4_aux_unique_context, fagt_5_4_ahs_def,
                fagt_6_4_aux_adh_weak])
QED
