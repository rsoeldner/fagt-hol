Theory hlr6_29c1

Ancestors hlr6_24 hlr6_25c1 hlr6_21c1 hlr5_3c1 hlr5_11c1 hlr5_7c1 hlr5_4 hlr5_2 hlr5_1 graph2_3 graph2_2 graph2_1 catA_1b catA_1 hlr4_26c1 hlr4_13 hlr4_4 pred_set

(* aux for 6.29-c1: P = {addVertex, addEdge, deleteVertex, del1of2edges} of Ex 5.5 *)
Definition e629_P_def:
  e629_P =
    {(e511_K3,e511_K3,e511_L3,e57_incl e511_K3,e57_incl e511_K3);
     (e57_L2,e57_L2,e57_R2,e57_incl e57_L2,e57_incl e57_L2);
     (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,e57_incl e511_K3);
     (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,e57_incl e57_K4)}
End

(* aux for 6.29-c1 *)
Theorem fagt_6_29_c1_aux_cat:
  is_category Graphs
Proof
  ACCEPT_TAC fagt_2_12_c2
QED

(* aux for 6.29-c1: the inclusion of a graph into itself is the identity *)
Theorem fagt_6_29_c1_aux_id:
  !A. e57_incl A = Graphs.id A
Proof
  simp[Graphs_def, e57_incl_def, gmor_id_def, restrict_def, FUN_EQ_THM]
QED

(* aux for 6.29-c1: a step of a non-deleting production is one pushout over G *)
Theorem fagt_6_29_c1_aux_1:
  !(C : ('o,'m) cat) M K0 R r G D H m k n f g.
    is_category C /\
    is_direct_trans C M (K0,K0,R,C.id K0,r) (G,D,H) (m,k,n,f,g) ==>
    ?h. is_pushout C (K0,R,G,H) (r,m) (h,n)
Proof
  rpt strip_tac >>
  `K0 IN C.obj /\ R IN C.obj /\ G IN C.obj /\ D IN C.obj /\ H IN C.obj /\
   r IN C.hom K0 R /\ m IN C.hom K0 G /\ k IN C.hom K0 D /\ n IN C.hom R H /\
   f IN C.hom D G /\ g IN C.hom D H /\
   is_pushout C (K0,K0,D,G) (C.id K0,k) (f,m) /\
   is_pushout C (K0,R,D,H) (r,k) (g,n)` by fs[fagt_5_2_def, fagt_5_1_def] >>
  `is_pushout C (K0,K0,D,D) (C.id K0,k) (C.id D,k)` by
    (irule e6_po_id_left >> asm_rewrite_tac[]) >>
  `?d. iso C G D d /\ C.comp D G D d f = C.id D /\ C.comp K0 G D d m = k` by
    metis_tac[fagt_2_20] >>
  `d IN C.hom G D` by fs[fagt_A_9_def] >>
  `C.comp K0 D H g k = C.comp K0 R H n r` by
    (qpat_x_assum `is_pushout C (K0,R,D,H) _ _` mp_tac >>
     simp[fagt_2_16_def]) >>
  `C.comp G D H g d IN C.hom G H` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp D G H (C.comp G D H g d) f = g` by
    metis_tac[fagt_6_25_c1_aux_assoc, fagt_6_25_c1_aux_id_l] >>
  `C.comp K0 G H (C.comp G D H g d) m = C.comp K0 R H n r` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `C.comp K0 K0 R r (C.id K0) = r` by metis_tac[fagt_6_25_c1_aux_id_l] >>
  qexists_tac `C.comp G D H g d` >>
  qspecl_then [`C`,`K0`,`K0`,`D`,`G`,`R`,`H`,`C.id K0`,`k`,`f`,`m`,`r`,
               `C.comp G D H g d`,`n`] mp_tac (cj 2 fagt_A_21) >>
  asm_rewrite_tac[]
QED

(* aux for 6.29-c1: a pushout over G is a step of a non-deleting production *)
Theorem fagt_6_29_c1_aux_2:
  !(C : ('o,'m) cat) M K0 R r G H m h n.
    is_category C /\ is_production C M K0 K0 R (C.id K0) r /\
    is_pushout C (K0,R,G,H) (r,m) (h,n) ==>
    is_direct_trans C M (K0,K0,R,C.id K0,r) (G,G,H) (m,m,n,C.id G,h)
Proof
  rpt strip_tac >>
  `K0 IN C.obj /\ R IN C.obj /\ G IN C.obj /\ H IN C.obj /\
   m IN C.hom K0 G /\ h IN C.hom G H /\ n IN C.hom R H` by
    fs[fagt_2_16_def] >>
  `C.id G IN C.hom G G` by fs[fagt_2_10_def] >>
  `is_pushout C (K0,K0,G,G) (C.id K0,m) (C.id G,m)` by
    (irule e6_po_id_left >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[fagt_5_2_def]
QED

(* aux for 6.29-c1: pushouts compose along the second leg *)
Theorem fagt_6_29_c1_aux_3:
  !(C : ('o,'m) cat) A B Cc D E X0 f g f' g' e e' e''.
    is_category C /\
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    is_pushout C (Cc,D,E,X0) (f',e) (e',e'') ==>
    is_pushout C (A,B,E,X0) (f, C.comp A Cc E e g) (e', C.comp B D X0 e'' g')
Proof
  rpt strip_tac >>
  `is_pushout C (A,Cc,B,D) (g,f) (g',f')` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (Cc,E,D,X0) (e,f') (e'',e')` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (A,E,B,X0) (C.comp A Cc E e g, f) (C.comp B D X0 e'' g', e')` by
    (irule (cj 1 fagt_A_21) >> asm_rewrite_tac[] >> metis_tac[]) >>
  metis_tac[fagt_4_26_c1]
QED

(* aux for 6.29-c1: one step is a transformation *)
Theorem fagt_6_29_c1_aux_4:
  !(C : ('o,'m) cat) M P p G D H d.
    is_category C /\ p IN P /\ is_direct_trans C M p (G,D,H) d ==>
    is_transformation_P C M P G H
Proof
  rpt strip_tac >>
  `H IN C.obj` by metis_tac[fagt_6_25_c1_aux_dt_obj] >>
  `is_transformation_P C M P H H` by
    metis_tac[is_transformation_P_rules, fagt_6_25_c1_aux_iso_refl] >>
  metis_tac[is_transformation_P_rules]
QED

(* aux for 6.29-c1: two steps of non-deleting productions can be joined *)
Theorem fagt_6_29_c1_aux_5:
  !(C : ('o,'m) cat) M P K1 R1 r1 K2 R2 r2 G D1 H1 D2 H2 d1 d2.
    is_category C /\
    (!A B Cc f g. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
                  f IN C.hom A B /\ g IN C.hom A Cc ==>
                  ?D f' g'. is_pushout C (A,B,Cc,D) (f,g) (f',g')) /\
    (K1,K1,R1,C.id K1,r1) IN P /\ (K2,K2,R2,C.id K2,r2) IN P /\
    is_direct_trans C M (K1,K1,R1,C.id K1,r1) (G,D1,H1) d1 /\
    is_direct_trans C M (K2,K2,R2,C.id K2,r2) (G,D2,H2) d2 ==>
    ?X. is_transformation_P C M P H1 X /\ is_transformation_P C M P H2 X
Proof
  rpt strip_tac >>
  PairCases_on `d1` >> PairCases_on `d2` >>
  `is_production C M K1 K1 R1 (C.id K1) r1 /\
   is_production C M K2 K2 R2 (C.id K2) r2` by fs[fagt_5_2_def] >>
  `?h1. is_pushout C (K1,R1,G,H1) (r1,d10) (h1,d12)` by
    metis_tac[fagt_6_29_c1_aux_1] >>
  `?h2. is_pushout C (K2,R2,G,H2) (r2,d20) (h2,d22)` by
    metis_tac[fagt_6_29_c1_aux_1] >>
  `G IN C.obj /\ H1 IN C.obj /\ H2 IN C.obj /\
   h1 IN C.hom G H1 /\ h2 IN C.hom G H2` by fs[fagt_2_16_def] >>
  `?X x2 x1. is_pushout C (G,H1,H2,X) (h1,h2) (x2,x1)` by metis_tac[] >>
  `is_pushout C (G,H2,H1,X) (h2,h1) (x1,x2)` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (K1,R1,H2,X) (r1, C.comp K1 G H2 h2 d10)
                              (x2, C.comp R1 H1 X x1 d12)` by
    (irule fagt_6_29_c1_aux_3 >> asm_rewrite_tac[] >> metis_tac[]) >>
  `is_pushout C (K2,R2,H1,X) (r2, C.comp K2 G H1 h1 d20)
                              (x1, C.comp R2 H2 X x2 d22)` by
    (irule fagt_6_29_c1_aux_3 >> asm_rewrite_tac[] >> metis_tac[]) >>
  qexists_tac `X` >>
  metis_tac[fagt_6_29_c1_aux_2, fagt_6_29_c1_aux_4]
QED

(* aux for 6.29-c1: pushouts exist in Graphs over num *)
Theorem fagt_6_29_c1_aux_6:
  !(A : (num,num) graph) B Cc f g.
    A IN Graphs.obj /\ B IN Graphs.obj /\ Cc IN Graphs.obj /\
    f IN Graphs.hom A B /\ g IN Graphs.hom A Cc ==>
    ?D f' g'. is_pushout Graphs (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  `wf_graph A /\ wf_graph B /\ wf_graph Cc /\ is_gmor A B f /\ is_gmor A Cc g` by
    fs[Graphs_def] >>
  `INFINITE univ(:num)` by simp[] >>
  `?D f' g'. gpo A B Cc f g D f' g'` by metis_tac[fagt_2_17_aux_gex] >>
  metis_tac[fagt_2_17]
QED

(* aux for 6.29-c1: the edge of addEdge is the second edge of del1of2edges *)
Theorem fagt_6_29_c1_aux_7:
  is_pushout Graphs (e57_L2,e57_R2,e57_K4,e57_L4)
    (e57_incl e57_L2,e57_incl e57_L2) (e57_incl e57_K4,e6_k4_to_e1)
Proof
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (GSYM Graphs_def))) >>
  irule fagt_5_7_c1_aux_PO >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def, e57_R2_def,
       e57_L4_def, e57_K4_def, e6_k4_to_e1_def, e57_incl_def] >>
  rw[gpo_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def, e57_R2_def,
        e57_L4_def, e57_K4_def, e6_k4_to_e1_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def, e57_R2_def,
        e57_L4_def, e57_K4_def, e6_k4_to_e1_def, e57_incl_def]
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def, e57_R2_def,
        e57_L4_def, e57_K4_def, e6_k4_to_e1_def, e57_incl_def]
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def, e57_R2_def,
           e57_L4_def, e57_K4_def, e6_k4_to_e1_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
  >- (irule fagt_2_25_c2_aux_spo >>
      simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def, e57_R2_def,
           e57_L4_def, e57_K4_def, e6_k4_to_e1_def, e57_incl_def] >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> rw[] >>
      TRY (fs[EXISTS_UNIQUE_THM] >> rpt strip_tac >> rw[] >> fs[] >> rw[] >> NO_TAC))
QED

(* aux for 6.29-c1: addEdge is a production *)
Theorem fagt_6_29_c1_aux_8:
  is_production Graphs e57_M e57_L2 e57_L2 e57_R2
    (Graphs.id e57_L2) (e57_incl e57_L2)
Proof
  rewrite_tac[GSYM fagt_6_29_c1_aux_id] >>
  rw[fagt_5_1_def, Graphs_def, e57_M_def] >>
  TRY (qexistsl_tac [`e57_L2`,`e57_R2`]) >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def, e57_L2_def, e57_R2_def,
       e57_incl_def]
QED

(* aux for 6.29-c1: a del1of2edges step is undone by an addEdge step *)
Theorem fagt_6_29_c1_aux_9:
  !G D H m k n f g.
    is_direct_trans Graphs e57_M
      (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,Graphs.id e57_K4)
      (G,D,H) (m,k,n,f,g) ==>
    ?D' d'. is_direct_trans Graphs e57_M
              (e57_L2,e57_L2,e57_R2,Graphs.id e57_L2,e57_incl e57_L2)
              (H,D',G) d'
Proof
  rpt strip_tac >>
  assume_tac (INST_TYPE [alpha |-> ``:num``, beta |-> ``:num``] fagt_6_29_c1_aux_cat) >>
  `is_direct_trans Graphs e57_M
     (e57_K4,e57_K4,e57_L4,Graphs.id e57_K4,e57_incl e57_K4)
     (H,D,G) (n,k,m,g,f)` by
    (fs[fagt_5_2_def, fagt_5_1_def]) >>
  `?h. is_pushout Graphs (e57_K4,e57_L4,H,G) (e57_incl e57_K4,n) (h,m)` by
    (irule fagt_6_29_c1_aux_1 >> rewrite_tac[fagt_6_29_c1_aux_cat] >>
     qexistsl_tac [`D`,`e57_M`,`g`,`f`,`k`] >> first_assum ACCEPT_TAC) >>
  `is_pushout Graphs (e57_L2,e57_R2,H,G)
     (e57_incl e57_L2, Graphs.comp e57_L2 e57_K4 H n (e57_incl e57_L2))
     (h, Graphs.comp e57_R2 e57_L4 G m e6_k4_to_e1)` by
    (irule fagt_6_29_c1_aux_3 >> asm_rewrite_tac[] >>
     metis_tac[fagt_6_29_c1_aux_7]) >>
  metis_tac[fagt_6_29_c1_aux_2, fagt_6_29_c1_aux_8]
QED

(* aux for 6.29-c1: P with identities written as identities *)
Theorem fagt_6_29_c1_aux_10:
  e629_P =
    {(e511_K3,e511_K3,e511_L3,Graphs.id e511_K3,e57_incl e511_K3);
     (e57_L2,e57_L2,e57_R2,Graphs.id e57_L2,e57_incl e57_L2);
     (e511_L3,e511_K3,e511_K3,e57_incl e511_K3,Graphs.id e511_K3);
     (e57_L4,e57_K4,e57_K4,e57_incl e57_K4,Graphs.id e57_K4)}
Proof
  rewrite_tac[e629_P_def, GSYM fagt_6_29_c1_aux_id]
QED

(* aux for 6.29-c1: a production of P is non-deleting or its steps can be undone *)
Theorem fagt_6_29_c1_aux_11:
  !p. p IN e629_P ==>
      (?K0 R r. p = (K0,K0,R,Graphs.id K0,r)) \/
      (!G D H d. is_direct_trans Graphs e57_M p (G,D,H) d ==>
                 ?q D' d'. q IN e629_P /\
                           is_direct_trans Graphs e57_M q (H,D',G) d')
Proof
  rewrite_tac[fagt_6_29_c1_aux_10, IN_INSERT, NOT_IN_EMPTY] >>
  rpt strip_tac
  >- (disj1_tac >> metis_tac[])
  >- (disj1_tac >> metis_tac[])
  >- (disj2_tac >> rpt strip_tac >> PairCases_on `d` >>
      qexistsl_tac [`(e511_K3,e511_K3,e511_L3,Graphs.id e511_K3,e57_incl e511_K3)`,
                    `D`,`(d2,d1,d0,d4,d3)`] >>
      conj_tac >- rewrite_tac[IN_INSERT] >>
      qpat_x_assum `p = _` SUBST_ALL_TAC >>
      fs[fagt_5_2_def, fagt_5_1_def])
  >- (disj2_tac >> rpt strip_tac >> PairCases_on `d` >>
      qpat_x_assum `p = _` SUBST_ALL_TAC >>
      drule fagt_6_29_c1_aux_9 >> strip_tac >>
      qexistsl_tac [`(e57_L2,e57_L2,e57_R2,Graphs.id e57_L2,e57_incl e57_L2)`,
                    `D'`,`d'`] >>
      asm_rewrite_tac[IN_INSERT])
QED

(* aux for 6.29-c1: an undone step followed by the other step *)
Theorem fagt_6_29_c1_aux_12:
  !(C : ('o,'m) cat) M P q p G D' H1 d' D2 H2 d2.
    is_category C /\ q IN P /\ p IN P /\
    is_direct_trans C M q (H1,D',G) d' /\
    is_direct_trans C M p (G,D2,H2) d2 ==>
    ?X. is_transformation_P C M P H1 X /\ is_transformation_P C M P H2 X
Proof
  rpt strip_tac >> qexists_tac `H2` >>
  `H2 IN C.obj` by metis_tac[fagt_6_25_c1_aux_dt_obj] >>
  `is_transformation_P C M P G H2` by metis_tac[fagt_6_29_c1_aux_4] >>
  metis_tac[is_transformation_P_rules, fagt_6_25_c1_aux_iso_refl]
QED

(* aux for 6.29-c1: the everywhere-ARB morphism is in M and is not mono, so Def 5.4 fails for (Graphs, M) as encoded *)
Theorem fagt_6_29_c1_aux_13:
  !P. ~is_ahs Graphs e57_M P
Proof
  rpt strip_tac >>
  `!(A : (num,num) graph) B f.
     A IN Graphs.obj /\ B IN Graphs.obj /\ f IN Graphs.hom A B /\ f IN e57_M ==>
     mono Graphs A B f` by
    (qpat_x_assum `is_ahs _ _ _` mp_tac >>
     rewrite_tac[fagt_5_4_ahs_def, fagt_4_9_def, fagt_4_13_def] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `is_ahs _ _ _` kall_tac >>
  qabbrev_tac `z = <| fV := (\v:num. ARB:num); fE := (\e:num. ARB:num) |>` >>
  qabbrev_tac `B = <| V := {ARB:num}; E := ({}:num set);
                      s := (\e:num. ARB:num); t := (\e:num. ARB:num) |>` >>
  `z IN e57_M` by
    (simp[e57_M_def] >> qexistsl_tac [`e511_K3`,`e511_K3`] >>
     simp[fagt_2_4_inj_def, fagt_2_4_def, e511_K3_def, Abbr `z`]) >>
  `e57_L2 IN Graphs.obj /\ B IN Graphs.obj /\ z IN Graphs.hom e57_L2 B` by
    simp[Graphs_def, fagt_2_1_def, fagt_2_4_def, e57_L2_def, Abbr `z`, Abbr `B`] >>
  `mono Graphs e57_L2 B z` by
    (first_x_assum (qspecl_then [`e57_L2`,`B`,`z`] mp_tac) >> asm_rewrite_tac[] >>
     disch_then irule >> simp[Graphs_def, fagt_2_1_def, e57_L2_def]) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  first_x_assum (qspecl_then [`e511_L3`,`e57_incl e511_L3`,`e6_pt1`] mp_tac) >>
  simp[Graphs_def, fagt_2_1_def, fagt_2_4_def, e57_L2_def, e511_L3_def,
       e57_incl_def, e6_pt1_def, gmor_comp_def, restrict_def, Abbr `z`,
       gmor_component_equality, FUN_EQ_THM] >>
  qexists_tac `0` >> simp[]
QED

(* Claim 6.29-c1 p149 l33 | deps: Def 6.24, Ex 5.5, Def 5.2, Def 5.4, Fact 2.17, Fact 2.20 | proof: own *)
Theorem fagt_6_29_c1:
  !G H1 H2 p1 p2 D1 D2 d1 d2.
    p1 IN e629_P /\ p2 IN e629_P /\
    is_direct_trans Graphs e57_M p1 (G,D1,H1) d1 /\
    is_direct_trans Graphs e57_M p2 (G,D2,H2) d2 ==>
    ?X. is_transformation_P Graphs e57_M e629_P H1 X /\
        is_transformation_P Graphs e57_M e629_P H2 X
Proof
  rpt strip_tac >>
  assume_tac (INST_TYPE [alpha |-> ``:num``, beta |-> ``:num``] fagt_6_29_c1_aux_cat) >>
  `(?K1 R1 r1. p1 = (K1,K1,R1,Graphs.id K1,r1)) \/
   (!G D H d. is_direct_trans Graphs e57_M p1 (G,D,H) d ==>
              ?q D' d'. q IN e629_P /\
                        is_direct_trans Graphs e57_M q (H,D',G) d')` by
    metis_tac[fagt_6_29_c1_aux_11] >>
  `(?K2 R2 r2. p2 = (K2,K2,R2,Graphs.id K2,r2)) \/
   (!G D H d. is_direct_trans Graphs e57_M p2 (G,D,H) d ==>
              ?q D' d'. q IN e629_P /\
                        is_direct_trans Graphs e57_M q (H,D',G) d')` by
    metis_tac[fagt_6_29_c1_aux_11]
  >- (irule fagt_6_29_c1_aux_5 >> asm_rewrite_tac[] >>
      rpt (qpat_x_assum `_ = _` SUBST_ALL_TAC) >>
      metis_tac[fagt_6_29_c1_aux_6])
  >- (first_x_assum drule >> strip_tac >>
      `?X. is_transformation_P Graphs e57_M e629_P H2 X /\
           is_transformation_P Graphs e57_M e629_P H1 X` by
        metis_tac[fagt_6_29_c1_aux_12] >>
      metis_tac[])
  >- (first_x_assum drule >> strip_tac >>
      metis_tac[fagt_6_29_c1_aux_12])
  >- (qexists_tac `G` >>
      first_x_assum drule >> strip_tac >>
      first_x_assum drule >> strip_tac >>
      metis_tac[fagt_6_29_c1_aux_4])
QED
