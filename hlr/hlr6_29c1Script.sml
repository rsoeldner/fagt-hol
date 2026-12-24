Theory hlr6_29c1

Ancestors hlr6_24 hlr6_25c1 hlr6_21c1 hlr5_3c1 hlr5_11c1 hlr5_7c1 hlr5_4 hlr5_2 hlr5_1 graph2_3 graph2_2 graph2_1 catA_1b catA_1 hlr4_26c1 pred_set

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
