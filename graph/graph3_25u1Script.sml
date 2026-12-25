Theory graph3_25u1

Ancestors graph3_33u1 graph3_33 hlr5_21 hlr5_20 hlr4_18 agraph11_11 graph2_2 catA_1 pred_set

(* over tag_cat C (ENCODING difference 10) *)
(* Def 3.25-u1 p54 l15 | deps: Def 3.1, Def 3.2, Def A.16, Def 5.20, Def 5.21 | proof: book *)
Definition fagt_3_25_u1_def:
  g_E_concurrent_production p1 p2 E e1 e2 p <=>
    is_E_concurrent_production (tag_cat Graphs) trg_M gcrit_E p1 p2 E e1 e2 p
End

(* Def 3.25-u1 p54 l35 | deps: Def 3.1, Def 3.2, Def A.16, Def 5.20, Def 5.21 | proof: book *)
Definition fagt_3_25_u1_related_def:
  g_E_related p1 p2 E e1 e2 t1 c1 t2 c2 <=>
    is_E_related (tag_cat Graphs) trg_M gcrit_E p1 p2 E e1 e2 t1 c1 t2 c2
End

(* Def 3.25-u1 p54 l15 | deps: Def 3.2, Def A.16, Def 5.20, Def 5.21 | proof: book *)
Definition fagt_3_25_u1_typed_def:
  tg_E_concurrent_production TG p1 p2 E e1 e2 p <=>
    is_E_concurrent_production (tag_cat (GraphsTG TG)) (trgtg_M TG) tgcrit_E
      p1 p2 E e1 e2 p
End

(* Def 3.25-u1 p54 l35 | deps: Def 3.2, Def A.16, Def 5.20, Def 5.21 | proof: book *)
Definition fagt_3_25_u1_trelated_def:
  tg_E_related TG p1 p2 E e1 e2 t1 c1 t2 c2 <=>
    is_E_related (tag_cat (GraphsTG TG)) (trgtg_M TG) tgcrit_E
      p1 p2 E e1 e2 t1 c1 t2 c2
End

(* Def 3.25-u1 p54 l20 | deps: Def 3.1, Def 3.2 | proof: book *)
Definition fagt_3_25_u1_overlap_def:
  g_overlap n1 m2 =
    gimg (FST n1) (FST m2) (SND (SND n1)) (FST (SND n1)) (FST (SND m2))
End

(* Def 3.25-u1 p54 l22 | deps: Def 3.1, Def 3.2 | proof: book *)
Definition fagt_3_25_u1_restrict_def:
  g_overlap_e1 n1 m2 = (FST n1,(FST (SND n1),g_overlap n1 m2))
End

(* Def 3.25-u1 p54 l22 | deps: Def 3.1, Def 3.2 | proof: book *)
Definition fagt_3_25_u1_restrict2_def:
  g_overlap_e2 n1 m2 = (FST m2,(FST (SND m2),g_overlap n1 m2))
End

(* Def 3.25-u1 p54 l20 | deps: Def 3.2 | proof: book *)
Definition fagt_3_25_u1_toverlap_def:
  tg_overlap n1 m2 =
    (gimg (FST (FST n1)) (FST (FST m2)) (FST (SND (SND n1)))
       (FST (SND n1)) (FST (SND m2)),
     SND (SND (SND n1)))
End

(* Def 3.25-u1 p54 l22 | deps: Def 3.2 | proof: book *)
Definition fagt_3_25_u1_trestrict_def:
  tg_overlap_e1 n1 m2 = (FST n1,(FST (SND n1),tg_overlap n1 m2))
End

(* Def 3.25-u1 p54 l22 | deps: Def 3.2 | proof: book *)
Definition fagt_3_25_u1_trestrict2_def:
  tg_overlap_e2 n1 m2 = (FST m2,(FST (SND m2),tg_overlap n1 m2))
End

(* aux for 3.25-u1: the restrictions e1, e2 are jointly surjective, i.e. lie in E' *)
Theorem fagt_3_25_u1_aux_js:
  (!n1 m2. (g_overlap_e1 n1 m2, g_overlap_e2 n1 m2) IN gcrit_E) /\
  (!n1 m2. (tg_overlap_e1 n1 m2, tg_overlap_e2 n1 m2) IN tgcrit_E)
Proof
  simp[gcrit_E_def, tgcrit_E_def, fagt_3_25_u1_restrict_def,
       fagt_3_25_u1_trestrict_def, fagt_3_25_u1_restrict2_def,
       fagt_3_25_u1_trestrict2_def, fagt_3_25_u1_overlap_def,
       fagt_3_25_u1_toverlap_def, tgjs_def, gjs_def, gimg_def]
QED
