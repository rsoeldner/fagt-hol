Theory agraph12_3c1

Ancestors agraph12_3u1 catA_4 agraph12_2c3 agraph12_2c2 agraph4_11c9 agraph8_6 agraph8_4 agraph8_1 hlr7_2 agraph12_1 hlr7_5 hlr7_4 hlr6_29u1 agraph8_8 catA_1 pred_set

(* aux for 12.3-c1: the class of all morphisms of AGraphs_ATG *)
Definition c123_all_def:
  c123_all SIG Sd zc TG = {h | ?P Q. h IN (AGraphs_ATG SIG Sd zc TG).hom P Q}
End

(* aux for 12.3-c1: all morphisms are closed under composition and decomposition *)
Theorem fagt_12_3_c1_aux_all:
  !SIG Sd zc TG.
    is_category (AGraphs_ATG SIG Sd zc TG) ==>
    mprime_comp_decomp_closed (AGraphs_ATG SIG Sd zc TG) (c123_all SIG Sd zc TG)
Proof
  rw[fagt_6_29_u1_comp_def, c123_all_def] >> rpt strip_tac
  >- (qexistsl_tac [`A`,`Cc`] >> fs[fagt_2_10_def] >> first_x_assum irule >>
      qexists_tac `B` >> simp[])
  >> qexistsl_tac [`A`,`B`] >> simp[]
QED

(* aux for 12.3-c1: Fact 7.5 for the class of all morphisms, given an initial object O0 *)
Theorem fagt_12_3_c1_aux_all_75:
  !SIG Sd zc TG O0 P Cc G a.
    is_category (AGraphs_ATG SIG Sd zc TG) /\ is_initial (AGraphs_ATG SIG Sd zc TG) O0 /\
    P IN (AGraphs_ATG SIG Sd zc TG).obj /\ Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\
    G IN (AGraphs_ATG SIG Sd zc TG).obj /\ a IN (AGraphs_ATG SIG Sd zc TG).hom P Cc ==>
    (nc_sat (AGraphs_ATG SIG Sd zc TG) (c123_all SIG Sd zc TG) G P Cc a <=>
     con_sat (AGraphs_ATG SIG Sd zc TG) (c123_all SIG Sd zc TG) G
       (con_neg (con_pc (AGraphs_ATG SIG Sd zc TG) O0 Cc)))
Proof
  rpt strip_tac >>
  `a IN c123_all SIG Sd zc TG` by (simp[c123_all_def] >> metis_tac[]) >>
  `!X h. X IN (AGraphs_ATG SIG Sd zc TG).obj /\ h IN (AGraphs_ATG SIG Sd zc TG).hom O0 X ==>
         h IN c123_all SIG Sd zc TG` by (simp[c123_all_def] >> metis_tac[]) >>
  `mprime_comp_decomp_closed (AGraphs_ATG SIG Sd zc TG) (c123_all SIG Sd zc TG)`
    by simp[fagt_12_3_c1_aux_all] >>
  metis_tac[fagt_7_5]
QED

(* aux for 12.3-c1: an object of AGraphs_ATG, unpacked *)
Theorem fagt_12_3_c1_aux_obj:
  !SIG Sd zc TG G D tG tD.
    ((G,D),(tG,tD)) IN (AGraphs_ATG SIG Sd zc TG).obj <=>
    is_attr_graph SIG Sd G D /\
    is_attr_gmor SIG Sd G D TG (final_alg_on zc SIG) tG tD
Proof
  rw[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def]
QED

(* aux for 12.3-c1: the graph without items over the data of G, typed by the data part of the typing *)
Theorem fagt_12_3_c1_aux_emp:
  !SIG Sd zc TG G D tG tD.
    ((G,D),(tG,tD)) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    ((G with <| VG := {}; EG := {}; ENA := {}; EEA := {} |>, D),
     (tG with <| fVG := (\x. ARB); fEG := (\x. ARB); fENA := (\x. ARB); fEEA := (\x. ARB) |>, tD))
      IN (AGraphs_ATG SIG Sd zc TG).obj
Proof
  rw[fagt_12_3_c1_aux_obj] >>
  fs[fagt_8_4_mor_def] >>
  `is_attr_graph SIG Sd (G with <|VG := {}; EG := {}; ENA := {}; EEA := {}|>) D` by
    fs[fagt_8_4_def, fagt_8_1_def] >>
  fs[fagt_8_1_egmor_def]
QED

(* aux for 12.3-c1: an initial object of AGraphs_ATG has no graph nodes and no edges of any kind *)
Theorem fagt_12_3_c1_aux_noitems:
  !SIG Sd zc TG O0.
    is_initial (AGraphs_ATG SIG Sd zc TG) O0 ==>
    (FST (FST O0)).VG = {} /\ (FST (FST O0)).EG = {} /\
    (FST (FST O0)).ENA = {} /\ (FST (FST O0)).EEA = {}
Proof
  rpt gen_tac >> PairCases_on `O0` >> simp[fagt_A_30_def] >> strip_tac >>
  drule fagt_12_3_c1_aux_emp >> strip_tac >>
  first_x_assum drule >> simp[EXISTS_UNIQUE_THM] >> strip_tac >>
  pop_assum kall_tac >>
  fs[fagt_12_2_c2_aux_hom] >>
  PairCases_on `m` >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >>
  simp[EXTENSION] >> metis_tac[]
QED

(* aux for 12.3-c1: the morphisms out of an initial object of AGraphs_ATG are in M'_2 *)
Theorem fagt_12_3_c1_aux_ini2:
  !SIG Sd zc TG O0 X h.
    is_initial (AGraphs_ATG SIG Sd zc TG) O0 /\ h IN (AGraphs_ATG SIG Sd zc TG).hom O0 X ==>
    h IN agM2 SIG Sd zc TG
Proof
  rpt strip_tac >> drule fagt_12_3_c1_aux_noitems >> strip_tac >>
  `?m. h = (O0,(m,X))` by (fs[fagt_8_8_def, fagt_A_5_def]) >>
  gvs[agM2_def]
QED

(* aux for 12.3-c1: injectivity of a restricted composite, both directions *)
Theorem fagt_12_3_c1_aux_inj:
  !f g s t u.
    (!v. v IN s ==> f v IN t) /\ (!v. v IN t ==> g v IN u) ==>
    (INJ f s t /\ INJ g t u ==> INJ (\v. if v IN s then g (f v) else ARB) s u) /\
    (INJ (\v. if v IN s then g (f v) else ARB) s u ==> INJ f s t)
Proof
  rw[INJ_DEF] >> metis_tac[]
QED

(* aux for 12.3-c1: the graph part of a composite in AGraphs_ATG *)
Theorem fagt_12_3_c1_aux_cmp:
  !SIG Sd zc TG A B Cc f g.
    f IN (AGraphs_ATG SIG Sd zc TG).hom A B /\ g IN (AGraphs_ATG SIG Sd zc TG).hom B Cc ==>
    ?m n. f = (A,(m,B)) /\ g = (B,(n,Cc)) /\
          is_egmor (FST (FST A)) (FST (FST B)) (FST m) /\
          is_egmor (FST (FST B)) (FST (FST Cc)) (FST n) /\
          (AGraphs_ATG SIG Sd zc TG).comp A B Cc g f =
            (A,((egmor_comp (FST (FST A)) (FST n) (FST m),
                 (\s x. if x IN (SND (FST A)).carrier s then SND n s (SND m s x) else ARB)),Cc))
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 12.3-c1: M'_2 is closed under composition and decomposition *)
Theorem fagt_12_3_c1_aux_m2:
  !SIG Sd zc TG.
    mprime_comp_decomp_closed (AGraphs_ATG SIG Sd zc TG) (agM2 SIG Sd zc TG)
Proof
  rw[fagt_6_29_u1_comp_def] >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `(AGraphs_ATG SIG Sd zc TG).comp A B Cc g f IN (AGraphs_ATG SIG Sd zc TG).hom A Cc` by
    (fs[fagt_2_10_def] >> metis_tac[]) >>
  drule_all fagt_12_3_c1_aux_cmp >> strip_tac >>
  fs[agM2_def, egmor_comp_def, fagt_8_1_egmor_def] >>
  metis_tac[fagt_12_3_c1_aux_inj]
QED

(* aux for 12.3-c1: Fact 7.5 in AGraphs_ATG for a class that contains the initial morphisms *)
Theorem fagt_12_3_c1_aux_75:
  !SIG Sd zc TG Mp O0 P Cc G a.
    mprime_comp_decomp_closed (AGraphs_ATG SIG Sd zc TG) Mp /\
    (!X h. X IN (AGraphs_ATG SIG Sd zc TG).obj /\ h IN (AGraphs_ATG SIG Sd zc TG).hom O0 X ==>
           h IN Mp) /\
    is_initial (AGraphs_ATG SIG Sd zc TG) O0 /\
    P IN (AGraphs_ATG SIG Sd zc TG).obj /\ Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\
    G IN (AGraphs_ATG SIG Sd zc TG).obj /\ a IN (AGraphs_ATG SIG Sd zc TG).hom P Cc ==>
    (a IN Mp ==>
     (agraph_neg_sat SIG Sd zc TG Mp G P Cc a <=>
      agraph_con_sat SIG Sd zc TG Mp G (con_neg (con_pc (AGraphs_ATG SIG Sd zc TG) O0 Cc)))) /\
    (a NOTIN Mp ==>
     (agraph_neg_sat SIG Sd zc TG Mp G P Cc a <=>
      agraph_con_sat SIG Sd zc TG Mp G con_true))
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `agraph_neg_sat SIG Sd zc TG Mp G P Cc a <=> nc_sat (AGraphs_ATG SIG Sd zc TG) Mp G P Cc a` by
    simp[fagt_12_3_u1_def, fagt_7_4_def] >>
  asm_rewrite_tac[fagt_12_1_def] >> pop_assum kall_tac >>
  conj_tac >> strip_tac >>
  metis_tac[fagt_7_5]
QED

(* Claim 12.3-c1 p240 l3 | deps: Fact 7.5, Def 12.1, Def 12.3-u1, Ex 9.22 | proof: book *)
Theorem fagt_12_3_c1:
  !SIG Sd zc TG Mp O0 P Cc G a.
    (Mp = agM2 SIG Sd zc TG \/ Mp = c123_all SIG Sd zc TG) /\
    is_initial (AGraphs_ATG SIG Sd zc TG) O0 /\
    P IN (AGraphs_ATG SIG Sd zc TG).obj /\ Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\
    G IN (AGraphs_ATG SIG Sd zc TG).obj /\ a IN (AGraphs_ATG SIG Sd zc TG).hom P Cc ==>
    (a IN Mp ==>
     (agraph_neg_sat SIG Sd zc TG Mp G P Cc a <=>
      agraph_con_sat SIG Sd zc TG Mp G (con_neg (con_pc (AGraphs_ATG SIG Sd zc TG) O0 Cc)))) /\
    (a NOTIN Mp ==>
     (agraph_neg_sat SIG Sd zc TG Mp G P Cc a <=>
      agraph_con_sat SIG Sd zc TG Mp G con_true))
Proof
  rpt gen_tac >> strip_tac >> irule fagt_12_3_c1_aux_75 >> asm_rewrite_tac[]
  >- (conj_tac >- metis_tac[fagt_12_3_c1_aux_ini2] >> simp[fagt_12_3_c1_aux_m2])
  >> conj_tac
  >- (simp[c123_all_def] >> metis_tac[])
  >> irule fagt_12_3_c1_aux_all >> metis_tac[fagt_4_11_c9_aux_cat]
QED
