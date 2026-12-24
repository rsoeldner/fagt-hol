Theory agraph12_3c1

Ancestors agraph12_3u1 agraph12_1 hlr7_5 hlr7_4 hlr6_29u1 agraph8_8 catA_1 pred_set

(* aux for 12.3-c1: the class of all morphisms of AGraphs_ATG *)
Definition c123_all_def:
  c123_all SIG Sd TG = {h | ?P Q. h IN (AGraphs_ATG SIG Sd TG).hom P Q}
End

(* aux for 12.3-c1: all morphisms are closed under composition and decomposition *)
Theorem fagt_12_3_c1_aux_all:
  !SIG Sd TG.
    is_category (AGraphs_ATG SIG Sd TG) ==>
    mprime_comp_decomp_closed (AGraphs_ATG SIG Sd TG) (c123_all SIG Sd TG)
Proof
  rw[fagt_6_29_u1_comp_def, c123_all_def] >> rpt strip_tac
  >- (qexistsl_tac [`A`,`Cc`] >> fs[fagt_2_10_def] >> first_x_assum irule >>
      qexists_tac `B` >> simp[])
  >> qexistsl_tac [`A`,`B`] >> simp[]
QED

(* aux for 12.3-c1: Fact 7.5 for the class of all morphisms, given an initial object O0 *)
Theorem fagt_12_3_c1_aux_all_75:
  !SIG Sd TG O0 P Cc G a.
    is_category (AGraphs_ATG SIG Sd TG) /\ is_initial (AGraphs_ATG SIG Sd TG) O0 /\
    P IN (AGraphs_ATG SIG Sd TG).obj /\ Cc IN (AGraphs_ATG SIG Sd TG).obj /\
    G IN (AGraphs_ATG SIG Sd TG).obj /\ a IN (AGraphs_ATG SIG Sd TG).hom P Cc ==>
    (nc_sat (AGraphs_ATG SIG Sd TG) (c123_all SIG Sd TG) G P Cc a <=>
     con_sat (AGraphs_ATG SIG Sd TG) (c123_all SIG Sd TG) G
       (con_neg (con_pc (AGraphs_ATG SIG Sd TG) O0 Cc)))
Proof
  rpt strip_tac >>
  `a IN c123_all SIG Sd TG` by (simp[c123_all_def] >> metis_tac[]) >>
  `!X h. X IN (AGraphs_ATG SIG Sd TG).obj /\ h IN (AGraphs_ATG SIG Sd TG).hom O0 X ==>
         h IN c123_all SIG Sd TG` by (simp[c123_all_def] >> metis_tac[]) >>
  `mprime_comp_decomp_closed (AGraphs_ATG SIG Sd TG) (c123_all SIG Sd TG)`
    by simp[fagt_12_3_c1_aux_all] >>
  metis_tac[fagt_7_5]
QED
