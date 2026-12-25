Theory agraph10_4c3b

Ancestors agraph10_4c3a agraph9_15c1 agraph9_14 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c8 agraph4_11c10 agraph4_11c10b graph2_2b graph2_2 catA_1 pred_set

(* aux for 10.4-c3: a DPO step of mm_gr graphs, given the morphism facts and the two componentwise pushouts *)
Theorem fagt_10_4_c3_aux_step:
  !Fp typ VK EK NAK EAK Vl El NAl EAl VR ER NAR EAR Fa tya V E NA EA
     Fg tyg Vg Eg NAg EAg Fh tyh Vh Eh NAh EAh fV fE fNA fEA dv.
    mm_ok mm_T Fp typ VK EK NAK EAK /\ mm_ok mm_T Fp typ Vl El NAl EAl /\ mm_ok mm_T Fp typ VR ER NAR EAR /\
    VK SUBSET Vl /\ EK SUBSET El /\ NAK SUBSET NAl /\ EAK SUBSET EAl /\
    VK SUBSET VR /\ EK SUBSET ER /\ NAK SUBSET NAR /\ EAK SUBSET EAR /\
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr mm_T Fp VK EK NAK EAK, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp VK EK NAK EAK))
      (mm_gr mm_D Fa V E NA EA, mm_D) (mm_ty mm_D tya (mm_gr mm_D Fa V E NA EA))
      (c1043_mor mm_T (mm_gr mm_T Fp VK EK NAK EAK) fV fE fNA fEA dv) /\
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr mm_T Fp Vl El NAl EAl, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp Vl El NAl EAl))
      (mm_gr mm_D Fg Vg Eg NAg EAg, mm_D) (mm_ty mm_D tyg (mm_gr mm_D Fg Vg Eg NAg EAg))
      (c1043_mor mm_T (mm_gr mm_T Fp Vl El NAl EAl) fV fE fNA fEA dv) /\
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr mm_T Fp VR ER NAR EAR, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp VR ER NAR EAR))
      (mm_gr mm_D Fh Vh Eh NAh EAh, mm_D) (mm_ty mm_D tyh (mm_gr mm_D Fh Vh Eh NAh EAh))
      (c1043_mor mm_T (mm_gr mm_T Fp VR ER NAR EAR) fV fE fNA fEA dv) /\
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr mm_D Fa V E NA EA, mm_D) (mm_ty mm_D tya (mm_gr mm_D Fa V E NA EA))
      (mm_gr mm_D Fg Vg Eg NAg EAg, mm_D) (mm_ty mm_D tyg (mm_gr mm_D Fg Vg Eg NAg EAg))
      (c1043_mor mm_D (mm_gr mm_D Fa V E NA EA) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x)) /\
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr mm_D Fa V E NA EA, mm_D) (mm_ty mm_D tya (mm_gr mm_D Fa V E NA EA))
      (mm_gr mm_D Fh Vh Eh NAh EAh, mm_D) (mm_ty mm_D tyh (mm_gr mm_D Fh Vh Eh NAh EAh))
      (c1043_mor mm_D (mm_gr mm_D Fa V E NA EA) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x)) /\
    apo (mm_gr mm_T Fp VK EK NAK EAK, mm_T) (mm_gr mm_T Fp Vl El NAl EAl, mm_T) (mm_gr mm_D Fa V E NA EA, mm_D) (mm_inc mm_T (mm_gr mm_T Fp VK EK NAK EAK))
      (c1043_mor mm_T (mm_gr mm_T Fp VK EK NAK EAK) fV fE fNA fEA dv) (mm_gr mm_D Fg Vg Eg NAg EAg, mm_D) (c1043_mor mm_D (mm_gr mm_D Fa V E NA EA) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x)) (c1043_mor mm_T (mm_gr mm_T Fp Vl El NAl EAl) fV fE fNA fEA dv) /\
    apo (mm_gr mm_T Fp VK EK NAK EAK, mm_T) (mm_gr mm_T Fp VR ER NAR EAR, mm_T) (mm_gr mm_D Fa V E NA EA, mm_D) (mm_inc mm_T (mm_gr mm_T Fp VK EK NAK EAK))
      (c1043_mor mm_T (mm_gr mm_T Fp VK EK NAK EAK) fV fE fNA fEA dv) (mm_gr mm_D Fh Vh Eh NAh EAh, mm_D) (c1043_mor mm_D (mm_gr mm_D Fa V E NA EA) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x)) (c1043_mor mm_T (mm_gr mm_T Fp VR ER NAR EAR) fV fE fNA fEA dv) ==>
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_gr mm_T Fp Vl El NAl EAl, mm_ty mm_T typ (mm_gr mm_T Fp Vl El NAl EAl))
      (mm_gr mm_T Fp VK EK NAK EAK, mm_ty mm_T typ (mm_gr mm_T Fp VK EK NAK EAK))
      (mm_gr mm_T Fp VR ER NAR EAR, mm_ty mm_T typ (mm_gr mm_T Fp VR ER NAR EAR))
      (mm_inc mm_T (mm_gr mm_T Fp VK EK NAK EAK)) (mm_inc mm_T (mm_gr mm_T Fp VK EK NAK EAK))
      (c1043_ob mm_D Fg tyg Vg Eg NAg EAg) (c1043_mor mm_T (mm_gr mm_T Fp Vl El NAl EAl) fV fE fNA fEA dv) (c1043_ob mm_D Fa tya V E NA EA)
      (c1043_ob mm_T Fp typ VK EK NAK EAK, (c1043_mor mm_T (mm_gr mm_T Fp VK EK NAK EAK) fV fE fNA fEA dv, c1043_ob mm_D Fa tya V E NA EA))
      (c1043_ob mm_D Fa tya V E NA EA, (c1043_mor mm_D (mm_gr mm_D Fa V E NA EA) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_ob mm_D Fg tyg Vg Eg NAg EAg))
      (c1043_ob mm_D Fh tyh Vh Eh NAh EAh) (c1043_mor mm_T (mm_gr mm_T Fp VR ER NAR EAR) fV fE fNA fEA dv)
      (c1043_ob mm_D Fa tya V E NA EA, (c1043_mor mm_D (mm_gr mm_D Fa V E NA EA) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c1043_ob mm_D Fh tyh Vh Eh NAh EAh))
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg mm_sig mm_T /\ is_alg mm_sig mm_D` by simp[fagt_9_6_u1_aux_alg] >>
  `is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
     (mm_gr mm_T Fp Vl El NAl EAl, mm_ty mm_T typ (mm_gr mm_T Fp Vl El NAl EAl))
     (mm_gr mm_T Fp VK EK NAK EAK, mm_ty mm_T typ (mm_gr mm_T Fp VK EK NAK EAK))
     (mm_gr mm_T Fp VR ER NAR EAR, mm_ty mm_T typ (mm_gr mm_T Fp VR ER NAR EAR))
     (mm_inc mm_T (mm_gr mm_T Fp VK EK NAK EAK)) (mm_inc mm_T (mm_gr mm_T Fp VK EK NAK EAK))` by
    (irule fagt_9_6_u1_aux_prod >> simp[]) >>
  `is_M_typed_mor mm_sig mm_SD I mm_TG (mm_gr mm_T Fp VK EK NAK EAK, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp VK EK NAK EAK))
     (mm_gr mm_T Fp Vl El NAl EAl, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp Vl El NAl EAl)) (mm_inc mm_T (mm_gr mm_T Fp VK EK NAK EAK)) /\
   is_M_typed_mor mm_sig mm_SD I mm_TG (mm_gr mm_T Fp VK EK NAK EAK, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp VK EK NAK EAK))
     (mm_gr mm_T Fp VR ER NAR EAR, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp VR ER NAR EAR)) (mm_inc mm_T (mm_gr mm_T Fp VK EK NAK EAK))` by fs[fagt_9_1_def] >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `!AG1 t1 AG2 t2 h. is_typed_attr_gmor mm_sig mm_SD I mm_TG AG1 t1 AG2 t2 h ==>
     ((AG1,t1),(h,(AG2,t2))) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (AG1,t1) (AG2,t2)` by
    (rpt gen_tac >> strip_tac >> ASM_SIMP_TAC std_ss [fagt_4_11_c8_aux_hom]) >>
  PURE_REWRITE_TAC[fagt_9_2_def, c1043_ob_def] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (first_x_assum irule >> first_assum ACCEPT_TAC)
  >> irule (cj 2 fagt_8_12_aux_typed) >> fs[fagt_8_7_mor_def, fagt_8_7_def] >> metis_tac[]
QED
