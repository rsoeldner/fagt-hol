Theory case13_13cex

Ancestors case13_13 case13_11 case13_8 case13_1 hlr4_27 agraph8_12 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_2 graph2_1 catA_1 algB_11 algB_11on algB_8 algB_7 algB_1 pred_set

(* aux for 13.13: the empty data signature *)
Definition cx13_sig_def:
  cx13_sig = <| sorts := ({} : unit set) ;
                ops := (\p : unit list # unit. ({} : unit set)) |>
End

(* aux for 13.13: the empty algebra *)
Definition cx13_alg_def:
  cx13_alg = <| carrier := (\s : unit. ({} : num set)) ;
                opfn := (\op : unit. \args : num list. (ARB : num)) |>
End

(* aux for 13.13: the empty attributed graph, used as K, L, D and G *)
Definition cx13_K_def:
  cx13_K = (<| VG := ({} : num set) ; EG := ({} : num set) ; VD := ({} : num set) ;
               ENA := ({} : num set) ; EEA := ({} : num set) ;
               sourceG := (\e. ARB) ; targetG := (\e. ARB) ;
               sourceNA := (\e. ARB) ; targetNA := (\e. ARB) ;
               sourceEA := (\e. ARB) ; targetEA := (\e. ARB) |>, cx13_alg)
End

(* aux for 13.13: one graph node 0 and nothing else, used as R and H *)
Definition cx13_R_def:
  cx13_R = (<| VG := {0n} ; EG := ({} : num set) ; VD := ({} : num set) ;
               ENA := ({} : num set) ; EEA := ({} : num set) ;
               sourceG := (\e. ARB) ; targetG := (\e. ARB) ;
               sourceNA := (\e. ARB) ; targetNA := (\e. ARB) ;
               sourceEA := (\e. ARB) ; targetEA := (\e. ARB) |>, cx13_alg)
End

(* aux for 13.13: type graph with two node types 0, 1 and nothing else *)
Definition cx13_TG_def:
  cx13_TG = <| VG := {0n; 1} ; EG := ({} : num set) ; VD := ({} : unit set) ;
               ENA := ({} : num set) ; EEA := ({} : num set) ;
               sourceG := (\e. ARB) ; targetG := (\e. ARB) ;
               sourceNA := (\e. ARB) ; targetNA := (\e. ARB) ;
               sourceEA := (\e. ARB) ; targetEA := (\e. ARB) |>
End

(* aux for 13.13: inheritance graph without edges *)
Definition cx13_I_def:
  cx13_I = <| V := {0n; 1} ; E := ({} : num set) ; s := (\e. ARB) ; t := (\e. ARB) |>
End

(* aux for 13.13: the morphism K -> R *)
Definition cx13_r_def:
  cx13_r = (<| fVG := (\v : num. (ARB : num)) ; fVD := (\v : num. (ARB : num)) ;
               fEG := (\e : num. (ARB : num)) ; fENA := (\e : num. (ARB : num)) ;
               fEEA := (\e : num. (ARB : num)) |>, (\s : unit. \x : num. (ARB : num)))
End

(* aux for 13.13: the typing of the empty graph *)
Definition cx13_ty_def:
  cx13_ty = <| fVG := (\v : num. (ARB : num)) ; fVD := (\v : num. (ARB : unit)) ;
               fEG := (\e : num. (ARB : num)) ; fENA := (\e : num. (ARB : num)) ;
               fEEA := (\e : num. (ARB : num)) |>
End

(* aux for 13.13: the typing of the one-node graph by the node type k *)
Definition cx13_tyn_def:
  cx13_tyn (k : num) =
    <| fVG := (\v : num. if v = 0 then k else ARB) ; fVD := (\v : num. (ARB : unit)) ;
       fEG := (\e : num. (ARB : num)) ; fENA := (\e : num. (ARB : num)) ;
       fEEA := (\e : num. (ARB : num)) |>
End

(* aux for 13.13: K and R are attributed graphs, r is a morphism *)
Theorem cx13_objs:
  is_attr_graph cx13_sig {} (FST cx13_K) (SND cx13_K) /\
  is_attr_graph cx13_sig {} (FST cx13_R) (SND cx13_R) /\
  cx13_K IN (AGraphs cx13_sig {}).obj /\ cx13_R IN (AGraphs cx13_sig {}).obj /\
  cx13_r IN (AGraphs cx13_sig {}).hom cx13_K cx13_R
Proof
  simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def, fagt_8_1_def, fagt_8_1_egmor_def,
       fagt_B_8_def, fagt_B_7_def, cx13_K_def, cx13_R_def, cx13_r_def, cx13_alg_def,
       cx13_sig_def]
QED

(* aux for 13.13: the ATGI of the counterexample *)
Theorem cx13_atgi:
  is_atgi cx13_sig {} (\s:unit. ()) cx13_TG cx13_I {}
Proof
  simp[fagt_13_1_def, fagt_8_7_atg_def, fagt_8_4_def, fagt_8_1_def, fagt_B_7_def,
       fagt_B_11_def, final_alg_on_def, fagt_2_1_def, cx13_TG_def, cx13_I_def, cx13_sig_def]
QED

(* aux for 13.13: the typings are concrete clan morphisms *)
Theorem cx13_clan:
  is_concrete_clan_morphism cx13_sig {} (\s:unit. ()) cx13_TG cx13_I {} (FST cx13_K) (SND cx13_K) cx13_ty /\
  (!k. k = 0 \/ k = 1 ==>
       is_concrete_clan_morphism cx13_sig {} (\s:unit. ()) cx13_TG cx13_I {} (FST cx13_R) (SND cx13_R)
         (cx13_tyn k))
Proof
  simp[fagt_13_8_concrete_def, fagt_13_8_def, cx13_atgi, cx13_objs] >>
  simp[cx13_K_def, cx13_R_def, cx13_TG_def, cx13_ty_def, cx13_tyn_def] >>
  rw[] >> simp[]
QED

(* aux for 13.13: (7') alone does not fix type_H: all hypotheses of part 2 hold, two typings of H satisfy (7') *)
Theorem fagt_13_13_aux_cex:
  INFINITE univ(:num) /\
  is_pushout (AGraphs cx13_sig {}) (cx13_K,cx13_K,cx13_K,cx13_K)
    ((AGraphs cx13_sig {}).id cx13_K, (AGraphs cx13_sig {}).id cx13_K)
    ((AGraphs cx13_sig {}).id cx13_K, (AGraphs cx13_sig {}).id cx13_K) /\
  is_pushout (AGraphs cx13_sig {}) (cx13_K,cx13_R,cx13_K,cx13_R)
    (cx13_r, (AGraphs cx13_sig {}).id cx13_K)
    (cx13_r, (AGraphs cx13_sig {}).id cx13_R) /\
  is_concrete_clan_morphism cx13_sig {} (\s:unit. ()) cx13_TG cx13_I {} (FST cx13_K) (SND cx13_K) cx13_ty /\
  is_concrete_clan_morphism cx13_sig {} (\s:unit. ()) cx13_TG cx13_I {} (FST cx13_R) (SND cx13_R) (cx13_tyn 0) /\
  (!v. v NOTIN (FST cx13_R).VG ==> (cx13_tyn 0).fVG v = ARB) /\
  (!v. v NOTIN (FST cx13_R).VD ==> (cx13_tyn 0).fVD v = ARB) /\
  (!e. e NOTIN (FST cx13_R).EG ==> (cx13_tyn 0).fEG e = ARB) /\
  (!e. e NOTIN (FST cx13_R).ENA ==> (cx13_tyn 0).fENA e = ARB) /\
  (!e. e NOTIN (FST cx13_R).EEA ==> (cx13_tyn 0).fEEA e = ARB) /\
  egmor_comp (FST cx13_K) cx13_ty (FST ((AGraphs cx13_sig {}).id cx13_K)) = cx13_ty /\
  egmor_comp (FST cx13_K) (cx13_tyn 0) (FST cx13_r) = cx13_ty /\
  (!k. k = 0 \/ k = 1 ==>
       is_concrete_clan_morphism cx13_sig {} (\s:unit. ()) cx13_TG cx13_I {} (FST cx13_R) (SND cx13_R)
         (cx13_tyn k) /\
       (!v. v NOTIN (FST cx13_R).VG ==> (cx13_tyn k).fVG v = ARB) /\
       (!v. v NOTIN (FST cx13_R).VD ==> (cx13_tyn k).fVD v = ARB) /\
       (!e. e NOTIN (FST cx13_R).EG ==> (cx13_tyn k).fEG e = ARB) /\
       (!e. e NOTIN (FST cx13_R).ENA ==> (cx13_tyn k).fENA e = ARB) /\
       (!e. e NOTIN (FST cx13_R).EEA ==> (cx13_tyn k).fEEA e = ARB) /\
       egmor_comp (FST cx13_K) (cx13_tyn k) (FST cx13_r) =
       egmor_comp (FST cx13_K) cx13_ty (FST ((AGraphs cx13_sig {}).id cx13_K))) /\
  cx13_tyn 0 <> cx13_tyn 1
Proof
  `is_category (AGraphs cx13_sig {} :
     ((num,num,num,num,num,num,num,num,num,num) egmor # (unit -> num -> num),
      (num,num,num,num,num) egraph # (num,unit,unit) alg) cat)` by simp[fagt_8_12_aux_cat] >>
  `(AGraphs cx13_sig {}).id cx13_K IN (AGraphs cx13_sig {}).hom cx13_K cx13_K` by
    (fs[fagt_2_10_def] >> first_x_assum irule >> simp[cx13_objs]) >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  asm_simp_tac (srw_ss()) [cx13_clan, fagt_4_27, cx13_objs] >>
  fs[cx13_tyn_def, cx13_ty_def, cx13_R_def, cx13_K_def, cx13_r_def, fagt_8_6_def,
     egmor_comp_def, egmor_id_def, egmor_component_equality, FUN_EQ_THM] >>
  rw[] >> fs[] >> TRY (first_x_assum (qspec_then `0` mp_tac) >> simp[])
QED

(* aux for 13.13: the book's part 2 with (7') only is false *)
Theorem fagt_13_13_aux_cex2:
  ~(!SIG Sd zc TG Ig A (AK : (num,num,num,num,num) egraph # (num,unit,unit) alg) AL AR AG AD AH
      l r m d m' l' r' tyL tyK tyR tyG.
     INFINITE univ(:num) /\
     is_pushout (AGraphs SIG Sd) (AK,AL,AD,AG) (l,d) (l',m) /\
     is_pushout (AGraphs SIG Sd) (AK,AR,AD,AH) (r,d) (r',m') /\
     is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AL) (SND AL) tyL /\
     is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AK) (SND AK) tyK /\
     is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AR) (SND AR) tyR /\
     is_concrete_clan_morphism SIG Sd zc (TG : (num,num,num,unit,num) egraph) (Ig : (num,num) graph) A
       (FST AG) (SND AG) tyG /\
     (!v. v NOTIN (FST AR).VG ==> tyR.fVG v = ARB) /\ (!v. v NOTIN (FST AR).VD ==> tyR.fVD v = ARB) /\
     (!e. e NOTIN (FST AR).EG ==> tyR.fEG e = ARB) /\ (!e. e NOTIN (FST AR).ENA ==> tyR.fENA e = ARB) /\
     (!e. e NOTIN (FST AR).EEA ==> tyR.fEEA e = ARB) /\
     egmor_comp (FST AK) tyL (FST l) = tyK /\
     egmor_comp (FST AK) tyR (FST r) = tyK /\
     egmor_comp (FST AL) tyG (FST m) = tyL ==>
     ?!tyH. is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AH) (SND AH) tyH /\
            (!v. v NOTIN (FST AH).VG ==> tyH.fVG v = ARB) /\ (!v. v NOTIN (FST AH).VD ==> tyH.fVD v = ARB) /\
            (!e. e NOTIN (FST AH).EG ==> tyH.fEG e = ARB) /\ (!e. e NOTIN (FST AH).ENA ==> tyH.fENA e = ARB) /\
            (!e. e NOTIN (FST AH).EEA ==> tyH.fEEA e = ARB) /\
            egmor_comp (FST AD) tyH (FST r') = egmor_comp (FST AD) tyG (FST l'))
Proof
  strip_tac >>
  first_x_assum (qspecl_then [`cx13_sig`,`{}`,`(\s:unit. ())`,`cx13_TG`,`cx13_I`,`{}`,`cx13_K`,`cx13_K`,`cx13_R`,
     `cx13_K`,`cx13_K`,`cx13_R`,`(AGraphs cx13_sig {}).id cx13_K`,`cx13_r`,
     `(AGraphs cx13_sig {}).id cx13_K`,`(AGraphs cx13_sig {}).id cx13_K`,
     `(AGraphs cx13_sig {}).id cx13_R`,`(AGraphs cx13_sig {}).id cx13_K`,`cx13_r`,
     `cx13_ty`,`cx13_ty`,`cx13_tyn 0`,`cx13_ty`] mp_tac) >>
  strip_assume_tac fagt_13_13_aux_cex >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (mp_tac o BETA_RULE o Q.SPECL [`cx13_tyn 0`,`cx13_tyn 1`] o CONJUNCT2 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  first_assum (qspec_then `0` mp_tac) >> first_x_assum (qspec_then `1` mp_tac) >>
  ASM_REWRITE_TAC [] >> simp_tac bool_ss [] >> rpt strip_tac >> ASM_REWRITE_TAC []
QED
