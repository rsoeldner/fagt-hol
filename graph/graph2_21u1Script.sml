Theory graph2_21u1

Ancestors graph2_19u1 graph2_3 graph2_2 graph2_1 pred_set relation

(* aux for 2.21-u1: G_E has nodes e1, e2, e3 = 1, 2, 3 and edge e1->e2 = 1 *)
Definition e221_GE_def:
  e221_GE = <| V := {1n; 2; 3} ; E := {1n} ;
               s := \e. if e = 1 then 1n else ARB ;
               t := \e. if e = 1 then 2n else ARB |>
End

(* aux for 2.21-u1: G_F has nodes f1, f2 = 1, 2 and the loop at f1 = 1 *)
Definition e221_GF_def:
  e221_GF = <| V := {1n; 2} ; E := {1n} ;
               s := \e. if e = 1 then 1n else ARB ;
               t := \e. if e = 1 then 1n else ARB |>
End

(* aux for 2.21-u1: G_B -> G_E *)
Definition e221_e_def:
  e221_e = <| fV := \v. if v = 1 \/ v = 2 then 1n else if v = 3 \/ v = 4 then 2 else ARB ;
              fE := \e. if e = 1 \/ e = 2 then 1n else ARB |>
End

(* aux for 2.21-u1: G_E -> G_F *)
Definition e221_e''_def:
  e221_e'' = <| fV := \v. if v = 1 \/ v = 2 then 1n else if v = 3 then 2 else ARB ;
                fE := \e. if e = 1 then 1n else ARB |>
End

(* aux for 2.21-u1: G_D -> G_F *)
Definition e221_e'_def:
  e221_e' = <| fV := \v. if v = 1 \/ v = 2 \/ v = 3 then 1n else ARB ;
               fE := \e. if e = 1 \/ e = 2 then 1n else ARB |>
End

(* Constr 2.21-u1 p33 l3 | deps: Fact 2.20, Constr 2.19-u1 | proof: book *)
Definition fagt_2_21_u1_def:
  fagt_2_21_u1 =
    ((e219_GA, e219_GB, e219_GC, e219_GD, e221_GE, e221_GF),
     (e219_gf, e219_gg, e219_gf', e219_gg', e221_e, e221_e', e221_e''))
End

(* aux for 2.21-u1: square (2) on nodes *)
Theorem fagt_2_21_u1_aux_V:
  spo e219_GB.V e221_GE.V e219_GD.V e221_e.fV e219_gg'.fV e221_GF.V
      e221_e'.fV e221_e''.fV
Proof
  irule fagt_2_19_u1_aux_spo >>
  qmatch_goalsub_abbrev_tac `EQC R` >>
  `EQC R (INL 1) (INR 1) /\ EQC R (INL 1) (INR 2) /\ EQC R (INL 2) (INR 1) /\
   EQC R (INL 2) (INR 3)` by
    (rpt conj_tac >> irule EQC_R >>
     simp[Abbr`R`, po_rel_def, e219_GB_def, e221_e_def, e219_gg'_def,
          RIGHT_AND_OVER_OR, EXISTS_OR_THM]) >>
  rpt conj_tac >>
  TRY (simp[e219_GB_def, e221_GE_def, e219_GD_def, e221_GF_def, e221_e_def,
            e219_gg'_def, e221_e'_def, e221_e''_def,
            RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM] >>
       rw[] >> fs[] >> NO_TAC) >>
  rpt Cases >> simp[po_ok_def, po_val_def, e221_GE_def, e219_GD_def,
                    e221_e'_def, e221_e''_def] >>
  rw[] >> fs[] >> metis_tac[EQC_SYM, EQC_TRANS, EQC_REFL]
QED

(* aux for 2.21-u1: square (2) on edges *)
Theorem fagt_2_21_u1_aux_E:
  spo e219_GB.E e221_GE.E e219_GD.E e221_e.fE e219_gg'.fE e221_GF.E
      e221_e'.fE e221_e''.fE
Proof
  irule fagt_2_19_u1_aux_spo >>
  qmatch_goalsub_abbrev_tac `EQC R` >>
  `EQC R (INL 1) (INR 1) /\ EQC R (INL 1) (INR 2)` by
    (rpt conj_tac >> irule EQC_R >>
     simp[Abbr`R`, po_rel_def, e219_GB_def, e221_e_def, e219_gg'_def,
          RIGHT_AND_OVER_OR, EXISTS_OR_THM]) >>
  rpt conj_tac >>
  TRY (simp[e219_GB_def, e221_GE_def, e219_GD_def, e221_GF_def, e221_e_def,
            e219_gg'_def, e221_e'_def, e221_e''_def,
            RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM] >>
       rw[] >> fs[] >> NO_TAC) >>
  rpt Cases >> simp[po_ok_def, po_val_def, e221_GE_def, e219_GD_def,
                    e221_e'_def, e221_e''_def] >>
  rw[] >> fs[] >> metis_tac[EQC_SYM, EQC_TRANS, EQC_REFL]
QED

(* aux for 2.21-u1: the new graphs and morphisms *)
Theorem fagt_2_21_u1_aux_G:
  wf_graph e221_GE /\ wf_graph e221_GF /\
  is_gmor e219_GB e221_GE e221_e /\ is_gmor e219_GD e221_GF e221_e' /\
  is_gmor e221_GE e221_GF e221_e''
Proof
  rw[fagt_2_1_def, fagt_2_4_def, e219_GB_def, e219_GD_def, e221_GE_def,
     e221_GF_def, e221_e_def, e221_e'_def, e221_e''_def] >> rw[] >> fs[]
QED

(* Constr 2.21-u1 p33 l3 | deps: Fact 2.20, Constr 2.19-u1 | proof: book *)
Theorem fagt_2_21_u1:
  fagt_2_21_u1 = ((GA,GB,GC,GD,GE,GF), (f,g,f',g',e,e',e'')) ==>
  is_pushout Graphs (GA,GB,GC,GD) (f,g) (f',g') /\
  is_pushout Graphs (GB,GE,GD,GF) (e,g') (e',e'') /\
  is_pushout Graphs (GA,GE,GC,GF)
    (Graphs.comp GA GB GE e f, g) (Graphs.comp GC GD GF e' f', e'')
Proof
  simp[fagt_2_21_u1_def] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  `is_pushout Graphs (e219_GA,e219_GB,e219_GC,e219_GD) (e219_gf,e219_gg)
     (e219_gf',e219_gg')` by
    metis_tac[fagt_2_17, fagt_2_19_u1_aux_G, gpo_def, fagt_2_19_u1_aux_V,
              fagt_2_19_u1_aux_E] >>
  `is_pushout Graphs (e219_GB,e221_GE,e219_GD,e221_GF) (e221_e,e219_gg')
     (e221_e',e221_e'')` by
    metis_tac[fagt_2_17, fagt_2_19_u1_aux_G, fagt_2_21_u1_aux_G, gpo_def,
              fagt_2_21_u1_aux_V, fagt_2_21_u1_aux_E] >>
  simp[] >> metis_tac[fagt_2_20, fagt_2_12_c2]
QED
