Theory agraph11_12b

Ancestors agraph11_12t agraph11_12u1 agraph8_6 agraph8_4 agraph8_1 catA_43c1 catA_4 catA_3 catA_1 algB_9 algB_8 algB_7 algB_1 graph2_2 pred_set pair

(* aux for 11.12: off the attribute edges the targets carry the tag ARB *)
Definition ag1112_rep_def:
  ag1112_rep (G : ('eea,'eg,'ena,'s # 'a,'vg) egraph) <=>
    (!e. e NOTIN G.ENA ==> FST (G.targetNA e) = ARB) /\
    (!e. e NOTIN G.EEA ==> FST (G.targetEA e) = ARB)
End

(* aux for 11.12: the full subcategory of ComCat_Id on these objects with
   pairwise disjoint attribute carriers *)
Definition ag1112_C_def:
  ag1112_C SIG Sd =
    (ComCat_Id SIG Sd) with obj :=
      {X | X IN (ComCat_Id SIG Sd).obj /\ ag1112_rep (FST X) /\
           (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
                    DISJOINT ((FST (SND X)).carrier s1) ((FST (SND X)).carrier s2))}
End

(* aux for 11.12: the functor to the comma category, on objects *)
Definition ag1112_to_def:
  ag1112_to Sd (P : ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg) =
    (<| VG := (FST P).VG; EG := (FST P).EG;
        VD := {(s,x) | s IN Sd /\ x IN (SND P).carrier s};
        ENA := (FST P).ENA; EEA := (FST P).EEA;
        sourceG := (FST P).sourceG; targetG := (FST P).targetG;
        sourceNA := (FST P).sourceNA;
        targetNA := (\e. if e IN (FST P).ENA
                         then ag1112_tag Sd (SND P).carrier ((FST P).targetNA e)
                         else (ARB, (FST P).targetNA e));
        sourceEA := (FST P).sourceEA;
        targetEA := (\e. if e IN (FST P).EEA
                         then ag1112_tag Sd (SND P).carrier ((FST P).targetEA e)
                         else (ARB, (FST P).targetEA e)) |>,
     SND P,
     (\i:num. if i = 1
              then (\p. if p IN {(s,x) | s IN Sd /\ x IN (SND P).carrier s}
                        then p else ARB)
              else ARB))
End

(* aux for 11.12: the functor to the comma category, on morphisms *)
Definition ag1112_tom_def:
  ag1112_tom Sd (P : ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg)
      (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'a,'a,'vg) egmor # ('s -> 'a -> 'a)) =
    (<| fVG := (FST f).fVG; fEG := (FST f).fEG;
        fENA := (FST f).fENA; fEEA := (FST f).fEEA;
        fVD := (\p. if FST p IN Sd /\ SND p IN (SND P).carrier (FST p)
                    then (FST p, SND f (FST p) (SND p)) else ARB) |>,
     SND f)
End

(* aux for 11.12: the inverse functor, on objects *)
Definition ag1112_from_def:
  ag1112_from Sd (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
                      (num -> 's # 'a -> 's # 'a)) =
    (<| VG := (FST X).VG; EG := (FST X).EG;
        VD := BIGUNION (IMAGE (FST (SND X)).carrier Sd);
        ENA := (FST X).ENA; EEA := (FST X).EEA;
        sourceG := (FST X).sourceG; targetG := (FST X).targetG;
        sourceNA := (FST X).sourceNA;
        targetNA := (\e. SND ((FST X).targetNA e));
        sourceEA := (FST X).sourceEA;
        targetEA := (\e. SND ((FST X).targetEA e)) |>,
     FST (SND X))
End

(* aux for 11.12: the inverse functor, on morphisms *)
Definition ag1112_fromm_def:
  ag1112_fromm Sd (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
                       (num -> 's # 'a -> 's # 'a))
      (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s # 'a,'s # 'a,'vg) egmor #
           ('s -> 'a -> 'a)) =
    (<| fVG := (FST f).fVG; fEG := (FST f).fEG;
        fENA := (FST f).fENA; fEEA := (FST f).fEEA;
        fVD := (\x. if x IN BIGUNION (IMAGE (FST (SND X)).carrier Sd)
                    then SND f (FST (ag1112_tag Sd (FST (SND X)).carrier x)) x
                    else ARB) |>,
     SND f)
End

(* aux for 11.12: the objects of the subcategory of ComCat_Id *)
Theorem fagt_11_12_aux_9:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
     (D : ('a,'o,'s) alg) op.
    (G,D,op) IN (ag1112_C SIG Sd).obj <=>
    wf_egraph G /\ is_alg SIG D /\ ag1112_rep G /\
    G.VD = {(s,x) | s IN Sd /\ x IN D.carrier s} /\
    op = (\i:num. if i = 1 then (\p. if p IN G.VD then p else ARB) else ARB) /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
             DISJOINT (D.carrier s1) (D.carrier s2))
Proof
  rpt gen_tac >>
  simp[ag1112_C_def, fagt_11_12_u1_def, fagt_11_12_u1_obj_def,
       fagt_11_12_u1_comma_def, fagt_A_43_c1_aux_obj,
       fagt_11_12_u1_V1_def, fagt_11_12_u1_V2_def, fagt_8_3_def, fagt_B_9_def,
       Sets_def] >>
  eq_tac >> strip_tac >> gvs[]
  >- (simp[FUN_EQ_THM] >> rw[] >> gvs[] >> first_x_assum (qspec_then `i` mp_tac) >> simp[])
  >> rw[]
QED

(* aux for 11.12: its morphisms *)
Theorem fagt_11_12_aux_10:
  !(SIG : ('o,'s) alg_sig) Sd (G1 : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
     (D1 : ('a,'o,'s) alg) op1 G2 D2 op2 fa fb.
    (G1,D1,op1) IN (ag1112_C SIG Sd).obj /\ (G2,D2,op2) IN (ag1112_C SIG Sd).obj ==>
    ((fa,fb) IN (ag1112_C SIG Sd).hom (G1,D1,op1) (G2,D2,op2) <=>
     is_egmor G1 G2 fa /\ is_hom SIG D1 D2 fb /\
     (!s x. s IN Sd /\ x IN D1.carrier s ==> fa.fVD (s,x) = (s, fb s x)))
Proof
  rpt gen_tac >> simp[fagt_11_12_aux_9] >> strip_tac >>
  simp[ag1112_C_def, fagt_11_12_u1_def, fagt_11_12_u1_comma_def,
       fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj,
       fagt_11_12_u1_V1_def, fagt_11_12_u1_V2_def, fagt_8_3_def, fagt_B_9_def,
       Sets_def] >>
  Cases_on `is_egmor G1 G2 fa` >> simp[] >>
  Cases_on `is_hom SIG D1 D2 fb` >> simp[] >>
  simp[FUN_EQ_THM, FORALL_PROD] >>
  `!s x. s IN Sd /\ x IN D1.carrier s ==> fa.fVD (s,x) IN G2.VD` by
    (rpt strip_tac >> fs[fagt_8_1_egmor_def]) >>
  `!s x. s IN Sd /\ x IN D1.carrier s ==>
         ?s' x'. fa.fVD (s,x) = (s',x') /\ s' IN Sd /\ x' IN D2.carrier s'` by
    (rpt strip_tac >> res_tac >> gvs[]) >>
  simp[] >> eq_tac >> rpt strip_tac >> rw[] >> gvs[] >>
  TRY (first_x_assum (qspecl_then [`s`,`x`] mp_tac) >> simp[] >> NO_TAC) >>
  metis_tac[]
QED

(* aux for 11.12: its composition and identities *)
Theorem fagt_11_12_aux_11:
  (!(SIG : ('o,'s) alg_sig) Sd (G1 : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
      (D1 : ('a,'o,'s) alg) op1 Y Z ga gb fa fb.
     (ag1112_C SIG Sd).comp (G1,D1,op1) Y Z (ga,gb) (fa,fb) =
     (egmor_comp G1 ga fa,
      (\s x. if x IN D1.carrier s then gb s (fb s x) else ARB))) /\
  (!(SIG : ('o,'s) alg_sig) Sd (G1 : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
      (D1 : ('a,'o,'s) alg) op1.
     (ag1112_C SIG Sd).id (G1,D1,op1) =
     (egmor_id G1, (\s x. if x IN D1.carrier s then x else ARB)))
Proof
  conj_tac >> rpt gen_tac >>
  simp[ag1112_C_def, fagt_11_12_u1_def, fagt_11_12_u1_comma_def,
       fagt_A_41_def, fagt_8_3_def, fagt_B_9_def]
QED

(* aux for 11.12: tagging on the data nodes of an attributed graph *)
Theorem fagt_11_12_aux_13:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'a,'vg) egraph) (D : ('a,'o,'s) alg).
    is_attr_graph SIG Sd G D ==>
    (!s x. s IN Sd /\ x IN D.carrier s ==> ag1112_tag Sd D.carrier x = (s,x)) /\
    (!x. x IN G.VD ==> ?s. s IN Sd /\ x IN D.carrier s /\
                           ag1112_tag Sd D.carrier x = (s,x)) /\
    (!s x. s IN Sd /\ x IN D.carrier s ==> x IN G.VD)
Proof
  rpt gen_tac >> simp[fagt_8_4_def] >> strip_tac >>
  drule (cj 2 fagt_11_12_aux_tag_bij) >> strip_tac >>
  simp[PULL_EXISTS] >> metis_tac[]
QED

(* aux for 11.12: the functor sends objects to objects *)
Theorem fagt_11_12_aux_14:
  !(SIG : ('o,'s) alg_sig) Sd (P : ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg).
    P IN (AGraphs SIG Sd).obj ==> ag1112_to Sd P IN (ag1112_C SIG Sd).obj
Proof
  rpt gen_tac >> simp[fagt_8_6_def] >> strip_tac >>
  drule fagt_11_12_aux_13 >> strip_tac >>
  simp[ag1112_to_def, fagt_11_12_aux_9, ag1112_rep_def] >>
  fs[fagt_8_4_def, fagt_8_1_def] >> rw[] >> metis_tac[]
QED

(* aux for 11.12: the functor sends morphisms to morphisms *)
Theorem fagt_11_12_aux_15:
  !(SIG : ('o,'s) alg_sig) Sd (P : ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg) Q f.
    f IN (AGraphs SIG Sd).hom P Q ==>
    ag1112_tom Sd P f IN (ag1112_C SIG Sd).hom (ag1112_to Sd P) (ag1112_to Sd Q)
Proof
  rpt gen_tac >> strip_tac >>
  `P IN (AGraphs SIG Sd).obj /\ Q IN (AGraphs SIG Sd).obj` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  imp_res_tac fagt_11_12_aux_14 >>
  PairCases_on `P` >> PairCases_on `Q` >> PairCases_on `f` >>
  `is_attr_graph SIG Sd P0 P1 /\ is_attr_graph SIG Sd Q0 Q1` by fs[fagt_8_6_def] >>
  `is_egmor P0 Q0 f0 /\ is_hom SIG P1 Q1 f1 /\
   (!s x. s IN Sd /\ x IN P1.carrier s ==> f0.fVD x = f1 s x)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `!s x. x IN P1.carrier s ==> f1 s x IN Q1.carrier s` by fs[fagt_B_8_def] >>
  qspecl_then [`SIG`,`Sd`,`P0`,`P1`] mp_tac fagt_11_12_aux_13 >>
  qspecl_then [`SIG`,`Sd`,`Q0`,`Q1`] mp_tac fagt_11_12_aux_13 >>
  simp[] >> rpt strip_tac >>
  rpt (qpat_x_assum `ag1112_to _ _ IN _` mp_tac) >>
  simp[ag1112_to_def, ag1112_tom_def] >> rpt strip_tac >>
  simp[fagt_11_12_aux_10] >>
  `wf_egraph P0 /\ wf_egraph Q0` by fs[fagt_8_4_def] >>
  rpt (qpat_x_assum `_ IN (ag1112_C _ _).obj` kall_tac) >>
  fs[fagt_8_1_egmor_def, fagt_8_1_def] >>
  simp[FORALL_PROD] >> rpt conj_tac >> rpt strip_tac >>
  TRY (rw[] >> gvs[] >> NO_TAC)
  >- (qpat_x_assum `e IN P0.ENA` assume_tac >>
      `?s. s IN Sd /\ P0.targetNA e IN P1.carrier s /\
           ag1112_tag Sd P1.carrier (P0.targetNA e) = (s,P0.targetNA e)` by
        metis_tac[] >>
      `Q0.targetNA (f0.fENA e) = f1 s (P0.targetNA e)` by metis_tac[] >>
      `f1 s (P0.targetNA e) IN Q1.carrier s` by metis_tac[] >>
      `ag1112_tag Sd Q1.carrier (f1 s (P0.targetNA e)) = (s,f1 s (P0.targetNA e))` by
        metis_tac[] >>
      ASM_REWRITE_TAC [] >> simp[])
  >> qpat_x_assum `e IN P0.EEA` assume_tac >>
  `?s. s IN Sd /\ P0.targetEA e IN P1.carrier s /\
       ag1112_tag Sd P1.carrier (P0.targetEA e) = (s,P0.targetEA e)` by
    metis_tac[] >>
  `Q0.targetEA (f0.fEEA e) = f1 s (P0.targetEA e)` by metis_tac[] >>
  `f1 s (P0.targetEA e) IN Q1.carrier s` by metis_tac[] >>
  `ag1112_tag Sd Q1.carrier (f1 s (P0.targetEA e)) = (s,f1 s (P0.targetEA e))` by
    metis_tac[] >>
  ASM_REWRITE_TAC [] >> simp[]
QED

(* aux for 11.12: tagging for an object of the subcategory of ComCat_Id *)
Theorem fagt_11_12_aux_16:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
     (D : ('a,'o,'s) alg) op.
    (G,D,op) IN (ag1112_C SIG Sd).obj ==>
    (!s x. s IN Sd /\ x IN D.carrier s ==> ag1112_tag Sd D.carrier x = (s,x)) /\
    (!p. p IN G.VD <=> FST p IN Sd /\ SND p IN D.carrier (FST p)) /\
    (!p. p IN G.VD ==> ag1112_tag Sd D.carrier (SND p) = p)
Proof
  rpt gen_tac >> simp[fagt_11_12_aux_9] >> strip_tac >>
  drule (cj 2 fagt_11_12_aux_tag_bij) >> strip_tac >>
  simp[FORALL_PROD]
QED

(* aux for 11.12: the inverse functor sends objects to objects *)
Theorem fagt_11_12_aux_17:
  !(SIG : ('o,'s) alg_sig) Sd
     (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
          (num -> 's # 'a -> 's # 'a)).
    Sd SUBSET SIG.sorts /\ X IN (ag1112_C SIG Sd).obj ==>
    ag1112_from Sd X IN (AGraphs SIG Sd).obj
Proof
  rpt gen_tac >> PairCases_on `X` >> strip_tac >>
  drule fagt_11_12_aux_16 >> strip_tac >>
  fs[fagt_11_12_aux_9] >>
  simp[ag1112_from_def, fagt_8_6_def, fagt_8_4_def] >>
  qpat_x_assum `X0.VD = _` kall_tac >>
  fs[fagt_8_1_def] >> rpt strip_tac >> simp[PULL_EXISTS] >>
  metis_tac[]
QED

(* aux for 11.12: the inverse functor sends morphisms to morphisms *)
Theorem fagt_11_12_aux_18:
  !(SIG : ('o,'s) alg_sig) Sd
     (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
          (num -> 's # 'a -> 's # 'a)) Y f.
    Sd SUBSET SIG.sorts /\
    X IN (ag1112_C SIG Sd).obj /\ Y IN (ag1112_C SIG Sd).obj /\
    f IN (ag1112_C SIG Sd).hom X Y ==>
    ag1112_fromm Sd X f IN (AGraphs SIG Sd).hom (ag1112_from Sd X) (ag1112_from Sd Y)
Proof
  rpt gen_tac >> strip_tac >>
  imp_res_tac fagt_11_12_aux_17 >>
  PairCases_on `X` >> PairCases_on `Y` >> PairCases_on `f` >>
  qpat_x_assum `_ IN (ag1112_C _ _).hom _ _` mp_tac >>
  simp[fagt_11_12_aux_10] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`X0`,`X1`,`X2`] mp_tac fagt_11_12_aux_16 >>
  qspecl_then [`SIG`,`Sd`,`Y0`,`Y1`,`Y2`] mp_tac fagt_11_12_aux_16 >>
  simp[] >> rpt strip_tac >>
  `!s x. x IN X1.carrier s ==> f1 s x IN Y1.carrier s` by fs[fagt_B_8_def] >>
  `wf_egraph X0` by fs[fagt_11_12_aux_9] >>
  fs[fagt_8_6_def] >> simp[fagt_8_4_mor_def] >>
  rpt (qpat_x_assum `is_attr_graph _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `_ IN (ag1112_C _ _).obj` kall_tac) >>
  simp[ag1112_from_def, ag1112_fromm_def] >>
  reverse conj_tac
  >- (rpt strip_tac >> rw[] >> metis_tac[FST]) >>
  fs[fagt_8_1_egmor_def, fagt_8_1_def] >>
  simp[PULL_EXISTS] >> rpt conj_tac >> rpt strip_tac
  >- (rw[] >> metis_tac[FST])
  >- (rw[] >> metis_tac[])
  >- (`?p. X0.targetNA e = p` by simp[] >>
      `FST p IN Sd /\ SND p IN X1.carrier (FST p)` by metis_tac[] >>
      `ag1112_tag Sd X1.carrier (SND p) = p` by metis_tac[] >>
      `f0.fVD (FST p, SND p) = (FST p, f1 (FST p) (SND p))` by metis_tac[] >>
      `Y0.targetNA (f0.fENA e) = f0.fVD p` by metis_tac[] >>
      `SND (Y0.targetNA (f0.fENA e)) = f1 (FST p) (SND p)` by
        metis_tac[PAIR, SND] >>
      ASM_REWRITE_TAC [] >> rw[] >> metis_tac[])
  >> `?p. X0.targetEA e = p` by simp[] >>
      `FST p IN Sd /\ SND p IN X1.carrier (FST p)` by metis_tac[] >>
      `ag1112_tag Sd X1.carrier (SND p) = p` by metis_tac[] >>
      `f0.fVD (FST p, SND p) = (FST p, f1 (FST p) (SND p))` by metis_tac[] >>
      `Y0.targetEA (f0.fEEA e) = f0.fVD p` by metis_tac[] >>
      `SND (Y0.targetEA (f0.fEEA e)) = f1 (FST p) (SND p)` by
        metis_tac[PAIR, SND] >>
      ASM_REWRITE_TAC [] >> rw[] >> metis_tac[]
QED
