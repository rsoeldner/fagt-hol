Theory agraph10_5u1

Ancestors agraph10_5 agraph9_8 agraph8_8 agraph8_6 agraph8_4 agraph8_1 pred_set

(* aux for 10.5-u1: the starred node set V_G^* (corrected components, see issue) *)
Definition bc_vstar_def:
  bc_vstar G H f =
    {a | a IN (FST G).VG /\
         ((?a'. a' IN (FST H).EG /\ a' NOTIN IMAGE (FST f).fEG (FST G).EG /\
                ((FST f).fVG a = (FST H).sourceG a' \/
                 (FST f).fVG a = (FST H).targetG a')) \/
          (?a'. a' IN (FST H).ENA /\ a' NOTIN IMAGE (FST f).fENA (FST G).ENA /\
                (FST f).fVG a = (FST H).sourceNA a') \/
          (?a'. a' IN (FST G).VG /\ a <> a' /\ (FST f).fVG a = (FST f).fVG a'))}
End

(* aux for 10.5-u1: the starred graph-edge set E_G^* *)
Definition bc_estar_def:
  bc_estar G H f =
    {a | a IN (FST G).EG /\
         ((?a'. a' IN (FST H).EEA /\ a' NOTIN IMAGE (FST f).fEEA (FST G).EEA /\
                (FST f).fEG a = (FST H).sourceEA a') \/
          (?a'. a' IN (FST G).EG /\ a <> a' /\ (FST f).fEG a = (FST f).fEG a'))}
End

(* aux for 10.5-u1: the starred NA-edge set E_NA^* *)
Definition bc_nstar_def:
  bc_nstar G f =
    {a | a IN (FST G).ENA /\
         (?a'. a' IN (FST G).ENA /\ a <> a' /\ (FST f).fENA a = (FST f).fENA a')}
End

(* aux for 10.5-u1: the starred EA-edge set E_EA^* *)
Definition bc_astar_def:
  bc_astar G f =
    {a | a IN (FST G).EEA /\
         (?a'. a' IN (FST G).EEA /\ a <> a' /\ (FST f).fEEA a = (FST f).fEEA a')}
End

(* aux for 10.5-u1: B' is an attributed subgraph of G with full data part containing the starred sets *)
Definition bc_cand_def:
  bc_cand G H f (B' : ('vg,'eg,'vd,'ena,'eea) egraph) <=>
    B'.VG SUBSET (FST G).VG /\ B'.EG SUBSET (FST G).EG /\
    B'.ENA SUBSET (FST G).ENA /\ B'.EEA SUBSET (FST G).EEA /\
    B'.VD = (FST G).VD /\
    (!e. e IN B'.EG ==> B'.sourceG e = (FST G).sourceG e /\
                        B'.targetG e = (FST G).targetG e /\
                        (FST G).sourceG e IN B'.VG /\ (FST G).targetG e IN B'.VG) /\
    (!e. e IN B'.ENA ==> B'.sourceNA e = (FST G).sourceNA e /\
                         B'.targetNA e = (FST G).targetNA e /\
                         (FST G).sourceNA e IN B'.VG) /\
    (!e. e IN B'.EEA ==> B'.sourceEA e = (FST G).sourceEA e /\
                         B'.targetEA e = (FST G).targetEA e /\
                         (FST G).sourceEA e IN B'.EG) /\
    bc_vstar G H f SUBSET B'.VG /\ bc_estar G H f SUBSET B'.EG /\
    bc_nstar G f SUBSET B'.ENA /\ bc_astar G f SUBSET B'.EEA
End

(* Constr 10.5-u1 p211 l11 | deps: Def 10.5, Def 8.1, Def 8.4, Def 8.6, Def 8.10, Def 9.8, Fact 10.7, Lem 11.17 | proof: book *)
Definition fagt_10_5_u1_B_def:
  bc_boundary G H f =
    (<| VG := {x | x IN (FST G).VG /\ !B'. bc_cand G H f B' ==> x IN B'.VG};
        EG := {x | x IN (FST G).EG /\ !B'. bc_cand G H f B' ==> x IN B'.EG};
        VD := (FST G).VD;
        ENA := {x | x IN (FST G).ENA /\ !B'. bc_cand G H f B' ==> x IN B'.ENA};
        EEA := {x | x IN (FST G).EEA /\ !B'. bc_cand G H f B' ==> x IN B'.EEA};
        sourceG := (FST G).sourceG; targetG := (FST G).targetG;
        sourceNA := (FST G).sourceNA; targetNA := (FST G).targetNA;
        sourceEA := (FST G).sourceEA; targetEA := (FST G).targetEA |>,
     SND G)
End

(* Constr 10.5-u1 p211 l28 | deps: Constr 10.5-u1, Def 8.1, Def 8.4 | proof: book *)
Definition fagt_10_5_u1_C_def:
  bc_context G H f =
    (<| VG := ((FST H).VG DIFF IMAGE (FST f).fVG (FST G).VG) UNION
              IMAGE (FST f).fVG (FST (bc_boundary G H f)).VG;
        EG := ((FST H).EG DIFF IMAGE (FST f).fEG (FST G).EG) UNION
              IMAGE (FST f).fEG (FST (bc_boundary G H f)).EG;
        VD := (FST H).VD;
        ENA := ((FST H).ENA DIFF IMAGE (FST f).fENA (FST G).ENA) UNION
               IMAGE (FST f).fENA (FST (bc_boundary G H f)).ENA;
        EEA := ((FST H).EEA DIFF IMAGE (FST f).fEEA (FST G).EEA) UNION
               IMAGE (FST f).fEEA (FST (bc_boundary G H f)).EEA;
        sourceG := (FST H).sourceG; targetG := (FST H).targetG;
        sourceNA := (FST H).sourceNA; targetNA := (FST H).targetNA;
        sourceEA := (FST H).sourceEA; targetEA := (FST H).targetEA |>,
     SND H)
End

(* Constr 10.5-u1 p212 l5 | deps: Constr 10.5-u1, Def 8.6 | proof: book *)
Definition fagt_10_5_u1_def:
  fagt_10_5_u1 G H f b g c <=>
    (* b, c are inclusions that are the identity on data *)
    (!x. x IN (FST (bc_boundary G H f)).VG ==> (FST b).fVG x = x) /\
    (!x. x IN (FST (bc_boundary G H f)).EG ==> (FST b).fEG x = x) /\
    (!x. x IN (FST (bc_boundary G H f)).ENA ==> (FST b).fENA x = x) /\
    (!x. x IN (FST (bc_boundary G H f)).EEA ==> (FST b).fEEA x = x) /\
    (!x. x IN (FST G).VD ==> (FST b).fVD x = x) /\
    (!s x. x IN (SND (bc_boundary G H f)).carrier s ==> SND b s x = x) /\
    (!x. x IN (FST (bc_context G H f)).VG ==> (FST c).fVG x = x) /\
    (!x. x IN (FST (bc_context G H f)).EG ==> (FST c).fEG x = x) /\
    (!x. x IN (FST (bc_context G H f)).ENA ==> (FST c).fENA x = x) /\
    (!x. x IN (FST (bc_context G H f)).EEA ==> (FST c).fEEA x = x) /\
    (!x. x IN (FST H).VD ==> (FST c).fVD x = x) /\
    (!s x. x IN (SND (bc_context G H f)).carrier s ==> SND c s x = x) /\
    (* g = f o b in every component *)
    (!x. x IN (FST (bc_boundary G H f)).VG ==> (FST g).fVG x = (FST f).fVG ((FST b).fVG x)) /\
    (!x. x IN (FST (bc_boundary G H f)).EG ==> (FST g).fEG x = (FST f).fEG ((FST b).fEG x)) /\
    (!x. x IN (FST (bc_boundary G H f)).ENA ==> (FST g).fENA x = (FST f).fENA ((FST b).fENA x)) /\
    (!x. x IN (FST (bc_boundary G H f)).EEA ==> (FST g).fEEA x = (FST f).fEEA ((FST b).fEEA x)) /\
    (!x. x IN (FST G).VD ==> (FST g).fVD x = (FST f).fVD ((FST b).fVD x)) /\
    (!s x. x IN (SND (bc_boundary G H f)).carrier s ==>
           SND g s x = SND f s (SND b s x))
End
