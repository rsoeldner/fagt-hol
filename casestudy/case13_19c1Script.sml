Theory case13_19c1

Ancestors case13_20 case13_18 case13_17 case13_16 case13_14 case13_8 agraph9_8 agraph8_6 agraph8_1 catA_1 pred_set

(* Claim 13.19-c1 p275 l27 | deps: Def 13.18, Lem 13.20, Lem 13.13, Def 13.16, Def 13.17, Def 13.14, Rem 13.15, Fact 13.11, Def 13.8 | proof: book *)
Theorem fagt_13_19_c1:
  !SIG Sd zc TG Ig A Mp (L : ('eea,'eg,'ena,'vd,'vg) egraph) (DL : ('vd,'o,'s) alg)
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK
     (R : ('eea,'eg,'ena,'vd,'vg) egraph) DR lG lD rG rD tyL tyK tyR NAC
     (G : ('eea,'eg,'ena,'vd,'vg) egraph) DG tyG mG mD AD AH d l' r' m'.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    fagt_13_16 SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A G DG tyG /\
    fagt_13_18 SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD) tyL
      (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD) /\
    is_pushout (AGraphs SIG Sd) ((Kg,DK),(L,DL),AD,(G,DG)) ((lG,lD),d) (l',(mG,mD)) /\
    is_pushout (AGraphs SIG Sd) ((Kg,DK),(R,DR),AD,AH) ((rG,rD),d) (r',m') ==>
    ?tyH.
      (* type_H given by the formula of Def 13.18, concrete *)
      fagt_13_18_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
        tyL tyR (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD) AD AH d l' r' m'
        (egmor_comp (FST AD) tyG (FST l')) tyH /\
      is_concrete_clan_morphism SIG Sd zc TG Ig A (FST AH) (SND AH) tyH /\
      (* independent of the choice of x' *)
      (!x1 x2. x1 IN (FST AD).VG /\ x2 IN (FST AD).VG /\
               (FST r').fVG x1 = (FST r').fVG x2 ==>
               (egmor_comp (FST AD) tyG (FST l')).fVG x1 =
               (egmor_comp (FST AD) tyG (FST l')).fVG x2) /\
      (!x1 x2. x1 IN (FST AD).VD /\ x2 IN (FST AD).VD /\
               (FST r').fVD x1 = (FST r').fVD x2 ==>
               (egmor_comp (FST AD) tyG (FST l')).fVD x1 =
               (egmor_comp (FST AD) tyG (FST l')).fVD x2) /\
      (!x1 x2. x1 IN (FST AD).EG /\ x2 IN (FST AD).EG /\
               (FST r').fEG x1 = (FST r').fEG x2 ==>
               (egmor_comp (FST AD) tyG (FST l')).fEG x1 =
               (egmor_comp (FST AD) tyG (FST l')).fEG x2) /\
      (!x1 x2. x1 IN (FST AD).ENA /\ x2 IN (FST AD).ENA /\
               (FST r').fENA x1 = (FST r').fENA x2 ==>
               (egmor_comp (FST AD) tyG (FST l')).fENA x1 =
               (egmor_comp (FST AD) tyG (FST l')).fENA x2) /\
      (!x1 x2. x1 IN (FST AD).EEA /\ x2 IN (FST AD).EEA /\
               (FST r').fEEA x1 = (FST r').fEEA x2 ==>
               (egmor_comp (FST AD) tyG (FST l')).fEEA x1 =
               (egmor_comp (FST AD) tyG (FST l')).fEEA x2) /\
      (* independent of the choice of x'' *)
      (!x1 x2. x1 IN R.VG /\ x2 IN R.VG /\ (FST m').fVG x1 = (FST m').fVG x2 /\
               (FST m').fVG x1 NOTIN IMAGE (FST r').fVG (FST AD).VG ==>
               tyR.fVG x1 = tyR.fVG x2) /\
      (!x1 x2. x1 IN R.VD /\ x2 IN R.VD /\ (FST m').fVD x1 = (FST m').fVD x2 /\
               (FST m').fVD x1 NOTIN IMAGE (FST r').fVD (FST AD).VD ==>
               tyR.fVD x1 = tyR.fVD x2) /\
      (!x1 x2. x1 IN R.EG /\ x2 IN R.EG /\ (FST m').fEG x1 = (FST m').fEG x2 /\
               (FST m').fEG x1 NOTIN IMAGE (FST r').fEG (FST AD).EG ==>
               tyR.fEG x1 = tyR.fEG x2) /\
      (!x1 x2. x1 IN R.ENA /\ x2 IN R.ENA /\ (FST m').fENA x1 = (FST m').fENA x2 /\
               (FST m').fENA x1 NOTIN IMAGE (FST r').fENA (FST AD).ENA ==>
               tyR.fENA x1 = tyR.fENA x2) /\
      (!x1 x2. x1 IN R.EEA /\ x2 IN R.EEA /\ (FST m').fEEA x1 = (FST m').fEEA x2 /\
               (FST m').fEEA x1 NOTIN IMAGE (FST r').fEEA (FST AD).EEA ==>
               tyR.fEEA x1 = tyR.fEEA x2) /\
      egmor_comp (FST AD) tyH (FST r') = egmor_comp (FST AD) tyG (FST l') /\
      fagt_13_14 SIG Sd zc TG Ig A R DR (egmor_comp R tyH (FST m')) tyR /\
      fagt_13_14 SIG Sd zc TG Ig A L DL (egmor_comp L tyG mG) tyL /\
      fagt_13_14 SIG Sd zc TG Ig A Kg DK
        (egmor_comp Kg (egmor_comp (FST AD) tyG (FST l')) (FST d)) tyK
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`L`,`DL`,`Kg`,`DK`,`R`,`DR`,`lG`,`lD`,
               `rG`,`rD`,`tyL`,`tyK`,`tyR`,`NAC`,`G`,`DG`,`tyG`,`mG`,`mD`]
    mp_tac fagt_13_20 >>
  impl_tac >- simp[] >> strip_tac >>
  first_x_assum (qspecl_then [`AD`,`AH`,`d`,`l'`,`r'`,`m'`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qexists_tac `tyH` >>
  qpat_x_assum `fagt_13_18_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (fn th => assume_tac th >>
              strip_assume_tac (REWRITE_RULE [fagt_13_18_trans_def] th)) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (qpat_x_assum `_ = egmor_comp _ tyH _` (ACCEPT_TAC o GSYM)) >>
  rpt strip_tac
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[IN_IMAGE]
  >- metis_tac[IN_IMAGE]
  >- metis_tac[IN_IMAGE]
  >- metis_tac[IN_IMAGE]
  >- metis_tac[IN_IMAGE]
QED
