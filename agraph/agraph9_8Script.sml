Theory agraph9_8

Ancestors agraph8_1 agraph8_4 agraph8_6 agraph8_8 agraph9_1

(* aux for 9.8 *)
Definition gp_vg_def:
  gp_vg L K l = IMAGE (FST l).fVG (FST K).VG
End

(* aux for 9.8 *)
Definition gp_eg_def:
  gp_eg L K l = IMAGE (FST l).fEG (FST K).EG
End

(* aux for 9.8 *)
Definition gp_ena_def:
  gp_ena L K l = IMAGE (FST l).fENA (FST K).ENA
End

(* aux for 9.8 *)
Definition gp_eea_def:
  gp_eea L K l = IMAGE (FST l).fEEA (FST K).EEA
End

(* aux for 9.8 *)
Definition ip_vg_def:
  ip_vg L m =
    {a | a IN (FST L).VG /\
         (?a'. a' IN (FST L).VG /\ a <> a' /\
                (FST m).fVG a = (FST m).fVG a')}
End

(* aux for 9.8 *)
Definition ip_eg_def:
  ip_eg L m =
    {a | a IN (FST L).EG /\
         (?a'. a' IN (FST L).EG /\ a <> a' /\
                (FST m).fEG a = (FST m).fEG a')}
End

(* aux for 9.8 *)
Definition ip_ena_def:
  ip_ena L m =
    {a | a IN (FST L).ENA /\
         (?a'. a' IN (FST L).ENA /\ a <> a' /\
                (FST m).fENA a = (FST m).fENA a')}
End

(* aux for 9.8 *)
Definition ip_eea_def:
  ip_eea L m =
    {a | a IN (FST L).EEA /\
         (?a'. a' IN (FST L).EEA /\ a <> a' /\
                (FST m).fEEA a = (FST m).fEEA a')}
End

(* aux for 9.8 *)
Definition dp_vg_def:
  dp_vg L G m =
    {a | a IN (FST L).VG /\
       ((?e. e IN (FST G).ENA /\
             e NOTIN IMAGE (FST m).fENA (FST L).ENA /\
             (FST m).fVG a = (FST G).sourceNA e) \/
        (?e. e IN (FST G).EG /\
             e NOTIN IMAGE (FST m).fEG (FST L).EG /\
             ((FST m).fVG a = (FST G).sourceG e \/
              (FST m).fVG a = (FST G).targetG e)))}
End

(* aux for 9.8 *)
Definition dp_eg_def:
  dp_eg L G m =
    {a | a IN (FST L).EG /\
       (?e. e IN (FST G).EEA /\
             e NOTIN IMAGE (FST m).fEEA (FST L).EEA /\
             (FST m).fEG a = (FST G).sourceEA e)}
End

(* Def 9.8 p188 l28 | deps: Def 8.1, Def 8.4, Def 8.7, Def 9.1, Def 3.9 | proof: book *)
Definition fagt_9_8_def:
  gluing_condition_AGraphs SIG Sd L K R G l r m <=>
    L IN (AGraphs SIG Sd).obj /\ K IN (AGraphs SIG Sd).obj /\
    R IN (AGraphs SIG Sd).obj /\ G IN (AGraphs SIG Sd).obj /\
    l IN (AGraphs SIG Sd).hom K L /\ r IN (AGraphs SIG Sd).hom K R /\
    m IN (AGraphs SIG Sd).hom L G /\
    (!a. a IN ip_vg L m UNION dp_vg L G m ==> a IN gp_vg L K l) /\
    (!a. a IN ip_eg L m UNION dp_eg L G m ==> a IN gp_eg L K l) /\
    (!a. a IN ip_ena L m ==> a IN gp_ena L K l) /\
    (!a. a IN ip_eea L m ==> a IN gp_eea L K l)
End

(* aux for 9.8 *)
Definition fagt_9_8_atg_def:
  gluing_condition_AGraphs_ATG SIG Sd zc TG Lt Kt Rt Gt lt rt mt <=>
    gluing_condition_AGraphs SIG Sd
      (FST Lt) (FST Kt) (FST Rt) (FST Gt)
      (FST (SND lt)) (FST (SND rt)) (FST (SND mt))
End
