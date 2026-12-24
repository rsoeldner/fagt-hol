Theory agraph9_22u3

Ancestors agraph9_22u1 agraph9_21c3 hlr5_26u1 agraph8_8 catA_1 pred_set

(* aux for 9.22-u3: the pair class E'_3, pairs jointly surjective on graph nodes and graph edges *)
Definition agE3p_def:
  agE3p SIG Sd zc TG =
    {(e1,e2) |
       e1 IN (AGraphs_ATG SIG Sd zc TG).hom (FST e1) (SND (SND e1)) /\
       e2 IN (AGraphs_ATG SIG Sd zc TG).hom (FST e2) (SND (SND e2)) /\
       SND (SND e1) = SND (SND e2) /\
       (!v. v IN (FST (FST (SND (SND e1)))).VG ==>
            (?a. a IN (FST (FST (FST e1))).VG /\ (FST (FST (SND e1))).fVG a = v) \/
            (?a. a IN (FST (FST (FST e2))).VG /\ (FST (FST (SND e2))).fVG a = v)) /\
       (!x. x IN (FST (FST (SND (SND e1)))).EG ==>
            (?a. a IN (FST (FST (FST e1))).EG /\ (FST (FST (SND e1))).fEG a = x) \/
            (?a. a IN (FST (FST (FST e2))).EG /\ (FST (FST (SND e2))).fEG a = x))}
End

(* aux for 9.22-u3: the class M'_3, morphisms injective on graph nodes and graph edges *)
Definition agM3p_def:
  agM3p SIG Sd zc TG =
    {M | M IN (AGraphs_ATG SIG Sd zc TG).hom (FST M) (SND (SND M)) /\
         INJ (FST (FST (SND M))).fVG (FST (FST (FST M))).VG (FST (FST (SND (SND M)))).VG /\
         INJ (FST (FST (SND M))).fEG (FST (FST (FST M))).EG (FST (FST (SND (SND M)))).EG}
End

(* Constr 9.22-u3 p198 l27 | deps: Constr 9.22-u1, Def 9.20, Def 8.1, Def B.15 | proof: book *)
Definition fagt_9_22_u3_def:
  fagt_9_22_u3 SIG Sd zc TG A1 A2 Cc f1 f2 K e1 e2 m <=>
    ?S i1 i2 f e.
      is_coproduct (AGraphs_ATG SIG Sd zc TG) (A1,A2,S) (i1,i2) /\
      Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\ K IN (AGraphs_ATG SIG Sd zc TG).obj /\
      f1 IN (AGraphs_ATG SIG Sd zc TG).hom A1 Cc /\
      f2 IN (AGraphs_ATG SIG Sd zc TG).hom A2 Cc /\
      f IN (AGraphs_ATG SIG Sd zc TG).hom S Cc /\
      (AGraphs_ATG SIG Sd zc TG).comp A1 S Cc f i1 = f1 /\
      (AGraphs_ATG SIG Sd zc TG).comp A2 S Cc f i2 = f2 /\
      e IN (AGraphs_ATG SIG Sd zc TG).hom S K /\
      m IN (AGraphs_ATG SIG Sd zc TG).hom K Cc /\
      (AGraphs_ATG SIG Sd zc TG).comp S K Cc m e = f /\
      e1 = (AGraphs_ATG SIG Sd zc TG).comp A1 S K e i1 /\
      e2 = (AGraphs_ATG SIG Sd zc TG).comp A2 S K e i2 /\
      (e1,e2) IN agE3p SIG Sd zc TG /\ m IN agM3p SIG Sd zc TG /\
      BIJ (FST (FST (SND e))).fENA (FST (FST S)).ENA (FST (FST K)).ENA /\
      BIJ (FST (FST (SND e))).fEEA (FST (FST S)).EEA (FST (FST K)).EEA /\
      BIJ (FST (FST (SND e))).fVD (FST (FST S)).VD (FST (FST K)).VD /\
      (!s. BIJ (SND (FST (SND e)) s) ((SND (FST S)).carrier s) ((SND (FST K)).carrier s))
End
