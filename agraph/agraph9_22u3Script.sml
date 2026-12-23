Theory agraph9_22u3

Ancestors agraph9_22u1 agraph9_21c3 agraph9_21u1 agraph9_20 hlr5_26u1

(* aux for 9.22-u3: the class E'_3, surjective on graph nodes and graph edges only *)
Definition agE3_def:
  agE3 SIG Sd TG =
    {M | M IN (AGraphs_ATG SIG Sd TG).hom (FST M) (SND (SND M)) /\
         SURJ (FST (FST (SND M))).fVG (FST (FST (FST M))).VG (FST (FST (SND (SND M)))).VG /\
         SURJ (FST (FST (SND M))).fEG (FST (FST (FST M))).EG (FST (FST (SND (SND M)))).EG}
End

(* aux for 9.22-u3: the class M'_3, injective on graph nodes and graph edges only *)
Definition agM3_def:
  agM3 SIG Sd TG =
    {M | M IN (AGraphs_ATG SIG Sd TG).hom (FST M) (SND (SND M)) /\
         INJ (FST (FST (SND M))).fVG (FST (FST (FST M))).VG (FST (FST (SND (SND M)))).VG /\
         INJ (FST (FST (SND M))).fEG (FST (FST (FST M))).EG (FST (FST (SND (SND M)))).EG}
End

(* Constr 9.22-u3 p198 l27 | deps: Constr 9.22-u1, Def 5.26-u1, Def 9.20, Def 8.1, Def B.15 | proof: own *)
Definition fagt_9_22_u3_def:
  fagt_9_22_u3 SIG Sd TG A1 A2 Cc f1 f2 K e1 e2 m <=>
    is_coprod_pair_fact (AGraphs_ATG SIG Sd TG) (agE3 SIG Sd TG) (agM3 SIG Sd TG)
      A1 A2 Cc f1 f2 K e1 e2 m /\
    (FST (FST K)).VG = IMAGE (FST (FST (SND e1))).fVG (FST (FST A1)).VG UNION
                       IMAGE (FST (FST (SND e2))).fVG (FST (FST A2)).VG /\
    (FST (FST K)).EG = IMAGE (FST (FST (SND e1))).fEG (FST (FST A1)).EG UNION
                       IMAGE (FST (FST (SND e2))).fEG (FST (FST A2)).EG
End
