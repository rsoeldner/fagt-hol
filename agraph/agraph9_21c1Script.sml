Theory agraph9_21c1

Ancestors agraph9_21c4 agraph9_21c3 agraph9_21c2 agraph8_8 agraph8_7 agraph8_6 catA_1 pred_set

(* Claim 9.21-c1 p196 l1 | deps: Def 5.26, Rem 9.21, Def 8.7, Def 8.8, Def A.15, Constr 9.21-c2, Claim 9.21-c3, Claim 9.21-c4 | proof: own *)
Theorem fagt_9_21_c1:
  (!SIG Sd TG A tA C tC f.
     ((A, tA), (f, (C, tC))) IN (AGraphs_ATG SIG Sd TG).hom (A, tA) (C, tC) ==>
     ?KT e m.
       KT IN (AGraphs_ATG SIG Sd TG).obj /\
       e IN (AGraphs_ATG SIG Sd TG).hom (A, tA) KT /\
       m IN (AGraphs_ATG SIG Sd TG).hom KT (C, tC) /\
       e IN agE0 SIG Sd TG /\ m IN agM0 SIG Sd TG /\
       (AGraphs_ATG SIG Sd TG).comp (A, tA) KT (C, tC) m e =
         ((A, tA), (f, (C, tC))) /\
       !K' e' m'.
         e' IN agE0 SIG Sd TG /\ m' IN agM0 SIG Sd TG /\
         e' IN (AGraphs_ATG SIG Sd TG).hom (A, tA) K' /\
         m' IN (AGraphs_ATG SIG Sd TG).hom K' (C, tC) /\
         (AGraphs_ATG SIG Sd TG).comp (A, tA) K' (C, tC) m' e' =
           ((A, tA), (f, (C, tC))) ==>
         ?!i. iso (AGraphs_ATG SIG Sd TG) KT K' i /\
              (AGraphs_ATG SIG Sd TG).comp (A, tA) KT K' i e = e' /\
              (AGraphs_ATG SIG Sd TG).comp KT K' (C, tC) m' i = m) /\
  (!SIG Sd TG P Q M.
     M IN agE0 SIG Sd TG /\ M IN (AGraphs_ATG SIG Sd TG).hom P Q ==>
     epi (AGraphs_ATG SIG Sd TG) P Q M) /\
  (!SIG Sd TG P Q M.
     M IN agM0 SIG Sd TG /\ M IN (AGraphs_ATG SIG Sd TG).hom P Q ==>
     mono (AGraphs_ATG SIG Sd TG) P Q M)
Proof
  rpt conj_tac
  >- (rpt strip_tac >>
      `?KT e m. img_fact SIG Sd TG A tA C tC f = (KT, e, m)` by
        metis_tac[pairTheory.PAIR] >>
      qexistsl_tac [`KT`, `e`, `m`] >>
      drule_all fagt_9_21_c2 >> strip_tac >>
      drule_all fagt_9_21_c3 >> strip_tac >> simp[] >>
      rpt strip_tac >> irule fagt_9_21_c4 >> metis_tac[])
  >- metis_tac[fagt_9_21_c3_aux_sepi]
  >> metis_tac[fagt_9_21_c3_aux_smono]
QED
