Theory agraph9_21c1

Ancestors agraph9_21c4 agraph9_21c3 agraph9_21c2 agraph8_8 agraph8_7 agraph8_6 catA_1 pred_set

(* Claim 9.21-c1 p196 l1 | deps: Def 5.26, Rem 9.21, Def 8.7, Def 8.8, Def A.15, Constr 9.21-c2, Claim 9.21-c3, Claim 9.21-c4 | proof: own *)
Theorem fagt_9_21_c1:
  (!SIG Sd zc TG A tA C tC f.
     INJ zc SIG.sorts UNIV /\
     ((A, tA), (f, (C, tC))) IN (AGraphs_ATG SIG Sd zc TG).hom (A, tA) (C, tC) ==>
     ?KT e m.
       KT IN (AGraphs_ATG SIG Sd zc TG).obj /\
       e IN (AGraphs_ATG SIG Sd zc TG).hom (A, tA) KT /\
       m IN (AGraphs_ATG SIG Sd zc TG).hom KT (C, tC) /\
       e IN agE0 SIG Sd zc TG /\ m IN agM0 SIG Sd zc TG /\
       (AGraphs_ATG SIG Sd zc TG).comp (A, tA) KT (C, tC) m e =
         ((A, tA), (f, (C, tC))) /\
       !K' e' m'.
         e' IN agE0 SIG Sd zc TG /\ m' IN agM0 SIG Sd zc TG /\
         e' IN (AGraphs_ATG SIG Sd zc TG).hom (A, tA) K' /\
         m' IN (AGraphs_ATG SIG Sd zc TG).hom K' (C, tC) /\
         (AGraphs_ATG SIG Sd zc TG).comp (A, tA) K' (C, tC) m' e' =
           ((A, tA), (f, (C, tC))) ==>
         ?!i. iso (AGraphs_ATG SIG Sd zc TG) KT K' i /\
              (AGraphs_ATG SIG Sd zc TG).comp (A, tA) KT K' i e = e' /\
              (AGraphs_ATG SIG Sd zc TG).comp KT K' (C, tC) m' i = m) /\
  (!SIG Sd zc TG P Q M.
     M IN agE0 SIG Sd zc TG /\ M IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
     epi (AGraphs_ATG SIG Sd zc TG) P Q M) /\
  (!SIG Sd zc TG P Q M.
     M IN agM0 SIG Sd zc TG /\ M IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
     mono (AGraphs_ATG SIG Sd zc TG) P Q M)
Proof
  rpt conj_tac
  >- (rpt strip_tac >>
      `?KT e m. img_fact SIG Sd zc TG A tA C tC f = (KT, e, m)` by
        metis_tac[pairTheory.PAIR] >>
      qexistsl_tac [`KT`, `e`, `m`] >>
      drule_all fagt_9_21_c2 >> strip_tac >>
      drule_all fagt_9_21_c3 >> strip_tac >> simp[] >>
      rpt strip_tac >> irule fagt_9_21_c4 >> metis_tac[])
  >- metis_tac[fagt_9_21_c3_aux_sepi]
  >> metis_tac[fagt_9_21_c3_aux_smono]
QED
