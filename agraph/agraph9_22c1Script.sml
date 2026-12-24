Theory agraph9_22c1

Ancestors agraph9_21c1 agraph9_22u1 agraph9_17u1 algB_16 algB_1 pred_set

(* aux for 9.22-c1: terms are equivalent when the data part h of a morphism evaluates them equally *)
Definition c922_equiv_def:
  c922_equiv h s t1 t2 <=> h s t1 = h s t2
End

(* aux for 9.22-c1: the relation is an equivalence on each sort *)
Theorem c922_equiv_equiv:
  !h s. (!t. c922_equiv h s t t) /\
        (!t1 t2. c922_equiv h s t1 t2 ==> c922_equiv h s t2 t1) /\
        (!t1 t2 t3. c922_equiv h s t1 t2 /\ c922_equiv h s t2 t3 ==> c922_equiv h s t1 t3)
Proof
  rw[c922_equiv_def]
QED

(* aux for 9.22-c1: a morphism factors as m o e with e epi and m mono (via 9.21-c1) *)
Theorem fagt_9_22_c1_aux_fact:
  !SIG Sd TG A tA C tC f.
    ((A, tA), (f, (C, tC))) IN (AGraphs_ATG SIG Sd TG).hom (A, tA) (C, tC) ==>
    ?KT e m.
      KT IN (AGraphs_ATG SIG Sd TG).obj /\
      e IN (AGraphs_ATG SIG Sd TG).hom (A, tA) KT /\
      m IN (AGraphs_ATG SIG Sd TG).hom KT (C, tC) /\
      epi (AGraphs_ATG SIG Sd TG) (A, tA) KT e /\
      mono (AGraphs_ATG SIG Sd TG) KT (C, tC) m /\
      (AGraphs_ATG SIG Sd TG).comp (A, tA) KT (C, tC) m e =
        ((A, tA), (f, (C, tC)))
Proof
  rpt strip_tac >>
  drule (CONJUNCT1 fagt_9_21_c1) >> strip_tac >>
  qexistsl_tac [`KT`, `e`, `m`] >> simp[] >>
  metis_tac[fagt_9_21_c1]
QED
