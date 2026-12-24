Theory agraph12_8

Ancestors agraph12_7u2 agraph12_5 agraph12_4 agraph12_1 hlr7_11 hlr7_6 hlr7_2 catA_1 relation pred_set

(* aux for 12.8: s : R -> S and p : P -> S in AGraphs_ATG jointly surjective on graph nodes and all kinds of edges *)
Definition agraph_jsurj_def:
  agraph_jsurj R P S s p <=>
    (!x. x IN (FST (FST S)).VG ==>
       (?a. a IN (FST (FST R)).VG /\ (FST (FST (SND s))).fVG a = x) \/
       (?a. a IN (FST (FST P)).VG /\ (FST (FST (SND p))).fVG a = x)) /\
    (!x. x IN (FST (FST S)).EG ==>
       (?a. a IN (FST (FST R)).EG /\ (FST (FST (SND s))).fEG a = x) \/
       (?a. a IN (FST (FST P)).EG /\ (FST (FST (SND p))).fEG a = x)) /\
    (!x. x IN (FST (FST S)).ENA ==>
       (?a. a IN (FST (FST R)).ENA /\ (FST (FST (SND s))).fENA a = x) \/
       (?a. a IN (FST (FST P)).ENA /\ (FST (FST (SND p))).fENA a = x)) /\
    (!x. x IN (FST (FST S)).EEA ==>
       (?a. a IN (FST (FST R)).EEA /\ (FST (FST (SND s))).fEEA a = x) \/
       (?a. a IN (FST (FST P)).EEA /\ (FST (FST (SND p))).fEEA a = x))
End

(* aux for 12.8: the gluings <S, s, p> of R and P, s arbitrary, p in M', (s, p) jointly surjective *)
Definition agraph_gluings_def:
  agraph_gluings DSIG Sd zc TG Mp R P =
    {g | ?S s p. g = (S,s,p) /\
         R IN (AGraphs_ATG DSIG Sd zc TG).obj /\ P IN (AGraphs_ATG DSIG Sd zc TG).obj /\
         S IN (AGraphs_ATG DSIG Sd zc TG).obj /\
         s IN (AGraphs_ATG DSIG Sd zc TG).hom R S /\
         p IN (AGraphs_ATG DSIG Sd zc TG).hom P S /\ p IN Mp /\
         agraph_jsurj R P S s p}
End

(* aux for 12.8 *)
Definition agraph_acc_rel_def:
  agraph_acc_rel = inv_image con_sub (\(DSIG,Sd,zc,TG,Mp,R,c). c)
End

(* aux for 12.8 *)
Theorem agraph_acc_rel_wf:
  WF agraph_acc_rel
Proof
  rw[agraph_acc_rel_def] >> irule relationTheory.WF_inv_image >> rw[con_sub_wf]
QED

(* Def 12.8 p243 l29 | deps: Assum 12.7-u2, Def 12.1, Def 12.4, Def 12.5, Def 7.11 | proof: book *)
Definition fagt_12_8_def:
  (agraph_acc DSIG Sd zc TG Mp R con_true = acon_true) /\
  (agraph_acc DSIG Sd zc TG Mp R (con_atom P Cc a) =
     acon_conj (IMAGE INR (agraph_gluings DSIG Sd zc TG Mp R P))
       (\idx. case idx of
          INL i => ARB
        | INR g =>
            if g IN agraph_gluings DSIG Sd zc TG Mp R P then
              acon_atom
                (IMAGE INR
                  (acc_quotients (AGraphs_ATG DSIG Sd zc TG) Mp (FST g) Cc
                    (acc_po_T (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))
                    (acc_po_t (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))
                    (acc_po_q (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))))
                (FST g) (FST (SND g))
                (\j. case j of
                   INL i => ARB
                 | INR h =>
                     if h IN acc_quotients (AGraphs_ATG DSIG Sd zc TG) Mp (FST g) Cc
                         (acc_po_T (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))
                         (acc_po_t (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))
                         (acc_po_q (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))
                     then FST h else ARB)
                (\j. case j of
                   INL i => ARB
                 | INR h =>
                     if h IN acc_quotients (AGraphs_ATG DSIG Sd zc TG) Mp (FST g) Cc
                         (acc_po_T (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))
                         (acc_po_t (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))
                         (acc_po_q (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))
                     then
                       (AGraphs_ATG DSIG Sd zc TG).comp (FST g)
                         (acc_po_T (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))
                         (FST h) (FST (SND h))
                         (acc_po_t (AGraphs_ATG DSIG Sd zc TG) P Cc a (FST g) (SND (SND g)))
                     else ARB)
            else ARB)) /\
  (agraph_acc DSIG Sd zc TG Mp R (con_neg c) =
     acon_neg (agraph_acc DSIG Sd zc TG Mp R c)) /\
  (agraph_acc DSIG Sd zc TG Mp R (con_conj k) =
     acon_conj (IMAGE INL UNIV)
       (\idx. case idx of
          INL i => agraph_acc DSIG Sd zc TG Mp R (k i)
        | INR g => ARB)) /\
  (agraph_acc DSIG Sd zc TG Mp R (con_disj k) =
     acon_disj (IMAGE INL UNIV)
       (\idx. case idx of
          INL i => agraph_acc DSIG Sd zc TG Mp R (k i)
        | INR g => ARB))
Termination
  WF_REL_TAC `agraph_acc_rel` >>
  rw[agraph_acc_rel_wf, agraph_acc_rel_def, relationTheory.inv_image_thm,
     con_sub_def] >> metis_tac[]
End
