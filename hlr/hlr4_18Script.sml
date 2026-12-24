Theory hlr4_18

Ancestors hlr4_17u2 hlr4_17 hlr4_17b hlr4_17a hlr4_16 hlr4_15c3 hlr4_11c1 hlr4_4 graph3_20 agraph11_11 graph2_2 graph2_1 catA_4 catA_1 pred_set

(* aux for 4.18: injective graph morphisms, tagged with domain and codomain *)
Definition trg_M_def:
  trg_M = {h | ?A f B. h = (A,(f,B)) /\ wf_graph A /\ wf_graph B /\ gmor_inj A B f}
End

(* aux for 4.18: injective typed graph morphisms, tagged *)
Definition trgtg_M_def:
  trgtg_M TG =
    {h | ?A f B. h = (A,(f,B)) /\ A IN (GraphsTG TG).obj /\ B IN (GraphsTG TG).obj /\
                 is_typed_gmor TG (FST A) (SND A) (FST B) (SND B) f /\
                 gmor_inj (FST A) (FST B) f}
End

(* aux for 4.18: the arrows of S_3 *)
Theorem fagt_4_18_aux_S3hom:
  (!A. A IN S3.obj <=> A < 3) /\
  (!A B f. f IN S3.hom A B <=>
           A < 3 /\ B < 3 /\ (A = B \/ A = 1 /\ B <> 1) /\ f = (A,B)) /\
  (!A. S3.id A = (A,A)) /\ (!A B Cc g f. S3.comp A B Cc g f = (A,Cc))
Proof
  rewrite_tac[S3_def] >> simp_tac (srw_ss()) [] >>
  rpt strip_tac >> rw[] >> eq_tac >> rw[] >> decide_tac
QED

(* aux for 4.18: S_3 is a category *)
Theorem fagt_4_18_aux_S3:
  is_category S3
Proof
  rewrite_tac[fagt_2_10_def, fagt_4_18_aux_S3hom] >>
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> simp[] >> decide_tac
QED

(* aux for 4.18: Thm 4.15(3) over a tagged adhesive category *)
Theorem fagt_4_18_aux_fun:
  !(X : ('m1,'o1) cat) (C : ('o,'m) cat) M.
    is_category X /\ is_category C /\ is_adhesive_category C /\
    is_adhesive_hlr_category (tag_cat C) M ==>
    is_adhesive_hlr_category (functor_cat X (tag_cat C)) (m_fun_trans X M)
Proof
  rpt strip_tac >> irule (cj 2 fagt_4_15_c3) >>
  simp[fagt_11_11_aux_3] >>
  metis_tac[fagt_3_20_aux_1, fagt_4_5_def]
QED

(* aux for 4.18: (tag Graphs, injective) is adhesive HLR *)
Theorem fagt_4_18_aux_G:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  is_adhesive_hlr_category (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M
Proof
  strip_tac >> irule fagt_4_11_c1 >>
  strip_assume_tac (UNDISCH (CONJUNCT1 fagt_4_16)) >>
  simp[fagt_11_11_aux_3, fagt_3_20_aux_1, fagt_2_12_c2] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS, trg_M_def, fagt_11_11_aux_4] >>
  simp[Graphs_def] >> metis_tac[]
QED

(* aux for 4.18: (tag GraphsTG, injective) is adhesive HLR *)
Theorem fagt_4_18_aux_TG:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('e,'v) graph). wf_graph TG ==>
  is_adhesive_hlr_category
    (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat))
    (trgtg_M TG)
Proof
  rpt strip_tac >> irule fagt_4_11_c1 >>
  strip_assume_tac (UNDISCH (CONJUNCT2 fagt_4_16)) >>
  first_x_assum drule >> strip_tac >>
  simp[fagt_11_11_aux_3, fagt_3_20_aux_1, fagt_2_12_c3] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS, trgtg_M_def, fagt_11_11_aux_4] >>
  simp[GraphsTG_def, pairTheory.FORALL_PROD] >> metis_tac[]
QED

(* over tag_cat C (ENCODING: injective morphisms of Graphs, GraphsTG, HyperGraphs as tagged M); M-functor transformations = componentwise injective *)
(* Fact 4.18 p90 l40 | deps: Def 4.17-u2, Fact 4.16, Fact 4.17, Thm 4.15, Def 4.9, Ex 4.11-c1, Def A.36 | proof: own *)
Theorem fagt_4_18:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  is_adhesive_hlr_category
    (functor_cat S3 (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)))
    (m_fun_trans S3 trg_M) /\
  (!(TG : ('e,'v) graph). wf_graph TG ==>
   is_adhesive_hlr_category
     (functor_cat S3 (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor,
                                ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)))
     (m_fun_trans S3 (trgtg_M TG))) /\
  is_adhesive_hlr_category
    (functor_cat S3 (tag_cat (HyperGraphs : (('e,'e,'v,'v) hmor, ('e,'v) hgraph) cat)))
    (m_fun_trans S3 hgraphs_M)
Proof
  strip_tac >> rpt conj_tac >> rpt strip_tac >> irule fagt_4_18_aux_fun >>
  simp[fagt_4_18_aux_S3, fagt_2_12_c2, fagt_2_12_c3, fagt_4_17_aux_9,
       fagt_4_18_aux_G, fagt_4_18_aux_TG, fagt_4_17, fagt_4_17_aux_25] >>
  metis_tac[fagt_4_16]
QED
