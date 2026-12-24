Theory hlr4_16

Ancestors hlr4_6t graph2_2 graph2_1 hlr4_4 pred_set

(* Fact 4.16 p89 l43 | deps: Def 4.5, Thm 4.6, Fact 2.15 | proof: own *)
Theorem fagt_4_16:
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   is_adhesive_category (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) /\
   !(G1 : ('e,'v) graph) (G2 : ('e,'v) graph) (f : ('e,'e,'v,'v) gmor).
     wf_graph G1 /\ wf_graph G2 ==>
     (mono Graphs G1 G2 f <=> gmor_inj G1 G2 f)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(TG : ('e,'v) graph).
     wf_graph TG ==>
     is_adhesive_category
       (GraphsTG TG : (('e,'e,'v,'v) gmor,
                       ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) /\
     !(G1 : ('e,'v) graph) (G2 : ('e,'v) graph)
       (type1 : ('e,'e,'v,'v) gmor) (type2 : ('e,'e,'v,'v) gmor)
       (f : ('e,'e,'v,'v) gmor).
       wf_graph G1 /\ is_typed_graph TG G1 type1 /\
       wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
       (mono (GraphsTG TG) (G1,type1) (G2,type2) f <=>
        is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_inj G1 G2 f))
Proof
  strip_assume_tac fagt_4_6 >>
  strip_assume_tac (INST_TYPE [``:'v`` |-> ``:'e``, ``:'e`` |-> ``:'v``, ``:'vt`` |-> ``:'e``, ``:'et`` |-> ``:'v``] fagt_2_15) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED
