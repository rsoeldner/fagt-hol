Theory agraph11_13

Ancestors agraph11_12 agraph4_11c5 agraph11_11 agraph11_5 agraph9_19u1 agraph8_10 agraph8_8 agraph8_7 catA_1 pred_set

(* Fact 11.13 p232 l6 | deps: Def 8.10, Thm 4.15, Fact 11.12, Def 8.8, Def A.5, Def 4.9, Thm 11.11 | proof: own *)
Theorem fagt_11_13:
  (!(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph).
     AGraphs_ATG SIG Sd zc TG = slice_cat (AGraphs SIG Sd) (TG, final_alg_on zc SIG)) /\
  (!(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) P Q N.
     is_attr_type_graph SIG Sd zc TG /\
     N IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
     (N IN agraphs_atg_M SIG Sd zc TG <=>
      is_M_attr_mor SIG Sd (FST P) (FST Q) (FST (SND N)))) /\
  (!(SIG : ('o,'s) alg_sig) Sd.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'a) ==>
     is_adhesive_hlr_category
       (tag_cat (AGraphs SIG Sd :
          (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'a,'a,'vg) egmor # ('s -> 'a -> 'a),
           ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg) cat))
       (agraphs_M SIG Sd)) /\
  (!(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph).
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) ==>
     is_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG))
Proof
  rpt conj_tac
  >- simp[fagt_8_8_def]
  >- (rpt strip_tac >>
      fs[fagt_8_8_def, fagt_A_5_def, fagt_11_5_ag_def, ag919_M_def,
         fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
      eq_tac >> rpt strip_tac >> gvs[] >> metis_tac[])
  >- (rpt strip_tac >> irule (el 6 (CONJUNCTS fagt_11_12)) >> asm_rewrite_tac[])
  >- (rpt strip_tac >> REWRITE_TAC[fagt_11_11_aux_33] >>
      irule fagt_4_11_c5 >> asm_rewrite_tac[])
QED
