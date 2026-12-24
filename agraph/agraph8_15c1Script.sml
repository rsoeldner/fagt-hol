Theory agraph8_15c1

Ancestors agraph10_3c1 agraph10_3c5 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 graph2_2b graph2_2 catA_1 pred_set

(* aux for 8.15-c1: an object of AGraphs_ATG, unfolded *)
Theorem fagt_8_15_c1_aux_obj:
  !SIG Sd zc TG P.
    P IN (AGraphs_ATG SIG Sd zc TG).obj <=>
    is_attr_graph SIG Sd (FST (FST P)) (SND (FST P)) /\
    is_attr_gmor SIG Sd (FST (FST P)) (SND (FST P)) TG (final_alg_on zc SIG)
      (FST (SND P)) (SND (SND P))
Proof
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def]
QED

(* aux for 8.15-c1: a morphism of AGraphs_ATG is a typed morphism in a triple *)
Theorem fagt_8_15_c1_aux_hom:
  !SIG Sd zc TG P Q h.
    INJ zc SIG.sorts UNIV /\ h IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==>
    h = (P, (FST (SND h), Q)) /\
    is_typed_attr_gmor SIG Sd zc TG (FST P) (SND P) (FST Q) (SND Q) (FST (SND h))
Proof
  rpt gen_tac >> simp[fagt_8_8_def, fagt_A_5_def] >> strip_tac >>
  simp[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def]
QED

(* Claim 8.15-c1 p180 l44 | deps: Fact A.23, Thm 11.3, Def 8.6, Def 8.8 | proof: own *)
Theorem fagt_8_15_c1:
  (!(SIG : ('o,'s) alg_sig) Sd
     (B : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Cc D f g.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\ INFINITE univ(:'vd) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     B IN (AGraphs SIG Sd).obj /\ Cc IN (AGraphs SIG Sd).obj /\ D IN (AGraphs SIG Sd).obj /\
     f IN (AGraphs SIG Sd).hom Cc D /\ g IN (AGraphs SIG Sd).hom B D ==>
     ?A f' g'. is_pullback (AGraphs SIG Sd) (A,B,Cc,D) (f,g) (f',g')) /\
  (!(SIG : ('o,'s2) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s2,'vg) egraph) B Cc D f g.
     INJ zc SIG.sorts UNIV /\ INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\ INFINITE univ(:'s2) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     B IN (AGraphs_ATG SIG Sd zc TG).obj /\ Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\
     D IN (AGraphs_ATG SIG Sd zc TG).obj /\
     f IN (AGraphs_ATG SIG Sd zc TG).hom Cc D /\ g IN (AGraphs_ATG SIG Sd zc TG).hom B D ==>
     ?A f' g'. is_pullback (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (f,g) (f',g'))
Proof
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `?pv : 'vg # 'vg -> 'vg. pb_inj pv` by metis_tac[pb_exists_p] >>
      `?pe : 'eg # 'eg -> 'eg. pb_inj pe` by metis_tac[pb_exists_p] >>
      `?pn : 'ena # 'ena -> 'ena. pb_inj pn` by metis_tac[pb_exists_p] >>
      `?pa : 'eea # 'eea -> 'eea. pb_inj pa` by metis_tac[pb_exists_p] >>
      `?pd : 'vd # 'vd -> 'vd. pb_inj pd` by metis_tac[pb_exists_p] >>
      qexistsl_tac [`cpb_obj SIG pv pe pn pa pd Cc B f g`,
                    `cpb_p2 SIG pv pe pn pa pd Cc B f g`,
                    `cpb_p1 SIG pv pe pn pa pd Cc B f g`] >>
      irule fagt_10_3_c1_aux_pb >> fs[fagt_8_6_def])
  >> rpt gen_tac >> strip_tac >>
  `?pv : 'vg # 'vg -> 'vg. pb_inj pv` by metis_tac[pb_exists_p] >>
  `?pe : 'eg # 'eg -> 'eg. pb_inj pe` by metis_tac[pb_exists_p] >>
  `?pn : 'ena # 'ena -> 'ena. pb_inj pn` by metis_tac[pb_exists_p] >>
  `?pa : 'eea # 'eea -> 'eea. pb_inj pa` by metis_tac[pb_exists_p] >>
  `?pd : 's2 # 's2 -> 's2. pb_inj pd` by metis_tac[pb_exists_p] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Cc`,`D`,`f`] mp_tac fagt_8_15_c1_aux_hom >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`B`,`D`,`g`] mp_tac fagt_8_15_c1_aux_hom >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  Cases_on `B` >> Cases_on `Cc` >> Cases_on `D` >> fs[] >>
  qabbrev_tac `m = FST (SND f)` >> qabbrev_tac `n = FST (SND g)` >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`pv`,`pe`,`pn`,`pa`,`pd`,`q'`,`r'`,`q`,`r`,`q''`,`r''`,`m`,`n`]
    mp_tac fagt_10_3_c1_aux_atg >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  rpt (qpat_x_assum `_ = (_,_,_)` SUBST1_TAC) >>
  metis_tac[]
QED
