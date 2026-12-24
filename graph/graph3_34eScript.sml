Theory graph3_34e

Ancestors graph3_34d graph3_34c graph3_34 graph3_33u1 graph3_33 graph3_33t graph3_32u1 graph3_30u1 graph3_20 graph3_2 graph3_1 agraph11_11 hlr5_25 graph2_2 graph2_1 catA_1 relation pred_set

(* aux for 3.34: E'-M' pair factorization in the tagged category of typed graphs *)
Theorem fagt_3_34_aux_18:
  !(TG : ('vt,'et) graph).
    has_pair_factorization
      (tag_cat (GraphsTG TG : (('v,'v,'e,'e) gmor,
                               ('v,'e) graph # ('v,'vt,'e,'et) gmor) cat))
      tgcrit_E (tag_mono (GraphsTG TG))
Proof
  gen_tac >> rewrite_tac[fagt_5_25_def, fagt_11_11_aux_1] >> rpt strip_tac >> gvs[] >>
  qspecl_then [`TG`,`A1`,`A2`,`Cc`,`f`,`f'`] mp_tac fagt_3_33_aux_9 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`K'`,`(A1,(e1,K'))`,`(A2,(e2,K'))`,`(K',(m,Cc))`] >>
  simp[tgcrit_E_def, tag_mono_def] >> metis_tac[fagt_A_12_def]
QED

(* aux for 3.34: a transformation by mono double pushouts in GraphsTG is a typed graph transformation *)
Theorem fagt_3_34_aux_19:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('vt,'et) graph) P (G : ('v,'e) graph # ('v,'vt,'e,'et) gmor) H.
    wf_graph TG /\ mstar (GraphsTG TG) P G H ==> tgt_star TG P G H
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac fagt_3_33_aux_25 >> asm_rewrite_tac[] >>
  disch_then (qspec_then `TG` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `mstar _ _ _ _` mp_tac >>
  rewrite_tac[mstar_def, tgt_star_def] >>
  map_every qid_spec_tac [`H`,`G`] >>
  match_mp_tac RTC_MONOTONE >> simp_tac (srw_ss()) [] >> rpt strip_tac
  >- (disj1_tac >>
      map_every PairCases_on [`x`,`y`,`L`,`Kc`,`R`,`D`] >>
      rewrite_tac[tgt_direct_def] >> metis_tac[])
  >- metis_tac[]
QED

(* Thm 3.34 p61 l15 | deps: 3.30-u1, 3.32-u1, 3.33-u1, Lem 3.33, Thm 4.6, Def 6.20, Def 6.26, Lem 6.22, Thm 6.28 | proof: book *)
Theorem fagt_3_34_typed:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('vt,'et) graph) P.
    is_tgts TG P /\
    (!L1 tL1 K1 tK1 R1 tR1 l1 r1 L2 tL2 K2 tK2 R2 tR2 l2 r2 (K : ('v,'e) graph) tK
      o1 D1 tD1 k1 f1 P1 tP1 n1 g1 o2 D2 tD2 k2 f2 P2 tP2 n2 g2.
       ((L1,tL1),(K1,tK1),(R1,tR1),l1,r1) IN P /\
       ((L2,tL2),(K2,tK2),(R2,tR2),l2,r2) IN P /\
       tcritical_pair TG L1 tL1 K1 tK1 R1 tR1 l1 r1 L2 tL2 K2 tK2 R2 tR2 l2 r2
         K tK o1 D1 tD1 k1 f1 P1 tP1 n1 g1 o2 D2 tD2 k2 f2 P2 tP2 n2 g2 ==>
       fagt_3_33_u1_typed TG (ptag P)
         ((L1,tL1),(K1,tK1),(R1,tR1),((K1,tK1),(l1,(L1,tL1))),((K1,tK1),(r1,(R1,tR1))))
         ((L2,tL2),(K2,tK2),(R2,tR2),((K2,tK2),(l2,(L2,tL2))),((K2,tK2),(r2,(R2,tR2))))
         ((K,tK),(D1,tD1),(P1,tP1))
         (((L1,tL1),(o1,(K,tK))),((K1,tK1),(k1,(D1,tD1))),((R1,tR1),(n1,(P1,tP1))),
          ((D1,tD1),(f1,(K,tK))),((D1,tD1),(g1,(P1,tP1))))
         ((D2,tD2),(P2,tP2))
         (((L2,tL2),(o2,(K,tK))),((K2,tK2),(k2,(D2,tD2))),((R2,tR2),(n2,(P2,tP2))),
          ((D2,tD2),(f2,(K,tK))),((D2,tD2),(g2,(P2,tP2))))) ==>
    is_tlocally_confluent_gts TG P
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `wf_graph TG` by fs[is_tgts_def] >>
  `is_adhesive_category (GraphsTG TG : (('v,'v,'e,'e) gmor,
      ('v,'e) graph # ('v,'vt,'e,'et) gmor) cat)`
    by (irule fagt_3_33_aux_24 >> asm_rewrite_tac[]) >>
  mp_tac fagt_3_33_aux_25 >> asm_rewrite_tac[] >>
  disch_then (qspec_then `TG` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac fagt_3_33_aux_26 >> asm_rewrite_tac[] >>
  disch_then (qspec_then `TG` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac fagt_3_34_aux_17 >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac fagt_3_34_aux_19 >> asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`GraphsTG TG : (('v,'v,'e,'e) gmor,
                               ('v,'e) graph # ('v,'vt,'e,'et) gmor) cat`,`P`,
               `tgcrit_E : (((('v,'e) graph # ('v,'vt,'e,'et) gmor) # ('v,'v,'e,'e) gmor #
                             (('v,'e) graph # ('v,'vt,'e,'et) gmor)) #
                            ((('v,'e) graph # ('v,'vt,'e,'et) gmor) # ('v,'v,'e,'e) gmor #
                             (('v,'e) graph # ('v,'vt,'e,'et) gmor))) set`]
    mp_tac fagt_3_34_aux_13 >>
  impl_tac
  >- (asm_rewrite_tac[fagt_2_12_c3, fagt_3_34_aux_18] >> rpt conj_tac
      >- (rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[])
      >- (rpt gen_tac >> strip_tac >>
          map_every PairCases_on [`L`,`K'`,`R`] >>
          qpat_x_assum `is_tgts TG P` (strip_assume_tac o REWRITE_RULE [is_tgts_def]) >>
          first_x_assum drule >>
          rewrite_tac[is_tprod_def] >> metis_tac[fagt_2_15_aux_19])
      >- (rpt gen_tac >> strip_tac >>
          map_every PairCases_on [`L1`,`K1`,`R1`,`L2`,`K2`,`R2`,`K'`,`D1`,`P1`,`D2`,`P2`] >>
          rewrite_tac[GSYM fagt_3_33_u1_typed_def] >>
          first_x_assum irule >> asm_rewrite_tac[fagt_3_32_u1_t_def] >>
          `is_typed_gmor TG L10 L11 K'0 K'1 o1 /\ is_typed_gmor TG L20 L21 K'0 K'1 o2 /\
           (L10,L11) IN (GraphsTG TG).obj /\ (L20,L21) IN (GraphsTG TG).obj /\
           (K'0,K'1) IN (GraphsTG TG).obj` by
            (qpat_x_assum `mono_dpo _ _ ((K'0,K'1),(D10,D11),(P10,P11)) _` mp_tac >>
             qpat_x_assum `mono_dpo _ _ ((K'0,K'1),(D20,D21),(P20,P21)) _` mp_tac >>
             rpt (pop_assum kall_tac) >>
             simp[mono_dpo_def, fagt_2_16_def, GraphsTG_def]) >>
          `gjs L10 L20 K'0 o1 o2` by
            (qpat_x_assum `_ IN tgcrit_E` mp_tac >> simp[tgcrit_E_def, tgjs_def]) >>
          asm_rewrite_tac[fagt_A_16_def] >>
          simp[GraphsTG_def] >> rpt strip_tac >>
          irule fagt_3_33_aux_6 >>
          qexistsl_tac [`L10`,`L20`,`FST Cc`,`K'0`,`o1`,`o2`] >>
          fs[fagt_2_6_mor_def])) >>
  strip_tac >>
  rewrite_tac[fagt_3_30_u1_tlocal_def] >> rpt gen_tac >>
  map_every PairCases_on [`GG`,`HH1`,`HH2`] >>
  rewrite_tac[tgt_direct_def] >> strip_tac >>
  qpat_x_assum `!L tL Kc tKc R tR l r G tG m D tD k f H tH n g. tdpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ <=> _`
    (fn th => rule_assum_tac (REWRITE_RULE [th])) >>
  first_x_assum (qspecl_then [`(L,tL)`,`(K',tK)`,`(R,tR)`,`l`,`r`,
     `(L',tL')`,`(K'',tK')`,`(R',tR')`,`l'`,`r'`,`(GG0,GG1)`,
     `(D,tD)`,`(HH10,HH11)`,`m`,`k`,`n`,`f`,`g`,
     `(D',tD')`,`(HH20,HH21)`,`m'`,`k'`,`n'`,`f'`,`g'`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> metis_tac[]
QED
