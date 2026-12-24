Theory agraph10_15c1

Ancestors agraph10_14 agraph12_2c3 agraph11_11 agraph11_10 agraph11_9 agraph11_8 agraph11_7 agraph11_5 agraph11_3 agraph11_3c2 agraph11_3c1 agraph11_3c0 agraph9_21c3 agraph9_20 agraph8_8 hlr5_29 hlr5_27 hlr4_26 hlr4_1b graph2_3 graph2_2b graph2_2 algB_11_2 algB_9 algB_8 algB_7 catA_3 catA_1 pred_set

(* aux for 10.15-c1: the decomposition property passes to a smaller class M' *)
Theorem fagt_10_15_c1_aux_mono:
  !(C : ('o,'m) cat) M M1 M2.
    has_M_Mprime_po_pb_decomp C M M2 /\ M1 SUBSET M2 ==>
    has_M_Mprime_po_pb_decomp C M M1
Proof
  rewrite_tac[fagt_5_27_def, SUBSET_DEF] >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  first_x_assum irule >> asm_rewrite_tac[] >>
  first_x_assum irule >> first_assum ACCEPT_TAC
QED

(* aux for 10.15-c1: the decomposition in Sets, for l injective and w injective or l bijective *)
Theorem fagt_10_15_c1_aux_sets:
  !(A : 'a set) B Cc D E Fz k l r s u v w p q.
    INFINITE univ(:'a) /\
    k IN Sets.hom A B /\ l IN Sets.hom A Cc /\
    s IN Sets.hom B D /\ u IN Sets.hom Cc D /\
    (!a. a IN A ==> s (k a) = u (l a)) /\
    (!a. a IN A ==> p a = r (k a)) /\
    (!c. c IN Cc ==> q c = w (u c)) /\
    INJ l A Cc /\ (INJ w D Fz \/ BIJ l A Cc) /\
    is_pushout Sets (A,Cc,E,Fz) (l,p) (v,q) /\
    is_pullback Sets (B,E,D,Fz) (w,v) (r,s) ==>
    is_pushout Sets (A,Cc,B,D) (l,k) (s,u)
Proof
  rpt gen_tac >> strip_tac >>
  (qspecl_then [`A`,`Cc`,`E`,`Fz`,`l`,`p`,`v`,`q`] mp_tac fagt_4_2_aux_mpo >>
   impl_tac >- asm_rewrite_tac[] >> strip_tac >>
   `BIJ l A Cc ==> BIJ v E Fz` by
     (strip_tac >> irule fagt_11_8_aux_7 >> metis_tac[]) >>
   drule fagt_4_2_aux_pb >> strip_tac >>
   qpat_x_assum `is_pushout _ _ _ _` kall_tac >>
   qpat_x_assum `is_pullback _ _ _ _` kall_tac >>
   `(!a. a IN A ==> k a IN B) /\ (!a. a IN A ==> l a IN Cc) /\
    (!b. b IN B ==> s b IN D) /\ (!c. c IN Cc ==> u c IN D) /\
    (!b. b IN B ==> r b IN E) /\ (!d. d IN D ==> w d IN Fz)` by
     metis_tac[fagt_4_2_aux_hom_in] >>
   `!b1 b2. b1 IN B /\ b2 IN B /\ s b1 = s b2 ==> b1 = b2` by
     (rpt strip_tac >>
      `v (r b1) = v (r b2)` by metis_tac[] >>
      `r b1 = r b2` by metis_tac[INJ_DEF] >>
      metis_tac[EXISTS_UNIQUE_THM]) >>
   `INJ s B D` by (simp[INJ_DEF] >> metis_tac[]) >>
   `IMAGE s B UNION IMAGE u Cc = D` by
     (simp[EXTENSION] >> gen_tac >> eq_tac
      >- (strip_tac >> metis_tac[]) >>
      strip_tac >>
      `w x IN Fz` by metis_tac[] >>
      Cases_on `BIJ l A Cc`
      >- (`SURJ v E Fz` by metis_tac[BIJ_DEF] >>
          `?e. e IN E /\ v e = w x` by
            (qpat_x_assum `SURJ v E Fz` mp_tac >>
             qpat_x_assum `w x IN Fz` mp_tac >>
             rpt (pop_assum kall_tac) >> simp[SURJ_DEF] >> metis_tac[]) >>
          metis_tac[EXISTS_UNIQUE_THM]) >>
      `INJ w D Fz` by metis_tac[] >>
      `(?c. c IN Cc /\ q c = w x) \/ (?e. e IN E /\ v e = w x)` by metis_tac[]
      >- (`w (u c) = w x` by metis_tac[] >>
          `u c IN D` by metis_tac[] >>
          `u c = x` by
            (qpat_x_assum `INJ w D Fz` mp_tac >> simp[INJ_DEF] >> metis_tac[]) >>
          metis_tac[]) >>
      metis_tac[EXISTS_UNIQUE_THM]) >>
   `!b1 b2. b1 IN Cc /\ b2 IN Cc /\ b1 <> b2 /\ u b1 = u b2 ==>
            b1 IN IMAGE l A /\ b2 IN IMAGE l A` by
     (rpt gen_tac >> strip_tac >>
      `q b1 = q b2` by metis_tac[] >>
      qpat_x_assum `!b1 b2. _ /\ _ /\ b1 <> b2 /\ q b1 = q b2 ==> _` irule >>
      asm_rewrite_tac[]) >>
   `is_pullback Sets (A,Cc,B,D) (s,u) (l,k)` by
     (irule fagt_4_2_aux_pb_mk >> asm_rewrite_tac[] >>
      reverse conj_tac >- metis_tac[] >>
      qx_genl_tac [`c`,`b`] >> strip_tac >>
      `q c = w (u c) /\ v (r b) = w (s b)` by metis_tac[] >>
      `q c = v (r b)` by metis_tac[] >>
      `r b IN E` by metis_tac[] >>
      `?a. a IN A /\ l a = c /\ p a = r b` by
        (qpat_x_assum `!b c. b IN Cc /\ c IN E /\ _ ==> _`
           (qspecl_then [`c`,`r b`] mp_tac) >>
         asm_rewrite_tac[] >> simp[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
      simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `a` >> asm_rewrite_tac[] >>
          qpat_x_assum `!b1 b2. b1 IN B /\ _ ==> b1 = b2` irule >>
          metis_tac[]) >>
      qpat_x_assum `INJ l A Cc` mp_tac >> simp[INJ_DEF] >> metis_tac[]) >>
   irule fagt_2_25_c2_sets >> asm_rewrite_tac[])
QED
