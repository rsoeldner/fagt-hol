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

(* aux for 10.15-c1: the first square of the decomposition is a pushout in AGSIG-Alg *)
Theorem fagt_10_15_c1_aux_alg:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D E Fz k l r s u v w.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    k IN (AGSIG_Alg GSIG DSIG).hom A B /\ l IN (AGSIG_Alg GSIG DSIG).hom A Cc /\
    r IN (AGSIG_Alg GSIG DSIG).hom B E /\ s IN (AGSIG_Alg GSIG DSIG).hom B D /\
    u IN (AGSIG_Alg GSIG DSIG).hom Cc D /\ w IN (AGSIG_Alg GSIG DSIG).hom D Fz /\
    (AGSIG_Alg GSIG DSIG).comp A B D s k = (AGSIG_Alg GSIG DSIG).comp A Cc D u l /\
    (A,(l,Cc)) IN agsig_M GSIG DSIG /\
    (!t. t IN GSIG.sorts /\ t NOTIN DSIG.sorts ==>
         INJ (w t) (D.carrier t) (Fz.carrier t)) /\
    is_pushout (AGSIG_Alg GSIG DSIG) (A,Cc,E,Fz)
      (l, (AGSIG_Alg GSIG DSIG).comp A B E r k)
      (v, (AGSIG_Alg GSIG DSIG).comp Cc D Fz w u) /\
    is_pullback (AGSIG_Alg GSIG DSIG) (B,E,D,Fz) (w,v) (r,s) ==>
    is_pushout (AGSIG_Alg GSIG DSIG) (A,Cc,B,D) (l,k) (s,u)
Proof
  rpt gen_tac >> strip_tac >>
  (* 1 *)
  `!t. is_pushout Sets (A.carrier t, Cc.carrier t, E.carrier t, Fz.carrier t)
         (l t, (AGSIG_Alg GSIG DSIG).comp A B E r k t)
         (v t, (AGSIG_Alg GSIG DSIG).comp Cc D Fz w u t)` by
    (irule fagt_11_10_aux_4 >> asm_rewrite_tac[] >> metis_tac[]) >>
  `!t. is_pullback Sets (B.carrier t, E.carrier t, D.carrier t, Fz.carrier t)
         (w t, v t) (r t, s t)` by
    (irule fagt_11_10_aux_3 >> asm_rewrite_tac[] >> metis_tac[]) >>
  (* 2 *)
  drule_all fagt_11_8_aux_34 >> strip_tac >>
  `is_hom (agsig_union GSIG DSIG) A B k /\ is_hom (agsig_union GSIG DSIG) B D s /\
   is_hom (agsig_union GSIG DSIG) Cc D u /\ is_hom (agsig_union GSIG DSIG) A Cc l` by
    fs[fagt_11_2_cat_def, fagt_B_9_def] >>
  `!t a. a IN A.carrier t ==> s t (k t a) = u t (l t a)` by
    (`(Alg (agsig_union GSIG DSIG)).comp A B D s k =
      (Alg (agsig_union GSIG DSIG)).comp A Cc D u l` by fs[fagt_11_2_cat_def] >>
     metis_tac[fagt_11_9_aux_comm]) >>
  `!t. BIJ (l t) (A.carrier t) (Cc.carrier t) \/
       INJ (w t) (D.carrier t) (Fz.carrier t)` by
    (gen_tac >> Cases_on `t IN DSIG.sorts`
     >- (disj1_tac >> fs[fagt_11_7_aux_2]) >>
     Cases_on `t IN GSIG.sorts` >- (disj2_tac >> metis_tac[]) >>
     disj1_tac >>
     `A.carrier t = {} /\ Cc.carrier t = {}` by
       fs[fagt_B_8_def, fagt_B_7_def, fagt_11_2_def] >>
     simp[BIJ_EMPTY]) >>
  (* 3 *)
  `!t. is_pushout Sets (A.carrier t, Cc.carrier t, B.carrier t, D.carrier t)
         (l t, k t) (s t, u t)` by
    (gen_tac >>
     qspecl_then [`A.carrier t`,`B.carrier t`,`Cc.carrier t`,`D.carrier t`,
                  `E.carrier t`,`Fz.carrier t`,`k t`,`l t`,`r t`,`s t`,`u t`,
                  `v t`,`w t`,
                  `(AGSIG_Alg GSIG DSIG).comp A B E r k t`,
                  `(AGSIG_Alg GSIG DSIG).comp Cc D Fz w u t`] mp_tac
       fagt_10_15_c1_aux_sets >>
     disch_then irule >> asm_rewrite_tac[] >> rpt conj_tac >>
     TRY (simp[fagt_11_2_cat_def, fagt_B_9_def] >> NO_TAC) >>
     TRY (irule fagt_11_9_aux_hom_sets >> metis_tac[] >> NO_TAC) >>
     metis_tac[]) >>
  (* 4 *)
  qspecl_then [`GSIG`,`DSIG`,`A`,`Cc`,`B`,`D`,`l`,`k`,`s`,`u`] mp_tac
    (CONJUNCT1 (CONJUNCT2 fagt_11_8)) >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >> first_x_assum irule >> first_assum ACCEPT_TAC
QED
