Theory agraph10_15c1

Ancestors agraph10_14 agraph12_2c3 agraph11_11 agraph11_10 agraph11_9 agraph11_8 agraph11_7 agraph11_5 agraph11_3 agraph11_3c2 agraph11_3c1 agraph11_3c0 agraph9_21c3 agraph9_20 agraph8_14 agraph8_8 agraph8_7 agraph8_1 hlr5_29 hlr5_27 hlr4_26 hlr4_1b graph2_3 graph2_2b graph2_2 algB_11_2 algB_9 algB_8 algB_7 catA_3 catA_1 pred_set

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

(* aux for 10.15-c1: an injective map restricted to the fibres of a typing is injective *)
Theorem fagt_10_15_c1_aux_fib:
  !(c1 : 'a set) (c2 : 'b set) (g : 'a -> 'b) X Y (f : 'a -> 'b) (t : 'c)
     (ty1 : 'a -> 'c) (ty2 : 'b -> 'c).
    (!x. x IN c1 <=> x IN X /\ ty1 x = t) /\
    (!x. x IN c2 <=> x IN Y /\ ty2 x = t) /\
    (!x. x IN c1 ==> g x = f x) /\
    INJ f X Y /\ (!x. x IN X ==> ty2 (f x) = ty1 x) ==>
    INJ g c1 c2
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `INJ f X Y` (strip_assume_tac o REWRITE_RULE [INJ_DEF]) >>
  rewrite_tac[INJ_DEF] >> conj_tac
  >- (rpt strip_tac >> metis_tac[]) >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 10.15-c1: F of an M'_2 morphism is injective on the sorts of graph nodes and of all edges *)
Theorem fagt_10_15_c1_aux_inj:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) P Q M t.
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q /\ M IN agM2 DSIG Sd zc TG /\
    t IN (agsig_G TG : ('o + 's agsig_op,'s) alg_sig).sorts /\
    t NOTIN (dsig_lift DSIG).sorts ==>
    INJ (fmor TG M t) ((fobj DSIG TG P).carrier t) ((fobj DSIG TG Q).carrier t)
Proof
  rpt gen_tac >> strip_tac >>
  `tgdisj DSIG TG` by simp[tgdisj_def] >>
  drule_all fagt_11_3_c2_aux_mor >> strip_tac >>
  gvs[agM2_def] >>
  rpt (qpat_x_assum `DISJOINT _ (_ UNION _)` kall_tac) >>
  `!x. x IN TG.VD ==> x IN DSIG.sorts` by metis_tac[fagt_11_3_c1_aux_typ] >>
  `!x. x IN G1.VG ==> fG.fVG x IN G2.VG` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.EG ==> fG.fEG x IN G2.EG` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.ENA ==> fG.fENA x IN G2.ENA` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.EEA ==> fG.fEEA x IN G2.EEA` by fs[fagt_8_1_egmor_def] >>
  `t IN TG.VG \/ t IN TG.EG \/ t IN TG.ENA \/ t IN TG.EEA` by
    (fs[agsig_G_def, dsig_lift_def] >> metis_tac[])
  >- (`!x. fmap TG fG fD t x = fG.fVG x` by simp[fmap_def] >>
      simp[fobj_def, falg_def, fmor_def] >>
      irule (INST_TYPE [``:'c`` |-> ``:'s``] fagt_10_15_c1_aux_fib) >>
      qexistsl_tac [`G1.VG`,`G2.VG`,`fG.fVG`,`t`,`(FST t1).fVG`,`(FST t2).fVG`] >>
      asm_simp_tac bool_ss [] >> simp[fcar_def])
  >- (`t NOTIN TG.VG` by metis_tac[DISJOINT_DEF, IN_INTER, NOT_IN_EMPTY] >>
      `!x. fmap TG fG fD t x = fG.fEG x` by simp[fmap_def] >>
      simp[fobj_def, falg_def, fmor_def] >>
      irule (INST_TYPE [``:'c`` |-> ``:'s``] fagt_10_15_c1_aux_fib) >>
      qexistsl_tac [`G1.EG`,`G2.EG`,`fG.fEG`,`t`,`(FST t1).fEG`,`(FST t2).fEG`] >>
      asm_simp_tac bool_ss [] >> simp[fcar_def])
  >- (`t NOTIN TG.VG /\ t NOTIN TG.EG` by
        metis_tac[DISJOINT_DEF, IN_INTER, NOT_IN_EMPTY] >>
      `!x. fmap TG fG fD t x = fG.fENA x` by simp[fmap_def] >>
      simp[fobj_def, falg_def, fmor_def] >>
      irule (INST_TYPE [``:'c`` |-> ``:'s``] fagt_10_15_c1_aux_fib) >>
      qexistsl_tac [`G1.ENA`,`G2.ENA`,`fG.fENA`,`t`,`(FST t1).fENA`,`(FST t2).fENA`] >>
      asm_simp_tac bool_ss [] >> simp[fcar_def]) >>
  `t NOTIN TG.VG /\ t NOTIN TG.EG /\ t NOTIN TG.ENA` by
    metis_tac[DISJOINT_DEF, IN_INTER, NOT_IN_EMPTY] >>
  `!x. fmap TG fG fD t x = fG.fEEA x` by simp[fmap_def] >>
  simp[fobj_def, falg_def, fmor_def] >>
  irule (INST_TYPE [``:'c`` |-> ``:'s``] fagt_10_15_c1_aux_fib) >>
  qexistsl_tac [`G1.EEA`,`G2.EEA`,`fG.fEEA`,`t`,`(FST t1).fEEA`,`(FST t2).fEEA`] >>
  asm_simp_tac bool_ss [] >> simp[fcar_def]
QED

(* aux for 10.15-c1: the first square of the decomposition is a pushout, for M'_2 *)
Theorem fagt_10_15_c1_aux_po:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) A B Cc D E Fz k l r s u v w.
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    A IN (AGraphs_ATG SIG Sd zc TG).obj /\ B IN (AGraphs_ATG SIG Sd zc TG).obj /\
    Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\ D IN (AGraphs_ATG SIG Sd zc TG).obj /\
    E IN (AGraphs_ATG SIG Sd zc TG).obj /\ Fz IN (AGraphs_ATG SIG Sd zc TG).obj /\
    k IN (AGraphs_ATG SIG Sd zc TG).hom A B /\ l IN (AGraphs_ATG SIG Sd zc TG).hom A Cc /\
    r IN (AGraphs_ATG SIG Sd zc TG).hom B E /\ s IN (AGraphs_ATG SIG Sd zc TG).hom B D /\
    u IN (AGraphs_ATG SIG Sd zc TG).hom Cc D /\ v IN (AGraphs_ATG SIG Sd zc TG).hom E Fz /\
    w IN (AGraphs_ATG SIG Sd zc TG).hom D Fz /\
    (AGraphs_ATG SIG Sd zc TG).comp A B D s k = (AGraphs_ATG SIG Sd zc TG).comp A Cc D u l /\
    l IN agraphs_atg_M SIG Sd zc TG /\ w IN agM2 SIG Sd zc TG /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (A,E,Cc,Fz)
      ((AGraphs_ATG SIG Sd zc TG).comp A B E r k, l)
      ((AGraphs_ATG SIG Sd zc TG).comp Cc D Fz w u, v) /\
    is_pullback (AGraphs_ATG SIG Sd zc TG) (B,E,D,Fz) (w,v) (r,s) ==>
    is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (k,l) (u,s)
Proof
  rpt gen_tac >> strip_tac >>
  (* 1 *)
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`] mp_tac fagt_11_11_aux_31 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_category (AGSIG_Alg (agsig_G TG) (dsig_lift SIG) :
         ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)` by
    simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
  `is_attr_graph_sig (agsig_G TG : ('o + 's agsig_op, 's) alg_sig) (dsig_lift SIG)` by
    metis_tac[fagt_11_3_c0] >>
  drule fagt_11_11_aux_18 >> strip_tac >>
  qabbrev_tac `Fo = (ffun SIG Sd zc TG).fobj` >>
  qabbrev_tac `Fm = (ffun SIG Sd zc TG).fmor` >>
  `!P. P IN (AGraphs_ATG SIG Sd zc TG).obj ==> Fo P = fobj SIG TG P` by
    simp[Abbr `Fo`, ffun_def] >>
  `!P Q M. P IN (AGraphs_ATG SIG Sd zc TG).obj /\ Q IN (AGraphs_ATG SIG Sd zc TG).obj /\
           M IN (AGraphs_ATG SIG Sd zc TG).hom P Q ==> Fm P Q M = fmor TG M` by
    simp[Abbr `Fm`, ffun_def] >>
  `(AGraphs_ATG SIG Sd zc TG).comp A B E r k IN (AGraphs_ATG SIG Sd zc TG).hom A E /\
   (AGraphs_ATG SIG Sd zc TG).comp Cc D Fz w u IN (AGraphs_ATG SIG Sd zc TG).hom Cc Fz` by
    metis_tac[fagt_8_14_aux_cat_comp] >>
  (* 2 *)
  `(AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).comp (Fo A) (Fo B) (Fo D) (Fm B D s) (Fm A B k) =
   (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).comp (Fo A) (Fo Cc) (Fo D) (Fm Cc D u) (Fm A Cc l)` by
    (qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AGSIG_Alg (agsig_G TG) (dsig_lift SIG) :
         ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)`,`Fo`,`Fm`,`A`,`B`,`Cc`,`D`,`k`,`s`,`l`,`u`]
       mp_tac fagt_11_11_aux_20 >>
     asm_rewrite_tac[]) >>
  `Fm A B k IN (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).hom (Fo A) (Fo B) /\ Fm A Cc l IN (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).hom (Fo A) (Fo Cc) /\
   Fm B E r IN (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).hom (Fo B) (Fo E) /\ Fm B D s IN (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).hom (Fo B) (Fo D) /\
   Fm Cc D u IN (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).hom (Fo Cc) (Fo D) /\ Fm D Fz w IN (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).hom (Fo D) (Fo Fz)` by
    metis_tac[] >>
  `(Fo A,(Fm A Cc l,Fo Cc)) IN agsig_M (agsig_G TG) (dsig_lift SIG)` by
    (`Fm A Cc l = fmor TG l /\ Fo A = fobj SIG TG A /\ Fo Cc = fobj SIG TG Cc` by
       metis_tac[] >>
     asm_rewrite_tac[] >>
     qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`A`,`Cc`,`l`] mp_tac fagt_11_11_aux_29 >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `!t. t IN (agsig_G TG : ('o + 's agsig_op, 's) alg_sig).sorts /\
       t NOTIN (dsig_lift SIG).sorts ==>
       INJ (Fm D Fz w t) ((Fo D).carrier t) ((Fo Fz).carrier t)` by
    (rpt strip_tac >>
     `Fm D Fz w = fmor TG w /\ Fo D = fobj SIG TG D /\ Fo Fz = fobj SIG TG Fz` by
       metis_tac[] >>
     asm_rewrite_tac[] >>
     irule fagt_10_15_c1_aux_inj >> asm_rewrite_tac[] >> metis_tac[]) >>
  `is_pullback (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)) (Fo B,Fo E,Fo D,Fo Fz) (Fm D Fz w,Fm E Fz v) (Fm B E r,Fm B D s)` by
    (qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AGSIG_Alg (agsig_G TG) (dsig_lift SIG) :
         ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)`,`Fo`,`Fm`,`B`,`E`,`D`,`Fz`,`w`,`v`,`r`,`s`]
       mp_tac fagt_11_11_aux_26 >>
     asm_rewrite_tac[]) >>
  `is_pushout (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)) (Fo A,Fo Cc,Fo E,Fo Fz)
     (Fm A Cc l, (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).comp (Fo A) (Fo B) (Fo E) (Fm B E r) (Fm A B k))
     (Fm E Fz v, (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).comp (Fo Cc) (Fo D) (Fo Fz) (Fm D Fz w) (Fm Cc D u))` by
    (qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AGSIG_Alg (agsig_G TG) (dsig_lift SIG) :
         ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)`,`Fo`,`Fm`,`A`,`E`,`Cc`,`Fz`,
                  `(AGraphs_ATG SIG Sd zc TG).comp A B E r k`,`l`,
                  `(AGraphs_ATG SIG Sd zc TG).comp Cc D Fz w u`,`v`]
       mp_tac fagt_11_11_aux_25 >>
     asm_rewrite_tac[] >>
     `Fm A E ((AGraphs_ATG SIG Sd zc TG).comp A B E r k) =
      (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).comp (Fo A) (Fo B) (Fo E) (Fm B E r) (Fm A B k) /\
      Fm Cc Fz ((AGraphs_ATG SIG Sd zc TG).comp Cc D Fz w u) =
      (AGSIG_Alg (agsig_G TG) (dsig_lift SIG)).comp (Fo Cc) (Fo D) (Fo Fz) (Fm D Fz w) (Fm Cc D u)` by metis_tac[] >>
     asm_rewrite_tac[] >>
     metis_tac[fagt_2_27_aux_6]) >>
  (* 3 *)
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(AGSIG_Alg (agsig_G TG) (dsig_lift SIG) :
         ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)`,`Fo`,`Fm`,`A`,`B`,`Cc`,`D`,`k`,`l`,`u`,`s`]
    mp_tac fagt_11_11_aux_23 >>
  asm_rewrite_tac[] >> disch_then irule >>
  rewrite_tac[Once fagt_2_27_aux_6] >>
  qspecl_then [`agsig_G TG`,`dsig_lift SIG`,`Fo A`,`Fo B`,`Fo Cc`,`Fo D`,`Fo E`,`Fo Fz`,
               `Fm A B k`,`Fm A Cc l`,`Fm B E r`,`Fm B D s`,`Fm Cc D u`,
               `Fm E Fz v`,`Fm D Fz w`] mp_tac
    (INST_TYPE [``:'a`` |-> ``:'s``, ``:'o`` |-> ``:'o + 's agsig_op``]
       fagt_10_15_c1_aux_alg) >>
  asm_rewrite_tac[]
QED

(* aux for 10.15-c1: the M-M' pushout-pullback decomposition property for M'_2 *)
Theorem fagt_10_15_c1_aux_dec:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph).
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd zc TG)
      (agraphs_atg_M SIG Sd zc TG) (agM2 SIG Sd zc TG)
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[fagt_5_27_def] >> rpt gen_tac >> strip_tac >>
  rename1 `is_pullback _ (B,E,D,Fz) (w,v) (r,s)` >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)` by
    (irule (CONJUNCT2 fagt_11_11) >> asm_rewrite_tac[]) >>
  drule fagt_5_29_aux_adh_weak >> strip_tac >>
  (* 1 *)
  `is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (k,l) (u,s)` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`A`,`B`,`Cc`,`D`,`E`,`Fz`,`k`,`l`,`r`,`s`,`u`,`v`,`w`]
       mp_tac fagt_10_15_c1_aux_po >>
     asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >> conj_tac
  (* 2 *)
  >- (qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`A`,`B`,`Cc`,`D`,`E`,`Fz`,`k`,`l`,`u`,`s`,
                   `r`,`w`,`v`] mp_tac (cj 3 fagt_2_20) >>
      asm_rewrite_tac[]) >>
  (* 3 *)
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`agraphs_atg_M SIG Sd zc TG`,`A`,`Cc`,`B`,`D`,
               `l`,`k`,`s`,`u`] mp_tac (cj 1 fagt_4_26) >>
  asm_rewrite_tac[] >>
  metis_tac[fagt_2_27_aux_6, fagt_2_27_aux_5]
QED

(* Claim 10.15-c1 p215 l34 | deps: Def 9.20, Def 5.27, Lem 10.14, Thm 11.11, Lem 11.8, Lem 11.9, Thm 11.3, Fact 2.20, Thm 4.26 | proof: own *)
Theorem fagt_10_15_c1:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph).
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd zc TG)
      (agraphs_atg_M SIG Sd zc TG) (agM0 SIG Sd zc TG) /\
    has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd zc TG)
      (agraphs_atg_M SIG Sd zc TG) (agM2 SIG Sd zc TG) /\
    !E' M'
      Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1
      Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
      G m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 H2 n2 g2.
      (M' = agM0 SIG Sd zc TG \/ M' = agM2 SIG Sd zc TG) /\
      fagt_9_20 SIG Sd zc TG E' M' /\
      attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
        G m1 D1 k1 f1 H1 n1 g1 /\
      attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
        G m2 D2 k2 f2 H2 n2 g2 /\
      ~attr_par_indep SIG Sd zc TG
         (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
         (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
         G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,H2,n2,g2) ==>
      ?K0 o1 N1 t1 v1 P1 u1 w1 o2 N2 t2 v2 P2 u2 w2 m z1 z2.
        attr_critical_pair SIG Sd zc TG E' M'
          (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
          (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
          K0 (o1,N1,t1,v1,P1,u1,w1) (o2,N2,t2,v2,P2,u2,w2) /\
        m IN (AGraphs_ATG SIG Sd zc TG).hom K0 G /\ m IN M' /\
        (AGraphs_ATG SIG Sd zc TG).comp ((GL1,Alg1),tL1) K0 G m
          (((GL1,Alg1),tL1),(o1,K0)) = (((GL1,Alg1),tL1),(m1,G)) /\
        (AGraphs_ATG SIG Sd zc TG).comp ((GL2,Alg2),tL2) K0 G m
          (((GL2,Alg2),tL2),(o2,K0)) = (((GL2,Alg2),tL2),(m2,G)) /\
        attr_ext_diagram SIG Sd zc TG [(Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)]
          K0 G m P1 H1 z1 /\
        attr_ext_diagram SIG Sd zc TG [(Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)]
          K0 G m P2 H2 z2
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_10_15_c1_aux_dec >> strip_tac >>
  `agM0 SIG Sd zc TG SUBSET agM2 SIG Sd zc TG` by
    (simp[SUBSET_DEF, agM0_def, agM2_def, inj_amor_def]) >>
  `has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd zc TG)
     (agraphs_atg_M SIG Sd zc TG) (agM0 SIG Sd zc TG)` by
    metis_tac[fagt_10_15_c1_aux_mono] >>
  asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
  irule fagt_10_14 >> asm_rewrite_tac[] >>
  qexistsl_tac [`D1`,`D2`,`f1`,`f2`,`g1`,`g2`,`k1`,`k2`,`n1`,`n2`] >>
  gvs[]
QED
