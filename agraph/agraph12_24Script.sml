Theory agraph12_24

Ancestors agraph11_3 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph12_23 agraph12_14u1 agraph12_15 agraph12_5 hlr7_8 catA_1b catA_1 pred_set

(* aux for 12.24: generic composition argument, q1 = h1 o ms o n' violates the NAC *)
Theorem fagt_12_24_aux_0:
  !(C : ('o,'m) cat) Mp L R N G0 G H H1 r n n' m0 g d ms h1.
    is_category C /\
    (!A B Cc f g. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ f IN Mp /\ g IN Mp ==>
       C.comp A B Cc g f IN Mp) /\
    L IN C.obj /\ R IN C.obj /\ N IN C.obj /\ G0 IN C.obj /\ G IN C.obj /\
    H IN C.obj /\ H1 IN C.obj /\
    d IN C.hom G H /\ ms IN C.hom R H /\ ms IN Mp /\ h1 IN Mp /\
    g IN C.hom G0 G /\ m0 IN C.hom L G0 /\ h1 IN C.hom H H1 /\
    n IN C.hom L N /\ n' IN C.hom N R /\ n' IN Mp /\
    C.comp L N R n' n = r /\
    C.comp L G H d (C.comp L G0 G g m0) = C.comp L R H ms r ==>
    ?p. p IN C.hom N H1 /\ p IN Mp /\
        C.comp L N H1 p n =
        C.comp L G0 H1 (C.comp G0 G H1 (C.comp G H H1 h1 d) g) m0
Proof
  rpt strip_tac >>
  `!A B Cc D f g h. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
     f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
     C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)`
    by fs[fagt_A_1_def] >>
  `!A B Cc g f. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
     g IN C.hom B Cc /\ f IN C.hom A B ==> C.comp A B Cc g f IN C.hom A Cc`
    by fs[fagt_A_1_def] >>
  `C.comp N R H ms n' IN C.hom N H` by simp[] >>
  `C.comp N R H ms n' IN Mp` by simp[] >>
  qexists_tac `C.comp N H H1 h1 (C.comp N R H ms n')` >>
  rpt conj_tac
  >- simp[]
  >- simp[]
  >- (`C.comp L N H (C.comp N R H ms n') n = C.comp L R H ms (C.comp L N R n' n)`
        by simp[] >>
      `C.comp L N H1 (C.comp N H H1 h1 (C.comp N R H ms n')) n =
       C.comp L H H1 h1 (C.comp L N H (C.comp N R H ms n') n)` by simp[] >>
      `C.comp L G0 H1 (C.comp G0 G H1 (C.comp G H H1 h1 d) g) m0 =
       C.comp L G H1 (C.comp G H H1 h1 d) (C.comp L G0 G g m0)` by simp[] >>
      `C.comp L G H1 (C.comp G H H1 h1 d) (C.comp L G0 G g m0) =
       C.comp L H H1 h1 (C.comp L G H d (C.comp L G0 G g m0))` by simp[] >>
      gvs[])
QED

(* aux for 12.24: AGraphs_ATG is a category, for general element types *)
Theorem fagt_12_24_aux_cat:
  !DSIG Sd zc TG. is_attr_type_graph DSIG Sd zc TG ==> is_category (AGraphs_ATG DSIG Sd zc TG)
Proof
  rpt strip_tac >> simp[fagt_8_8_def] >> irule fagt_11_3_aux_slice >>
  fs[fagt_8_12_aux_cat, fagt_8_7_atg_def, fagt_8_6_def]
QED

(* Lem 12.24 p255 l19 | deps: Def 12.23, Def 12.15, Assum 12.14-u1, Def 12.5, Def 12.16-u1, Def A.17 | proof: book *)
Theorem fagt_12_24:
  !DSIG Sd zc TG Mp L R N G0 G H H1 r n n' m0 g d ms h1.
    is_attr_type_graph DSIG Sd zc TG /\
    agraph_nondel_assum DSIG Sd zc TG Mp /\
    agraph_tracking DSIG Sd zc TG Mp L R G H r
      ((AGraphs_ATG DSIG Sd zc TG).comp L G0 G g m0) ms d /\
    G0 IN (AGraphs_ATG DSIG Sd zc TG).obj /\ N IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    H1 IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    g IN agraphs_atg_M DSIG Sd zc TG /\ h1 IN agraphs_atg_M DSIG Sd zc TG /\
    g IN (AGraphs_ATG DSIG Sd zc TG).hom G0 G /\
    m0 IN (AGraphs_ATG DSIG Sd zc TG).hom L G0 /\
    h1 IN (AGraphs_ATG DSIG Sd zc TG).hom H H1 /\
    n IN (AGraphs_ATG DSIG Sd zc TG).hom L N /\
    n' IN (AGraphs_ATG DSIG Sd zc TG).hom N R /\ n' IN Mp /\
    (AGraphs_ATG DSIG Sd zc TG).comp L N R n' n = r ==>
    ~agraph_nac_sat DSIG Sd zc TG Mp L H1
       ((AGraphs_ATG DSIG Sd zc TG).comp L G0 H1
          ((AGraphs_ATG DSIG Sd zc TG).comp G0 G H1
             ((AGraphs_ATG DSIG Sd zc TG).comp G H H1 h1 d) g) m0) N n
Proof
  rpt strip_tac >> drule fagt_12_24_aux_cat >> strip_tac >>
  qpat_x_assum `agraph_nac_sat _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fagt_12_5_def, fagt_7_8_nac_def] >>
  gvs[fagt_12_23_def, fagt_12_14_u1_def, fagt_A_17_def] >>
  `h1 IN Mp` by gvs[SUBSET_DEF] >>
  qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`Mp`,`L`,`R`,`N`,`G0`,`G`,`H`,`H1`,
    `(AGraphs_ATG DSIG Sd zc TG).comp L N R n' n`,`n`,`n'`,`m0`,`g`,`d`,`ms`,`h1`] mp_tac fagt_12_24_aux_0 >>
  impl_tac >- gvs[] >> metis_tac[]
QED
