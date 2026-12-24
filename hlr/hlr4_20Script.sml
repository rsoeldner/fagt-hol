Theory hlr4_20

Ancestors hlr4_6 graph2_2 graph2_1 catA_1 pred_set

(* aux for 4.20: identity net morphism *)
Definition enmor_id_def:
  enmor_id (N : ('p,'t) enet) =
    <| fP := restrict N.places (\p. p) ; fT := restrict N.trans (\t. t) |>
End

(* aux for 4.20: composition of net morphisms *)
Definition enmor_comp_def:
  enmor_comp (N1 : ('p,'t) enet) (g : ('p,'p,'t,'t) enmor) f =
    <| fP := restrict N1.places (\p. g.fP (f.fP p)) ;
       fT := restrict N1.trans (\t. g.fT (f.fT t)) |>
End

(* aux for 4.20: the category ElemNets *)
Definition ElemNets_def:
  ElemNets =
    <| obj := {N : ('p,'t) enet | wf_enet N} ;
       hom := \N1 N2. {f | is_enmor N1 N2 f} ;
       id := \N. enmor_id N ;
       comp := \N1 N2 N3 g f. enmor_comp N1 g f |>
End

(* aux for 4.20: ElemNets is a category *)
Theorem fagt_4_20_aux_cat:
  is_category (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat)
Proof
  rw[fagt_2_10_def, ElemNets_def]
  >- (rw[fagt_4_20_u1_enmor_def, enmor_id_def, restrict_def] >>
      fs[fagt_4_20_u1_def, SUBSET_DEF, EXTENSION] >> metis_tac[])
  >- (fs[fagt_4_20_u1_enmor_def, enmor_comp_def, restrict_def] >>
      rw[] >> fs[fagt_4_20_u1_def]
      >- (`IMAGE (\p. if p IN A.places then g.fP (f.fP p) else ARB) (A.pre tr) =
           IMAGE g.fP (IMAGE f.fP (A.pre tr))` suffices_by metis_tac[] >>
          rw[EXTENSION] >> metis_tac[SUBSET_DEF])
      >> `IMAGE (\p. if p IN A.places then g.fP (f.fP p) else ARB) (A.post tr) =
          IMAGE g.fP (IMAGE f.fP (A.post tr))` suffices_by metis_tac[] >>
      rw[EXTENSION] >> metis_tac[SUBSET_DEF])
  >- (fs[fagt_4_20_u1_enmor_def] >>
      rw[enmor_comp_def, restrict_def, FUN_EQ_THM] >> rw[])
  >- (fs[fagt_4_20_u1_enmor_def] >>
      rw[enmor_comp_def, enmor_id_def, restrict_def, FUN_EQ_THM,
         fetch "hlr4_6" "enmor_component_equality"] >> rw[] >> metis_tac[])
  >> fs[fagt_4_20_u1_enmor_def, fagt_4_20_u1_def] >>
  rw[enmor_comp_def, enmor_id_def, restrict_def, FUN_EQ_THM,
     fetch "hlr4_6" "enmor_component_equality"] >> rw[] >> metis_tac[]
QED
