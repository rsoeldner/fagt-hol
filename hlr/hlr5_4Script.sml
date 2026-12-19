Theory hlr5_4

Ancestors hlr5_2 hlr5_1 hlr4_13 hlr4_4 catA_1 pred_set

(* Def 5.4 p102 l39 | deps: Def 5.1, Def 4.9, Def 4.13 | proof: book *)
Definition fagt_5_4_ahs_def:
  is_ahs C M P <=>
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    (!L K R l r. (L,K,R,l,r) IN P ==> is_production C M L K R l r)
End

(* aux for 5.4: transformations using only productions from P (Def 5.2, Def 3.4) *)
Inductive is_transformation_P:
  (!C M P G G'. G IN C.obj /\ G' IN C.obj /\ objs_iso C G G' ==>
     is_transformation_P C M P G G') /\
  (!C M P G H H' p D d.
     p IN P /\ is_direct_trans C M p (G,D,H) d /\
     is_transformation_P C M P H H' ==> is_transformation_P C M P G H')
End

(* Def 5.4 p102 l45 | deps: Def 5.4, Def 5.2 | proof: book *)
Definition fagt_5_4_def:
  ahg_language C M P S = {G | is_transformation_P C M P S G}
End

(* Def 5.4 p102 l42 | deps: Def 5.4 | proof: book *)
Definition fagt_5_4_ahg_def:
  is_ahg C M P S <=> is_ahs C M P /\ S IN C.obj
End
