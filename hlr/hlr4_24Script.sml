Theory hlr4_24

Ancestors hlr4_24u1 hlr4_19a hlr4_6 catA_1 pred_set

(* aux for 4.24: the category Spec of algebraic specifications; objects are pairs (SIG,E), morphisms are the signature morphisms that are specification morphisms *)
Definition Spec_def:
  Spec =
    <| obj := {SP | is_spec SP} ;
       hom := \SP1 SP2. {f | is_spec_mor SP1 SP2 f} ;
       id := \SP. Sig.id (FST SP) ;
       comp := \SP1 SP2 SP3 g f. Sig.comp (FST SP1) (FST SP2) (FST SP3) g f |>
End

(* aux for 4.24: objects and morphisms of Spec *)
Theorem fagt_4_24_aux_1:
  (!SP. SP IN Spec.obj <=> is_spec SP) /\
  (!SP SP' f. f IN Spec.hom SP SP' <=> is_spec_mor SP SP' f)
Proof
  simp[Spec_def]
QED
