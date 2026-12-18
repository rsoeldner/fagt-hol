Theory algB_6

Ancestors algB_1 catA_1 pred_set

(* Def B.6 p354 l45 | deps: Def B.1, Def B.4, Def A.1 | proof: book *)
Definition fagt_B_6_def:
  Sig =
    <| obj := {SIG : ('s,'o) alg_sig | wf_sig SIG};
       hom := \S1 S2. {(hS, hOP) | is_sig_morph S1 S2 hS hOP};
       id := \SIG. ((\s. if s IN SIG.sorts then s else ARB),
                    \op. if op IN sig_ops SIG then op else ARB);
       comp := \S1 S2 S3 g f.
                 ((\s. if s IN S1.sorts then (FST g) ((FST f) s) else ARB),
                  \op. if op IN sig_ops S1 then (SND g) ((SND f) op) else ARB) |>
End
