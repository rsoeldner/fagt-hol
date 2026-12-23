Theory case13_24

Ancestors case13_24u1 case13_23 case13_22 case13_16 pred_set

(* aux for 13.24: every production of P-hat lies over a production of P *)
Theorem fagt_13_24_aux_1:
  !SIG Sd TG Ig A P p t NACbar.
    (p,t,NACbar) IN atgi_phat SIG Sd TG Ig A P ==> p IN P
Proof
  rw[fagt_13_24_u1_def] >> gvs[]
QED
