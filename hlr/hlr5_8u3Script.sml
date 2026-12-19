Theory hlr5_8u3

Ancestors hlr5_2 hlr5_1 catA_1 pred_set

(* Constr 5.8-u3 p108 l27 | deps: Def 5.1, Def 5.2 | proof: book *)
Definition fagt_5_8_u3_def:
  is_param_passing C M (SD,D,QD,SN,N,QN) (sl,sr,h,sn,qn,ql,qr) <=>
    is_production C M SD D QD sl sr /\
    SN IN C.obj /\ N IN C.obj /\ QN IN C.obj /\
    h IN C.hom D N /\
    is_pushout C (D,SD,N,SN) (sl,h) (sn,qn) /\
    is_pushout C (D,QD,N,QN) (sr,h) (ql,qr)
End
