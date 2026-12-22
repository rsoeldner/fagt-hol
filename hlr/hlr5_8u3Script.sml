Theory hlr5_8u3

Ancestors hlr5_2 hlr5_1 catA_1 pred_set

(* aux for 5.8-u3: the two parameter-passing pushouts (1), (2) along h form a direct transformation *)
Theorem fagt_5_8_u3_aux_trans:
  !(C : ('o,'m) cat) M SD D QD SN N QN sl sr h sn ql qn qr.
    is_production C M SD D QD sl sr /\
    SN IN C.obj /\ N IN C.obj /\ QN IN C.obj /\
    h IN C.hom D N /\ sn IN C.hom SD SN /\ ql IN C.hom QD QN /\
    qn IN C.hom N SN /\ qr IN C.hom N QN /\
    is_pushout C (D,SD,N,SN) (sl,h) (qn,sn) /\
    is_pushout C (D,QD,N,QN) (sr,h) (qr,ql) ==>
    is_direct_trans C M (SD,D,QD,sl,sr) (SN,N,QN) (sn,h,ql,qn,qr)
Proof
  rw[fagt_5_2_def]
QED

(* Constr 5.8-u3 p108 l27 | deps: Def 5.1, Def 5.2 | proof: book *)
Definition fagt_5_8_u3_def:
  stack_queue_trans C M (SD,D,QD,SN,N,QN) (sl,sr,h,sn,ql,qn,qr) <=>
    is_production C M SD D QD sl sr /\
    is_direct_trans C M (SD,D,QD,sl,sr) (SN,N,QN) (sn,h,ql,qn,qr)
End
