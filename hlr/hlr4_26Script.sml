Theory hlr4_26

Ancestors hlr4_13 hlr4_26c1 hlr4_26c7 hlr4_26c13 hlr4_26c16 hlr4_26c17 hlr4_26c18 hlr4_26c23 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Thm 4.26 p96 l41 | deps: Def 4.1, Def 4.9, Def 4.10-u1, Def 4.13, Fact 4.27, Fact 2.27, Lem A.21, Def A.17, Def A.20, Def A.22, Def A.9, Def A.12 | proof: book *)
Theorem fagt_4_26:
  (* item 1: pushouts along M-morphisms are pullbacks *)
  (!(Cat : ('o,'m) cat) M A B Cc D k l u s.
     is_category Cat /\ is_weak_adhesive_hlr_category Cat M /\
     is_pushout Cat (A,B,Cc,D) (k,l) (u,s) /\ k IN M ==>
     is_pullback Cat (A,B,Cc,D) (u,s) (k,l)) /\
  (* item 2: M pushout-pullback decomposition *)
  (!(Cat : ('o,'m) cat) M A B Cc D E F k l s u r v w.
     is_category Cat /\ is_weak_adhesive_hlr_category Cat M /\
     A IN Cat.obj /\ B IN Cat.obj /\ Cc IN Cat.obj /\ D IN Cat.obj /\
     E IN Cat.obj /\ F IN Cat.obj /\
     k IN Cat.hom A B /\ l IN Cat.hom A Cc /\ s IN Cat.hom B D /\
     u IN Cat.hom Cc D /\ r IN Cat.hom B E /\ v IN Cat.hom E F /\
     w IN Cat.hom D F /\
     Cat.comp A B D s k = Cat.comp A Cc D u l /\
     Cat.comp B E F v r = Cat.comp B D F w s /\
     is_pushout Cat (A,E,Cc,F) (Cat.comp A B E r k, l)
       (Cat.comp Cc D F w u, v) /\
     is_pullback Cat (B,E,D,F) (w,v) (r,s) /\
     w IN M /\ (l IN M \/ k IN M) ==>
     is_pushout Cat (A,B,Cc,D) (k,l) (u,s) /\
     is_pushout Cat (B,E,D,F) (r,s) (w,v) /\
     is_pullback Cat (A,B,Cc,D) (u,s) (k,l) /\
     is_pullback Cat (B,E,D,F) (w,v) (r,s)) /\
  (* item 3: cube pushout-pullback lemma *)
  (!(Cat : ('o,'m) cat) M A B Cc D A' B' Cc' D' m f n g m' f' n' g' a b c d.
     is_category Cat /\ is_weak_adhesive_hlr_category Cat M /\
     A IN Cat.obj /\ B IN Cat.obj /\ Cc IN Cat.obj /\ D IN Cat.obj /\
     A' IN Cat.obj /\ B' IN Cat.obj /\ Cc' IN Cat.obj /\ D' IN Cat.obj /\
     m IN Cat.hom A B /\ f IN Cat.hom A Cc /\ n IN Cat.hom Cc D /\
     g IN Cat.hom B D /\
     m' IN Cat.hom A' B' /\ f' IN Cat.hom A' Cc' /\ n' IN Cat.hom Cc' D' /\
     g' IN Cat.hom B' D' /\
     a IN Cat.hom A' A /\ b IN Cat.hom B' B /\ c IN Cat.hom Cc' Cc /\
     d IN Cat.hom D' D /\
     Cat.comp A B D g m = Cat.comp A Cc D n f /\
     Cat.comp A' B' D' g' m' = Cat.comp A' Cc' D' n' f' /\
     Cat.comp A' A B m a = Cat.comp A' B' B b m' /\
     Cat.comp A' A Cc f a = Cat.comp A' Cc' Cc c f' /\
     Cat.comp Cc' Cc D n c = Cat.comp Cc' D' D d n' /\
     Cat.comp B' B D g b = Cat.comp B' D' D d g' /\
     m IN M /\ f IN M /\ n IN M /\ g IN M /\
     m' IN M /\ f' IN M /\ n' IN M /\ g' IN M /\
     is_pullback Cat (A',B',Cc',D') (n',g') (m',f') /\
     is_pushout Cat (Cc',D',Cc,D) (n',c) (n,d) /\
     is_pushout Cat (B',D',B,D) (g',b) (g,d) ==>
     (is_pullback Cat (A,B,Cc,D) (n,g) (m,f) <=>
      is_pushout Cat (A',Cc',A,Cc) (f',a) (f,c) /\
      is_pushout Cat (A',B',A,B) (m',a) (m,b))) /\
  (* item 4: uniqueness of pushout complements *)
  (!(Cat : ('o,'m) cat) M A B Cc C' D k l s u l' u'.
     is_category Cat /\ is_weak_adhesive_hlr_category Cat M /\
     A IN Cat.obj /\ B IN Cat.obj /\ Cc IN Cat.obj /\ C' IN Cat.obj /\
     D IN Cat.obj /\
     k IN Cat.hom A B /\ l IN Cat.hom A Cc /\ s IN Cat.hom B D /\
     u IN Cat.hom Cc D /\ l' IN Cat.hom A C' /\ u' IN Cat.hom C' D /\
     is_pushout Cat (A,B,Cc,D) (k,l) (u,s) /\
     is_pushout Cat (A,B,C',D) (k,l') (u',s) /\
     k IN M ==>
     ?i. iso Cat Cc C' i /\
         Cat.comp A Cc C' i l = l' /\
         Cat.comp Cc C' D u' i = u)
Proof
  rpt conj_tac
  >- (rpt strip_tac >>
      `is_pushout Cat (A,Cc,B,D) (l,k) (s,u)` by
        metis_tac[fagt_4_26_c1] >>
      `is_pullback Cat (A,Cc,B,D) (s,u) (l,k)` by
        (irule fagt_4_26_c7 >> simp[] >> qexists_tac `M` >> simp[]) >>
      metis_tac[fagt_4_26_c1])
  >- (rpt gen_tac >> strip_tac >> irule fagt_4_26_c13 >> simp[] >>
      qexists_tac `M` >> simp[])
  >- (rpt gen_tac >> strip_tac >> eq_tac
      >- (strip_tac >> conj_tac
          >- (irule fagt_4_26_c16 >> simp[] >>
              qexistsl_tac [`B`,`B'`,`D`,`D'`,`M`,`b`,`d`,`g`,`g'`,`m`,`m'`,`n`,`n'`] >>
              simp[])
          >> irule fagt_4_26_c17 >> simp[] >>
          qexistsl_tac [`Cc`,`Cc'`,`D`,`D'`,`M`,`c`,`d`,`f`,`f'`,`g`,`g'`,`n`,`n'`] >>
          simp[])
      >> strip_tac >> irule fagt_4_26_c18 >> simp[] >>
      qexistsl_tac [`A'`,`B'`,`Cc'`,`D'`,`M`,`a`,`b`,`c`,`d`,`f'`,`g'`,`m'`,`n'`] >>
      simp[])
  >> rpt gen_tac >> strip_tac >> irule fagt_4_26_c23 >> simp[] >>
  qexistsl_tac [`B`,`M`,`k`,`s`] >> simp[]
QED
