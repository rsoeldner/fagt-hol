# Book misprints and errors

One row per issue labelled `book-misprint` (`gh issue list --label book-misprint --state all`).
The issue body, section "Book misprints", has the full note. Statements are transcribed
faithfully; `statement_public` carries the correction unless the last column says otherwise.

| Issue | Item | Book prints | We prove / use instead |
|---|---|---|---|
| #21 | 2.17 | proof: s_D, t_D induced by universal property of the edge set E_D | slip swapped with 2.23; statement unaffected |
| #22 | 2.18-u1 | "eqivalence" | "equivalence" |
| #25 | 2.23 | proof: s_A, t_A induced by universal property of the node set V_A | mirror slip of 2.17; statement unaffected |
| #28 | 2.25-c2 | Graphs_GT | Graphs_TG |
| #88 | 3.51-c2 | P(x_1, x_2) | P(x_1, y_1) |
| #104 | A.8 | OB_{C^op} | Ob_{C^op} |
| #121 | 4.2 | m(a') ≠ p_2; parenthesis set as subscript | m'(a') ≠ p_1 and ≠ p_2; k(p_2); transcribed as printed |
| #123 | 4.3-c2 | jointly surjective pair m', g' (different codomains) | g', n' (by Rem 2.25) |
| #136 | 4.26 | id_c | id_C |
| #160 | 5.23 | system with start object S; c_1, c_2 over k; "E-related" for a direct step | AHS = (C, M, P); k_1, k_2; direct transformation via p_1 *_E p_2 (proof text) |
| #174 | 6.3 | "inital pushout" | "initial pushout" |
| #175 | 6.4 | "pushouts,a match" | space restored |
| #178 | 6.5-u2 | stray ".then also" | sentence ends at "over d in M" |
| #179 | 6.5 | stray ".then also" | same |
| #180 | 6.7 | id'_{G_0} | id_{G_0'} |
| #185 | 3.27-u1 | "production" | "productions" |
| #189 | 6.16 | diagram labels (1)/(2) swapped in proof; letter h reused | proof's (1) = statement's (2); rename h |
| #202 | 6.26 | "Confluence.:" | colon dropped |
| #208 | 6.28 | p_1,m_2 on left arrow; "extension the diagrams" | p_1,m_1; "the extension diagrams" |
| #212 | A.25 | lead-in: "last square is a pushout" | pullback (outside lemma) |
| #213 | A.26 | morphism [f,g] without "unique" | "unique" added |
| #226 | 7.6 | M'' ; sentence copied from Def 7.2 | M'; "satisfiability of arbitrary application conditions" |
| #238 | 7.16 | I constructed | I' ⊆ I |
| #239 | 7.17 | solid Z_i → D also named z; uses Thm 6.18 (s ∈ M) | z' with z = z'∘z_i; Rem 6.19 (s ∈ M') added to deps |
| #246 | 7.23 | no hypothesis that atomic constraints PC(a) have a ∈ M | statement_public adds: c built from atomic constraints PC(a) with a in M |
| #252 | A.29 | proof: i_{A_2} for i_{A_1}; h for h_1; label (1) on square (3) | corrected readings (proof text only) |
| #253 | 5.18 | proof part 1: primes swapped on m_2 / m_2' | as in the theorem's diagram |
| #271 | A.37 | α_a | α_A |
| #272 | A.40-u1 | λ_i ≥ 0 in set, λ_i > 0 in normal form | λ_i > 0 (corrected in statement_public; item reopened to re-check the proof) |
| #277 | A.46 | F(G)(v)=V, F(G)(v')=E; "amd"; F^{-1} without target; Id_{catGraphs} | v ↦ E, v' ↦ V; "and"; F^{-1}: [S,Sets] → Graphs; Id_{Graphs} |
| #302 | A.14 | "slice category" in last bullet | "coslice category" |
| #304 | A.23 | op : s_1 … s_2 → s; comma missing | s_1 … s_n → s; ((x_1,y_1),…,(x_n,y_n)) |
| #305 | 4.15 | words in math mode; "(weak) adhesive category" in proof item 1 | M-functor transformations; "(weak) adhesive HLR category" |
| #309 | 3.27-c1 | "direct typed graph production" | "transformation" |
| #332 | 4.18 | "Fact 4.15 item 3" | "Theorem 4.15, item 3" |
| #340 | A.39 | claim P preserves pullbacks (false: uniqueness fails) | book error (counterexample in issue: only a weak pullback); statement_public: P preserves pullbacks along injective maps (f_1 or f_2 injective) |
| #341 | 4.20 | (ElemNets, M) is an adhesive HLR category (false: the proof uses Lem A.39 for all pullbacks) | book error: a pushout along M that is not a VK square (`fagt_4_20_aux_12`); statement in the issue: weak adhesive HLR category, but not an adhesive HLR category (`fagt_4_20` states both) |
| #342 | 4.11-c4 | ElemNets listed among the adhesive HLR categories | book error, same as 4.20 (#341); statement in the issue: weak adhesive HLR category, but not adhesive HLR |
| #343 | A.40 | λ_i ≥ 0; "λ_j^1 ≠ o" | λ_i > 0 (corrected in statement_public); ≠ 0 |
| #353 | A.24 | "Remark 4.21"; ⊆ P_A^{n+m}; g(t_C)=T; missing T-subscripts; [l] for [s] | Remark 4.22; ∈; g(t_C)=t; f'_T, g'_T; [s] |
| #369 | 8.12 | t_1, t_2 | t^1, t^2 |
| #372 | 8.14 | pullback of f, g with f ∈ M | of f', g' with f' ∈ M |
| #379 | 10.5 | labels b/c and f/g swapped; square labelled (1) | b : B → G, c : C → H, g : B → C, f : G → H; square (2) |
| #382 | 11.3 | E_j^{TG} inconsistent | E_j^{TG} ⊆ S_E in both bullets |
| #387 | 11.7 | "homorphisms" | "homomorphisms" |
| #388 | 11.8 | d ∈ D_S | d ∈ D_s |
| #394 | 11.12 | f_{D_1}; ID vs Id; wrong Def 8.10 reference; M_1 on Sets | f_{D_s}; same subcategory; Def 8.4; injective functions |
| #398 | 11.17 | garbled "AGSIG and (AGraphs_ATG, M) are well structured" | (AGSIG-Alg, M) with AGSIG well structured, and (AGraphs_ATG, M), have initial pushouts |
| #399 | 12.1-u1 | "M' = all morphisms, i.e. M' = M" | four choices: all morphisms, M, M'_1, M'_2 (context only) |
| #410 | 13.4 | source_1/target_1, … indexed 1,2,3 | 1,2,3 mean G, NA, EA |
| #415 | 13.8 | type : AG → ATG | type : AG → ATGI |
| #417 | 13.10 | V_NA component; tar_3; extra ")"; stray ".,", | u_{ATG,V_D}(n_2); tar_EA; parens and chain fixed (as printed in statement) |
| #419 | 13.12-u1 | u_ATG ∘ type | u_ATG ∘ \overline{type} |
| #421 | 13.13 | f : G_3 → ATG; "Thm 13.12" for pushout (2'); item 2: type_H unique "such that (6') and (7') commute" | ATGI; item 1 of the lemma (proof text); type_H unique with (7') and type_H ∘ m' = type_R, as the proof's (8') (false with (7') alone: `fagt_13_13_aux_cex2`) |
| #426 | B.12-u1 | ladd, first | ladd_Z, first_Z |
| #444 | 9.7 | p = (L ← K → K) | p = (L ← K → R) |
| #445 | 9.8 | m_{E_NA}(a), m_{E_G}(a), m_{E_EA}(a) ill-typed; unbalanced parenthesis in DP_{E_G} | m_{V_G}(a) in DP_{V_G}, m_{E_G}(a) in DP_{E_G}; parenthesis closed |
| #455 | 10.1 | id'_{G_0} | id_{G'_0} |
| #456 | 10.2 | AGraph_ATG; refers to Def 9.4 | AGraphs_ATG; Def 9.2 (Def 9.4 stays in cites) |
| #462 | 10.5-u1 | f_{E_G}(a), f_{E_NA}(a), f_{E_EA}(a) for a node/edge of G | f_{V_G}(a) (twice), f_{V_G}(a), f_{E_G}(a) |
| #468 | 10.13 | E'–M' pair factorization in Section 9.3 | Section 9.4 (outside definition) |
| #476 | 12.4 | M'' | M' |
| #492 | 12.22 | "c_k is finitary"; "After step n" | finite; "after step k_0" (proof text) |
| #495 | 12.24 | arrow L → G_0 labelled m_1 | m_0 |
| #496 | 12.25 | c_r^k; "m ⊨ NAC"; "After step n" | c_p^k; m_k ⊨ NAC; "after step k_0" |
| #499 | 3.37 | missing space after "4." | space restored |
| #1388 | 2.26 | "the pullback object D is constructed as D = {(5,1),(5,2),(6,3)}" | pullback object A (D is the given codomain) |
| #1390 | A.31 | "In general, a coslice category has no initial object." (false) | id_X is initial in X\C for every C and X |
| #442 | 9.6-u1 | checkNewParameter: noOfPars = n−1 on R (not a DSIG term), n on L and on order | n+1 on L and on order, n on R (`mm_n1 = add(n, succ(zero))`) |
| #471 | 10.16-c2 | critical pairs (checkNewParameter, exchangeParameter): 5; (exchangeParameter, exchangeParameter): 11; total 22. The extra pairs come from matches identifying the two exchanged parameters, which in the language also identify their two deleted order edges | 4, 6 (ordered matches; 5 modulo swap), total 16. Such matches violate the identification condition, so they have no step; refuted by `fagt_10_16_c2_aux_noid` and `fagt_10_16_c2_aux_uniq` |
| #474 | 10.20-c1 | 22 critical pairs; case (1) joined by one addParameter step on each side (matches with numberOfPars one higher) | 16 pairs (10.16-c2); case (1): P1 =>aP X1 =>exch X <=aP P2, printed form refuted by `fagt_10_20_c1_aux_c1r` on an overlap over D |
| #963 | 12.10-c2 | acc_1 has five disjuncts T_11..T_15 (graph parts) | the list is incomplete for M'_2: node 6 can be identified with 2 or 3 while the two param edges stay parallel. `fagt_12_10_c2` proves the five and one such sixth member (`c1210_ti 6`) to be in `acc_quotients`; completeness of the longer list is not claimed |
| #48 | 3.17-c3 | p. 49: S =>(setFlag) G_1 =>(setTurn1) G_5 | G_2 as the target of setTurn1 (Ex 3.6) |
| #229 | 3.48-c2 | p. 69: N(x, ∧_{i∈I} x_i) ≡ ∧_{i∈I} P(x_i ∘ x, e) for all i ∈ I | only the i with x_i injective, as Fact 7.9 prints it (I'). The printed form is false; paper argument, not formalised: L empty, X two nodes, one C_1 with one node, x_1 : X → C_1, G one node. N holds (no injective X → G), P(x_1 ∘ x, e) fails (C_1 → G is injective) |
| #327 | 3.35-c2 | p. 62: all critical pairs of MutualExclusion are strictly confluent, so the system is locally confluent | false on all graphs typed over TG: refuted by `fagt_3_35_c2_aux_nlc` (local confluence) and `fagt_3_35_c2_aux_ncp` (critical pairs). `fagt_3_35_c2` proves confluence and local confluence on the graphs derivable from S |
| #198 | 6.21-c1 | p. 141: "We then have the following five critical pairs (up to isomorphism)" | the list is incomplete; `fagt_6_21_c1` proves only that the five are critical pairs. Checked on paper, not formalised: del1of2edges twice on three parallel edges a, b, c, with matches onto (a,b) and (b,c), is a further critical pair |
| #922 | 13.20 | p. 276: type_{D(,X}x′) | type_{D,X}(x′) |
| #925 | 13.22 | p. 278: item 2, parenthesis never closed; proof: t_{L,V_G}(x_2) | closed after "Lemma 13.20, item 1"; t_{K,V_G}(x_2) |
| #929 | 13.24 | pp. 280-281, proof: "Definition 13.18" for NAC-bar; type_G ∘ m; o : N → G | Definition 13.17; type_{G_1} ∘ m; o : N → G_1 |
| #932 | A.28-u1 | eval_A, eval_B on all terms of Σ(A+B); t = [x^A], t = [x^B] | eval_A only on terms over Σ and OP_A, eval_B over Σ and OP_B (statement_public keeps the printed wording); t = x^A, t = x^B |
| #937 | 9.22-u1 | p. 196: AG_1, AG_2 in the coproduct paragraph | AG^1, AG^2 |
| #938 | 9.22-u3 | p. 198, item 4: (e_1,e_2) ∈ E′_2, m ∈ M′_2 | E′_3, M′_3 |
| #939 | 9.23 | p. 200: m_{V_D} = (x_d) = d; x ∈ X_i. p. 201: "by tem 1"; e_1, e_2 | m_{V_D}(x_d) = d; X^i; "by item 1"; e^1, e^2 |
| #941 | 11.16 | p. 235: "commmutative"; proof: a square with one bijective side is a pushout | "commutative"; the opposite side must be bijective too, which holds there; statement unaffected |
| #945 | 11.14 | wrong lemma cited for the completeness of critical pairs | Lemma 10.14 |
| #949 | 9.26 | p. 203, triangle: p_1 *_D p_2 | p_1 *_E p_2 |
| #959 | 12.7-u2 | p. 243: "Theorem 12.8" twice | Theorem 12.9 |
| #960 | 12.8 | the identity for I = ∅ is printed for the whole conjunction, but I depends on S | it holds for each S with I = ∅ (statement_public keeps the printed wording) |
