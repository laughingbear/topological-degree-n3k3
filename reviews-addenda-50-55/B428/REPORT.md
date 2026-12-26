# B428 second reading of P802 and P821
Verdicts, repairs and overstatements (full text also in the hand-back message)

P802
- Lemma Q: CORRECT AFTER REPAIR. ceil(2rR) half-open intervals of length 1/(rR) miss the end point 1 when 2rR is an integer. Repair: |d|_1 argument, d=beta_k-beta_l: since alphas lie in [0,R]^r, 1<=alpha_l.d<=R*sum d+, 1<=alpha_k.(-d)<=R*sum d-, so |d|_1>=2/R. Half-open cubes of side 2/(rR): two points in one cube have |d|_1<2/R. So m<=(floor(rR)+1)^r <= ceil(2rR)^r for m>=2 (then R>=1, rR>=1). m=1 trivial.
- Corollary: CORRECT, even R>=(M^(1/4)-1)/4. Needs strict faces (functional zero only at the three corners).
- One row allows R ~ m: verified (|x-y|^2 on g x g points, rank 4, R=2(g-1)^2), functionals and c-points only.
- 6x6 sign-nonsingular: now PROVED for all grids (all 38760 0/1 matrices with distinct rows of exactly 3 ones: none SNS; monotone).
- Lemma S: tool, GAP as stated; repaired statement proved, tested exactly 2x2,2x3,3x3 -> +1 row.
- Lemma O: first sentence PROVED; K_(3,3) sentence GAP, repaired version proved.
- |d|<=F/2 CORRECT; O(V) for grids WRONG as deduction (only 3 x m style sparse); half of the pairs CORRECT; stacking CORRECT; example V=63 not rebuilt, own examples V=27,F=81,|d|=21 etc.
- Rebuilt EXACT: STS7, Z3, Z4, Z2xZ2, STS9, Z5 (cyclic).
P821
- Theorem 1 CORRECT (cited: R1, R3, P672, P677). Section 2 CORRECT AFTER REPAIR (S non-empty, V large).
Programs: prog/ ; certificates prog/cert_*.txt
