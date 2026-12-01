# Referee report: review-sparse-2026-12-01 ("The depth law for sparse vertex sets")

Referee: cold review, 2026-12-01. No contact with the authors. All code in `own/` was written from CLAIMS.md section 0
only; nothing from the bundle's `code/` is reused, except that two certificate scripts call the bundle's `real.degs` as
a second opinion on a degree.

**Bottom line.** Lemma F, Lemma X, Theorem P and the Corollary are correct. I found no error in the three proofs and no
counterexample in about 3.6 million exact tests of Theorem P and 10.9 million of Lemma X (V = 6..14, every sparse set
on every map), nor by hill-climbing. The errors are around the theorem, not in it: **the depth law (H) as stated in
section 0 is false** (it needs the range h ≤ b + 1; explicit counterexample at V = 8, h = 4), one sentence of
section 4 is false at h = V/2, and a few statements in section 5 are not supported by the bundle's own logs.

## 1. Summary table

| # | Claim | Verdict | One line |
|---|---|---|---|
| 1 | Lemma F | CONFIRMED | Both determinant identities and the permutation sign are right, including the closing edge. |
| 2 | Lemma X | CONFIRMED | Proof checked line by line; all edge cases hold; 10.9 M exact tests, 0 failures; tight on real maps. |
| 3 | Theorem P | CONFIRMED | Key step and the "no face of size ≥ 3" claim are right; 3.6 M exact tests, 0 failures. |
| 4 | Corollary | CONFIRMED WITH CORRECTIONS | Formulas right. "This is (H), for every h" is only true because sparse forces h ≤ b + 1. |
| 5 | Section 0, statement of (H) | REFUTED as stated | No range for h is given. V = 8, h = 4: a map with deg 3 and a half-space set of size 4, f = 2. |
| 6 | Section 3, consistency statements | CONFIRMED (arithmetic) | Cross-references to earlier documents could not be checked. |
| 7 | Section 4, bullet 3 (even V) | REFUTED at h = V/2 | The "missing ⌊h/2⌋" cannot be fully recovered: sparse half-space set {0,2,4,6}, V = 8, deg 3 > f = 2. |
| 8 | Section 5 S, table | CONFIRMED | All 55 table entries match the logs; 44 of 55 logs re-run, identical. |
| 9 | Section 5 S, encoding (`pat.py`) | CONFIRMED WITH CORRECTIONS | Lattice demand is sound, but relies on Lemma W at pattern level, which is not justified in the text. |
| 10 | Section 5 S, readings | CONFIRMED WITH CORRECTIONS | Counts right. "Three consecutive, V = 15: ≤ 2b − 1" is not in the logs (true; I recomputed it). |
| 11 | Section 5 L | CONFIRMED | Re-run V = 7..10 identical to the bundle log. |
| 12 | Section 5 R | CONFIRMED WITH CORRECTIONS | Numbers match the logs. "Recomputed with a second test vector" is not true of the logged runs. |
| 13 | Section 6, half-space set of size b + 1 | CONFIRMED | Correct for odd V as argued (one genericity detail). |
| 14 | Section 6, block version of Lemma X | No counterexample | 56 M exact tests on real maps, V = 6..14, plus hill-climbing; tight. Proof sketch does not extend as written. |
| 15 | Novelty | Not found in the literature | Closest: Bihan, arXiv 2610.29808 and 2611.34336. |

## 2. Details per claim

### Lemma F — CONFIRMED
- Substitution: C_{y+1} = −(αC_{y−1} + βC_j + γC_{j+1} + δC_y). In det(C_{y−1}, C_y, C_j, C_{y+1}) only the C_{j+1} term
  survives, giving −γ·det(y−1, y, j, j+1). In det(C_{y−1}, C_y, C_{j+1}, C_{y+1}) only the C_j term survives, giving
  −β·det(y−1, y, j+1, j) = +β·det(y−1, y, j, j+1). Both as written.
- Permutation sign: the facet order is (i, i+1, j, j+1) with indices mod V. Swapping the two edges is an even
  permutation, so (y−1, y, j, j+1) has sign s_G whichever edge the convention lists first.
- Closing edge: if y = 0 the edge is written (V−1, 0) = (y−1, y); if j = V−1 the slot is (V−1, 0) = (j, j+1). In both
  cases the formal order is the one in the lemma. (Relative to *sorted* order a wrap facet has the opposite sign, but
  the lemma never uses sorted order.)
- I also checked that this sign convention is the consistent orientation: deg and all link degrees are independent of
  the test vector on all 30,785 maps.
- Numerical: 214,486 covering slots, s_G = τ_{j+1} = −τ_j every time; fold rule and 2|w_y| ≤ V − 3 never violated.

### Lemma X — CONFIRMED
Checked each step.
- Step 1 (slot without X vertex): the cone condition uses only C_{y−1}, C_j, C_{j+1}, C_y, C_{y+1}; none is negated. Right.
- Step 2 (slot with one X vertex): Lemma F applied in C′ gives s′_G = ε τ′_v = ε τ_v, and s′_G = −s_G, so it cannot cover
  in both. Right. (Even more directly: the coefficient at x changes sign.)
- Step 3: right, because τ_j is unchanged for j ∉ X.
- Ends of the path: if X contains y+2 (or y−2) there is no segment before it; the slot (y+2, y+3) goes to the segment
  starting at y+3, which exists and is not in X because X is sparse and V ≥ 6. Right.
- Segments of length 1: the list is [(x, v_1)], [(v_1, x′)]; the two end slots share v_1. One active: ±1, one vertex.
  Both active: 1 − 1 = 0. Right.
- Run sums: only inner slots: alternating ±2, sum 0 or ±2, r + 1 ≥ 2 vertices. One end slot: 1 − 2 + 2 − … = ±1 for every
  r, r ≥ 1 vertices. Both end slots (L + 1 slots): 1 − 2 + … ∓ 1 = 0 for L odd and L even (checked both parities).
- Disjointness of runs: an inactive slot (v_k, v_{k+1}) puts v_k in the earlier run and v_{k+1} in the later one. Right.
- Numerical: every y and every sparse X ⊆ {y+2..y−2} on every map: 10,922,480 tests, 0 failures. Equality occurs for
  every (V, |X|), V = 6..14, so the lemma is tight on real maps. Hill-climbing never exceeded the bound.

### Theorem P — CONFIRMED
- "A sparse U contains no face with 3 or more vertices": a face of size ≥ 3 lies in {i, i+1, j, j+1}; any 3 of these
  4 vertices contain i, i+1 or j, j+1. Right. Every pair is an edge, so (A1) gives S(U) = Σ w_y − Σ w_xy. Tested directly.
- Key step w_y(C^(X)) − w_y(C) = −Σ_{x∈X} w_xy: by (W) w_y is a sum over slots; a slot's contribution depends only on
  which of its own two vertices are negated (y−1, y, y+1 are not in X); no slot holds two vertices of X; so the change
  is additive over x ∈ X, and each single change is −w_xy by (A1). Right. Tested for every (y, sparse X): 0 failures.
  For non-sparse X the same identity fails in 33.5 M of 56.3 M cases, so sparseness is really used here.
- Double count: Σ_y [2w_y − Σ_{x≠y} w_xy] = 2Σ w_y − 2Σ_pairs w_xy = 2S(U). Right.
- Numerical: every sparse U on every map, V = 6..14: 3,561,765 tests, 0 failures. V = 6 and V = 7 are included
  (the bundle starts at V = 7). Hill-climbing on max |S(U)| per (V, h): no violation.
- Sharpness on real maps (mine): equality for all h at V ≤ 9; V = 10: h = 1, 2, 3, 5; V = 11: all h; V = 12: h = 1, 6;
  V = 13: h = 1..4; V = 14: h = 1, 7. So also for h = V/2 at even V = 8..14, which the bundle did not see.

### Corollary — CONFIRMED WITH CORRECTIONS
- (A2) is used correctly. V = 2b+3: h(2b+1−h)/2 = hb − h(h−1)/2. V = 2b+4: h(2b+2−h)/2 = hb − h(h−1)/2 + h/2 = f_b(h) + h/2,
  floor f_b(h) + ⌊h/2⌋. Both right.
- Correction: "This is (H), for every h" should read "for every h for which a sparse set exists, h ≤ b + 1". See 3.1.
- Numerical: 53,747 maps-with-a-sparse-half-space-set tests, 0 failures; a constrained hill-climb (U fixed as a
  half-space set) never exceeded the bound.

### Section 3 consistency statements — CONFIRMED (arithmetic only)
h = 1 → b. h = 2 → V − 4 = 2b − 1 (odd), 2b (even). h = 3, even V → ⌊3(2b−1)/2⌋ = 3b − 2. h = b + 1, odd V →
b(b+1)/2 = (V−1)(V−3)/8. All right. On real maps I see, for pairs at even V, 2b at even distance and 2b − 1 at odd
distance (V = 8, 10), in line with "attained at even distance". I could not check that these agree with "Theorem 1",
"Proposition 1", "Theorems 3, 4" or "the referee's finding of 11-30": those documents are not in the bundle.

### Section 5 — see 3.3 to 3.6 below.

### Section 6
- *Half-space set of size b + 1 at odd V*: correct. Take a generic path of functionals from ℓ to −ℓ; two vectors are
  never on the hyperplane at the same time (codimension 2), so the size changes by ±1, from h to V − h. One of these is
  ≤ (V−1)/2 = b + 1 and the other ≥ b + 2, so b + 1 occurs. The write-up should say "generic path". At even V the
  argument gives size V/2 = b + 2, not b + 1 (and b + 1 can fail to occur), so the reduction is odd-V only, as stated.
- *Block version*: on real maps, every y and every non-sparse X disjoint from {y, y±1}: 56,293,620 tests, V = 6..14,
  0 violations of |w_y(C) + w_y(C^(X))| ≤ V − 3 − blocks(X); equality found at every V = 6..14. The bundle's solver
  check (V = 8..11) re-runs identically.
- *The proof sketch*: "a slot with two negated vertices covers in at most one of the two maps" is right (both
  coefficients change sign). "With opposite signs" has no clear meaning: such a slot has s′_G = s_G and never covers in
  both maps. More important, step 3 of Lemma X does not carry over: for a shared vertex j ∈ X, Lemma F gives signs τ_j
  and −τ′_j = +τ_j when the two slots are active in different maps, so neighbouring active slots across a negated
  vertex can have the SAME sign. The run accounting has to be redone for blocks; it is not a routine extension.

### Novelty
I found no earlier statement of Lemma X or Theorem P. The setting is that of F. Bihan, "Topological degree of sparse
polynomial maps" (arXiv:2610.29808) and "Descartes' rule of signs for the topological degree" (arXiv:2611.34336). The
second paper bounds |deg| by half-counts of sign changes and by ½·min(M(n,N), M(k,N)), and lists the maximal degree
for n, k ≥ 3 as open; it has no statement about negating columns, link degrees or sparse vertex sets. Lemma W (fold
rule, |w_y| ≤ half the path) is the same mechanism as Bihan's two-variable rule "|deg| ≤ half the cyclic sign changes"
applied to a link. A different problem with a similar flavour: maximal degree of simplicial maps from cyclic polytope
boundaries (arXiv:2512.01137, appendix). Limits of this search are in section 4.

## 3. Errors, gaps and unclear statements (most serious first)

**3.1 The depth law (H) is false as stated in section 0 (no range for h).** "A half-space set of size h forces
|deg C| ≤ f_b(h)" fails for h ≥ b + 2.
- Certificate (`own/out/cert_H.txt`), V = 8, b = 2: the integer map listed there has all 70 minors nonzero and
  deg C = 3 (five test vectors, two implementations). ℓ = (−4, −6, 2, 6) is positive exactly on U = {2, 3, 5, 7}.
  h = 4 = V/2 and f_2(4) = 2 < 3. Same at V = 10: deg −6, half-space set of size 5, f_3(5) = 5.
- This is not only "h > V/2 is weaker": h = V/2 is inside the range the readings treat as meaningful.
- For h > V/2 it is immediate: the complement of a half-space set is a half-space set (perturb ℓ), and
  f_b(V − 1) = −(b + 1) < 0. At V = 6 every map has a half-space set of size 3 and f_1(3) = 0.
- Consequences: (H) must be stated for 1 ≤ h ≤ b + 1. The table's "depth law" column lists values outside this range
  (V = 8: "2, 0" for h = 4, 5). Nothing in Lemma F, Lemma X, Theorem P or the Corollary depends on this.
- For h ≤ b + 1 I found no violation of (H): on the best map of a |deg| climb at each V = 6..14, every half-space
  set size where |deg| > f_b(h) was ≥ b + 2. This is weak evidence only; the climb does not reach (V−1)(V−3)/8 for V ≥ 8.

**3.2 Section 4, bullet 3 is false at h = V/2.** "For sparse half-space sets the missing ⌊h/2⌋ needs the half-space
beyond (A2)" suggests the bound f_b(h) holds there. Certificates (`own/out/cert_sparse.txt`): maps whose half-space
set is exactly the even vertices (ℓ = first coordinate), with |deg C| = 1, 3, 6 at V = 6, 8, 10, against
f = 0, 2, 5 (Corollary bound 1, 4, 7). So at h = V/2 at most part of ⌊h/2⌋ can be removed.

**3.3 The lattice demand in `pat.py` needs Lemma W at pattern level; the text does not prove it there.** The encoding
sets "deficit < 0" to False, for single fans and for partial paths. If some fan could have w > b for a free sign
pattern, the solver would report too small a maximum, and the table would no longer be an upper bound. Lemma F's proof
is linear algebra and does not apply to free signs. The gap closes: the two relevant literals (slot (j−1, j) with j−1
replaced by y+1, slot (j, j+1) with j+1 replaced by y+1) are the same variable {apex, y, j, y+1} with opposite
permutation signs, so the fold rule, hence w ≤ b, holds for every pattern, every N (also N ∋ y ± 1) and both fans.
Confirmed with my own encoder (`own/out/mypat.txt`, part A). With this, I checked the lattice clauses by hand
(a = 0 forces deficit_u ≤ d; a = d + 1 forces G[N∖u][d]; the middle clauses force a valid split) and found them sound
and complete. No other encoding mistake found in `fan`, `lit`, `types`, `best`.

**3.4 Thirteen survey entries are "None", which CLAIMS.md does not mention.** `best()` stops at
dmax = h(h−1)/2 + 2; for 13 types (all containing three consecutive vertices; V = 13, 15, 16) the log says
"max sum = h*b − None = ?". They are below the row maximum, so the table is unaffected. But:
- "Three consecutive vertices: |S| ≤ 2b − 1 (odd V) … V = 7..16" is **not supported by the logs at V = 15**: the log
  proves only ≤ 12, the claim is 11. (V = 13 and 16: the log gives the bound but not the value.)
- The statement is nevertheless true: `pat.py` with dmax = 9 gives 9, 11, 12 at V = 13, 15, 16, and my independent
  encoder gives the same (`own/out/mypat.txt`, part C).

**3.5 Section 5 R: "The degree and link degrees were recomputed with a second test vector" is not true of the logged
runs.** Only `real.py` does that. The two logs in the bundle come from `real2.py` and `real3.py`, which call `degs`
once per map. There is no log of `real.py`. (My runs do recompute with a second vector on every map; no discrepancy.)
Also, these runs sample 8 sets per map and start at V = 7; mine are exhaustive per map and include V = 6.

**3.6 Sign slip in section 5 S.** "For real maps each such sum is ∓S(U)": by (A1) the telescoping sum is exactly
+S(U). The header of `pat.py` says it "equals −deg L^(U)", which holds only when deg L = 0. Harmless for the maximum
(the pattern model is symmetric under a global sign change), but wrong as written.

**3.7 Smaller points.**
- Corollary: "for every h" → "for every h ≤ b + 1" (3.1).
- Section 6: say "generic path"; "with opposite signs" is unclear (see section 2).
- Theorem P and Lemma X silently need V ≥ 6.
- Name clash: in Bihan's papers "(H)" is the half-space condition; here "(H)" is the depth law. Worth renaming before
  anything is sent to him.
- `pat.py` lines "self.cl.append(…[])" / "self.cl.pop()" are dead code.
- `real.py`'s Lemma X draw uses `except RecursionError` around a `while True` loop that cannot raise it; harmless.

## 4. What I could not check, and why
- The published inputs (A1), (A2), (W) were to be assumed. I did test them numerically (A1 full formula 184,710 times,
  link form 2.16 M, (A2) 307,850, (W) 1.06 M with both fans and on flipped maps): no failure. I did not check their proofs.
- "Theorem 1 of the h = 2 proof", "Proposition 1", "Theorems 3, 4", "addendum 7 §8", "the referee's solver finding of
  11-30", and "the published lower bound (V−1)(V−3)/8": not in the bundle. My |deg| search reaches (V−1)(V−3)/8 at
  V = 7 only (it finds 5 of 6 at V = 9 and 9 of 10 at V = 11), so I neither confirm nor contradict that lower bound.
- Survey logs not re-run (time): V = 12, h = 5, 6; V = 13, h = 5, 6; V = 14, h = 4..6; V = 15, 16, h = 4, 5 (11 of 55).
  For these I only checked that table, summary and readings agree with the logs. My independent encoder covers all
  types with V = 7..10, h ≤ 3 (44 agree, 0 disagree) and a sample of sparse types up to V = 14.
- `lemmaX_sat.py` re-run for V = 7..10 only (bundle: 7..13).
- Real-map sharpness of Theorem P at (V, h) = (10, 4), (12, 2..5), (13, 5..6), (14, 2..6): not attained in my searches.
  Open, as section 4 of CLAIMS.md says.
- Novelty: I read the two Bihan preprints only through search extracts, not in full, and a web search including X
  turned up nothing else. "Not found" is not "does not exist".
- The block version (section 6) is tested, not proved.

## 5. Files in the zip
- `own/` — my code: `topdeg.py` (definitions), `test_all.py`, `climb.py`, `pairs.py`, `mypat.py` (own SAT encoder),
  `analyse_logs.py`, `cert_H.py`, `cert_sparse.py`; outputs in `own/out/`.
- `rerun_logs/` — logs from re-running the bundle's `pat.py`, `xcheck.py`, `lemmaX_sat.py`, `lemmaXb.py` (all identical
  to the bundle's, apart from timings).
