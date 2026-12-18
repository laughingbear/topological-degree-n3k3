# Batch 54 cold review: R6 reply (Wedge Lemma, 3/8 corollary, window maxima, spiral)

Reviewer: independent cold referee. Everything below was recomputed with my own scripts in this folder. I used exact integer or Fraction arithmetic and pysat's bundled CaDiCaL 1.5.3, with at most 2 cores at nice 19.

## Summary

| Item | Claim | Verdict |
|---|---|---|
| A | Wedge Lemma (2×2 block of crossing consecutive edges: the four M are not all equal) | **CONFIRMED WITH FIXES** (proof correct; minor wording and sign-convention fixes E1–E4). Numerics: 0 all-equal blocks among 119,210 all-crossing real configurations. SAT C1: UNSAT for s ≡ +1 and for s ≡ −1. |
| B | \|lk\| ≤ 3LL′/8; window bound \|lk\| ≤ μ(k,k′)LL′/(2kk′) for L>k, L′>k′; bookkeeping; shared vertices | **CONFIRMED WITH FIXES** (E5 minor; note N1 on the consequences) |
| C | window_sat.py (WEnc) soundness; μ values | **CONFIRMED**. Encoder sound and complete. 180 real configurations, 0 mismatches. μ(2,2)=3, (2,3)=5, (2,4)=6, (3,3)=7, (3,4)=9, (4,4)=11, (5,5)=17, (6,6)=23 reproduced with an independent encoder. Decoded (3,3) models pass all 1,260 GP relations with objective 7. |
| D | Spiral: X(V)=3n against L′=2n+1; one-sided wedge arguments cap at 3/8 | **CONFIRMED** (exact, n = 2, 3, 4, with and without a rational perturbation). The "cap" statement is correct for per-wedge bounds. The broader phrasing ("any argument that … runs a potential along c′") and the "16-orthant LP is exact" remark are heuristic and **UNVERIFIED** (E6). |
| E | Novelty | Flags only (N2) |

No critical errors. No moderate errors. Six minor errors (E1–E6) and three notes (N1–N3).

## A. Wedge Lemma

### Line-by-line check of the proof (§1, steps 1–6)

1. **Step 1: correct.** oλu = p + q with p ∈ int cone(e_i), q ∈ int cone(e′_j). In R⁴/⟨u⟩ this gives p̄ = −q̄ ≠ 0 (p̄ = 0 would put u in span(a,b)). So the open arc ē_i meets the open arc −ē′_j.
2. **Step 2: correct under the convention det₃(x̄,ȳ,z̄) := det(u,x,y,z).** Substituting y′ gives det(a,b,x′,y′) = (oλ/δ)·det(a,b,x′,u) = −(oλ/δ)·det(u,a,b,x′), so s = −o·σ. Substituting b gives s = −o·sign det₃(x̄′,ȳ′,ā). With the other natural convention det(·,·,·,u), both formulas become s = +o·σ, and nothing downstream changes. **E3 (minor):** the reply does not state the convention.
3. **Step 3: correct but terse (E4, minor).** σ₀₁ = −σ₀₀ because the short arc −ē′₀ crosses the great circle of ē₀ exactly once, so ā′ and v̄′ lie on opposite sides of it. For σ₁₀ = −σ₀₀ the argument needs the dual quantity τ_ij = sign det₃(x̄′_j, ȳ′_j, initial vertex of e_i). From s = −oσ = −oτ we get σ_ij = τ_ij. The arc ē₀ meets −ē′₀, which lies on the great circle of ē′₀, so ā and v̄ are separated and τ₁₀ = −τ₀₀. Then σ₁₁ = −σ₁₀ = σ₀₀. I checked numerically on 8,029 all-crossing configurations that s = −oσ, s = −oτ and the checkerboard pattern of σ all hold (wedge_steps.py).
4. **Step 4: correct.** Π = span(a,v,b) does not contain u (general position), so Π → R³ is an isomorphism, and likewise for Π′. At a crossing, p is the Π-lift of p̄ and q is the Π′-lift of −p̄. So f(p̄)·u = p + q = oλu, and sign f(p̄_ij) = o_ij.
5. **Step 5: correct with a wording fix.**
   - **E1 (minor):** the points p̄₀ⱼ lie in the open side (ā,v̄) and the points p̄₁ⱼ in the open side (v̄,b̄). They are on the boundary of the triangle, not in the "open spherical triangle".
   - The chart is fine: take a functional positive on ā, v̄, b̄. Each sub-arc between two crossing points is a sub-arc of a short arc, so it is the short arc between two points of the convex cone and lies inside the chart.
   - Disjointness of opposite sides is correct. The great circles of −ē′₀ and −ē′₁ meet only at ±v̄′, neither of which lies in those open arcs (each arc is shorter than π and has −v̄′ as an endpoint). The circles of ē₀ and ē₁ meet in the chart only at v̄, an endpoint.
   - **E2 (minor):** the convexity argument ("prolonging a side through a reflex vertex would hit the opposite side") is only sketched. A clean replacement: p̄₀₀ and p̄₀₁ lie on one open ray segment from v̄, and p̄₁₀ and p̄₁₁ on another, and the angle at v̄ is less than π. The sides p̄₀₁p̄₁₁ and p̄₁₀p̄₀₀ are disjoint, which forces the nested order: if p̄₀₁ is nearer v̄ than p̄₀₀, then p̄₁₁ is nearer v̄ than p̄₁₀. Each interior angle of the quadrilateral is then an angle of a triangle with apex v̄, or π minus one, so all are less than π and Q is convex.
6. **Step 6: correct.** The diagonals of a convex quadrilateral meet at z, and f is affine. If o were a checkerboard, f(z) would be both positive and negative.

### Numerics (wedge_num.py)

Exact int64 determinants were used (coordinates ≤ 1000, so no overflow). I drew 12 M configurations from cube, Gaussian and "clustered" distributions (the clustered one puts c-vertices near w and c′-vertices near −w).

- 119,210 configurations had all four pairs crossing. None had all four s equal.
- All 14 other sign patterns occur.

### Chirotope level (wedge_sat.py; my own GP clause generator)

- Labels a,v,b,a′,v′,b′,u; the four crossing constraints and the 3-term GP relations: SAT (sanity check).
- Adding s ≡ +1: UNSAT. Adding s ≡ −1: UNSAT.
- Without the GP clauses, s ≡ +1 is SAT, so GP is essential.
- Enumerating feasible (s₀₀,s₀₁,s₁₀,s₁₁) patterns: exactly the 14 patterns that are not all equal. This matches the real numerics exactly.

### Realizability argument

The argument is correct. A uniform rank-4 OM on 7 elements has a uniform rank-3 dual on 7 elements. Rank-3 OMs on ≤ 8 elements are realizable (Goodman–Pollack; the first non-stretchable pseudoline arrangements have 9 lines). Realizability is preserved by duality.

Two remarks:
- For uniform sign maps, the 3-term GP relations are exactly the chirotope axioms (Björner et al., Thm 3.6.2), so the SAT space is exactly the set of uniform chirotopes. As a check of my encoding, SAT enumeration on 6 elements gives 3,840 uniform rank-4 chirotopes, and 300k random real samples produce exactly 3,840 distinct chirotopes (gp_count.py).
- The SAT result C1 proves the chirotope-level lemma directly, so the quoted realizability fact is not needed.

## B. Corollary and window generalisation

- **Averaging argument: correct.**
  - For a window of k consecutive rows and k′ consecutive columns (cyclic), entry (r,c) lies in the windows starting at rows r−k+1, …, r and columns c−k′+1, …, c. These are kk′ distinct windows when k ≤ L and k′ ≤ L′. There are LL′ windows.
  - So 2kk′·lk = Σ_windows ΣM, which gives |lk| ≤ μLL′/(2kk′).
  - The encoder needs k+1 distinct path vertices, i.e. L ≥ k+1. L = k+1 is fine: the window then uses every vertex and omits only the closing edge. L = k is not covered, because the path closes up.
  - **E5 (minor):** the two-sided bound also needs min = −μ. This holds because −χ is a chirotope (GP terms are products of two signs) and M(−χ) = −M(χ); equivalently, reflect one coordinate.
- **Corollary 3/8: correct** for L, L′ ≥ 3 (2×2 cyclic blocks are genuine wedges). It needs only the real Wedge Lemma and P1.
- **Abstract maximum as a bound for real configurations: valid.** A generic real configuration together with u gives a uniform chirotope satisfying all GP relations. Each M-entry depends only on the chirotope of its 4 labels plus u. So the window sum is at most μ_abstract.
- **Bookkeeping with k, k′ ≤ 4: every pair is covered.**
  - If min(L,L′) ≤ 4, the fan bound gives (L−2)⌊L′/2⌋/(LL′) ≤ (L−2)/(2L) ≤ 1/4.
  - Otherwise L, L′ ≥ 5 > k, k′.
  - A pair with L ≤ k (or L′ ≤ k′) and both sides ≥ 5 cannot occur when k, k′ ≤ 4. It does occur once k ≥ 5 (see N1).
- **Shared vertices: the perturbation argument works.**
  - If c and c′ share vertices, c and −c′ are still disjoint (generically no vertex is antipodal to a point of the other polygon).
  - By compactness, any sufficiently small perturbation of c′'s vertices keeps the two polygons disjoint throughout, so lk(c,−c′) is constant. Perturb until all L+L′ vertices and u are in general position, then apply the bound, which depends only on L and L′.
  - The same argument handles closed walks with repeated vertices: perturb each occurrence separately.
  - The M-sum formula itself does not apply to pairs that share a vertex (det = 0), which is why one must perturb first and not evaluate directly.

**N1 (consequences, not an error in R6).**
- The best constants from the abstract maxima are μ/(2kk′): (2,2) 0.375, (3,3) 0.389, (2,3) 0.417, (3,4) 0.375, (4,4) 0.344, (5,5) 0.34, (6,6) 0.319; the input log gives (7,7) 0.316, which I did not recheck.
- So with k, k′ ≤ 4, β ≤ 11/32 and κ ≤ 11/64 ≈ 0.172. This is worse than the published 3/20.
- R6's success thresholds (μ(3,3) ≤ 5, μ(3,4) ≤ 7, μ(4,4) ≤ 9) all fail: the actual values are 7, 9, 11.
- Even (6,6) gives 23/144 ≈ 0.160 > 0.15. Moreover, with k = 6, pairs with min(L,L′) ∈ {5,6} are not covered by the fan lemma at that level: L = 6 gives 1/3 > 23/72. They would need mixed windows or the (B)-SAT results.
- The window method in this form does not reach 3/20 at any size computed.

## C. Window encoder (window_sat.py, WEnc)

### Soundness

- For each pair there are 2 "pos" variables, (s=+1, w=±1), each implying all five literals. They are mutually exclusive, because the four substituted signs cannot equal both +1 and −1.
- There are 2 "neg" variables, each forced by its five literals.
- The cardinality constraint is Σpos + Σ¬neg ≥ K + |pos|. Since |pos| = |neg|, this is Σpos − Σneg ≥ K.
- M = s·[all four substituted signs equal], which matches the definition: u ∈ int cone iff all Cramer coefficients are positive, iff each substituted determinant has the sign of det Q, and −u is the opposite case.
- Hence SAT(K) ⇔ some uniform chirotope has ΣM ≥ K. The encoder is sound and complete.

### Validation (win_validate.py)

- I used my own evaluator: Fraction Gaussian elimination for the cone coefficients of u, which is independent of the determinant-substitution method.
- 60 configurations each at (2,2), (3,3), (2,4), half of them hill-climbed: 0 mismatches. The SAT check is satisfiable at the real value and unsatisfiable at value+1.
- Real values reached: (2,2) up to 3, (3,3) up to 5, (2,4) up to 5.

### Maxima

I recomputed the maxima with an independent encoder (my_window.py: my GP generator, full ↔ indicator variables, totalizer cardinality instead of a sequential counter) and also re-ran the supplied encoder.

| (k,k′) | μ | SAT at μ | UNSAT at μ+1 | supplied encoder |
|---|---|---|---|---|
| (2,2) | 3 | ✓ | ✓ | — |
| (2,3) | 5 | ✓ | ✓ | — |
| (2,4) | 6 | ✓ | ✓ | — |
| (3,3) | 7 | ✓ | ✓ | SAT 7 / UNSAT 8 |
| (3,4) | 9 | ✓ | ✓ | — |
| (4,4) | 11 | ✓ (0.7 s) | ✓ | SAT 11 / UNSAT 12 |
| (5,5) | 17 | ✓ (3 s) | ✓ | SAT 17 / UNSAT 18 |
| (6,6) | 23 | ✓ (12.5 s) | ✓ (23.5 s) | UNSAT 24 (28 s) |

(7,7) = 31 from the log was not rechecked: its UNSAT run took 682 s.

**Decoded (3,3) model** (check_model.py; decoded from both my encoder and WEnc):
- All 1,260 3-term GP relations hold, checked through the alternating extension with the real GP sign pattern.
- Objective ΣM = 7, with M = [[1,0,1],[1,0,1],[1,1,1]].

**N3 (real versus abstract).**
- μ(3,3) = 7 is attained by a real configuration: annealing found one, re-verified exactly (climb.log). So the abstract maximum is tight at (3,3).
- At (4,4), a first 300 s annealing run reached only 8 against the abstract 11. Two further 240 s runs (climb44a.log, climb44b.log; rerun after a server restart cut the original 500 s runs) each reached 9, re-verified exactly with the Fraction evaluator and in general position. So the best real (4,4) window found is 9 against the abstract 11.
- Whether real (4,4) windows reach 11 is open. A smaller real maximum would improve the real-configuration window bound, but not the chirotope-level bound.
- **This matters for Bihan.** β and κ are about real configurations, so the real window maximum is what counts. If the real μ(4,4) were 9 (the best found so far), the window bound would give β ≤ 9/32 and κ ≤ 9/64 ≈ 0.1406 < 3/20, which is exactly R6's threshold. The abstract SAT maximum 11 cannot settle this question. Recommended follow-up: a longer or smarter real search at (4,4), or a realizability test of the abstract optima at 10 and 11 (e.g. solving for realizations of the SAT models, or SAT with additional non-GP constraints).

## D. Spiral (spiral.py)

- Setup: a, v, b, u = e₁, e₂, e₃, e₄, so det(a,v,b,u) = 1 > 0. A_j = D^{j−1}(−1,1,1,1) and B_j = D^{j−1}(1,−8,−4,−2) with D = diag(4,16,4,16), closed by A_{n+1} → A₁.
- Results were checked exactly, unperturbed and with two random perturbations of size ≤ 9/1000 per coordinate. The perturbed configurations are in full general position (all 4-subsets of the wedge, u and c′ independent).

| n | L′ | X(V) | row (a,v) | row (v,b) |
|---|---|---|---|---|
| 2 | 5 | 6 | 1,0,1,0,0 | 1,1,1,1,0 |
| 3 | 7 | 9 | 1,0,1,0,1,0,0 | 1,1,1,1,1,1,0 |
| 4 | 9 | 12 | n ones | 2n ones |

- This matches the described crossings: A_j→B_j gives +1 in both rows, B_j→A_{j+1} gives +1 in row (v,b) only, and the closing edge gives 0. So X(V) = 3n against L′ = 2n+1.
- The upper bound X(V) ≤ 3L′/2 follows from the Wedge Lemma (each column pair is a block: 2X ≤ 3L′). So sup X/L′ = 3/2.
- Summing a per-wedge bound over the L wedges gives 4·lk ≤ L·sup X, so per-wedge arguments cap at 3/8. **Correct.**
- **E6 (minor, labelling):** the wider claims are labelled PROVED but are heuristic. These are "any argument that fixes ≤ 2 consecutive edges of c and runs a potential along c′ caps at 3/8" (true when the potential telescopes on closed c′, but "argument" is not defined) and "averaging over the scaling group shows the 16-orthant LP is exact". I did not verify the latter.

## E. Novelty flags

**N2.** The 3mn/8 bound for stick links is described as beating "mn/2 (Hsu, 2014 REU report)". However:
- mn/2 is the trivial projection bound (at most mn crossings, and lk is half the signed sum).
- The Wedge Lemma is an elementary statement about two 2-stick chains. Its planar form, read in a generic projection, is the kind of fact used in stick-number versus crossing-number bounds (Negami; Calvo; Huh–Oh; and others).
- An unpublished REU report is a weak baseline.

Before claiming novelty, search the stick-knot and stick-link literature: linking numbers of stick links, crossing-number bounds for stick knots, and any "mn/4" conjecture sources. I did no web search, by instruction.

## Errors

| ID | Grade | Location | Description | Fix |
|---|---|---|---|---|
| E1 | minor | §1 step 5 | The crossing points lie on the open sides (ā,v̄) and (v̄,b̄), not in the open triangle | Reword |
| E2 | minor | §1 step 5 | The convexity argument is only sketched | Use the nested-points-on-two-rays argument above |
| E3 | minor | §1 step 2 | The det₃ convention is unstated; signs hold for det₃ = det(u,·,·,·) | State the convention (checkerboard conclusion is convention-free) |
| E4 | minor | §1 step 3 | "By the symmetric formula σ₁₀ = −σ₀₀" skips σ = τ and the dual separation argument | Add two lines |
| E5 | minor | §2 window | The lower bound (min = −μ) is not stated | χ → −χ symmetry |
| E6 | minor | §3 | Heuristic statements labelled PROVED (scope of the "cap"; the orthant LP being exact) | Relabel HEURISTIC |

## Scripts (all in /home/claude/batch54/work)

| Script | Purpose |
|---|---|
| wedge_sat.py | C1 SAT and pattern enumeration |
| wedge_num.py | Real numerics for the Wedge Lemma |
| wedge_steps.py | Checks of steps 2–3 |
| gp_count.py | Check of the GP encoding (3,840 chirotopes on 6 elements) |
| win_validate.py | Independent exact evaluator and WEnc validation |
| my_window.py | Independent window encoder; log in mywin.log and my66.log |
| theirs.log | Re-runs of the supplied encoder |
| dec_theirs.py, check_model.py | Decoding and verifying the (3,3) models |
| win_real_climb.py | Real lower bounds; results in climb*.log |
| spiral.py | Item D |
