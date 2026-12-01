# Claims for cold review — the third rung and the Radon relaxation (2026-11-30, 21:00 PT)

(Reproduced as submitted, apart from this line; the corrected statements are in ../../README.md and ../../t1-proof.md.
The records and code it refers to were in the review package; the code as published is in ../../solver/.)

UNPUBLISHED, never reviewed. Two parts: **Part T** (pen and paper: half-space triples at even V have |deg| ≤ 3b − 2)
and **Part R** (a SAT encoding, "Radon relaxation", and computer results on the depth law (H) for V up to 16).
Part R is the more important one to attack: everything in it rests on one new encoder written in one evening.
Write-ups: `RECORD-h3-first-step.md` (Part T), `RECORD-radon-relaxation.md` (Part R). Code: `code/`. Logs: `logs/`.
Background that you may ASSUME (published and reviewed twice; say so first if something there looks wrong):
`background/README-addendum7.md` (setting, twist-cost formula A1, half-space formula A2, Lemma W, the depth law (H))
and `background/h2-proof.md` (pattern lemma = Lemma 2, Theorems 1–5, Theorem H2, the affine picture = Proposition 3).

## Setting in brief (details in background/)
C(V,4): vertices 0..V−1 cyclically; facets = all {i, i+1, j, j+1} with disjoint cyclic edges (incl. blocks
{i..i+3}), ordered (i, i+1, j, j+1) with the closing edge written (V−1, 0) (`code/fr.py: facets`). A map: vectors
C_k ∈ R⁴, all 4×4 minors ≠ 0; s_G = sign det(C_G); deg = Σ_G s_G [u ∈ open cone C_G]; link degree w_T; b = ⌊(V−3)/2⌋;
C^{(N)} = vectors of N negated. Half-space set U: ℓ > 0 on U, ℓ ≤ 0 elsewhere. (H): |deg| ≤ f_b(h) := hb − h(h−1)/2 for a
half-space set of size h ≤ b. Affine picture: C_k = (P_k, 1) off U and −(P_k, 1) on U, P_k ∈ R³ generic; conversely for
ANY points P_k and ANY subset U this defines a map in which U is a half-space set. L := the map with all C_k = (P_k, 1)
(deg L = 0).

## Part T (RECORD-h3-first-step.md)
- **T0.** For a half-space triple U and d := 3b − deg C (deg C ≥ 0): with a_u(R) := b − w_u(C^{(U∖u∖R)}), every ordering
  (u₁,u₂,u₃) of U has a_{u₁}(∅) + a_{u₂}({u₁}) + a_{u₃}({u₁,u₂}) = d; hence the formulas of §1 for a_v({u}), w_uv, w_xyz.
- **T1 (Proposition T1).** V even, U a half-space triple: |deg C| ≤ 3b − 2. Proof: §2 (the table for d = 1: only the
  positions (x, x+1, x+2) and (x−2, x, x+1) survive) and §3 (two tetrahedron conditions that exclude each other).
- T2 (count). For d = 2 there are 19 defect tables up to renaming. (Not a theorem; check the count if you like.)
- NOT claimed: |deg| ≤ 3b − 3 at even V by hand.

## Part R (RECORD-radon-relaxation.md)
**The encoding** (`code/rad.py`). Boolean χ(S) for every 4-subset S ⊆ {0..V−1}: the sign of det of the rows (P_k, 1),
k ∈ S in increasing order. Clauses:
- (R) for every 5-set Q = {q₀<…<q₄}: the signs (−1)^i χ(Q∖q_i) are not all equal;
- (GP), optional, per 6-set: for every 2-subset σ and the remaining {a<b<c<d}: χ(σab)χ(σcd), −χ(σac)χ(σbd), χ(σad)χ(σbc)
  are not all of one sign (tuples as written, sign of the sorting permutation applied);
- twisting: χ of the map L^{(N)} on a tuple T is χ(T)·(−1)^{|T∩N|};
- fan at u in L^{(N)}, side +: apex u−1, test vector −C_{u+1}; for each slot j = u+2..u−3 with facet g ∋ {u−1, u, j, j+1}
  (in facet order): the slot "covers" iff χ(g with g_t replaced by u+1) ≠ χ(g) for the three positions t with g_t ≠ u;
  it then contributes χ(g). Side −: apex u+1, test vector −C_{u−1}, same slots. w = Σ contributions;
- demand(U, K): for every ordering (u₁..u_h) of U and every choice of sides: Σ_i w_{u_i}(L^{(u₁..u_{i−1})}) ≥ K (totalizer).
- **R1 (soundness).** For real points every clause holds and every such sum equals deg L − deg L^{(U)} = −deg(L^{(U)}).
  Hence: if demand(U, K) with (R) and any set of GP relations is UNSAT for U, then no real configuration has
  −deg(L^{(U)}) ≥ K; by the mirror image (reflect R³: all χ flip, all sums flip) none has |deg| ≥ K; and by rotation
  and reflection of the cycle it suffices to treat one U per dihedral class. So UNSAT at K = f_b(h) + 1 for all
  classes of h-sets proves (H) at (V, h).
- **R2 (controls).** `radctl.py`: 31 random real configurations (V = 8..11, h ≤ 3, −deg > 0) with their chirotope
  imposed: SAT at K = −deg, UNSAT at K = −deg + 1, all 31. `radctl2.py`: K = f_b(h) is SAT at (9,3), (10,3), (12,2), (12,3).
- **R3 (calibration on pairs, `rad.py`, V = 7..10, K = 2b).** UNSAT with (R) alone for: odd V at every distance, and
  even V at distance 1 and odd distance; SAT with (R) alone but UNSAT with GP on the 6-sets inside
  {pair, neighbours, second neighbours} for even V, even distance ≥ 4; SAT with those but UNSAT with all GP for even V,
  distance 2. (This matches Theorems 1–5 of the background.)
- **R4 (triples, `rad3.py`).** K = 3b − 1: UNSAT with (R) alone for every class of triples at V = 8 and V = 10.
  K = 3b − 2 at V = 10: UNSAT with (R) alone for the classes with gaps (1,1,8), (1,4,5); UNSAT with GP within cyclic
  distance 2 of U for (1,3,6), (2,3,5), (2,4,4), (3,3,4); for (1,2,7), (2,2,6) SAT with those and UNSAT with all GP.
- **R5 ((H) with all GP, `radH.py`, logs `H_V*_h*.txt`).** UNSAT at K = f_b(h) + 1 for every class of h-sets:
  V = 12: h = 2, 3, 4; V = 13: h = 3, 4, 5 (h = 5 in mode "lean": all 120 orderings, sides all + or all −);
  V = 14: h = 2, 3, 4; V = 16: h = 2, 3. V = 14, h = 5: 19 of 79 classes UNSAT, 60 NOT RUN (time limit) — not claimed.
  One solver (CaDiCaL 1.5.3 through python-sat), no proof certificates.
- **R6 (interpretation, weakest claim).** "Every pattern argument of the background is an instance of the uniqueness
  of the Radon partition of five points." Offered as an observation supported by R3; judge whether it is accurate.

## Where the authors think an error is most likely (attack these first)
1. **The fan in `rad.py`** (function `fan`): the facet tuple and its sign for both sides; the cover condition; the
   test vector under twisting when u+1 (or u−1) is itself in N; slots when a slot vertex is in N; u in U adjacent to
   another element of U. Re-implement the fan from the definitions and compare link degrees on real maps for ALL
   twists, both sides, including adjacent U (our control used random U, mostly non-adjacent, and small degrees).
2. **R1:** is Σ_i w_{u_i}(L^{(u₁..u_{i−1})}) = deg L − deg L^{(U)} exactly (sign!), is deg L = 0, and does the mirror /
   dihedral reduction hold (does reversing the cycle preserve the facet sign rule)? Is "UNSAT ⇒ (H)" valid also for
   half-space sets with vectors ON the hyperplane (ℓ = 0)?
3. **The (R) and GP clauses**: sign conventions for unsorted tuples (`psign`, `lit`); are the 16 forbidden patterns
   exactly "all three terms of one sign"? Validate against real chirotopes (every clause must be satisfied).
4. **The controls are weak**: only 31 configurations with small degrees. Build stronger ones: impose the chirotope
   of high-degree real maps (e.g. inserted cyclic maps, and the maps in `code/maps.json` after bringing a half-space
   set into the affine form) and check SAT exactly up to the true value.
5. **The class reduction in `radH.py`** (`canon`, `types`): are all h-sets covered?
6. **Part T, §2:** the step "p_u = d iff the pair {v, w} has (b, b, 0) in C", the case Σp = 2 (same k at z from x and
   from y), and the reduction to z = x ± 2 when y is adjacent to x (which fan is used, and is the pattern comparison
   legitimate when the test vector belongs to U?). **§3:** which map has which lifts; the last slot / first slot.
7. Anything stated more strongly than shown; "no proof certificates" — if you can, produce and check a DRAT/DRUP
   proof for at least a few UNSAT answers, and rerun a sample of R5 with a second solver or your own encoder.

## Evidence supplied (script → log)
| claim | script | log |
|---|---|---|
| T0 (six orderings; examples of tables) | `t3.py`, `t3b.py` | `t3.txt`, `t3b.txt` |
| T1 §3, tetrahedron conditions on one-sided examples (V = 8) | `onesided.py 1 55` | `onesided.txt` (8 examples in this short rerun; the record's "43 examples" came from a 110-second run whose output was not kept) |
| R2 | `radctl.py`, `radctl2.py` | `radctl.txt`, `radctl2.txt` |
| R3 | `rad.py` | `pairs_calibration.txt` |
| R4 | `rad3.py 8 300`, `rad3.py 10 450` | `rad3_V8.txt`, `rad3_V10.txt` |
| R5 | `radH.py V h seconds [full|lean]` | `H_V*_h*.txt`, `SUMMARY.txt` (modes: full everywhere except (13,5) and (14,5): lean) |
Needs: numpy, scipy, python-sat. `maps.json` = ten stored integer maps used by `t3.py`.
