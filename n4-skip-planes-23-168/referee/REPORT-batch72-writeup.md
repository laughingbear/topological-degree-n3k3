# Batch 72 write-up referee: Addendum 45 (n4-skip-planes-23-168), 2026-12-19

I worked only in /home/claude/review72. I did not edit the draft, and nothing was pushed, committed, posted or emailed.

## What I checked

- **Every proof in README §§2–8, line by line**, against Addendum 44 (notation, (I), (II), (III), Theorem 44.5), the round-9 and round-10 Fable replies (P583, P584), and REPORT-batch69/70/71.
- **Theorem 44.5's intermediate inequality.** A44 README lines 115–117 give it: (III) + |y| ≥ x − a/2 + 2|z| ≥ 4x − 2a + ½|w̃| ≥ 2x − a − b − 14V, so 8x − 3.5a − b − 14V ≤ N₀ + 21V, i.e. 8x ≤ N₀ + 3.5a + b + 35V. **Correct.** Its a is the perturbed a (A44 §1; in A44's code a = nc/2 from the crossings of the perturbed G1), the same a as in Prop 45.1.
- **The arithmetic of Theorem 45.7.** 4·(8x ≤ …) + 5·(2x ≤ a + 3b + 3.5V) gives 42x ≤ 4N₀ + 19(a + b) + 157.5V ≤ 11.5V² + 151.5V. Then 11.5/42 = 23/84 and 151.5/42 = 101/28. **Correct.** The odd-V constant 3V ≤ 3.5V, so one constant covers both parities.
- **The other constants.** a + b ≤ V(V−4)/2 + 2V = V²/2 exactly. Theorem 45.6 for V even: ½Σβ + (V/4)(min_odd + min_even) + 3V ≤ Σμ + 3V, plus |m∥| ≤ ½Σμ + V/2, gives (3/2)Σμ + 7V/2. For V odd: ½(Σμ + V·min μ + 5V) + ½(Σμ + V) ≤ (3/2)Σμ + 3V. **All correct.**
- **The LP, recomputed independently** (HiGHS, using the README §6 constraint set exactly: (I), (II), (III) with absolute values, a + b ≤ ½, |x₂ − 2x| ≤ a, |x₂| ≤ Cb). Results: C = 3 → 23/84, C = 2 → 7/26, C = 1.5 → 19/72, C = 1 → 1/4, no x₂ constraint → 9/32. So **the §6 table (κ = 23/168, 7/52, 19/144, 1/8) is correct for the stated constraints**, and not only for batch 70's larger octant LP. By hand I also checked that the primal point (23, 3, 6, 4, 40, 2, 6)/84 meets every constraint, all of them with equality.
- **Code.** `python3 -I check_skip_planes.py` from code/ ran with rc 0, and its output is **byte-identical** to logs/check_skip_planes.log.
- **Checksums.** `sha256sum -c SHA256SUMS` passes for all files, and the file set equals the listing.
- **Referee scripts, spot-run from copies.** scripts71/lp71_dual.py → identical to lp71_dual.log. scripts71/t71.py seed 3 → identical to t71_seed3.log (11 s). scripts70/lp70b.py → identical to lp70b.log, which contains the C-table.
- **Literature, fetched.**
  - Bihan arXiv:2611.34336, Theorem 2: under the hypothesis that all maximal minors are nonzero, |deg F| < ½·min(M(n,N), M(k,N)) for n, k ≥ 2, with M(d,N) the number of facets of the cyclic d-polytope and N = n + k + 1. The paper also gives the "≤ 13 for n = k = 4" value. **Confirmed.**
  - Enomoto–Kitagawa–Umehara arXiv:2612.15986, "Rigidity of the Clifford tori as immersed surfaces in the 3-sphere": uses lk(K, −K) for frame-lifts (eq. 3.2, Props 3.2–3.3), with no upper bound and no polygons. **Confirmed.**
  - Hass–Lagarias: Crossref has the title "The Minimal Number of Triangles Needed to Span a Polygon Embedded in ℝ^d", Discrete and Computational Geometry (Algorithms and Combinatorics), 2003, pp. 509–526. The arXiv math/0211364 title is "The Number of Triangles Needed to Span…". **Confirmed.**
  - DeTurck–Gluck arXiv:0802.0320, "Linking integrals in the n-sphere". **Confirmed.**

## Required fixes

1. **§2, Prop 45.1 step 1: the sign is wrong as written.** In this README's notation −X is the antipodal image, so "−2Γ + Γ⁽²⁾" reads as chain negation, which is not what the antipodal map gives.
   - Old: "Applying the antipodal map gives Σ_j ∂(−Δ_j) = −2Γ + Γ⁽²⁾ in the orientation-preserving sense: the antipodal map of S³ has det(−I₄) = +1."
   - New: "The antipodal map preserves the orientation of S³ (det(−I₄) = +1) and commutes with ∂, so Σ_j ∂(−Δ_j) = 2(−Γ) − (−Γ⁽²⁾), where −X is the antipodal image of the oriented chain X."
   - Optionally add to §1: "−X denotes the antipodal image a_*X of X, as an oriented chain". This is the convention the code uses (T = (−p_{j−1}, −p_j, −p_{j+1})), and it is the one under which I(−C, Δ) = I(C, −Δ) holds.

2. **§3, end of the proof of Lemma 45.2: the contacts are misdescribed.** The whole edge f_j lies in P_j (it is a side of Δ_j), not just its endpoints.
   - Old: "The only contacts are the vertices p_{j±1} (and p_j for V odd) of the half-polygon on ∂Δ_j, and these never lie in −Δ_j."
   - New: "The half-polygon meets P_j only in transversal crossings and in its edge f_j ⊂ Δ_j (for V odd, Γ⁽²⁾ also touches P_j at p_j). Neither f_j nor p_j meets −Δ_j, so every intersection with −Δ_j is transversal."

3. **§3, Lemma 45.3(c): the claimed bound on |m×| has no proof.** (b) and (c) argue only for the half that contains f_j.
   - Add to the proof of (b): "For the other half (used in m×), the pairs {e_{i−1}, e_i} with i ≢ j (mod 2) other than f_{j±1} partition the V − 4 non-adjacent edges, and f_{j±1} only touch P_j at p_j. So it also crosses P_j at most μ_j times, and removing p_j leaves a single arc."
   - Alternatively, drop |m×| from (c), since only (S1) is used later.

4. **§3 and §9: the equality claim fails at V = 8.** The log shows V = 8: m = −4 with ½Σμ + V/2 = 8, so the bound is not attained there.
   - §3, old: "Equality holds on the even screws (V/2 − 1, V/2 − 2), where m∥ = −V and ½Σμ_j = V/2" → new: "…on the even screws (V/2 − 1, V/2 − 2) with V ≥ 10, where…".
   - §9, old: "σ = 4 (0 at V = 8), m∥ = −V, Σμ_j = V and b = V/2. Lemma 45.3(c) is attained." → new: "σ = 4 and m∥ = −V for V ≥ 10 (σ = 0, m∥ = −4 at V = 8), Σμ_j = V and b = V/2. Lemma 45.3(c) is attained for V ≥ 10."

5. **§4, the paragraph after Cor 45.5, is false as written.**
   - A polygon in an open hemisphere need not have β = 0 for spheres through its edges: a non-convex one is crossed by its own edge spheres.
   - β ≡ 0 gives only |x(H)| ≤ t·n from Cor 45.5, not x(H) = 0.
   - Replace the paragraph with: "Corollary 45.5 is a stable form of the hemisphere argument (Fable's 'stable Theorem C'). If no edge of H crosses any S_j strictly (β ≡ 0), then, as in the proof of Proposition 45.9(b), H lies in an open hemisphere and x(H) = 0. In general |x(H)| is bounded by the number of strict crossings, up to t·n."

6. **"In one paragraph", item 3: the plain-language description of Lemma 45.4 is inaccurate.**
   - Old: "It is the number of crossings with great spheres through its edges, plus one extra term."
   - New: "It is half the number of crossings with great spheres through the polygon's edges, plus an extra term: n/2 times the crossings with one further sphere."

7. **§5, wrong cross-reference.** Old: "|x(Γ⁽²⁾)| = V − 3 (§8)." → new: "(§9)".

8. **§9, torus records: m is used for two different things.** The first bullet's m is undefined, and the next bullet's "m = 0" means the triangle term.
   - Old: "x = 2·C(m,2); … m = 0 and Σμ_j = b = 0."
   - New: "x = 2·C(m,2) = (V−1)(V−3)/4 with m = (V−1)/2; … the triangle term Σ_j I(Γ⁽²⁾, −Δ_j) = 0, and Σμ_j = b = 0."

9. **§9, the description of the Lemma 45.2 check is imprecise.** The code checks only (S1) and (S3), not (S2) (batch 70 checked (S2)). It also fixes the sign of the triangle term from the first instance and then requires it everywhere. The printed result is {0: 1, 1: 1}, i.e. exactly the signs stated.
   - Old: "Lemma 45.2 holds exactly, with one sign convention for each parity;"
   - New: "(S1) and (S3) of Lemma 45.2 hold exactly, with the signs as stated. The code fixes the sign of the triangle term on the first instance of each parity and then requires it everywhere; it came out +1 for both. ((S2) was checked in batch 70.)"
   - Optional: add `assert SIGN == {0: 1, 1: 1}` before "ALL CHECKS PASSED" so that the check is not convention-free. This changes neither the output nor the log.

10. **§10: the a-versus-perturbed-a correction is misattributed.** It was round 9 that used a = ½ΣA_j (P583, Conventions; batch 70's "Fix"). Round 10 does not define a.
    - Old: "Round 10 used a = ½ΣA_j, …" → new: "Round 9 used a = ½ΣA_j, …".

11. **§10: one batch-70 correction is missing.** Add: "Round 9's §4 also said that a counterexample needs b below roughly (9/64)V². That is unjustified: only b − a < σ follows (batch 70)."
    - Optional: "Round 9 claimed" → "Round 9 guessed (its GUESS 7)", since that is how Fable labelled it.

12. **Attribution of Lemma 45.3(a) and Prop 45.9(b).**
    - Lemma 45.3(a) (f_i crosses P_j iff exactly one of e_{i−1}, e_i does) was proved first by the batch-69 referee (REPORT-batch69 §4, "New (PROVED, mine): skip-polygon lune bounds") and passed to Fable in the round-9 brief ("the 2B_j + 4 count you used").
    - In the intro, old: "Lemmas 45.2–45.4, Corollary 45.5, Theorem 45.6 and Proposition 45.9 were proposed by Claude Fable 5.2 (rounds 9 and 10)" → new: "…(rounds 8–10; Lemma 45.3(a) is the batch-69 referee's)".
    - In §12, add "Lemma 45.3(a)" to the batch-69 referee's line. Add "x₂ = 0 exactly in Proposition 45.9(b)" to the batch-70 referee's line.
    - In the Status block, old: "batch 69: Proposition 45.1;" → new: "batch 69: Proposition 45.1 and Proposition 45.9(b);" and old: "batch 70: … Proposition 45.9" → new: "… Proposition 45.9(a)". This matches the §12 table.

## Optional suggestions

- **Prop 45.9(b): the bound can be sharpened.** With x₂ = 0 and every B_j = 0, Prop 45.1 gives 2x ≤ a ≤ V(V−4)/2 + 2V = V²/2, so x ≤ V²/4 with no +2V term. The "+2V" is batch 69's route via z. The current text is true, only weaker.
- **Prop 45.9(b) proof: clearer wording.** "U contains Γ_od and −Γ_ev" → "the vertices of Γ_od and of −Γ_ev are vertices of U, and an open hemisphere is geodesically convex, so both lie in U's hemisphere".
- **§7: say where the lower bound comes from.** "hence κ = 1/8" → "hence κ ≤ 1/8, and so κ = 1/8 by the torus records".
- **§7: the data sentence on x₂ − b.** "Without climbing, the largest x₂ − b found over all logged polygons was +1" → "Over batch 69's 77 logged polygons (records, random polygons and stored optima) the largest x₂ − b was +1". The logged set contains climb optima.
- **§1: simpler form of the μ bounds.** "Σμ_j ≤ 2·½ΣA_j" → "Σμ_j ≤ min(ΣA_j, ΣB_j) ≤ 2·min(a, b)".
- **§11 and "In one paragraph": say how Bihan's N matches our V.** Add that Bihan's N is our V (N = n + k + 1 monomials). For V ≥ 9, M(4,V) is the minimum in Theorem 2.
- **§11: EKU's curves.** "for smooth curves" → "for frame-lifts of smooth spherical curves".
- **On publication:** update the Status line and the §12 row "Batch 72 … pending".

## Verdict

**CONFIRMED WITH FIXES.**
- The mathematics holds: every constant, the A44 intermediate inequality, the LP optimum and table, the code check and the logs.
- Fixes 1, 2 and 5 are genuine mathematical misstatements in the write-up. None affects a theorem.
- Fix 3 is a missing proof sentence.
- The rest are factual, data or attribution corrections.
