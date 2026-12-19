# Batch 69 cold referee: Fable round 8 (P578) and Opus pass P581 (2026-12-19)

I worked only in /home/claude/review69 (code and logs in work/). Nothing was pushed, posted or emailed. All linking numbers, crossing counts, A_j and B_j are exact integers, computed with the batch-67 primitives (core.py, selfq.py, copied unchanged) plus my r69.py. r69.py adds octant classification of P_j-crossings, the skip polygon, alternation, and a hemisphere test: an LP finds the functional, which is then verified exactly in integers. The LPs are leading-order relaxations (lp69.py, lp69b.py, scipy HiGHS).

## 0. Dictionary (P578 §0) against Addendum 44: CONFIRMED. The "naming mismatch" is only prose.
- Γ̃, S_j^±, A_j, B_j: same as A44. Fable's B_j is the number of antipodal Γ̃-edge pairs crossing P_j, which equals A44's B_j.
- Types: A44 arc I_α corresponds to the coefficient-sign pair (I_1 ++, I_2 −+, I_3 −−, I_4 +−).
  - Fable's ±(++++) is A44 {1,1} ∪ {3,3}, which counts x.
  - (++,−−) is A44 {1,3}, which counts y.
  - The 8 patterns with one equal and one unequal pair are A44's mixed types, ≈ −2z.
  - (±∓,±∓) is A44's ee, ≈ w̃/2.
  - So Fable's own formulas agree with A44. Only the sentence "mine attach ee to y and 1–3 to 2z" is a mislabel: there "ee" means "equal-equal signs", not "even arcs". No content discrepancy.
- **Four lune sums: CONFIRMED, exactly**, with lk(Γ₁,aΓ) = x, which held in every case (no O(V) needed). Tests t1_dict.py, seeds 1–4: 601 polygons (random V = 5..15 plus records V = 6..15), 0 failures:
  - ΣI(Γ₁,S⁺) = 2y − z;
  - ΣI(Γ₁,S⁻) = z − 2x;
  - both side lunes = x − y;
  - all four sum to 0.
  - For Γ̃₁ (24 polygons, exact): S^± give ±(2z′ − w̃) with z′ = lk(Γ̃₁,Γ) = z in all cases, and both side lunes give 0.
  - General rule (my derivation): both side lunes equal lk(A,aΓ) − lk(A,Γ) for any A, because {λ > 0} = S⁺ ∪ T is the hemisphere bounded by C_j.
- **"(I) in full form" |2y−z| + |2x−z| + 2|x−y| ≤ 2a: CONFIRMED (PROVED).** Each crossing lies in exactly one of the four lunes, so Σ|lune totals| ≤ 2a. The largest excess observed was 0.
- **δ-sum: CONFIRMED.** Σ ε_ij does not depend on c and equals the sum of the type totals exactly. Its distance from x + y − 2z + w̃/2 is at most 21V by A44's constants; the observed maximum was 0.5V (V ≤ 13).

## 1. Theorem C (V even, all B_j = 0): CONFIRMED (PROVED), with explicit constants
I checked each step.
1. *Supporting planes.* B_j(Γ) = 0 means that for U = alt(Γ) every u_k with k ∉ {j−1, j, j+1} lies strictly on one side of P_j. This holds because Γ-same-side corresponds to U-opposite-side.
2. *Pointed cone.* A line in cone(u) would lie in every P_j. Generically P_j ∩ P_{j+1} ∩ P_{j+2} ∩ P_{j+3} = 0. So **U lies in an open hemisphere**, and conv is a 3-polytope in a chart with every consecutive triple a facet.
3. *Γ outside Q.* The positive-hemisphere part of [u_{2k}, −u_{2k+1}] is the ray extending the polytope edge [p_{2k+1}, p_{2k}] beyond p_{2k}. It meets Q only at p_{2k}. The other part lies in the antipodal hemisphere.
4. *z.* Take the cone disk over U from an interior point. Γ₁ meets it only near the V/2 shared vertices, at most 2 edges × 2 triangles each, so |lk(Γ₁,U)| ≤ 2V. The same bound holds for aU, so **|z| ≤ 4V**.
5. *w̃.* w̃ = 2lk(U₁,U) + 2lk(U₁,aU). The second term is 0 because the hemisphere separates U from aU. For the first, the outward radial push-off misses Q, so it gives 0. A44's perturbation bound then gives **|w̃| ≤ 24V** for any vertex push-off.
6. *x.* With B ≡ 0, a ≤ V(V−4)/2 + 2V = V²/2. So 2x ≤ a + |z| gives **x ≤ V²/4 + 2V**.

Fix to the wording: step 2 is the real content, and it is exactly the hemisphere case of Opus (1d) (see §3).

Exact tests: 0 violations of |z| ≤ 4V, of x ≤ V²/4 + 2V, or of "U in an open hemisphere".
- 32 random "band" polygons (zigzags across a thickened random closed curve on S², V = 8..20 even). All have B ≡ 0, and none is a torus record (x = 0 for all).
- 38 further band starts, followed by B ≡ 0-constrained hill climbs maximising |x|, |z| or |w̃| (V = 12, 16).
- The 2 P580 V = 8 examples.

Observed: **z = 0 on every even B ≡ 0 polygon**. The largest |w̃| was 7 (adversarial climb, V = 12) and the largest x was 8 (V = 16). From band starts, unconstrained climbs of z − b (Fable's robustness test 5, V = 12) reached at most 0.

Caveat: every B ≡ 0 even polygon found has small x. I found no even B ≡ 0 polygon with x of order V²; no even screw polygon with V ≤ 20 has B ≡ 0. So the bound on x is proved but not stress-tested near V²/4.

V odd (Fable's GUESS): UNCHECKED beyond the data.
- The P580 V = 7 example has Q in a hemisphere, with z = −1.
- The records have Q in a hemisphere and x_Q = 0.
- Descent on ΣB from random V = 11 starts never reached 0 (8 failures of 20,000 steps each).

## 2. "Barner false as a matroid statement": CONFIRMED
All three P580 examples (V = 7, 8, 8) have B ≡ 0 and a non-alternating chirotope of U: the sign counts are 29/41, 23/12 and 38/32. **But U lies in an open hemisphere in all three**, as Theorem C step 2 says (verified with an exact integer functional). So "non-convex" in P580 means "not cyclic-polytope order", not "not in convex position".

## 3. Opus P581 claims
- **(1a) duality: CONFIRMED.**
  - Γ̃ = Q + aQ − C_V for V odd, and Q + aQ for V even: derived arc by arc.
  - z(Q) = z(Γ) exactly on all 30 even-V polygons tested (t6_dual.py, 67 polygons).
  - For V odd, |z − z_Q| ≤ (V−3)/2 observed; the proved bound is |lk(·,C_V)| ≤ V/2 twice, plus the perturbation term.
  - ΣA_j(Q) = ΣB_j(Γ) exactly for V even, and within V for V odd (observed 0.76V).
  - |a_Q − b| ≤ 1.55V and |a − b_Q| ≤ 1.47V observed.
- **(1b) |z − 2x_Q| ≤ b + O(V) and |x − x_Q| ≤ V²/4 + O(V) for all V: CONFIRMED (PROVED).**
  - Observed: |2x_Q − z| − b ≤ 8 (records, V = 17: the (V−3)/2 defect term), and |x − x_Q| − V²/4 ≤ −0.89V.
- **(1c) "(Z) ⟺ z ≤ b + 2x_Q + O(V)": the wording needs a fix.** The right-hand side is a theorem, true for every polygon, so it is not equivalent to (Z). The correct statement: (Z) holds whenever x_Q ≤ o(V²) in the x ≥ 0 orientation. A counterexample needs x_Q ≥ (z−b)/2 − O(V), so x and x_Q must both be large and of the same sign.
- **(1d) Q in an open hemisphere ⇒ |z| ≤ b + O(V): CONFIRMED (PROVED).**
  - Then x_Q = 0 exactly, and (1b) applies.
  - The O(V) here is the a_Q excess (≤ 2V, plus V/2 for V odd) plus |z − z_Q| (0 for V even, ≤ V/2 + perturbation for V odd).
  - **Correction:** Opus's remarks "B_j = 0 alone does not give it (P580)" and "B_j = 0 ⇒ Q convex is false" are wrong as stated. For V even, B ≡ 0 does force the hemisphere (Theorem C step 2), and all P580 examples are in a hemisphere. Only the alternating-matroid form fails.
- **Circle identity |x + y − z| ≤ a: CONFIRMED** (exact identity; slack at least 2 in 601 tests). It is implied by Fable's full (I): S⁺ + T is the hemisphere bounded by C_j.
- **LP table: CONFIRMED** (lp69.py). Every row reproduces: 9/32; 7/26 for z ≤ 2b, |w̃| ≤ 2b, and |x_Q| ≤ b/2 (that last one only with the Q-side constraints); 19/72 for z ≤ 1.5b and |w̃| ≤ b; 1/4 for (Z), and for (E) with the Q side.
  - Fix: (D) |x+y| ≤ a cuts to 7/26 only when it is applied to Q as well, giving |w̃| ≤ 2b. Applied to Γ alone it leaves 9/32.
  - Also: (C) applied to Γ gives 1/4 directly (x ≤ ΣA/4 ≤ V²/4).
- (C), (D), (E) remain GUESSES. My incidental data: max (C) margin +0.75, (E) −6.25, (D) −7.

## 4. Lemma D and the strip
- **Lemma D: CONFIRMED, exactly, with the P_j orientation** (601 polygons, 0 failures):
  - ΣI(Γ₁,Δ) = 2y − y₂
  - ΣI(Γ₁,−Δ′) = y₂ − z
  - ΣI(Γ₁,−Δ) = x₂ − 2x
  - ΣI(Γ₁,Δ′) = z − x₂
  - Hence z = x₂ + s⁺ = y₂ − s⁻ exactly.
- **New (PROVED, mine):** the alternation bound applies to any subset of P_j, so |x₂ − 2x| ≤ a. Hence **2x ≤ a + x₂ exactly** (x ≥ 0).
  - So **(Z″): x₂ ≤ b + o(V²) alone gives κ = 1/8**.
  - x₂ = lk(Γ, aΓ⁽²⁾) needs no push-off, because Γ and aΓ⁽²⁾ are disjoint (perturbed and clean values agreed in all 54 tests).
- **Fable's "either (Z′a) or (Z′b) alone cuts the LP vertex": half REFUTED** (LP, lp69b.py, with the full 8-octant budget).
  - (Z′b) x₂ ≤ b gives 1/4.
  - (Z′a) does not cut the profile even with C = 0, i.e. no strip crossings at all: then z = x₂ = y₂ = V²/16 is feasible.
  - The 8-octant refinement alone does not cut either; Fable was right there.
- **Data (t5_zprime.py: 77 polygons, namely records V = 7..17, random V = 8..15, all stored optima; plus climbs):**
  - On records, s⁺ = s⁻ = 0 and x₂ = y₂ = z = −(V−3)/2.
  - Over all logged polygons: max x₂ − b = +1 (P580 V = 7, b = 0), max s⁺ − b = 0, max |s⁻| − b = 1, max w̃ − 2b = 4.
  - Unsigned strip crossings: about 0.6b on random polygons. The climbs reached uns − 2b = +2 (V = 11, uns = 16, b = 7) and uns − 4b = +2 (V = 13, b = 1, uns = 6). So (Z′a) is plausible only with C ≥ 2 plus O(V), and it is useless without (Z′b) anyway.
  - Climbs on x₂ − b (V = 11, 12, 13, 15, random and record starts, 6 runs): best −1 (V = 15 record start), with the others between −12 and −2.
  - Climbs on s⁺ − b: −3; s⁻ − b: −4; w̃ − 2b: −14.
- **New (PROVED, mine): skip-polygon lune bounds.**
  - The skip edge [v_{i−1}, v_{i+1}] crosses P_j iff exactly one of e_{i−1}, e_i does. So #(Γ⁽²⁾ ∩ P_j) ≤ 2B_j + O(1): observed at most 2B_j + 4.
  - Corollary 44.2 with A = aΓ⁽²⁾ then gives |2x₂ − z₂| + |z₂ − 2y₂| + 2|x₂ − y₂| ≤ 4b + O(V), with z₂ = lk(aΓ⁽²⁾, Γ̃). The identities are exact (54 polygons), and the observed excess was at most 28 at V = 15 (b = 0 records).
  - So x₂ ≈ y₂ ≈ z₂/2 up to 2b. This does not cut the profile by itself: x₂ = y₂ = 1/16 is still feasible.

## 5. Fable §3, smaller items
- **Alternation duality: CONFIRMED.** z is fixed exactly; |w̃ − 2(x_Q+y_Q)| ≤ 5 and |w̃_Q − 2(x+y)| ≤ 6 observed.
  - Fix to the wording: (II) for Γ *follows from* full (I) for Q, via |2z − w̃| ≤ |z − 2x_Q| + |z − 2y_Q| ≤ 2b + O(V). That is an implication, not a symmetric exchange.
- **Refined (III): CONFIRMED.** The ee pairs split as U×U ∪ aU×aU, totalling x̃, and U×aU, totalling ỹ. The observed excess is ≤ 0 (30 even polygons). It does not cut the profile (LP).
- **The w̃ remark: CONFIRMED.**
  - Q = alt(record) (V odd): x_Q = 0 and Q lies in a hemisphere.
  - w̃_Q = 13, 29, 56, 90, 132, 182 for V = 7, …, 17, about 0.63V². So "w̃ ≤ o(V²)" is false.
  - The weaker |w̃| ≤ 2b + o(V²) survives the tests.
- **Winding numbers: CONFIRMED.** This is the circle identity, and C_j ⊂ P_j ∩ P_{j+1} gives the min bound.
- "No new inequality from lunes and types alone": consistent with all my LPs (octants, Q side, refined (III), skip lunes). Still a GUESS.

## 6. What is now proved about (Z), ranked
1. (Z) holds whenever the alternated polygon Q lies in an open hemisphere: |z| ≤ b + O(V) (Opus 1d).
2. For V even, B ≡ 0 forces this hemisphere: |z| ≤ 4V, |w̃| ≤ 24V and x ≤ V²/4 + 2V (Theorem C).
3. Universally, |z − 2x_Q| ≤ b + O(V) and |x − x_Q| ≤ V²/4 + O(V), so a counterexample needs x_Q ≳ (z−b)/2 > 0 quadratically.
4. Exact reformulations:
   - z = x₂ + s⁺;
   - 2x ≤ a + x₂, so (Z″) x₂ ≤ b + o(V²) is an alternative sufficient condition for κ = 1/8;
   - the skip lune bound |x₂ − y₂| ≤ 2b + O(V).
5. Not proved: (Z), (Z′a), (Z′b)/(Z″), (C), (D), (E).

**Most promising next lemma.**
- First choice: **(Z″) x₂ = lk(Γ, −Γ⁽²⁾) ≤ ½ΣB_j + o(V²)**.
  - It needs no push-off.
  - It alone gives 1/8 through an exact inequality.
  - x₂ ≈ z on every polygon tested (strip crossings are about 0 on records and small elsewhere).
  - The skip polygon's crossings of P_j are controlled by B_j, so the budget b appears naturally.
  - Evidence: max x₂ − b = +1 over 77 logged polygons and 6 adversarial climbs (V ≤ 15, best −1).
  - In the hemisphere case it follows from (1d), since z ≈ x₂ there. A proof route would combine the skip-lune identities (budget 2b) with an apex count for the pair (Γ, Γ⁽²⁾) or (Γ, E + O) (V even: Γ⁽²⁾ is the even and odd V/2-gons).
- Second choice: Opus's (C) |x| ≤ ¼ΣA_j + O(V). It gives 1/8 outright, and its margins are O(1) (+0.75 in my data, +2.25 at V = 15 elsewhere). But the margins have been creeping up with V, so its growth must be watched.
