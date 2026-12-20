# Batch 78 cold review: interactive Fable session (2026-12-20)

Reviewer scripts are in /home/claude/review78/rev/. None of the provided files were modified. All geometry is exact integer arithmetic in my own code (`rev/mylib.py`, `rev/mycert.py`). The only things I reused from the project code were the instance generator conventions (same `randint` generator and seeds as cnt2.py) and, for C5, `ear.State` itself, since C5 is about that code.

Validation of my own code: the common-apex identity x(H) = Σ_k σ_k(o) (Theorem A) held on 300/300 random polygons, and ψ_k = N⁻(S_k) held on 2785/2785 tips. So my σ, ψ, lk and crossing conventions agree with §0 of the brief.

## Summary table

| Claim | Verdict |
|---|---|
| C1 (a) arithmetic | **PROVED** (exact rationals) |
| C1 (b) the chain | **PROVED, conditional on V0.** Every step after V0 follows from reviewed items. Two wording problems are noted below. |
| C1 (c) V0 = "L2 without the quadratic term" | **Yes** (C = 2, c = 0 row, 7/52) |
| C1 (d) 23/168 and 37/272 | **PROVED** |
| C2 L1 is false | **CONFIRMED** (independent lk and cost code) |
| C3 n = 4 certificates in all 16 patterns, count depends only on pattern | **CONFIRMED-NUMERICALLY** (4000 instances, independent enumerator). Fable's "iff" is FALSE. |
| C4 no fixed parity | **CONFIRMED** (independent recount matches 132/132 seeds) |
| C5 ear-test data | **CONFIRMED-NUMERICALLY on a spot sample.** "Every first move valid" is a tautology, not evidence. |

No bugs found in trees.py, cnt2.py, ear.py or safe1.py. There is one robustness caveat (see C3).

---

## C1

### (a) Arithmetic: correct
- Normalise V² = 1. Line L1 (Thm 44.5): 8x ≤ ½ + 3.5a + b with a = ½ − b gives x ≤ 9/32 − 5b/16. Correct.
- Line L2 from V0: x ≤ 1/4 + b/2.
- The two lines meet where 1/32 = (13/16)b, so b = 1/26 and x = 7/26 (L1 gives the same value at b = 1/26). Hence κ = 7/52 ≈ 0.134615.
- L1 decreases in b and L2 increases, so the worst case of min(L1, L2) is at the crossing. b = 1/26 is in the feasible range.

### (d) The analogous cases: correct
For a line L2 of the form x ≤ 1/4 + c·b (c = (C−1)/2 when x₂ ≤ C·b):
- the crossing is at b = 1/(32c + 10), with x = 1/4 + c/(32c + 10);
- c = 1 (C = 3, Addendum 45) gives b = 1/42, x = 23/84, κ = **23/168**;
- c = 3/4 gives b = 1/34, x = 37/136, κ = **37/272** ≈ 0.136029;
- c = 1/2 gives **7/52**;
- c = 1/4 gives 19/144 = 0.131944 (matches the P587 table row C = 1.5);
- c = 0 gives 1/8.

All checked with Python Fractions.

### (b) The chain, step by step

**0. What V0 says.** V0 is not defined in either provided brief; it exists only in Fable's session and the CLAIMS text. As written in CLAIMS ("|lk(γ, H)| ≤ ½Σ#(γ ∩ S_k) for the pushoff"), the statement is wrong if γ is taken to be the pushoff H′ of H: lk(H′, H) is a framing (self-linking) number, not x(H).
- The meaningful reading, which is also what the code does, is **lk(γ, −H)** with γ = H′. In bf.py mode 'V0' the band is {−1, 0} on every sub-face, the boundary is the cone over −H, and memb.lk_negH links against perturbed −H.
- Equivalently, lk(γ, H) with γ a pushoff of −H. The antipodal map preserves orientation and each S_k is a great sphere, so the two readings agree.
- Please fix the notation before anything is written up.

**1. V0 ⇒ x(H) ≤ Σψ_k + O(n).** This holds.
- Take γ = H′. Then lk(H′, −H) = x(H) (lk is symmetric, and x does not depend on the perturbation).
- #(H′ ∩ S_k) ≤ (strict non-adjacent crossings) + 3. The arcs h_{k−1}, h_k, h_{k+1} each contribute at most 1 after the pushoff, because a short arc meets a great sphere at most once unless it lies in it.
- By §3 (reviewed), ½·(strict crossings) ≤ ψ_k + ½. So the excess is at most 2n.
- Only γ = H′ and only the upper bound are used. "Exact V0 for all γ" is much stronger than this chain needs. What the chain actually needs is (Q₀) with c\* = O(1), only for the tip-plane family S_k = P_j (apexes = vertices of the other half). That is exactly the "pure form |x(H)| ≤ ½Σβ_j + O(n)" of P587 §6(b), i.e. Fable's earlier GUESS 2.

**2. D_H ≤ −Σσ_k + O(n).** This holds.
- Brief item 5 (round 14, cold-reviewed) gives D_H = x(H) − Σφ_k(q_k) − adj with adj ∈ [0, 3n].
- So D_H ≤ x(H) − Σσ_k − Σψ_k ≤ −Σσ_k + 2n.
- The signs are consistent with Theorem B and with Lemma 45.2: there x₂ = σ + m∥, so −Σσ_k plays the role of m∥.

**3. −Σσ_k ≤ Σψ_k + n.** This holds, and it does **not** need the unreviewed fact.
- |σ_k| ≤ ψ_k + 1 appears only in brief §5 hint 2b, marked "(dry-run reader, PROVED)". It is not marked reviewed, and it is not in P587.
- The chain uses only the lower half, −σ_k ≤ ψ_k. That is elementary from the §0 definitions: −Δ_k ⊂ S_k⁻, so φ_k = #(+ in S_k⁺) + #(+ in −Δ_k) + #(− in S_k⁻ ∖ −Δ_k) ≥ 0. This is round 14's P_k + R_k form. The reviewed step-function lemma gives the same (take g ≡ 0).
- So the step is justified without hint 2b. More simply: D_H ≤ x(H) − Σφ_k ≤ x(H) ≤ Σψ_k + O(n).
- Numerical check of the full two-sided bound |σ_k| ≤ ψ_k + 1 (`rev/c1_tests.py`, `rev/c1_adv.py`):
  - 96,150 tip/apex samples on random polygons and perturbed torus records, n = 6–15;
  - apexes uniform, near −h_k, and near vertices of −H;
  - 0 violations, and max(|σ_k| − ψ_k) = 1 is attained, so the "+1" is needed for the upper half;
  - 0 cases of φ_k < 0.
- Minor wording problem: the brief's "|σ_k| ≤ ψ_k + 1, *so* 0 ≤ φ_k" is a non-sequitur, since that bound only gives φ_k ≥ −1. The 0 comes from the definition.

**4. x₂ ≤ 2b + O(V).** This holds.
- Brief item 2 (Lean-checked): x₂ = Σ_halves[½Σ_tips β + D_H].
- For half H, tip k is the plane P_j with f_j = h_k, and β_j is the strict count by non-adjacent edges. The adjacent skip edges f_{j±2} only touch P_j at p_{j±1}. So ψ_k = ½β_j + {0, ±½}.
- Hence x₂ ≤ Σ_halves Σ_tips β + O(V) ≤ 2b + O(V), using Lemma 45.3(b) and Σμ_j ≤ Σ B_j = 2b.
- The definitions match across the records: x₂ = lk(Γ, −Γ_ev) + lk(Γ, −Γ_od) = lk(Γ, −Γ⁽²⁾) for V even, and b = ½ΣB_j in both briefs.

**5. Final step.** 2x ≤ a + x₂ (Prop 45.1) ≤ a + 2b + O(V) ≤ V²/2 + b + O(V), using a + b ≤ V²/2. So x ≤ V²/4 + b/2 + O(V). This holds; only the upper bound on x₂ is needed. Odd V follows via V + 1 (reviewed).

**Unproved things the chain rests on:**
- (i) V0 itself, which is a hypothesis.
- (ii) Prop 45.1, which is published but not Lean-checked (brief B.4).

Nothing else.

### (c) Comparison with the A46 line L2
- A46 (P587 §3) has |x₂| ≤ 2b + 6b²/V² + 6.5V, so x ≤ V²/4 + b/2 + 3b²/V² + 3.25V. The quadratic term is Theorem S's 3m² shadow term per half after balancing.
- V0 replaces |x(H)| ≤ ½Σβ + 3m² + O(n) with ½Σβ + O(n). So yes: the V0 line is exactly L2 without the quadratic term, up to the O(V) constant. It is the "C = 2, c = 0 (pure Y removal)" row of the P587 table, 0.134615 = 7/52.
- Fable's route through D_H gives the same C = 2 as the existing σ + m∥ route. The lossy step −Σσ_k ≤ Σψ_k is the analogue of |m∥| ≤ ½Σμ_j + V/2 (Lemma 45.3(c)), which is sharp on even screws.
- So **V0 gains only about 0.0007 over the current 0.135288 and cannot reach 1/8 by this chain.** Reaching 1/8 needs C = 1, i.e. D_H = O(V), which is (L\*\*).
- Note: in the P587 brief I was given, the A46 balancing step is still marked "UNREVIEWED, ours". I did not re-review it here.

---

## C2: L1 is false. CONFIRMED.

Script: `rev/c2_check.py`, my own lk and cost code.

- **H is generic:** no 4×4 minor of H is zero (n = 7).
- **x(H) = 0** under 4 different perturbations of −H.
- **φ_k = 0 for every k** at the given apexes, from my σ + ψ code, so Σφ = 0.
- **lk(γ, −H) = 1**, the same value in all 15 evaluations:
  - 5 cone points;
  - both orders, A = γ / B = −H and A = −H / B = γ;
  - exact −H and a perturbed −H.
- **γ is a valid polygon:** no consecutive antipodal vertices.
- **cost(γ) = 0**, with 0 degenerate tests. Cost was computed from scratch: the crossing point from the 5-vector kernel, inside −Δ_k iff α, β, t < 0, ι = sgn D_k(end).
- **The 4 crossings match the JSON exactly:** seg1/S5 up outside, seg4/S6 down inside, seg7/S5 down inside, seg10/S6 up outside, each with cost 0.

I also checked that the cost rule's orientation is the right one, since the counterexample depends on it. On 1582 random tips, applied to H's own non-adjacent edges:
- Fable's rule (ι = −1 outside −Δ costs; ι = +1 inside −Δ costs) equals φ_k on **1582/1582**.
- The swapped rule matches on only 618/1582. On γ the swapped rule would cost 4 and there would be no counterexample.

So L1 is the natural generalisation of φ_k to arbitrary curves, and it fails.

Two remarks:
- Applied to γ = H′, L1 would give x(H) ≤ Σφ_k + O(1) per tip, i.e. (L\*\*) with c\* = 0 up to adjacent terms. The §4 violators (T = +14 at n = 30) already contradict exact L1 in spirit. The new example is still useful because it is tiny (n = 7, x = 0).
- The example only refutes the **exact** inequality (lk − cost = 1). It says nothing against L1 + O(1) or L1 + O(n).

Caveat: L1's precise statement (Fable's stage-1 text) was not among the provided files. I took the definition from memb.py and the brief's φ formula.

---

## C3: n = 4 tree certificates. CONFIRMED-NUMERICALLY. Fable's "iff" claim is FALSE.

**Definition check.** The certificate specification (Fable stage 3, item (3)) is not in the provided briefs. I checked trees.py against its own docstring and against the geometry:
- every point of every fan curve lies on S_k (asserted in my code);
- G_{k+1} = S_k ∩ S_{k+1} contains −v_{k+1} and the point of the triangle with side {k, k+1};
- diagonal arcs lie on S_k ∩ S_j;
- the fan runs from the triangle with side {k, k+1} to the triangle with side {k−1, k}, and the orientation of −h_k is −v_k → −v_{k+1};
- 'short' mode fixes all arc bits (dom = (1,) for non-triangle variables).

**Independent enumerator** (`rev/mycert.py`): my own triangulations, fan order by cyclic offsets, cross product, and arc-crossing test via the adjugate kernel.
- It agrees with cnt_4…cnt_8 on short_total for every seed compared: 30 + 30 + 30 + 30 + 12 = 132.
- It also agrees on tri_with_short for n = 4, 5, 6.

**Pattern census** (`rev/c3_patterns.py`): 4000 fresh n = 4 instances (seeds 10⁶ + s), with pattern bit k = [h_{k+2} crosses S_k].
- All 16 patterns occur (193–297 instances each).
- The pair (#certificates for diagonal {0,2}, #certificates for diagonal {1,3}) is constant within every pattern.
- Pattern 0000 gives (3, 3). The other patterns give (2, 2), (2, 3) or (3, 2).
- **Neither diagonal ever has 0 certificates.** So "exists iff no edge crosses its opposite sphere" is false.
- Why this is plausible: for n = 4, two of the four fan curves are short-arc triangles, which are automatically simple. Only the two quadrilaterals constrain the signs.

**Robustness caveat (not a bug on this data).** In trees.py, simple() and open_simple() return False on Degenerate, so a degenerate configuration is silently counted as "no certificate" instead of raising. My enumerator raises on degeneracy and never did, so the counts are unaffected here. On structured inputs (records, screws, apexes at vertices) this could undercount without warning. Better to raise.

---

## C4: no fixed parity. CONFIRMED.

- My recount reproduces short_total exactly (see C3).
- **Short totals take both parities at every n:**

  | n | example totals |
  |---|---|
  | 4 | 4, 5 |
  | 5 | 9, 14 |
  | 6 | 23, 46 |
  | 7 | 77, 56 |
  | 8 | 268, 237 |

- **The 'any'-mode counts also take both parities at n = 4, 5, 6:** any_raw, any_cls_pts_diags, any_cls_pts.
- The counting itself is right. In short mode each certificate is a triangle-sign vector per triangulation, short_total sums over all triangulations, and the arcs are determined.
- So no mod-2 invariant (degree-type argument) exists for these totals, in either mode.

---

## C5: ear tests. Spot-checked; consistent, with one important caveat.

**Logic of ear.py.** The joints lie on S_i ∩ S_j, the new arcs lie on the right great circles, and the closing curve on S_j is π_j + [P(j,l) → t] + [t → P(i,j)]. The new open paths are prefixes of the final closed curves. The final step uses one point of S_a ∩ S_b ∩ S_c for all three remaining spheres. Every short-arc tree certificate is reachable by ear removal in any order compatible with its triangulation. So "valid" is a necessary condition and "safe" (extends to a certificate) is the right notion. safe1's `fix={tri: s}` matches ear's point t: (k−1, k, k+1) is a cyclic shift of the sorted triple, so the sign is the same. I verified this numerically: 324/324 moves agree with my enumerator.

**"Every first move valid" is a tautology.** The first closing curve is the short-arc triangle −h_j + two arcs, which is always simple. The new π_i and π_l are two short arcs on distinct circles meeting at a joint, which are always simple. So 100% validity carries no information.

**Spot sample** (`rev/c5_spot.py`): 60 instances, n = 6, 7, random apexes, safety from my own enumerator using the actual points.

| Measure | Result |
|---|---|
| First moves valid | 782/782 |
| Safe | 762/782 = 97.4% (claim: 97.5%) |
| a = 0 moves | 370, of which 16 unsafe (so a = 0 is not sufficient) |
| Instances with a safe a = 0 move | 60/60 |
| Instances with a certificate | 60/60 |
| G0 random completion | 26/60 = 43% |
| G0 dead ends | 34, all at \|R\| = 3 |

The 29% G0 figure in the claim comes from a different mix: n up to 9 and half of the runs with minimising apexes. 43% at n = 6–7 with random apexes is not inconsistent with it. I did not have the safe_*/greedy_* data files, so the quoted percentages themselves are not re-verified.

---

## Bugs found
- No computational bugs in the reviewed code paths.
- Minor: trees.py and ear.py treat Degenerate as "not simple", which can undercount silently on structured inputs (see C3).
- Notational error in CLAIMS C1: lk(γ, H) for the pushoff should be lk(H′, −H). See C1 (b), step 0.
- Brief §5 hint 2b: "so 0 ≤ φ_k" does not follow from |σ_k| ≤ ψ_k + 1. The 0 comes from the definition.

## What must not be built on
1. **Do not present V0 as a route to κ = 1/8.** Even exact V0 for all γ gives only C = 2, i.e. κ = 7/52 ≈ 0.134615, a gain of about 0.0007 over the current (unreviewed) 0.135288. The loss is in −Σσ_k ≤ Σψ_k, the same place as |m∥| ≤ ½Σμ.
2. **V0 is unproved.** 7/52 is conditional. The chain needs only the weaker one-curve (γ = H′), one-sided, O(n)-slack version for the tip-plane family. State it that way if it is pursued.
3. **|σ_k| ≤ ψ_k + 1 is not cold-reviewed** (dry-run reader only). It is numerically solid (0 failures in about 96k samples, and the +1 is attained), but the chain does not need it.
4. **Exact L1 is dead.** Any membrane or charging scheme must allow an additive slack. The counterexample does not rule out L1 + O(1) per tip.
5. **Fable's n = 4 "iff" characterisation is false.** Do not use it as a model for general n.
6. **There is no parity invariant** for certificate counts (short or any mode).
7. **The 100% first-move validity is automatic** and is not evidence for the ear strategy. The meaningful numbers are the safe fraction and the completion rates. Greedy completion stays well below 100% and every dead end is at |R| = 3, so the ear process alone is not a proof mechanism.

## Reviewer scripts (/home/claude/review78/rev/)
- mylib.py: det, kernels, lk in the cone convention, perturbation
- c1_tests.py, c1_adv.py: Theorem A validation, ψ = N⁻, |σ_k| ≤ ψ_k + 1, x vs Σψ
- c2_check.py, c2_rule.py: L1 counterexample and cost-rule orientation
- mycert.py, c3_patterns.py, my4.txt … my8.txt: independent certificate counts
- c5_spot.py, c5_signs.py: ear spot checks and the safe1 sign convention
- v0_bf.py: 12 small instances; bf V0 mode and plain-band mode both feasible (context only)
