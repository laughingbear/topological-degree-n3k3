# Batch 83 cold review: cabling (P602) and Lambda

Referee scripts: `/home/claude/review83/rev/` (all exact integers / Fractions; no float enters any decision).

- `mylib.py`: my own primitives. Leibniz det4 (checked against `rq.det4` on 200 random cases). Exact rational null vector, used for the arc/triangle test. lk as the intersection with a cone chain. My own pencil page cells, crossing lists, P_k and (a_k, b_k).
- `t0.py`: lk sanity. Hopf link = +1 (the same convention as rq). lk(H, K) does not depend on the cone point and is symmetric on random pairs.
- `c2.py`: C1/C2. Rebuilds the cables, computes x with my lk under two perturbations, and finds the exact per-tip minimum of P over all page cells.
- `c4.py`: C4(i)–(iii). Counts every near and far crossing in explicit small-δ cables and compares each with the first-order rule.
- `c4b.py`: C4(iv). Tests whether the sign conditions are feasible, and checks the stored u.
- `c5.py`: C5. Computes φ on cables with transplanted apexes.
- `c6.py`, `c6r.py`: C6. My own φ from the definition, an explicit-apex check, dense in-cell sampling, and an exact refinement of the cells.
- `c7.py`: C7 and the Proposition 47.10 identities.

The lk convention was checked against the theory, not just against rq. On P2_coherent_violation_n24, my lk satisfies the sign-sensitive identities x = Σσ_k(−g_k) + lk(H′, W_g) and lk(H′, H) − ΣI(H′, Θ*_k) = lk(H′, W_g) of Proposition 47.10 (see C7). So the orientation of x is the one in which (P) and Theorem 47.5 are stated.

---

## C1. x(H_m) = m² x(H): **PROVED** (for every m, with δ = δ(m) small)

The argument is correct. For δ(m − 1) small, H_m lies in a tube N(H) and its projection to the core has degree m. So H_m − m·H = ∂(chain in N(H)). The antipodal tube −N(H) = N(−H) contains −H_m and is disjoint from N(H) because H ∩ −H = ∅. Bilinearity of lk on disjoint tubes gives lk(H_m, −H_m) = m·lk(H, −H_m) = m²·lk(H, −H).

The proof needs δ to depend on m (the offsets run up to (m − 1)δ). The claim should say "for δ < δ₀/m".

Numerically, with my own lk and two independent perturbations of −H_m: x = 72, 162, 288, 648 at m = 2, 3, 4, 6. This equals 18m² exactly (x(H14) = 18 with three perturbations).

## C2. Data: **CONFIRMED**

- `cable14.json` H14 is byte-identical to `a47/data/climb_n14_x18_W.json`.
- My rebuild of `mcable` (L = 10⁷, u·1000, noise seed 7) equals the H stored in `cable14_m2_n28.json` and `cable14_m3_n42.json`.

| m | n | x (own lk) | ΣP on file pages (own) | Σ_k min over all pages of P_k (own pencil) | tips with P > 0 |
|---|---|---|---|---|---|
| 1 | 14 | 18 | – | 0 | – |
| 2 | 28 | 72 | 1 (file: 1) | 1 | 13 |
| 3 | 42 | 162 | 2 (file: 2) | 2 | 13, 27 |
| 4 | 56 | 288 | – | 3 | 13, 27, 41 |
| 6 | 84 | 648 | – | 5 | 13, 27, 41, 55, 69 |

The tips with P = 1 are exactly the transition edges e_j (copies of h_13 joining strand j − 1 to strand j, j = 1…m − 1). This is the strand-swap cost; see C4/C5.

## C3. (P) false for every c′: **PROVED for all m** (after the fixes below), not just evidence

**What the finite table proves on its own.** The listed instances alone refute (P) only for c′ < (648 − 5)/84 ≈ 7.65 (the best ratio is at m = 6). A finite table is not a refutation of "(P) for some constant".

**What makes it a proof for all m.** The following combination does:

1. C1, with δ = δ(m).
2. The first-order rules C4(i)–(iii). I re-derived them by hand (below) and they are confirmed numerically.
3. Finite exact facts about H14, which I verified:
   - every tip has a page with P_k = 0, and on all of them (a_k, b_k) = (+, −);
   - the stored u satisfies T_k(u_k) > 0, det(v_k, v_{k+1}, u_k, u_{k+1}) < 0 and, at every tip, sgn D_k(u_k) = a_k and sgn D_k(u_{k+1}) ≠ b_k on a P = 0 page (14/14 tips).
4. A bound on the swap cost, which the claims only gesture at. Here is the bound.

   Every near pair (tip, edge) obeys the regular rule with s = the strand offset at the shared original vertex. For copies of h_{k−1} and h_{k+1} this holds automatically. Parallel copies of h_k have equal offsets at both ends (s₀ = s₁), with one exception: pairs in which exactly one member is the closing edge e₀ (offsets (m − 1, 0)) and the other is a transition edge e_j (offsets (j − 1, j)). Then s₀ = m − j > 0 and s₁ = −j < 0, and eps flips sign to sgn(s₀s₁)·det(...) = +.

   This gives at most 2(m − 1) extra crossings, so ΣP(H_m) ≤ 2(m − 1). The observed value is m − 1.

With these, for every m: x(H_m) − ΣP(H_m) ≥ 18m² − 2(m − 1) with n = 14m. That is ≥ 0.0918 n² − O(n), which exceeds c′n for every c′.

**Consequences.**
- (R) of Theorem 47.5 is false, since (R) ⇒ (P).
- The sign-word forms x ≤ ΣP + τ⁻ + m_inc and x ≤ ΣP + τ⁻ + τ⁺ + m_inc are false with any additive O(n). They are instances of (P) with c′ ≤ 3, because τ^±, m_inc ≤ n.
- Note the clash of notation: the "m" in those forms counts incoherent vertices, not strands.

**What is not proved or refuted.** (L\*\*), κ = 1/8 and V0 are untouched. Theorem 47.5 and Corollary 47.6 remain true; Corollary 47.6 is now vacuous.

## C4. Near-crossing analysis

**(i)–(iii): PROVED (first order) and CONFIRMED numerically.**

By hand, writing [y, z] := det(v_k, v_{k+1}, y, z) on the quotient R⁴/span(v_k, v_{k+1}):
- D_k^{(i)}(v_k + jδu_k) = (j − i)δ·D_k(u_k) + O(δ²).
- eps(copy of h_{k−1}) = sgn((j − i)·T_k(u_k)), since det(v_k, v_{k+1}, v_{k−1}, ·) = T_k by an even permutation.
- For copies of h_k at tip k − 1: eps = −sgn((j − i)T_k(u_k)).
- For parallel copies the determinant is second order: (j − i)²δ²·det(v_k, v_{k+1}, u_k, u_{k+1}).

All of these match the claim. I also derived the ι and side of each near crossing:
- A (copy of h_{k−1}): ι = −a_k, side = eps·a_k.
- B (copy of h_{k+1}): ι = b_k, side = −eps·b_k.
- C (parallel, regular): ι = sgn(s·D_k(u_{k+1})), and exactly one of the two orders lies in S_k⁺.

Direct test (`c4.py`): 40 random cables (n = 5–8, m = 2–4, random u and apexes, δ ≈ 10⁻¹⁰, no noise). The rule matches the computed existence, side, eps and ι for every pair:

| type | pairs | agree |
|---|---|---|
| A | 1474 | 1474 |
| B | 1474 | 1474 |
| C (regular parallel) | 1324 | 1324 |
| Cx (closing-edge exceptions, with the s₀s₁ rule) | 150 | 150 |
| far | 7432 | 7432 |

**(iv): REFUTED as stated** ("simultaneously satisfiable for generic H and pages"). It holds for the instance used.

At a tip with a_k = b_k, the four local conditions on (u_k, u_{k+1}) are infeasible whenever det(v_{k−1}, v_k, v_{k+1}, v_{k+2}) < 0. The conditions are T_k(u_k) > 0, sgn D_k(u_k) = a_k, T_{k+1}(u_{k+1}) > 0, sgn D_k(u_{k+1}) = −b_k, together with det(v_k, v_{k+1}, u_k, u_{k+1}) < 0.

Proof in the quotient plane, with q̄ at angle 0. For a = b = +, v̄_{k−1} sits at angle α and v̄_{k+2} at β, both in (π, 2π).
- The conditions force ū_k ∈ (α, 2π) and ū_{k+1} ∈ (0, β − π).
- [ū_k, ū_{k+1}] < 0 then needs ū_k < β, so α < β, i.e. [v̄_{k−1}, v̄_{k+2}] = det(v_{k−1}, v_k, v_{k+1}, v_{k+2}) > 0.
- The case a = b = − is the same.

Sampling (`c4b.py`) agrees:

| (a = b, sgn det(v_{k−1}…v_{k+2})) | configurations | feasible |
|---|---|---|
| (−, −) | 21 | 0 |
| (+, −) | 20 | 0 |
| (−, +) | 17 | 17 |
| (+, +) | 20 | 19 (one miss is a sampling miss) |

The stronger condition "no eps = + near crossing at all" is therefore not always available. Two weaker statements do hold:
- Only eps = + crossings in S_k⁺ count for P. By the side rules above, A never counts when a_k = −, and B never counts when b_k = +. For each fixed tip they can always be avoided; I did not prove this globally around the cycle.
- On H14 every tip has (a, b) = (+, −) and det(v_{k−1..k+2}) > 0, so the obstruction does not arise. The stored u verifies all conditions exactly.

Fix: replace "satisfiable for generic H and pages" with "verified for H14 with its P = 0 pages", or state the correct local criterion.

## C5. Λ and (L\*\*): **CONFIRMED WITH FIXES**

**Checks.**
- Near crossings lie outside W_k, which is antipodal and far from h_k. They count in φ iff ι = −1.
- From the ι rules: A always contributes exactly one crossing per pair, counted iff a_k = +. B contributes exactly one, counted iff b_k = −. C contributes one counted crossing iff sgn D_k(u_k) ≠ sgn D_k(u_{k+1}), and none otherwise.
- So the per-pair minimum is [a = +] + [b = −] = c(a, b), with c(−−) = c(++) = 1, c(−+) = 0, c(+−) = 2. Summed over k this is n + τ⁻ − τ⁺. All as claimed.
- The minimum is attained at all tips simultaneously: take u_k with D_{k−1}(u_k) > 0 and D_k(u_k) > 0. This is always feasible for generic H, since the two functionals are independent.
- The cable tips inherit (a_k, b_k): checked on 30 cables.

**Numerical test** (`c5.py`, 30 random cables, m = 2–4). With that u and transplanted apexes:

Σφ(H_m) = m²Σφ(H) + C(m, 2)·Σc_k + (m − 1)

holds exactly in 30/30 cases. The difference is 1, 2, 3 for m = 2, 3, 4. With random u the difference is always ≥ 2, ranging up to 39.

**Hence:** Λ(H_m) ≥ m²Λ(H) − (m − 1).

**Fixes.**
1. Only "≥" is justified. The minimum for H_m may use apexes not of cable form, so "= m²Λ" is unsupported.
2. "≥" is the direction needed: if Λ(H) > 0 (hence ≥ ½), then x(H_m) − Σφ(H_m) ≥ Λ(H_m) ≥ m²/2 − m, which beats c\*·mn. So (L\*\*) is false.
3. The swap cost is O(m) (exactly m − 1 here), not O(m²).
4. The logic is right, and in sharper form: (L\*\*) ⇔ Λ(H) ≤ 0 for all H ⇔ sup Λ < ∞.
   - (⇐): c ≤ 2 gives x ≤ Σφ + n + sup Λ.
   - (⇒): via the cable.

## C6. lamx.py exact 2Λ: **CONFIRMED WITH FIXES**

**The formula is right.** For c = αv_k + βv_{k+1} + t·w with t < 0, c ∈ W(q) with q = a·v_k + b·v_{k+1} + w iff a < α/t and b < β/t (λ₃ = −t). Every (a, b) is realisable in S_k⁺.

**Gap in the exactness argument.** The code uses one page representative per vertex cell of the pencil. The threshold minimum depends on the orders of the α/t and β/t values. These change inside a vertex cell where v_{k+1}, c, c′ (respectively v_k, c, c′) become linearly dependent, which can happen at isolated spheres within a cell. "One representative per cell is exact" is therefore not justified.

**Repair** (`c6r.py`). I refined each cell by all such swap spheres, so that the minimum is constant on each refined cell, and recomputed exactly. Every reported value survives. I also used my own φ from the definition, and on every page of two polygons constructed the explicit minimising apex and evaluated it (`c6.py check`). Dense sampling (8 page points per cell) found nothing lower.

| polygon | 2Λ lamx | 2Λ own (reps) | 2Λ own (refined, exact) | Λ |
|---|---|---|---|---|
| climb_n14_x18_W | −48 | −48 | −48 | −24 |
| climb_n18_x24_T5 | −20 | −20 | −20 | −10 |
| climb_n18_x24_W | −26 | −26 | −26 | −13 |
| violator_n30_appendixB | −32 | −32 | −32 | −16 |
| P2_violation_by2_n24 | −29 | −29 | −29 | −14.5 |
| P2_violation_m0_n18 | −23 | −23 | −23 | −11.5 |

Recommendation: add the swap-sphere refinement to lamx.py (cheap) before using it as an exact objective.

## C7. Dissection numbers: **CONFIRMED** (P2_coherent_violation_n24, own code)

| quantity | value |
|---|---|
| x | 4 (also lk(H′, −H) = 4) |
| ΣP | 1 |
| τ⁻ | 1 |
| τ⁺ | 1 |
| incoherent vertices | 0 |
| Σσ_k(−g_k) | 0 |
| lk(H′, W_g) | 4 (two cone points) |
| lk(H, H′) | −11 |
| ΣI(H′, Θ*_k) | −15 |

Both Proposition 47.10 identities hold: 4 = 0 + 4 and −11 − (−15) = 4.

---

## (a) Do not build on
- C4(iv) as stated (generic simultaneous satisfiability of the "no eps = + near crossing" conditions). It fails when a_k = b_k and det(v_{k−1}, v_k, v_{k+1}, v_{k+2}) < 0.
- "Λ(H_m) = m²Λ(H)". Only "≥ m²Λ(H) − (m − 1)" is proved.
- The phrase "O(m²) swap cost". It is O(m): exactly m − 1 here, at most 2(m − 1) in general.
- lamx.py's "exact" Λ via one representative per vertex cell, without the swap-sphere refinement. The values reported so far are correct, but the method is not exact in general.
- The finite table alone as a refutation of (P). It only refutes c′ < 7.65.
- Any route to κ = 1/8 through (P), (R) or the sign-word forms. All are false.

## (b) Safe to build on
- C1: x(H_m) = m²x(H), proved.
- C4(i)–(iii): the first-order near-crossing rules, including the ι and side rules and the closing-edge exception (s₀s₁ sign).
- The C2 numbers.
- (P) is false for every constant c′ (proof for all m: H14 + stored u + C1 + C4(i)–(iii) + swap bound ≤ 2(m − 1)). Consequently (R) and the sign-word forms (P₂), all-sign-changes and coherent-page are false with any O(n) correction.
- C5 in the form "(L\*\*) ⇔ Λ ≤ 0 for all H ⇔ Λ bounded above", with Λ(H_m) ≥ m²Λ(H) − (m − 1).
- The six Λ values (exact, after refinement).
- The C7 numbers.

## (c) Corrections to a47/README.md
The theorems stay valid: 47.5 ((R) ⇒ (P) ⇒ (L\*\*)) and Corollary 47.6 (now vacuous). The status statements about (P) need notes:
1. "In one paragraph", item 3: "No polygon tested refutes (P) … Whether (P) holds with some constant is open" → (P) is false for every constant (cabling, P602 / batch 83). (L\*\*) remains open.
2. §3, after Corollary 47.6: "It needs c′ > 1" → superseded: no constant works. The m-fold cable of climb_n14_x18_W has x = 18m² and ΣP ≤ 2(m − 1).
3. §8: add the row "(P) with any c′ | m-fold cables of climb_n14_x18_W (n = 14m, x = 18m², min ΣP = m − 1 at m = 2, 3, 4, 6)". Also add "(R) of Theorem 47.5" as false.
4. §9: remove (P) from the open list. Replace the last bullet's "Whether some O(1) correction suffices is unknown" with "no O(n) correction suffices".
5. Corollary 47.2′ and (L\*\*) are unaffected. Optionally record (L\*\*) ⇔ sup_H Λ(H) ≤ 0.
