# Round 14 reply: D_H ≤ C·V is not proved; exact decoupling, a half-sphere bound, and one isolated intrinsic lemma

**Bottom line.** I do not have a complete proof of D_H ≤ C·V. What I have is a PROVED reduction that removes K, the perturbation, the spokes, S₀ and the other half of Γ from the problem. The target becomes a statement about the n-gon H alone, one edge at a time, and I isolate one intrinsic lemma, (N) or its stronger form (W⁺), that would finish it. That lemma is a GUESS; I could only check it on torus and cable models. Nothing below is relaxation-only: every statement is about real polygons.

Notation is yours. I add: n = V/2, and ε_{kl} := sgn det(v_k, v_{k+1}, v_l, v_{l+1}) for l ∉ {k−1, k, k+1}, which is symmetric in k, l. C(h_k) is the great circle through h_k. For tip k with apex q_k := p_{j(k)}, S_k⁺ is the open half of S_k = P_{j(k)} bounded by C(h_k) that contains q_k, and S_k⁻ is the other half. Note −Δ_k ⊂ S_k⁻.

## 1. Exact H-only formula for D_H (PROVED, given your §00 form)

Start from your identity D_H = x(H) − Σ_k (p_out(k) + m_in(k)). Translate each crossing of K ≈ −h_l with S_k at u into the crossing of h_l with S_k at −u. The antipodal map swaps S_k⁺ and S_k⁻ and swaps the two sides of S_k.

Write the crossing point as c = a·v_k + b·v_{k+1} + t·q_k, so c ∈ S_k⁺ iff t > 0. Then det(v_k, v_{k+1}, v_l, v_{l+1}) has the sign of −t·D(v_k, q_k, v_{k+1}, v_{l+1}). Hence:

- a + crossing of K in S_k⁻ ⇔ h_l crosses S_k⁺ with ε_{kl} = +1;
- a + crossing of K in S_k⁺ ⇔ h_l crosses S_k⁻ with ε_{kl} = −1;
- a − crossing of K in Δ_k ⇔ h_l crosses −Δ_k with ε_{kl} = +1.

Define, over strict crossings of non-adjacent edges only:

- P_k := #{l : ε_{kl} = +1, h_l crosses S_k⁺}
- R_k := #{l : ε_{kl} = +1, h_l crosses −Δ_k} + #{l : ε_{kl} = −1, h_l crosses S_k⁻ ∖ (−Δ_k)}
- φ_k := P_k + R_k

**Proposition 1 (PROVED).** x(H) − Σ_k φ_k − 3n ≤ D_H ≤ x(H) − Σ_k φ_k.

The slack 3n is the at most 3 perturbation crossings per plane; each adds 0 or 1 to p_out + m_in. A consistency check: ½β_k − K·Δ_k = φ_k follows from alternation along H.

**Corollary 1a (decoupling, PROVED).** φ_k depends only on (H, q_k), and S_k = span(h_k, q_k). The apexes q_k are independent free points of S³, since any H with any apexes is a generic Γ. So

 sup over Γ with Γ_ev = H of D_H = x(H) − Σ_k min_q φ_k(H; q), up to 3n.

The target is therefore exactly this intrinsic statement:

> **(L\*\*)** For every closed n-gon H on S³: x(H) ≤ Σ_k min_{q ∈ S³} φ_k(H; q) + C·n.

**Corollary 1b (necessary condition, PROVED).** Put q_k next to the midpoint of h_k, so Δ_k is a sliver. Then (L\*\*) implies x(H) ≤ ½Σ_k #(H ∩ S_k) + C·n for arbitrary great spheres S_k ⊃ h_k. That is Lemma Q for K = −H with the (n/2)·c₀ term deleted. Any proof of the target must prove this.

**Consequence for falsification.** Your adversarial climbs maximised Ξ, J and so on, not D_H. Corollary 1a gives a much sharper attack: fix H and minimise φ_k over q separately for each k. Each minimisation is a finite problem: a pencil of spheres about C(h_k), then a triangle in the chosen sphere. I recommend this search before investing further in spokes.

## 2. The half-sphere bound (PROVED)

Since R_k ≥ 0, we get φ_k ≥ P_k. Define

 ω_k := Σ_{l ≠ k, k±1} ε_{kl}·[h_l crosses S_k⁺] = P_k − #{l : ε_{kl} = −1, h_l crosses S_k⁺}.

**Proposition 2 (PROVED).** D_H ≤ x(H) − Σ_k P_k ≤ x(H) − Σ_k max(0, ω_k).

**Lemma 2a (PROVED up to ±2).** ω_k does not depend on which half-sphere bounded by C(h_k) is used, up to ±2. Rotating the half-sphere about C(h_k) changes the algebraic count only when it sweeps v_{k−1} or v_{k+2}. So ω_k is the regularised linking number lk(H, C(h_k)), an invariant of (H, k) that does not see Γ's other half.

**Lemma 2b (PROVED up to ±1).** Let d be a generic point next to an interior point of h_k, displaced into S_k⁺. Recall x(H)/2 = deg(d) = Σ_{pairs {m,l}} ε_{ml}·[d ∈ cone(h_m, h_l)], the chord degree. Then d ∈ cone(h_k, h_l) iff h_l crosses S_k⁺. Hence

 x(H)/2 = tri_k + ω_k,

where tri_k is the signed number of pairs {m, l} not containing k with d ∈ cone(h_m, h_l) (chords of H through a point of h_k). The ±1 is the pair {k−1, k+1}.

## 3. The isolated lemma (GUESS)

> **(N)** Σ_k min over half-spheres S⁺ bounded by C(h_k) of P_k(S⁺) ≥ x(H) − C·n.
>
> **(W⁺)** (stronger, cleaner) Σ_k max(0, ω_k) ≥ x(H) − C·n, i.e. Σ_k max(0, lk(H, C(h_k))) ≥ lk(H, −H) − C·n.

By Proposition 2, either one gives D_H ≤ C·n for every Γ with that half, hence (Z″) and κ = 1/8. Both are sufficient, not necessary: they discard R_k. If they fail on data while D_H ≤ 0 holds, then R_k (the −Δ_k terms) is essential.

**Evidence (SKETCH, model computations only):**

- **Clifford-torus polygons T(p, q), p ≤ q ≤ n/2.** The tangent great circle stays in the solid torus on one side and is isotopic to its core. So ω_k ≈ p, and Σω_k ≈ n·p ≥ 2pq = 2x.
- **Thin cables around a great circle.** Σω_k ≥ 3x.
- **Cabling a core polygon.** Both sides scale by m² and the twist term is O(n), so (W⁺) is stable under cabling.
- **Relation to your data.** A factor-2 margin of this kind would match your observation that the margin of D_H grows with V (SKETCH).

**Warning (SKETCH).** The version without the positive part, Σω_k ≥ x − C·n, should be false. For an affine torus knot of the wrong chirality, x = 0, and Σω_k = −Σ tri_k is of order −n·q·√ρ. Test (W⁺), not (W).

**A link to Theorem 44.5 (SKETCH; signs and the O(n) regularisation unverified).** Orient C(h_k) along h_k. Then C(h_k) = h_k + [v_{k+1}, −v_k] + (−h_k) + [−v_{k+1}, v_k]. The complementary arcs are exactly the reversed edges of the alternated polygon of H plus its antipode (your Γ̃, built from H). So

 Σ_k ω_k = x(H) + y(H) − z(H) + O(n),

with y, z as in Theorem 44.5 applied to H, up to orientation conventions for Γ̃. On torus records this reads y ≈ x, z ≈ 0, consistent with (III) being saturated. If the signs check out, (W⁺) becomes a statement in your existing variables. One exact run fixes the signs.

## 4. What I could not do

- I did not prove (N) or (W⁺).
- I made no progress on Target A/B at u\*, on θ, or on M_s. Corollary 1b shows those routes are all attempts at the same S₀-free Lemma Q.
- When all S_k pass through a common point d, the cone from d gives a chain with no S₀ term, and x(H) is at most the number of mutually crossing pairs with ±d ∈ cone(h_k, h_l) (PROVED). Even then, a non-simple quadrilateral (d, v_k, q_k, v_{k+1}) can overcharge. So the common-point case does not give D_H ≤ 0 for free.

## 5. Cheap exact tests (integer determinants only, O(n²) per half)

Conventions: D_k(·) = det(v_k, q_k, v_{k+1}, ·). The edge h_l crosses S_k iff D_k(v_l)·D_k(v_{l+1}) < 0. The crossing point is c = |D_k(v_{l+1})|·v_l + |D_k(v_l)|·v_{l+1}. Solve c = a·v_k + b·v_{k+1} + t·q_k. Then c ∈ S_k⁺ iff t > 0, and c ∈ −Δ_k iff a, b, t < 0.

- **T1 (Prop. 1).** Check 0 ≤ x(H) − Σ_k(P_k + R_k) − D_H ≤ 3n on the corpus.
- **T2 (Lemma 2a).** Recompute ω_k with q_k replaced by random points; the values should lie within ±2.
- **T3 (Lemma 2b).** Check x/2 = tri_k + ω_k within ±1, with d = midpoint of h_k + η·q_k for small η.
- **T4 ((N) and (W⁺)).** Tabulate x(H) − Σ_k max(0, ω_k) and x(H) − Σ_k P_k on all halves. Then run adversarial climbs on H alone (n vertices, no Γ) maximising these two numbers. A value growing faster than n refutes the lemma but not the target.
- **T5 (target, decoupled).** For fixed H, compute min_q φ_k for each k and climb on x(H) − Σ_k min_q φ_k. This is the exact supremum of D_H over all Γ with that half.
- **T6 (§3 link).** Compare Σ_k ω_k with ±x ± y ± z for H to fix the signs.

If T4 holds with a linear bound, the whole problem is the single intrinsic inequality (W⁺) about linking numbers of an n-gon with the great circles of its own edges.