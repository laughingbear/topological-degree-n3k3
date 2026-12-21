# Batch 91 cold review: congruence for screws, record screw, criterion for Theorem S(ii), P4, P5

The referee came to this cold. The code is the certified lk from batch 90 (`rev/lkd.c`, `rev/lkw.py`), in the batch-89/90 sign
convention. The new scripts are `rev/b91scan.py`, `rev/b91an.py` and `rev/b91p3.py`, with their logs and `b91scan.json`.

**Scan.** All exact screws P(V; r, s) with 1 ≤ r < s < V/2, for V = 7..40, odd V included. That is 2278 screws.
- x is computed signed, and also x(P(V; r, −s)).
- For even V, x₂ and σ are computed too.
- Compute time: about 10 s.

## Verdicts

| Claim | Verdict |
|---|---|
| P1 | **PROVED** under the authors' hypotheses. Corrected and extended in Theorem P1 below. No exception in the scan |
| P1(c) | **PROVED** for x₂ modulo V (not 2V). σ is determined modulo 2V via V/2 |
| P2 | Logic **correct**. **R_V ∩ AR_V = ∅ PROVED for every even V.** So x(R_V) ∈ {rs, rs − 2V, rs − 4V, …} is **PROVED**. The crude lower bound is **open** |
| P3 | The formula **agrees** with brute force for every V ≤ 80. Its sufficient/necessary bounds hold. Its algebraic derivation was **not re-derived** (UNCLEAR as a proof; CONFIRMED as a statement for V ≤ 80) |
| P4 | Main claim **PROVED**, but its dichotomy is vacuous: λ = b + O((δ+ε)V² + V) always. The companion claim is **REFUTED as stated**: the implication runs the wrong way. Corrected form below |
| P5 | Given the inputs as stated, the constant is **C = 3**, not 4 |

## P1(a): computation

**Classification** (V even / V odd):

| | V even | V odd |
|---|---|---|
| vertex-coincident | 317 | 0 |
| not certified disjoint (DEG, no vertex coincidence) | 3 | 10 |
| disjoint | 819 | 1129 |

The 13 DEG cases are listed in `b91p3.log`. They are (15; 2, 7), (21; 4, 10), (30; 4, 14), (30; 8, 13), (30; 11, 14),
(33; 5, 16), (33; 8, 14), (35; 3, 17), (35; 8, 13), (35; 9, 16), (39; 4, 17), (39; 7, 19), (39; 10, 16). They were excluded.

**Congruence on the 1948 disjoint screws.**
- **Every case with r/g, s/g not both odd satisfies x ≡ rs (mod 2V).** There are 0 exceptions: 1561 with different v₂, 36 with
  equal v₂ and even V, and 68 with equal v₂ and odd V.
- The only cases with x ≢ rs (mod 2V) are the **283 screws with V odd and r, s both odd**. These are outside the claim's
  hypothesis.
  - On all 283, **x ≡ rs + V (mod 2V)**, exactly as Theorem P1(c) below predicts.
  - Example: (7; 1, 3) has x = −4 and rs = 3.
- So 2V is the right modulus; the extra +V occurs only in that excluded class.

**Further checks.**
- Negative frequencies: x(P(V; r, −s)) = −x(P(V; r, s)) on every disjoint screw, consistent with rs ↦ −rs.
- gcd(r, s) > 1 is covered in the scan, with no exception.

**The authors' 18 screws.** Every screw with rs + |x| ∈ 2V·Z and |x| ≠ rs, for even V from 12 to 30. There are exactly 18, and
**every one has x < 0**, so the congruence holds with signed x.

| screw | x | rs | screw | x | rs | screw | x | rs |
|---|---|---|---|---|---|---|---|---|
| (14; 2, 6) | −16 | 12 | (22; 3, 10) | −14 | 30 | (28; 4, 13) | −4 | 52 |
| (18; 2, 6) | −24 | 12 | (26; 2, 6) | −40 | 12 | (30; 2, 6) | −48 | 12 |
| (20; 4, 9) | −4 | 36 | (26; 2, 10) | −32 | 20 | (30; 2, 10) | −40 | 20 |
| (22; 2, 6) | −32 | 12 | (26; 4, 11) | −8 | 44 | (30; 2, 14) | −32 | 28 |
| (22; 2, 10) | −24 | 20 | (26; 4, 12) | −56 | 48 | (30; 4, 12) | −72 | 48 |
| (28; 4, 12) | −64 | 48 | | | | (30; 4, 13), (30; 8, 14) | −8, −8 | 52, 112 |

## P1(b): Theorem P1 (proved)

**Theorem P1.** Let V ≥ 3 and 0 < |r|, |s| < V/2, and let P = P(V; r, s) satisfy P ∩ AP = ∅.

(a) If v₂(r) ≠ v₂(s), that is r/g and s/g are not both odd, then **x(P) ≡ rs (mod 2V)**.

(b) If v₂(r) = v₂(s) = k and V is even, then P ∩ AP = ∅ forces v₂(V) ≤ k. (If k < v₂(V), the shift m = V/2^{k+1} gives a vertex
coincidence.) In that case **x(P) ≡ rs (mod 2V)** as well. This covers (14; 2, 6) and all such screws.

(c) If v₂(r) = v₂(s) and V is odd, then x(P) ≡ rs + Vs (mod 2V). That is rs when r and s are even, and **rs + V** when r and s are
odd.

**Proof.** The authors' sketch is essentially right. Here is the version that closes their doubts (i)–(v).

**1. The homotopy.**
- Let P_t be the renormalised straight-line homotopy of every edge to its arc of C_{r′,s′}. Here (r′, s′) ≡ (r, s) mod V is a
  chosen pair of representatives, with **s′ = s** kept narrow.
- Because |s|h < π, the z₂ coordinate never vanishes. So P_t is defined, and it never meets the core circle {z₂ = 0}.
- P_t(θ + h) = g P_t(θ), with g = diag(e^{ir′h}, e^{is′h}) = diag(e^{irh}, e^{ish}). The homotopy is g-equivariant because g is
  linear.

**2. Counting events.**
- Let Φ(t, θ, θ′) = (P_t(θ), −P_t(θ′)), a map [0,1] × T² → S³ × S³.
- lk(P₁, AP₁) − lk(P₀, AP₀) is the algebraic intersection number of Φ with the diagonal Δ. It is defined because Φ misses Δ on
  ∂: at t = 0 by hypothesis, and at t = 1 because C_{r′,s′} ∩ AC_{r′,s′} = ∅ when v₂(r′) ≠ v₂(s′).
- The group G = Z/V × Z/2 acts:
  - the shift (θ, θ′) ↦ (θ + h, θ′ + h), covered by g × g;
  - the swap (θ, θ′) ↦ (θ′, θ), covered by (A × A)∘τ, where τ exchanges the factors.
- Φ is G-equivariant.

**3. Signs are constant on orbits.** This settles doubts (ii) and (iii).
- The shift preserves the orientation of the domain, and g × g preserves both S³ × S³ and Δ.
- The swap reverses the orientation of the domain. τ reverses the orientation of S³ × S³ (sign (−1)^{3·3}) and fixes Δ
  pointwise. A × A preserves everything, since A has det +1.
- The net local sign is therefore +.

**4. Where the action is not free.**
- A swap∘shift^k fixes a point only for k = 0 (θ = θ′) or, for V even, k = V/2 (θ′ = θ + π).
- On θ = θ′, Φ = (p, −p) never meets Δ.
- On θ′ = θ + π, a hit means p = −g^{V/2}p, with g^{V/2} = diag((−1)^{r′}, (−1)^{s′}).
  - If s′ is even, the hit needs z₂ = 0, which never happens.
  - If r′ and s′ are both even, it needs p = 0.
  - If both are odd, then P = AP up to labelling, which is the vertex-coincident case, excluded.
- So Φ misses Δ on a neighbourhood of the non-free set.
- On the free part, perturb Φ G-equivariantly and rel ∂ to be transverse to Δ; this is standard on the quotient, which is a
  manifold. This settles doubt (i).
- The intersection points then form free G-orbits of size 2V with constant sign. Hence **x(P) − lk(C′, AC′) ∈ 2V·Z**.
- The authors' Step 4 argument for k = i + V/2 is equivalent to this one, but transversality is what makes the count legitimate.

**5. The endpoint.** By batch-90 Theorem S, step 4, lk(C_{r′,s′}, AC_{r′,s′}) = r′s′, including multiple covers.

**6. The three cases.**
- (a) Take (r′, s′) = (r, s). If s is odd, then r is even (the v₂ differ), and swapping the roles of r and s keeps the even
  frequency narrow.
- (b) Take r′ = r + V, with s even. Then v₂(r + V) ≠ k because v₂(V) ≤ k. And r′s′ = rs + Vs ≡ rs (mod 2V), since s is even.
- (c) Take r′ = r + V. This flips the parity of r, so v₂(r′) ≠ v₂(s). For V odd there are no non-free swap fixed points at all.
  The endpoint gives r′s′ = rs + Vs.

∎

**Answer to doubt (iv).** For equal v₂, the torus endpoint is replaced by C_{r+V,s}. That endpoint explains the stable values:
for (14; 2, 6), x = −16 ≡ 96 = 16·6 ≡ 12 (mod 28).

**Core circles** (the authors' concern). They matter only through the non-free set, and there they are avoided because the
coordinate of even frequency stays narrow, hence nonzero.

## P1(c): x₂ and σ

**x₂: proved modulo V.**
- Statement: let V be even, |r| < V/4 for the coordinate kept narrow on H and Q, |s| < V/2, v₂(r) ≠ v₂(s), and P disjoint from
  A(H ∪ Q). Then **x₂(P) ≡ 2rs (mod V)**.
- Proof: the same argument with domain [0,1] × S¹ × (S¹ ⊔ S¹) and only the shift, which acts freely (it swaps H and Q). There is
  no swap symmetry, so the orbits have size V. The endpoint is 2rs.
- Modulus V is right, not 2V:
  - in the range r < V/4 with different v₂, 60 of 515 screws fail modulo 2V;
  - 0 of 1110 fail modulo V, over all even-V screws where x₂ is defined, inside and outside the proved range.

**σ.**
- σ(P) = 2x(P(V/2; r, s)) (batch 90). So σ ≡ 2r̃s̃ (mod 2V), with (r̃, s̃) the representatives modulo V/2, whenever Theorem P1
  applies at V/2.
- In the scan, σ − 2r̃s̃ ≡ 0 modulo 2V on 708 cases and modulo V only on 120. I attribute the 120 to the "+V" class of P1(c) at
  odd V/2, but did not check this case by case.

**Adjacent twists.** Γ* = P(V; −ρ, −(ρ−1)). Theorem P1 for x₂ applies when ρ − 1 < V/4 and Γ* is disjoint from A(H ∪ Q). Then
x₂(Γ*) ≡ 2ρ(ρ−1) (mod V), so any bound |x₂(Γ*) − 2ρ(ρ−1)| < V/2 would pin it. **I know of no such bound.**

## P2: the record screw

**R_V ∩ AR_V = ∅ for every even V (PROVED).**

1. Write c_j = conj C(θ_j). Then the R vertices are ε_j c_j with ε_j = (−1)^j, R edge j is ε_j·E_j with E_j = [c_j, −c_{j+1}],
   and AR edge k is −ε_k·E_k. They meet iff E_j ∩ (−ε_jε_k)E_k ≠ ∅.
2. Points of E_j, after conjugating back, are z₁ = αw(1 − tζ) and z₂ = αw²(1 − tζ²), with w = e^{iθ_j}, ζ = e^{ih}, α > 0 and
   t ∈ [0, ∞] (where t = ∞ means the endpoint −c_{j+1}).
3. Hence arg(z₂/z₁²) = F(t) := arg((1 − tζ²)/(1 − tζ)²), independent of j. Two facts:
   - Im[(1 − tζ²)(1 − tζ̄)²] = 2(t + t²) sin h (1 − cos h) > 0. So F ∈ (0, π) for 0 < t < ∞, with F(0) = 0 and F(∞) = π.
   - d/dt F ∝ (1 − cos h)(1 + t²) + 2t sin²h > 0. So F is strictly increasing.
4. Case j − k even: E_j ∩ −E_k ≠ ∅ would need F(t) = F(t′) + π. That forces {t, t′} = {0, ∞}, i.e. c_j = c_{k+1} or
   c_{j+1} = c_k. This is impossible, since j − k is even, V is even, and j ≠ k ± 1.
5. Case j − k odd: E_j ∩ E_k ≠ ∅ would need F(t) = F(t′), so t = t′. Then z₁ forces w = w′, i.e. j = k, a contradiction. ∎

The authors' suggested route through e₂ = 0 is not needed.

**Logic.**
- The inequality 2x ≤ V²/2 + V/2 + x₂(Γ*) is for generic polygons. It transfers to the exact R_V because:
  - R_V ∩ AR_V = ∅ (just proved), so x is constant on small perturbations;
  - R_V* = conj M_V is disjoint from A(H ∪ Q) (batch 90), so x₂(Γ*) = 4 on small perturbations.
- Hence x(R_V) ≤ V²/4 + V/4 + 2 = (n−1)(n−2) + 3.5n.
- By Theorem P1(a) (v₂(n−1) ≠ v₂(n−2)), x(R_V) ≡ (n−1)(n−2) (mod 2V). Since 3.5n < 2V, this gives **x(R_V) ∈ {rs, rs − 2V,
  rs − 4V, …} (PROVED)**.
- So x(R_V) = (n−1)(n−2) ⇔ x(R_V) > rs − 2V.

**The crude lower bound is open.**
- No reviewed inequality bounds x from below.
- A possible route is to count the event orbits of the Theorem P1 homotopy for R_V: x − rs = 2V·(signed number of free orbits).
  By symmetry this reduces to pairs (edge 0, edge m), m = 0..V−1, each a 3-parameter system in (t, u, u′). Showing the signed
  total is ≥ 0 would suffice.
- Certified data (batch 90): x(R_V) = rs for V ≤ 40.

**Γ_k = P(4k; k, k+1).**
- Disjointness of the exact Γ_k is certified numerically for k ≤ 10 only. There, x(Γ_k) = k(k+1), x(Γ_k*) = k(k−1) and
  x₂(Γ_k*) = 2k(k−1), for k = 3..10.
- If disjoint, P1 gives x(Γ_k) ≡ k(k+1) (mod 8k).
- If Γ_k* is disjoint from A(H ∪ Q), P1(c) gives x₂(Γ_k*) ≡ 2k(k−1) (mod 4k).
- The known inequality gives only x ≤ 5k² with these values. That window is far wider than 8k, so **nothing is pinned**.

## P3: criterion for Theorem S(ii) on adjacent twists

**Verified against `crit.py` (brute force), for every V = 8..80 and 2 ≤ ρ < n/2.**
- The claimed criterion "(ρ−1)u₀ < n − 2ρ² + 3ρ" agrees in every case.
- The claimed sufficient bound (n ≥ 3ρ² − 5ρ + 2) and necessary bound (fails for n ≤ 2ρ² − 3ρ) hold throughout.
- ρ = 3 holds for n = 12 and n ≥ 14. ρ = 4 holds for n ∈ {24, 27, 28} and n ≥ 30. Both are as claimed.

**The value persists where the criterion fails.** For V ≤ 40, x₂(P(V; ρ, ρ−1)) = 2ρ(ρ−1) on all 72 cases, including the 48 where
the criterion fails. For these, the congruence modulo V is now a proof; the exact value is not.

**Γ_k claims.**
- For Γ_k* = conj P(4k; k, k−1), m = 2 is an interior double overlap for k = 3..10. **Confirmed** (all k would need the algebra,
  which is not done).
- For x(P(4k; k, k+1)), coordinate k overlaps at every m ≡ 2 (mod 4), for k = 3..10. **Confirmed.**

## P4

**Main claim: PROVED.**
- b ≤ V²/2 − 2x + x₂(Γ) ≤ V²/2 − (½ − 2ε)V² + δV² + λ, so λ ≥ b − (δ + 2ε)V².
- λ ≤ ½Σβ + V/2 ≤ b + V/2.
- This always gives λ = b + O((δ + ε)V² + V), and also ½Σβ ≥ b − (δ + 2ε)V² − V/2. The "either b small or λ near its ceiling"
  phrasing is therefore not a dichotomy; λ ≈ b in every case.

**Companion claim: REFUTED as stated.**
- With the floor, x₂* ≤ 2x − S + ½Σβ + V/2. So x + x₂* ≤ V²/4 follows from **½Σβ − S ≤ V²/4 − 3x − V/2**.
- Adding a + b ≤ V²/2 shows that this condition *implies* (a − S) + ½Σβ + b ≤ 3(V²/4 − x) − V/2.
- The converse would need a + b ≥ V²/2. So the stated inequality is necessary, not sufficient.
- With the correct condition, near the corner S ≳ V²/2 + ½Σβ − O(εV²). Since S ≤ a, this forces b ≤ V²/2 − a = O(εV²) and Σβ
  small. So "this route forces b small" is right.

## P5

- From the inputs as stated: σ = x(H) + x(Q) ≤ Σβ_j + O(V) (Lemma Q), and m∥ ≤ ½Σβ + V/2.
- So x₂ = σ + m∥ ≤ (3/2)Σβ + O(V) ≤ 3b + O(V), using Σβ ≤ Σμ ≤ 2b.
- **C = 3**, consistent with batch 89. The reader's C = 4 is loose bookkeeping.

## Unfinished / not checked

- P3's algebraic derivation was not re-derived; it was only checked against brute force for V ≤ 80.
- The lower bound x(R_V) > rs − 2V is open.
- Disjointness of the exact Γ_k for all k is open.
- The σ "mod V only" cases were not individually matched to the +V class.
- The equivariant-transversality step is standard but was written here without full detail.

## Do not build on

- "x ≡ rs (mod 2V)" for odd V with r, s both odd: the correct residue there is rs + V.
- x₂ ≡ 2rs modulo 2V: false in general; only modulo V is true.
- The companion inequality in P4 as a sufficient condition.
- x(R_V) = (n−1)(n−2) for all V as proved: still needs the lower bound.
- x₂(Γ*) = 2ρ(ρ−1) as forced: it is known only modulo V, with no bound to pin it.
