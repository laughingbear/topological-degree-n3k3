# The page inequality: an apex-free sufficient condition for the constant 1/8, and why it is false (2026-12-20)

> **Status:** cold-reviewed in five batches, each with the referee's own exact code ([referee/](referee/)):
> - batch 76: Proposition 47.1 (Fable round 14);
> - batch 77: the pentagon identity and reduction behind Proposition 47.12;
> - batch 78: Theorem 47.13 (the conditional 7/52) and the stage 1–4 refutations;
> - batch 79: Lemma 47.3, Theorems 47.4 and 47.5, the dual-polygon identities (Proposition 47.10) and the stage 5–9 data;
> - batch 80: Propositions 47.7–47.11, Theorem 47.14 (refined Lemma Q) and its LP, and the (P₂) counterexamples.
>
> Every statement marked PROVED below was confirmed there; one remark that batch 80 found to be informal is not claimed (§9).
> Write-up review: batch 82 (CONFIRMED WITH FIXES, applied; see §11). Not peer-reviewed.
>
> **Update (2026-12-20, later the same day): the page inequality (P) is FALSE for every constant** (Theorem 47.15, §8a; cold-reviewed
> in batch 83, which proved it for all cable multiplicities). Theorem 47.5 and Corollary 47.6 remain true as implications, but their
> hypotheses (R) and (P) are false, so they give no route to 1/8. (L\*\*) is not refuted; §8a shows that it is equivalent to Λ(H) ≤ 0
> for every H, the form that survives cabling (Proposition 47.16). The text below is the original, with the status of (P) corrected
> where it is mentioned and with the new §8a. Write-up review of the update: batch 84 (CONFIRMED WITH FIXES, applied).

Forty-seventh addendum. It continues the forty-fifth ([n4-skip-planes-23-168/](../n4-skip-planes-23-168/README.md)) and the
forty-sixth ([n4-balanced-tilt/](../n4-balanced-tilt/README.md)), whose notation is used. **It does not change the constant**
(still (497 − 5√265)/3072, Addendum 46). It records a reduction of the conjectured constant 1/8 to a single inequality about one
polygon with free pages, which turned out to be false (§8a), the tools proved on the way, and a list of natural sharp forms that are false. Found with Claude: most
statements were proposed by Claude Fable 5.2 in round 14 and in an interactive session on 2026-12-19/20, and tested and corrected
by Claude Opus and the batch referees (attribution in §11). Fable's own write-up of the session, with full proofs, is
[notes/fable-session-writeup.md](notes/fable-session-writeup.md); the brief it worked from is
[notes/interactive-brief.md](notes/interactive-brief.md).

**In one paragraph.**
1. By Addendum 45, κ = 1/8 follows from x₂ ≤ b + o(V²) (condition (Z″)). **Proposition 47.1** turns that, for V even and each half
   H of the skip polygon, into a statement about H alone in which the other half only supplies one free "apex" per edge: **(L\*\*)**.
2. **Theorem 47.5** shows that (L\*\*) follows from an inequality with no apexes at all, the **page inequality (P)**: for every
   closed n-gon H and every choice of a half great sphere (a "page") through each edge, x(H) ≤ Σ_k P_k + O(n), where P_k counts
   positive crossings of H with the k-th page.
3. **(P) is false for every constant** (update, Theorem 47.15 in §8a): running a suitable 14-gon m times around itself multiplies
   x by m² while, on suitable pages, Σ_k P_k stays at most 2(m − 1), so x − Σ_k P_k grows like n². Before that was found, three exact forms of
   (P), with the error term counted by sign changes of the edge-sign word ((P₂), an "all sign changes" form and the coherent-page
   form), had been refuted one at a time: (P₂) by 1 at n = 18 and by 2 at n = 24 (also on a fully coherent page system), the other
   two by 1 (§8); the 2-fold cable violates (P₂) and the all-sign-changes form by 15 (n = 28). Corollary 47.6 is therefore vacuous. (L\*\*) itself remains open.
4. Along the way: an inequality for "membrane" chains (Theorem 47.4), a criterion for coherence of consecutive pages
   (Proposition 47.9), exact identities for a dual polygon of triple points (Proposition 47.10), a refined Lemma Q (Theorem 47.14;
   no gain in κ), and the conditional constant 7/52 (Theorem 47.13).

## 1. Setting and notation

For the reduction (§2): V even, Γ a closed geodesic V-gon as in Addendum 45, H one of the half-polygons Γ_ev, Γ_od, n = V/2. Write
H = (v_0, …, v_{n−1}) with edges h_k = [v_k, v_{k+1}]. The tip plane of h_k is S_k = P_{j(k)} = span(h_k, q_k), whose **apex**
q_k = p_{j(k)} is the vertex of the other half between v_k and v_{k+1}.

From §2 on, H is any closed geodesic n-gon on S³ in general position, and the q_k are any generic points (one per edge). Then:
- D_k(·) = det(v_k, q_k, v_{k+1}, ·) orients S_k; ε_kl = sgn det(v_k, v_{k+1}, v_l, v_{l+1}) for l ∉ {k−1, k, k+1}.
- Only **non-adjacent** edges h_l (l ∉ {k−1, k, k+1}) crossing S_k strictly are counted. A crossing point is
  c = |D_k(v_{l+1})|·v_l + |D_k(v_l)|·v_{l+1} = αv_k + βv_{k+1} + t·q_k.
- The great circle C_k through h_k splits S_k into two open halves ("pages"): S_k⁺ ∋ q_k (t > 0) and S_k⁻. Δ_k is the triangle
  (v_k, v_{k+1}, q_k); its antipodal image **W_k = −Δ_k** lies in S_k⁻ (α, β, t < 0).
- A crossing has orientation ι = sgn D_k(v_{l+1}). N^±(R) is the number of crossings in a region R ⊂ S_k with ι = ±1. On S_k⁺,
  ε = −ι; on S_k⁻, ε = +ι.
- **P_k** = #{crossings in S_k⁺ with ε = +1} = N⁻(S_k⁺). σ_k = Σ ε·[crossing in W_k]. ψ_k = P_k + #{ε = −1 in S_k⁻} = N⁻(S_k).
  **φ_k = σ_k + ψ_k** = N⁻(S_k ∖ W_k) + N⁺(W_k) ≥ 0.
- x(H) = lk(H, −H), computed against a small generic perturbation of −H. H′ is the **corner-cutting pushoff**
  v′_k = v_k + η(v_{k−1} + v_{k+1}), η > 0 small; lk(H′, −H) = x(H).
- **Signs.** a_k = sgn D_k(v_{k−1}), b_k = sgn D_k(v_{k+2}); τ⁻ = #{k : (a_k, b_k) = (+, −)}, τ⁺ = #{k : (a_k, b_k) = (−, +)}.
- **Coherence.** At −v_k, G_k = S_{k−1} ∩ S_k is a great circle through ±v_k. Vertex k is coherent if the ray of G_k at −v_k on the
  S_k⁺ side of C_k and the ray on the S_{k−1}⁺ side of C_{k−1} are the same ray. m = number of incoherent vertices.

## 2. The reduction to one polygon with free apexes

Let K be a small generic perturbation of −H and β_k(K) = #(K ∩ S_k). Define **D_H = lk(Γ, K) − ½Σ_k β_k(K)**, so that, by (S1) of
Lemma 45.2 and the definition, x₂ = Σ_{halves} (½Σ_k β_k(K) + D_H).

**Proposition 47.1 (Fable round 14, Proposition 1 and Corollary 1a; batch 76).** For every half H,

    x(H) − Σ_k φ_k(q_k) − 3n ≤ D_H ≤ x(H) − Σ_k φ_k(q_k),

and φ_k depends only on H and q_k.

*Proof (batch 76).* A crossing of K's edge −h_l with S_k at −c corresponds to the crossing of h_l with S_k at c; the antipodal map
swaps S_k⁺ and S_k⁻ and the two sides of S_k. Substituting c into the determinant gives
det(v_k, v_{k+1}, v_l, v_{l+1}) = −(t/α)·D_k(v_{l+1}). Hence a positive crossing of K in S_k⁻ is a crossing of h_l in S_k⁺ with ε = +1,
a positive crossing of K in S_k⁺ is a crossing of h_l in S_k⁻ with ε = −1, and a negative crossing of K in Δ_k is a crossing of h_l
in W_k with ε = +1. Counting the terms of lk(Γ, K) − ½Σβ_k exactly gives ½β_k − K·Δ_k = φ_k + adj_k, where adj_k ∈ [0, 3] comes
from the three perturbed edges −h_{k−1}, −h_k, −h_{k+1}. The vertex q_k enters only S_k and Δ_k. ∎

Since any n-gon H with any generic apexes is a half of a generic V-gon (v_0, q_0, v_1, q_1, …), the apexes are free:

> **(L\*\*)** There is a constant c\* such that for every closed generic n-gon H and every family of generic apexes (q_k):
> **x(H) ≤ Σ_k φ_k(q_k) + c\*·n.**

**Corollary 47.2.** If (L\*\*) holds, then for every even V, |lk(Γ, −Γ)| ≤ V²/4 + O(V), so max|deg| ≤ V²/8 + O(V) on C(V,4) for V even.

*Proof.* Mirror so that x ≥ 0. By Proposition 47.1 and (L\*\*), D_H ≤ c\*n for both halves. By Lemma 45.3(b) and the
perturbation, Σ_halves ½Σ_k β_k(K) ≤ ½Σ_j (μ_j + 3) ≤ b + 1.5V. So x₂ ≤ b + O(V), and Proposition 45.1 gives
2x ≤ a + x₂ ≤ a + b + O(V) ≤ V²/2 + O(V). ∎

Only the orientation with x(Γ) ≥ 0 is needed, so (L\*\*) for all apex families is slightly more than necessary (batch 76). This
addendum does not treat odd V. The torus records (x = (V − 1)(V − 3)/4 for V odd) show that 1/8 cannot be lowered.

**Corollary 47.2′ (necessary condition; Fable round 14, Cor 1b; batch 76).** (L\*\*) implies
x(H) ≤ ½Σ_k #(H ∩ S_k) + O(n) for every choice of great spheres S_k ⊃ h_k: let q_k approach an interior point of h_k, so that W_k
becomes a sliver. This is Lemma 45.4 for K = −H without its S₀ term. On the torus records it holds with a factor-2 margin
(rec25: x = 132 against 262.5).

## 3. From membranes to the page inequality

A **V0 chain** is an integer 2-chain c = Σ_k c_k[S_k], with c_k a step function on S_k taking values in {−1, 0} on every sub-face
(sub-faces: the pieces of S_k cut out by the circles S_k ∩ S_l and by the arc −h_k), such that ∂c = −H (the antipodal image). For
such a chain, lk(γ, −H) = Σ_k Σ_{p ∈ γ ∩ S_k} ι_p c_k(p) for every closed γ in general position. Whether a V0 chain exists for given
spheres is decided exactly by a negative-cycle test (Proposition 47.7). R_k := {c_k = −1}; it is forced to lie next to −h_k on the
S_k⁺ side.

**Lemma 47.3 (pushoff lemma; Fable session; batch 79).** Along h′_{k−1}, h′_k, h′_{k+1} the signs of D_k at the vertices are
(a_k, a_k, b_k, b_k). So H′ crosses S_k next to h_k exactly once if a_k ≠ b_k and not at all otherwise, with ι = −1 exactly when
(a_k, b_k) = (+, −), and that crossing lies outside W_k. The non-adjacent crossings of H′ are those of H, with the same ι and the same
position relative to W_k.

*Proof.* D_k(v′_k) = η·D_k(v_{k−1}) and D_k(v′_{k+1}) = η·D_k(v_{k+2}), while D_k(v′_{k−1}) and D_k(v′_{k+2}) have the signs of
D_k(v_{k−1}) and D_k(v_{k+2}) for small η. ∎

**Theorem 47.4 (F1; Fable session; batch 79).** If a V0 chain exists for the spheres S_k = span(h_k, q_k), then

    x(H) ≤ Σ_k N⁻(S_k ∖ W_k) + τ⁻ + Ω,  Ω = Σ_k #{ι = −1 crossings of H′ with S_k in R_k ∩ W_k}.

In particular x(H) ≤ Σ_k φ_k(q_k) + τ⁻ + Ω.

*Proof.* x = lk(H′, −H) = Σ_k [N⁻_{H′}(R_k) − N⁺_{H′}(R_k)] ≤ Σ_k N⁻_{H′}(R_k). Split the negative crossings of H′ into the own-edge
ones (at most τ⁻ in total, by Lemma 47.3), those outside W_k (at most N⁻(S_k ∖ W_k)) and those in R_k ∩ W_k. ∎

**Theorem 47.5 ((R) ⇒ (P) ⇒ (L\*\*); Fable session; batch 79).** Consider:
- **(R)** every (H, q) admits a V0 chain with Ω ≤ c·n;
- **(P), the page inequality:** for every closed generic n-gon H and every choice of pages (a great sphere S_k ⊃ h_k and a side
  S_k⁺ for each k), **x(H) ≤ Σ_k P_k + c′·n**.

Then (R) ⇒ (P) ⇒ (L\*\*). (Only these directions are claimed.)

*Proof.* (R) ⇒ (P): fix the pages and let q_k tend to a point of −h_k from inside S_k⁺. Then W_k fills S_k⁻, so
N⁻(S_k ∖ W_k) → N⁻(S_k⁺) = P_k, and Theorem 47.4 gives x ≤ Σ_k P_k + τ⁻ + Ω ≤ Σ_k P_k + (c + 1)n. (P) ⇒ (L\*\*): for the page of q_k,
P_k ≤ φ_k(q_k), since φ_k = P_k + (a non-negative count). ∎

**Corollary 47.6.** The page inequality (P), with any constant, implies κ = 1/8 for V even (Corollary 47.2).

(P) is apex-free and LP-free: both sides are counts read off H and the pages. The climb polygon
[data/climb_n18_x24_W.json](data/climb_n18_x24_W.json) has x = 24 and min over pages of Σ_k P_k = 1 at n = 18, so c′ > 1 is needed.
**Update: no constant suffices; (P) and (R) are false (Theorem 47.15, §8a).**

## 4. Tools

All PROVED (batch 80 unless stated); full proofs in [notes/fable-session-writeup.md](notes/fable-session-writeup.md) §3 and §2.5,
with the corrections listed in [referee/REPORT-batch80.md](referee/REPORT-batch80.md).

**Proposition 47.7 (band duality).** For fixed spheres and a band system (an allowed interval of integer values on each sub-face), an
integer chain in the band with boundary −H exists if and only if lk(γ, −H) ≤ cost(γ) for every closed curve γ crossing ∪_k S_k transversally in sub-face interiors (batch 80's precise form of "closed cell path"),
where each
crossing costs the largest allowed value of ι·c there. Equivalently, the difference-constraint system on chamber potentials has no
negative cycle (H₁ of the union of the spheres vanishes, so all chains differ by coboundaries).

**Proposition 47.8 (flip lemma).** Feasibility of a band system does not change when four spheres pass through a common point, if no
−h_j and no window side is nearby.

**Proposition 47.9 (coherence is a sign condition).** Vertex k is coherent if and only if b_{k−1} = a_k. Hence, for fixed spheres,
flipping the page of S_k negates (a_k, b_k), replaces P_k by the count on the other page and toggles the coherence of vertices k and
k + 1; τ⁻ + τ⁺ = #{k : a_k ≠ b_k} depends only on the spheres; in a fully coherent system τ⁻ = τ⁺. (Batch 80 gave its own
three-line determinant proof; 3,767/3,767 vertices agree, and [code/check_page.py](code/check_page.py) re-checks them.)

**Proposition 47.10 (dual polygon; batches 79 and 80).** Let g_k be the point of S_{k−1} ∩ S_k ∩ S_{k+1} in S_k⁺,
Θ_k = (−v_k, −v_{k+1}, g_k) and Θ*_k = (v_k, v_{k+1}, g_k). Let W_g^∓ be the dual polygon through the g_k whose edge on G_k runs from
g_{k−1} to g_k along the short arc at a coherent vertex, and through ∓v_k at an incoherent one. Then
a(H) = Σ_k ∂Θ_k + W_g⁻ and H = Σ_k ∂Θ*_k + W_g⁺, so

    x(H) = Σ_k σ_k(−g_k) + lk(H′, W_g⁻),  lk(H′, H) − Σ_k I(H′, Θ*_k) = lk(H′, W_g⁺),

    lk(H′, W_g⁻) − lk(H′, W_g⁺) = Σ_{k incoherent} lk(H′, (−v_k, g_k, v_k, −g_k)),

with σ_k(−g_k) ≤ P_k termwise. (500/500 systems with m = 0…10 in batch 80.)

**Proposition 47.11 (tree certificates suffice for V0).** Given a triangulation of the index n-gon, a point of S_a ∩ S_b ∩ S_c for each
triangle, an arc of S_a ∩ S_b for each diagonal and an arc of G_k from −v_k for each side, if every resulting fan curve ∂_k ⊂ S_k
(−h_k followed by the arcs of the fan at k) is simple, their winding functions form a V0 chain.

**Proposition 47.12 (pentagon identity and reduction; dry run 15d, a Claude Opus reader of the round-15 brief; batch 77).** For any points p_k ∈ G_k,
x(H) = Σ_k lk(H′, Q_k) + lk(H′, W) with Q_k = (−v_k, −v_{k+1}, p_{k+1}, p_k) and W = (p_0, …, p_{n−1}). If all but r tips are
"admissible", then x(H) − Σ_k φ_k(q_k) ≤ lk(H′, W) + (n − r) + r(n − 2). (Statement and proof in
[referee/REPORT-batch77.md](referee/REPORT-batch77.md); lk is always taken against the fixed pushoff H′, because W can meet H in an open
set of configurations.)

Also proved (batch 80): the lune construction of the write-up §3.6, and the lower bound Ω_min ≥ x − Σ_k N⁻(S_k ∖ W_k) − τ⁻.

## 5. The conditional constant 7/52

**V0 (open).** For every closed n-gon H and every choice of great spheres S_k ⊃ h_k, a V0 chain exists. For the application only
the curve γ = H′ is needed, i.e. the pure form **|x(H)| ≤ ½Σ_k β_k + O(n)** (batch 78).

**Theorem 47.13 (Fable session; batch 78).** If the pure form holds for the half-polygons with their tip planes, then κ ≤ 7/52.

*Proof.* It replaces the shadow term of Corollary 46.3, giving x₂ ≤ 2b + O(V) (only this upper bound is needed; batch 78); the row C = 2, c = 0 of the table in §6 of Addendum 46
gives 7/52 (for a row x₂ ≤ C·b + O(V), κ = (1/4 + c′/(32c′ + 10))/2 with c′ = (C − 1)/2; C = 3 gives 23/168 and C = 2 gives
7/52). ∎

7/52 ≈ 0.13462 is below the proved (497 − 5√265)/3072 ≈ 0.13529 but cannot reach 1/8. V0 chains existed on every instance tested (Fable's session: 234 instances with n = 6–12, the violators with n = 14, 18,
24, and records to n = 21; batch 79 built chains on all 103 of its instances, up to n = 30).

## 6. A refined Lemma Q

**Theorem 47.14 (refined Lemma Q; Fable session; batch 80).** In the setting of Lemma 45.4, let β₀(H) be the number of edges of H
crossing S₀. Then

    |lk(H, K)| ≤ ½·Σ_j c_j(K) + ¼·(n + β₀(H))·c₀(K).

*Proof.* In Lemma 45.4's construction, γ_j and γ_{j+1} meet S₀ only at their endpoints, so the only constraint on the arc g_j ⊂ G_j is
to avoid h_j ∩ S₀. Choose the short arc whenever h_j misses S₀; then at most β₀(H) arcs are longer than π. A generic great circle
Λ ⊂ S₀ meets a short arc at most once and any arc at most twice, so #(Y ∩ Λ) ≤ n + β₀(H). Since Y·Λ = 0, the winding function w of Y
has oscillation at most ½#(Y ∩ Λ). The crossings of K with S₀ have zero signed sum, so subtracting min w gives
|Y₀·K| ≤ ¼(n + β₀(H))c₀(K). ∎

For x(H) it gives |x(H)| ≤ ½Σβ_j + ¼(n + β_min)β_min + O(n). In the setting of Addendum 46 this becomes |x₂| ≤ 2.5b + 2b²/V² + O(V),
which alone gives κ = 0.13613 and, combined with Addendum 46's row, leaves the LP at 0.1352875: **no gain** (batch 80; the new row
only wins for b > V²/8, where line (L1) already dominates).

## 7. Data

Exact integers throughout. [code/check_page.py](code/check_page.py) (output [logs/check_page.log](logs/check_page.log)) uses the
batch-80 referee's library and re-checks the counterexamples of §8, the exact minima below, and Proposition 47.9.

**Exact minimum over all page systems.** For fixed H, P_k, a_k and b_k are constant on each cell of the pencil of spheres through h_k
between consecutive spheres through vertices (batch 80 proved this; 0/3,456 mismatches). So min over all page systems of any
right-hand side of the form Σ_k (P_k + local sign terms) + (vertex terms) is an exact 4-state cyclic dynamic programme
(`code/lib/pencil.py`, `exact_G`). With G = min(RHS) − x:

| polygon (data/) | n | x | (P₂) RHS ΣP + τ⁻ + m | all sign changes ΣP + τ⁻ + τ⁺ + m | no transit term ΣP + m |
|---|---|---|---|---|---|
| P2_violation_m1_n18 | 18 | 8 | G = −1 | G = 1 | G = −3 |
| P2_violation_m0_n18 (= allsign_violation_n18's polygon) | 18 | 8 | −1 | **−1** | −2 |
| climb_n18_x24_W | 18 | 24 | 3 | 12 | −6 |
| climb_n18_x24_T5 | 18 | 24 | 4 | 12 | −6 |
| climb_n14_x18_W | 14 | 18 | 10 | 10 | −4 |
| violator_n30_appendixB | 30 | 14 | 16 | 25 | 1 |
| P2_violation_by2_n24 (exact climb) | 24 | 4 | **−2** | −1 | −4 |

On 63 further polygons (stored climb and violator polygons, torus records n = 7–25, 40 random n = 8–16) the exact (P₂) gap was at
least 1 (batch 80). Adversarial searches over H that minimise these gaps are summarised in [logs/climbs.md](logs/climbs.md) (the runs were stopped at about 13:31 PT after Theorem 47.15; the tables there are the 13:07 PT snapshot).

## 8. False statements

| Statement | Killed by |
|---|---|
| **(P)** with any constant c′, and **(R)** of Theorem 47.5 with any c | the m-fold cables of [data/climb_n14_x18_W.json](data/climb_n14_x18_W.json): n = 14m, x = 18m², min Σ_k P_k = m − 1 at m = 2, 3, 4, 6 and ≤ 2(m − 1) for all m (Theorem 47.15, §8a; batch 83). |
| (P₂) and the all-sign-changes form with any O(n) correction | the same cables (exact gaps −15 at n = 28, −76 at n = 42; batch 84). |
| **(P₂)** x ≤ Σ_k P_k + τ⁻ + m for every page system | [data/P2_violation_m1_n18.json](data/P2_violation_m1_n18.json): x = 8, ΣP = 5, τ⁻ = 1, m = 1. [data/P2_violation_m0_n18.json](data/P2_violation_m0_n18.json): a fully coherent page system (m = 0), x = 8, ΣP = 6, τ⁻ = 1. Both violate by 1 (batch 80, independent code). An exact climb found [data/P2_violation_by2_n24.json](data/P2_violation_by2_n24.json), n = 24, x = 4, violated by **2** (exact DP; [logs/climbs.md](logs/climbs.md)); the minimum is also attained by a fully coherent page system (m = 0), [data/P2_coherent_violation_n24.json](data/P2_coherent_violation_n24.json). |
| **All sign changes:** x ≤ Σ_k P_k + τ⁻ + τ⁺ + m | [data/allsign_violation_n18.json](data/allsign_violation_n18.json): x = 8, ΣP = 5, τ⁻ = 1, τ⁺ = 0, m = 1. Violated by 1 (found 2026-12-20 after batch 80; checked with the batch-80 library and with our own code). |
| **Coherent-page form:** x ≤ Σ_k P_k + τ⁻ + 1 for page systems with m ≤ 1 | m = 1: [data/P2_violation_m1_n18.json](data/P2_violation_m1_n18.json) (8 > 5 + 1 + 1; for m = 1 this is (P₂)). m = 0: [data/P2_coherent_violation_n24.json](data/P2_coherent_violation_n24.json), the n = 24 polygon (mirrored, x = 4) with a fully coherent page system, ΣP = 1, τ⁻ = τ⁺ = 1, m = 0: violated by 1, and (P₂) by 2 (batch 82: exact DP restricted to m = 0, independent evaluation). Batch 80 had found it tight (gap 0) on [data/P2_violation_m0_n18.json](data/P2_violation_m0_n18.json). |
| x ≤ Σ_k P_k + m (no transit term) | violated by 6 on both n = 18, x = 24 climb polygons (exact DP). |
| x ≤ Σ_k P_k + ½·#(sign changes of the word) | 24 > 1 + 18 on the n = 18, x = 24 polygon. |
| Exact page band (a chain with values {−1, 0} on S_k⁺ and 0 on S_k⁻) | the n = 18, x = 24 polygon: 24 > ΣP + τ⁻ = 19 (batch 80's corrected reason). |
| **(R₀):** Ω_min = 0 always | n = 18, x = 24 polygon with q_k → −h_k on the minimising pages: Ω_min = 11 at the limit (batch 79). |
| Ω_page ≤ #incoherent vertices | coherent page systems of the n = 18, x = 24 polygons: Ω_page = 2 and 3 at 0 incoherent vertices (batch 79). |
| lk(H′, W_g) ≤ τ⁻ (+1) on fully coherent systems | with random spheres, 55/142 fully coherent systems have A > τ⁻ + 1 (rec25: A − τ⁻ = 72; batch 79). |
| lk(H′, W_g⁻) ≤ #(sign changes) | 7 against 4 on the (P₂) counterexample; rec25 above. |
| **L1:** lk(γ, −H) ≤ cost(γ) in the windowed band ({0,1} inside W_k, {−1,0} outside) | an explicit closed γ with lk = 1 and cost 0 (n = 7; batch 78). Refutes exact L1 only. |
| Convex tree certificates always exist; certificate counts have a parity invariant; a local greedy ear rule always completes | session data: 0/240; odd counts in 12–16 of 30 at each n = 4–8; greedy rules complete on 29–48% of runs. Batch 78 confirmed independently that the counts take both parities at every n = 4–8, and found 43% greedy completion on its own n = 6–7 sample; the 0/240 and the quoted percentages were not re-verified (batches 78, 80). |
| n = 4: a certificate with diagonal {0, 2} exists iff no edge crosses its opposite sphere | certificates exist in all 16 crossing patterns (batch 78). |

**Not claimed false:** Fable's "pure ¾" bound |lk(γ, H)| ≤ ¾Σ_k #(γ ∩ S_k). Its argument was withdrawn (it used an oscillation
bound n/2 where the proved bound is n); the statement is unproved (batch 80). Theorem 47.14 replaces it.

## 8a. Cabling: the page inequality is false (added 2026-12-20; batch 83)

For a closed generic n-gon H, vectors u_k and an integer m ≥ 2 (in this section m is the cable multiplicity, not
the number of incoherent vertices of §1), the **m-fold cable** H_m is the closed mn-gon that runs through the
strands v_k + jδu_k (k = 0, …, n − 1) for j = 0, 1, …, m − 1 in turn, with δ > 0 small (and a small generic perturbation). Its edges are
copies of the edges of H, except the m − 1 *transition edges* joining strand j − 1 to strand j and the *closing edge* joining strand
m − 1 to strand 0, which are copies of h_{n−1} with different offsets at the two ends.

**Lemma 47.15a (Fable, second session; batch 83).** x(H_m) = m²·x(H) for δ < δ₀/m.

*Proof.* H_m lies in a tube N around H and is homologous to m·H there; −H_m lies in −N, which is disjoint from N because H ∩ −H = ∅.
Linking is bilinear on cycles in disjoint tubes. ∎

**Lemma 47.15b (near crossings, first order in δ; Fable, second session; batch 83).** Let T_k(u) = det(v_{k−1}, v_k, v_{k+1}, u). Give each
copy of the page of H at tip k the same apex q_k, and each copy of an edge its endpoint offsets. For two strands with offsets i < j, a
page of strand i at tip k and the copies in strand j of the three edges next to h_k (for transition and closing edges read i, j as
the offsets at the original vertex the two edges share), and for δ small enough:
- the copy of h_{k−1} crosses S_k iff sgn D_k(u_k) ≠ a_k, with ε = sgn T_k(u_k) (and in the reverse pair, strand i's edge against
  strand j's page, iff sgn D_k(u_k) = a_k, with ε = −sgn T_k(u_k));
- the copy of h_{k+1} crosses S_k iff sgn D_k(u_{k+1}) ≠ b_k, with ε = −sgn T_{k+1}(u_{k+1}) (reverse pair: iff equal, with the opposite ε);
- the parallel copy of h_k crosses S_k iff sgn D_k(u_k) ≠ sgn D_k(u_{k+1}), with ε = sgn det(v_k, v_{k+1}, u_k, u_{k+1}); for pairs
  consisting of the closing edge and a transition edge (offset differences of opposite signs at the two ends) both the crossing
  criterion and ε are reversed: they cross iff sgn D_k(u_k) = sgn D_k(u_{k+1}), with ε = −sgn det(v_k, v_{k+1}, u_k, u_{k+1}).
All other pairs (far pairs) cross exactly as the corresponding edges of H do, with the same ε and on the same page.
(Checked by the referee on 40 random cables: 1474 + 1474 + 1324 near pairs, 150 closing-edge pairs and 7432 far pairs, all in agreement.)

**Theorem 47.15 ((P) is false; Fable, second session; batch 83).** Let H be the 14-gon [data/climb_n14_x18_W.json](data/climb_n14_x18_W.json) (x = 18;
every tip has a page with P_k = 0 and (a_k, b_k) = (+, −)) and u the offsets in [data/cable14.json](data/cable14.json). Then for
every m ≥ 2 the cable H_m (δ small enough, depending on m) has n = 14m vertices,

    x(H_m) = 18m²  and  min over pages of Σ_k P_k ≤ 2(m − 1),

so x − Σ_k P_k ≥ 0.0918·n² − O(n). Hence **(P) fails for every constant c′, (R) fails for every constant c**, and every form
x ≤ Σ_k P_k + (a fixed linear combination of τ⁻, τ⁺ and the number of incoherent vertices) + O(n), required for all page systems,
is false.

*Proof.* The stored u satisfies T_k(u_k) > 0 and det(v_k, v_{k+1}, u_k, u_{k+1}) < 0 at all 14 tips, and at every tip there is a page
with P_k = 0 on which sgn D_k(u_k) = a_k and sgn D_k(u_{k+1}) ≠ b_k (exact finite check; not every P_k = 0 page works, e.g. only one of
the five at tip 0). Use these pages on every strand. By Lemma 47.15b, copies of h_{k−1} then cross only in the reverse order and
copies of h_{k+1} only in the forward order, both with ε = −1; regular parallel copies do not cross, since
sgn D_k(u_k) = sgn D_k(u_{k+1}) = + (because (a_k, b_k) = (+, −)); only the 2(m − 1) pairs of the closing edge with a transition edge
can contribute, at most one each; far crossings contribute m²·P_k(H) = 0. Lemma 47.15a gives x. ∎

Exact values ([code/check_cable.py](code/check_cable.py), [logs/check_cable.log](logs/check_cable.log); the referee's own code agrees):

| m | n | x | min over pages of Σ_k P_k | (x − ΣP)/n |
|---|---|---|---|---|
| 2 | 28 | 72 | 1 | 2.54 |
| 3 | 42 | 162 | 2 | 3.81 |
| 4 | 56 | 288 | 3 | 5.09 |
| 6 | 84 | 648 | 5 | 7.65 |

The positive page counts sit exactly on the transition edges. The cables for m = 2, 3 with their pages are stored as
[data/cable14_m2_n28.json](data/cable14_m2_n28.json) and [data/cable14_m3_n42.json](data/cable14_m3_n42.json).

**Remark (not every polygon cables this cleanly).** The sign conditions on u used in the proof cannot all be met at a tip with
a_k = b_k and det(v_{k−1}, v_k, v_{k+1}, v_{k+2}) < 0 (batch 83). The theorem needs them only for the 14-gon above.

**What cabling leaves of (L\*\*).** For φ_k every near crossing lies outside W_k and counts iff ι = −1. For a pair of strands the
least number of counted near crossings at tip k is c(a_k, b_k), with c(−, −) = c(+, +) = 1, c(−, +) = 0, c(+, −) = 2, and the minimum
is attained at all tips at once (take D_{k−1}(u_k) > 0 and D_k(u_k) > 0); the total per pair is n + τ⁻ − τ⁺. Define

    Λ(H) = x(H) − min over spheres, sides and apexes of Σ_k [φ_k + ½·c(a_k, b_k)].

**Proposition 47.16 (Fable, second session; batch 83).** Λ(H_m) ≥ m²·Λ(H) − (m − 1). Consequently (L\*\*) holds if and only if Λ(H) ≤ 0 for every H, if and
only if Λ is bounded above; and if (L\*\*) holds, it holds in the form x ≤ Σ_k φ_k + ½(n + τ⁻ − τ⁺).

*Proof.* With that u and the apexes of H transplanted to every strand, Σφ(H_m) = m²Σφ(H) + C(m, 2)·Σ_k c_k + (m − 1), and the
tips of H_m inherit (a_k, b_k). The last term is the strand swap: the 2(m − 1) pairs of the closing edge with a transition edge all
cross, and ι = −1 exactly for the m − 1 in which the page is the transition edge's (Lemma 47.15b with the offsets at v_0); 30/30
test cables in batch 83 and 12 on the 14-gon in batch 84 agree. Even the crude bound 2(m − 1) suffices below. If Λ(H) > 0 then Λ(H) ≥ ½ and
x(H_m) − Σφ(H_m) ≥ m²/2 − m, which exceeds c\*·mn for large m. Conversely c ≤ 2 gives x ≤ Σφ + n + sup Λ. ∎

The minimum in Λ splits over the tips, since φ_k + ½c(a_k, b_k) depends only on q_k. On the stored polygons: −24 (n = 14, x = 18), −10 and −13 (the two n = 18, x = 24 polygons), −16
(Appendix B), −14.5 and −11.5 (the (P₂) violators), all confirmed by the referee's refined-cell exact computation. Short hill climbs
(not reviewed) raise these values, so they are not the maximum; **whether Λ ≤ 0 always holds is open, and it is now the exact form
of (L\*\*).**

## 9. Open, and not claimed

- (L\*\*), equivalently Λ(H) ≤ 0 for every H (Proposition 47.16); V0 and its pure form (7/52). **(P) and (R) are no longer
  open: they are false (Theorem 47.15).**

- The growth of Ω_page with n was observed as Ω_page/n ≈ 0.6–0.9 at n = 14, 18; by Theorems 47.4 and 47.15 it is not O(n):
  on the page systems of Theorem 47.15, any V0 chain has Ω ≥ x − ΣP − τ⁻ ≥ 18m² − 16m + 2 in the page limit (if no V0 chain exists
  there, V0 itself fails).
- The write-up's §3.3 ("obstruction to a homotopy proof") is an informal remark, not a theorem (batch 80), and is not claimed.
- The exact sign-word forms of (P) tested are false: (P₂) by 2 (n = 24, also with no incoherent vertex), the all-sign-changes and
  the coherent-page forms by 1 (best found before cabling; later, unverified climb records are in [logs/climbs.md](logs/climbs.md)).
  For (P₂) and the all-sign-changes form no O(n) correction suffices (Theorem 47.15; on the 2- and 3-fold cables of §8a the exact
  gaps are −15 and −76). The coherent-page form restricts the page systems, so it is not an instance of (P), and the cables do not
  refute it (exact gaps +27 and +49 there, batch 84); whether it holds with an O(n) correction is open.

## 10. Literature

- Lemma 45.4 and the crossing-count bounds: see Addendum 45 (P586).
- A check on (W⁺)-type statements (linking of a polygon with the great circles of its edges) found no prior statement (project check
  P591, 2026-12-19).
- A V0 chain, seen from a generic point, is a polyhedral "roof" over H with one facet in each prescribed plane through an edge. Roofs
  over planar polygons correspond to bisector graphs (O. Aichholzer, F. Aurenhammer, D. Alberts, B. Gärtner, 1995; G. Eder,
  M. Held, P. Palfrader, IJCGA 28 (2018) 309–340), and weighted straight skeletons with mixed-sign weights can be non-planar and
  contain cycles (T. Biedl, M. Held, S. Huber, D. Kaaser, P. Palfrader, Comput. Geom. 48 (2015) 120–133). We found nothing on roofs
  over space polygons, on S³, or in connection with linking numbers, and no existence theorem we could use.

## 11. Reviews and attribution

| Review | Scope | Verdict |
|---|---|---|
| Batch 76 | Fable round 14: Proposition 47.1, Cor 1b, Lemmas 2a/2b | PROVED (orientation caveat noted in §2) |
| Batch 77 | pentagon identity and reduction (Proposition 47.12) | PROVED with c₁ = 1, under the H′ convention |
| Batch 78 | stage 1–4 of the session: Theorem 47.13, L1, n = 4, parity, ear tests | as in §5 and §8 |
| Batch 79 | stage 5–9: Lemma 47.3, Theorems 47.4, 47.5, Proposition 47.10 (m ≤ 1), the Ω computations | PROVED / CONFIRMED with fixes |
| Batch 80 | write-up §3 and §7, general m, the page-system computations, the (P₂) counterexamples | PROVED except §3.3; computations CONFIRMED with fixes |
| Batch 82 (write-up review) | this README, code and data (check_page.py re-run byte for byte; n = 24 record checked independently), logs/climbs.md, banner | CONFIRMED WITH FIXES (12 fixes, applied; found the coherent-page counterexample) |
| Batch 83 | cabling: Lemmas 47.15a/b, Theorem 47.15, Proposition 47.16, the Λ values | PROVED / CONFIRMED with fixes (applied: the theorem is stated for the 14-gon only; "≥" in Proposition 47.16; refined-cell Λ values; "a suitable u exists for generic H" refuted as stated, see the Remark in §8a) |
| Batch 84 (write-up review) | the cabling update: §8a, banner, §3, §9, §11, §12, logs/climbs.md (check_cable.py re-run byte for byte; independent lk, pages and u-conditions; exact (P₂) gaps on the cables) | CONFIRMED WITH FIXES (16 fixes, applied; found that the cables do not refute the coherent-page form) |

Attribution:
- **Claude Fable 5.2:** Proposition 47.1 and Corollary 47.2′ (round 14); Lemma 47.3, Theorems 47.4, 47.5, 47.13, 47.14 and
  Propositions 47.7–47.11, the lune construction and the (P₂) and all-sign-changes formulations (interactive session).
- **Claude Opus:** the Ω and page computations, the coherent-page test, the (P₂) counterexample (found by an adversarial search), the
  all-sign-changes counterexample, the n = 24 exact-climb record, Proposition 47.12 (dry run 15d), and this write-up.
- **Claude Fable 5.2 (2026-12-20, second session; project record P602, summarised in §8a):** the cabling argument, Theorem 47.15,
  the near-crossing rules and Λ.
- **The batch-83 referee:** the swap bound 2(m − 1) that makes Theorem 47.15 a proof for all m, the remark on tips that do not
  cable cleanly, the direction and O(m) swap cost in Proposition 47.16, and the refined-cell exact Λ.
- **The batch referees (76–80, 82):** the checks, the corrections and fixes recorded in their reports, the second (m = 0) (P₂)
  counterexample, the exact dynamic programme `exact_G`, and the general-m form of Proposition 47.10; the fully coherent n = 24 violation (batch 82).

## 12. Files

| Path | Content |
|---|---|
| `code/check_page.py` | exact checks (§7, §8, Proposition 47.9). Run `python3 -I -B check_page.py` from `code/` |
| `code/check_cable.py`, `logs/check_cable.log` | exact check of Theorem 47.15's table (§8a). Run `python3 -I -B check_cable.py 6` from `code/` |
| `code/lib/` | the batch-80 referee's exact library (`rq.py`, `pencil.py` with `exact_G`, `evalsys.py`) |
| `data/` | the counterexamples (H with the violating page points `pages_q`) and the stored climb polygons; the cabling data `cable14*.json` (§8a) |
| `logs/check_page.log`, `logs/climbs.md` | outputs and the climb summary |
| `notes/fable-session-writeup.md` | Fable's write-up of the session, with proofs (its status labels predate batch 80) |
| `notes/interactive-brief.md`, `notes/fable-round14-reply.md` | the brief and Fable's round-14 reply |
| `referee/REPORT-batch76.md` … `REPORT-batch80.md` | the cold reviews |
| `referee/REPORT-batch82-writeup.md` | the write-up review |
| `referee/REPORT-batch83.md`, `referee/scripts83/` | the cold review of §8a and the referee's code (own lk, pages, φ; refined-cell Λ in `c6r.py`) |
| `referee/REPORT-batch84-writeup.md` | the write-up review of the cabling update |
| `referee/scripts76/` … `scripts80/`, `referee/scripts83/` | the referees' code and logs; they keep the referees' working paths (`/home/claude/review83/…` for scripts83). `referee/scripts80/hclimbX.py` and `referee/scripts79/omclimb.py` are our climb drivers, not referee files; they keep their working paths |
| `SHA256SUMS` | checksums of every file |
