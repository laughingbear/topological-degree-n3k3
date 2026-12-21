# The twist duality, a b-free inequality, and the linking numbers of the adjacent screws (Addendum 48, 2026-12-21)

> **Status:** the mathematics was cold-reviewed in five batches, each by a referee who came to it cold and wrote or ran independent code ([referee/](referee/)):
> - batch 88: the twist duality and the lune formula (sections 1–3);
> - batch 89: the b-free inequality, the family (J_α) and its counterexample (4.1–4.5, 5);
> - batch 90: the corner point and Theorem S (4.6, 4.7);
> - batch 91: the congruence for screws and R_V ∩ AR_V = ∅ (4.8, 4.9);
> - batch 92: Lemma T, Theorem A and Theorem B (4.10–4.12).
>
> Every statement marked PROVED below was confirmed there. Statements marked NUMERICAL, CERTIFIED NUMERICS or "not reviewed" are computations, not theorems.
> Write-up reviews: four cold reads of the note (see [referee/WRITEUP-REVIEWS.md](referee/WRITEUP-REVIEWS.md)); their corrections are applied. The last small set of corrections was not re-read. Not peer-reviewed.
>
> One slip in a referee report, which does not affect its verdict: REPORT-batch92, section 3.2, writes Ȳ′ = K/(1 + (K − 1)sin²y). The correct formula, used in 4.11 below, is K/(cos²y + K²sin²y).

> **Later the same day:** [Addendum 49](../n4-screws-x-le-rs-and-twists/README.md) proves several statements listed below as open, not claimed or numerical (x ≤ rs for screws; x₂ of the twists of the adjacent screws with r ≥ V/4; the threshold 3/2 for (J_α)). Its section 6 lists what changes here. The text below is left as published.

Nothing here improves the published constant (497 − 5√265)/3072 ≈ 0.1352884 of Addendum 46 ([n4-balanced-tilt](../n4-balanced-tilt/README.md) and the folders named in the top-level README). "Addendum 45" below is [n4-skip-planes-23-168](../n4-skip-planes-23-168/README.md).

## Plain-language summary

**The question.** Take a closed polygon with V corners on the 3-sphere, and its antipodal copy (every point moved to the opposite point of the sphere). The two curves are linked a certain number of times; half of that linking number is the degree. Bihan's question, for cyclic 4-polytopes, comes down to showing the degree is at most about V²/8. The published bound is about 0.1353·V². The conjectured maximum of the linking number is V²/4.

**What was shown.** If V is even, move every second corner of the polygon to its opposite point. Call the result the twisted polygon. Three things follow (items 1–3), and a fourth result (item 4) concerns the record polygons themselves. All are independently checked:

1. For each of the V spheres through three consecutive corners, the twist swaps the number of edges that cross it with the number that do not (the counts A_j and B_j).
2. A second linking number that our earlier bounds could not control (x₂, the linking of the polygon with the antipodal copies of the two polygons that join every second corner) differs between a polygon and its twist by a term with an explicit bound. In computations the bound is attained on small perturbations of the record screws.
3. Together these give a bound in which the troublesome count b has disappeared: |degree| ≤ V²/8 + V/8 + ¼·(x₂ of the twisted polygon), with x₂ taken with the sign that makes the degree positive.
4. Separately, the linking number of the best polygons known (the record screws) is now proved for every even V, by a new method that projects the polygon and its antipodal copy to a torus and shows the two projections never meet.

**What it says about 1/8.** It does not change the question. It says what a counterexample would have to look like: a polygon whose degree exceeds V²/8 by a definite fraction of V² must have a twist whose x₂ is also a definite fraction of V². For the record screws, the best polygons known, the twist is the trigonometric moment polygon (proved) and its x₂ equals 4 (proved for even V ≥ 10, computed at V = 8). The linking number of the record screws is proved for every even V ≥ 6: it is (V/2 − 1)(V/2 − 2) = V²/4 − 3V/2 + 2. So the record screws come within a vanishing fraction of the conjectured maximum V²/4, and at that corner the x₂ of the twist stays at 4. The same method gives the linking number r(r+1) for a whole family of screws (the "adjacent" ones), and the x₂ of their twists for part of the family.

**What it does not say.** It does not prove 1/8 and does not improve the published constant. The twist and the bound in item 3 cover only polygons with an even number of corners. Large values of the twisted x₂ do occur: a family computed exactly for k ≤ 10 has x₂ of the twist near V²/8. In every example we have, that happens only at degrees far below the maximum.

**Still open.** A real sufficient condition: show that a polygon with nearly maximal degree has a twist with small x₂. It is proved at the record screws (they are nearly maximal and their twists have x₂ = 4) and, by the same method, on the neighbouring screws of the adjacent family near that corner. For other polygons near them there is no firm evidence either way: our searches are known to miss polygons elsewhere, so their silence near the record screws is not evidence.

## 0. Notation and conventions

Γ = (p_1, …, p_V) is a closed generic geodesic V-gon on S³, indices mod V, edges e_j = [p_j, p_{j+1}]. AX is the antipodal image of X. As in Addendum 45:

- x = lk(Γ, AΓ) = 2·deg.
- P_j is the great 2-sphere through p_{j−1}, p_j, p_{j+1}. A_j and B_j are the numbers of non-adjacent edges that cross and do not cross P_j; A_j + B_j = V − 4; μ_j = min(A_j, B_j).
- a = ½Σ_j #(Γ₁ ∩ P_j) for a small perturbation Γ₁ of Γ, so a ≤ ½ΣA_j + 2V. b = ½ΣB_j. a + b ≤ V²/2.
- Δ_j is the triangle (p_{j−1}, p_j, p_{j+1}); f_j = [p_{j−1}, p_{j+1}]; Γ⁽²⁾ = Σf_j; x₂ = lk(Γ, AΓ⁽²⁾).
- For V even, Γ⁽²⁾ = H + Q, the V/2-gons through the even and the odd vertices, each oriented by increasing index. σ = x(H) + x(Q), where x(K) = lk(K, AK). m∥ = x₂ − σ. β_j is the number of edges of the half containing f_j that cross P_j strictly.
- Cabling: the m-fold cable Γ_m is the closed mV-gon through the strands p_j + iδu_j, i = 0..m−1. It multiplies x and x₂ by m² and V by m (batches 83, 84, 87).
- screw(V; r, s): p_j = (e^{2πirj/V}, e^{2πisj/V})/√2, with a small generic perturbation where the exact configuration is degenerate. Exchanging r and s is an orientation-preserving isometry and changes nothing. The record screws are screw(V; V/2 − 1, V/2 − 2).
- Near-extremal means x ≥ (¼ − ε)V² for small ε.

**Throughout this note V is even, except in 4.6 (the value of x), 4.7, 4.8, 4.10, 4.11 and the screw scans of 6.7, where odd V is allowed and this is said.** 4.12 needs V even. The twist is not defined for odd V, and 2.3 is false for odd V.

## 1. The twist

**Definition.** Γ\* = (s_1p_1, …, s_Vp_V) with s_i = (−1)^i. Shifting the starting vertex by one, or reversing the direction of traversal, replaces Γ\* by AΓ\*. Every invariant used below (x, x₂, σ, A_j, B_j, β_j) is the same for AΓ\* as for Γ\*, so the choice does not matter.

**1.1 (PROVED, batch 88).** Γ\* is generic and P_j(Γ\*) = P_j(Γ).

**1.2 (PROVED, batch 88).** A non-adjacent edge of Γ\* crosses P_j exactly when the corresponding edge of Γ does not. Hence A_j(Γ\*) = B_j(Γ), B_j(Γ\*) = A_j(Γ), μ_j is unchanged, b(Γ) = ½ΣA_j(Γ\*), and a(Γ\*) ≤ b(Γ) + 2V.

**1.3 (PROVED, batch 88).** Γ\*⁽²⁾ = H + AQ. Hence σ(Γ\*) = σ(Γ). Since each edge of Γ\*⁽²⁾ is f_j or Af_j and P_j is antipodally symmetric, β_j is unchanged.

**1.4 (PROVED, batches 88, 89).** The twist commutes with cabling. It commutes with reflection of S³, which reverses the sign of x, x₂ and x₂(Γ\*) and fixes a, b, β_j. Reversing the direction of traversal changes no sign.

## 2. The lune formula

For each j let L_j ⊂ P_j be the lune with corners ±p_j bounded by the half great circles through p_{j−1} and p_{j+1}, oriented so that ∂L_j = e_{j−1} + e_j − (the path p_{j−1} → −p_j → p_{j+1}). Let K_j be the half of Γ⁽²⁾ containing f_j. Put λ_j = I(L_j, AK_j) and λ = Σλ_j.

**2.1 (PROVED, batch 88).** x₂(Γ) = x₂(Γ\*) + λ, and λ = m∥(Γ) − m∥(Γ\*).

*Reason.* Γ − Γ\* = Σ_{j odd} ∂L_j and Γ − AΓ\* = Σ_{j even} ∂L_j. Link the first with AH and the second with AQ.

**2.2 (PROVED, batch 88).** |λ_j| ≤ ⌈β_j/2⌉, so |λ| ≤ Σ⌈β_j/2⌉ = ½Σβ_j + ½·#{j : β_j odd} ≤ ½Σβ_j + V/2. Attained on the record screws.

**2.3 (PROVED, batch 89).** ½Σβ_j ≤ ½Σμ_j ≤ b.

## 3. Consequences for the target (T)

**(T):** for every generic V-gon Γ, in the orientation with x ≥ 1, x₂ ≤ b + V/2.

**3.0 Background (PROVED, batch 87).** By Prop. 45.1, 2x ≤ a + x₂, so x₂ ≤ b + o(V²) is sufficient for 1/8, and it is needed only for near-extremal x. For generic Γ with x ≥ 1, cabling shows that x₂ ≤ b + o(V²) uniformly in Γ is equivalent to (T).

**3.1 Theorem (PROVED, batch 88).** x₂(Γ) ≤ x₂(Γ\*) + ½Σβ_j + V/2. The same holds with Γ and Γ\* exchanged (since Γ\*\* = Γ).

**3.2 Criterion (PROVED, batch 88).** (T) holds for Γ whenever σ + min(0, m∥(Γ\*)) ≤ b − ½Σβ_j.

*Reason.* Lemma 45.3(c) gives m∥(Γ) ≤ ½Σβ_j + V/2, so x₂ ≤ σ + ½Σβ_j + V/2. Statement 3.1 gives x₂ ≤ σ + m∥(Γ\*) + ½Σβ_j + V/2. The first is implicit in Addendum 45, the second is new, and the two are incomparable.

## 4. The b-free inequality

**4.1 Theorem (PROVED, batch 89).** For every Γ, with no sign hypothesis,

|2x(Γ) − x₂(Γ\*)| ≤ V²/2 + V/2, and likewise |2x(Γ\*) − x₂(Γ)| ≤ V²/2 + V/2.

By 2.2 the term V/2 can be replaced by ½·#{j : β_j odd}.

*Chain.* 2x ≤ a + x₂ (Prop. 45.1, which has no sign hypothesis); x₂ ≤ x₂(Γ\*) + ½Σβ_j + V/2 (3.1); ½Σβ_j ≤ b (2.3); a + b ≤ V²/2. The reverse sign follows by reflection, under which a and b are invariant (1.4). The second inequality is the first applied to Γ\*.

**4.2 Corollary (PROVED, batch 89).** |deg| ≤ V²/8 + V/8 + ¼·sgn(x)·x₂(Γ\*).

**4.3 What a counterexample must look like (PROVED; immediate from 4.1).** Every Γ with x ≥ (¼ + η)V² has x₂(Γ\*) ≥ 2ηV² − V/2.

This is a necessary condition on counterexamples, not a reduction of the conjecture. (The dry run found that the "sufficient condition" in the first draft, and in batch 89's minimal form, was equivalent to its own conclusion.)

**4.4 Genuine sufficient conditions.** Either of the following implies deg ≤ (1/8 + o(1))V² for even V:
- (J_α) for some α > 0 (section 5; PROVED sufficient, batch 89);
- there is δ(ε) with δ(ε) → 0 as ε → 0⁺ such that x ≥ (¼ − ε)V² forces x₂(Γ\*) ≤ δ(ε)V² for all V ≥ V₀(ε) (PROVED sufficient, batch 90; δ → 0 along a sequence is enough). It is not a tautology because ε > 0: the hypothesis covers polygons below V²/4, which exist. Restricted to x ≥ V²/4 it would be one.

**4.5 Caution (PROVED, batch 89).** b ≤ V²/2 − 2x + x₂(Γ). So for x ≥ (¼ − ε)V², assuming x₂(Γ) small already includes b ≤ x₂(Γ) + 2εV². The two are not independent hypotheses. (Conversely x₂(Γ) ≤ 3b + O(V) by Addendum 45, so at near-extremal x "b small" and "x₂(Γ) small" are equivalent up to constants.) This caution concerns x₂(Γ), not x₂(Γ\*).

**4.6 The corner point (PROVED, batch 90).** Let M_V be the trigonometric moment polygon through (e^{iφ}, e^{2iφ})/√2, φ = 2πj/V. Then x(M_V) = 2 for every V ≥ 5 (odd V included); x₂(M_V) = 4 for every even V ≥ 8, and M_V is disjoint from AM_V⁽²⁾; σ(M_V) = 4 for every even V ≥ 10. The proof covers V ≥ 6 for x, even V ≥ 10 for x₂, and even V ≥ 12 for σ. Certified by computation, not proved by this method: x₂ at V = 8, and σ at V = 10 (which is 2·x(M_5)). The value x(M_5) = 2 is proved in 4.11. All have the same sign as x of the record screws. For smaller V the curves involved meet, so the quantities are undefined (checked by computation).

*Method.* Each edge, and the arc of the curve it spans, lies in a product of two sectors of angle less than π; sectors of the polygon and of the antipodal polygon cannot overlap in both coordinates at once; so the polygons can be homotoped to the smooth curve C and its antipode AC without meeting, and lk(C, AC) = 2 for parallel (1, 2) torus curves.

*Consequence.* Since R_V\* is the conjugate of M_V and conjugation is orientation-preserving, x(R_V\*) = 2 and x₂(R_V\*) = 4 for every even V ≥ 8 (x₂ computed at V = 8, proved from V = 10), and σ(R_V) = 4 for every even V ≥ 10 (proved from V = 12, computed at V = 10). The same values hold for every sufficiently small perturbation; how small depends on V.

**4.7 Theorem S (PROVED, batch 90).** The frequencies are written (r, s) here, to keep a and b for the crossing counts.

*Setting.* V ≥ 3, r, s integers, P = P(V; r, s) the polygon through C_{r,s}(2πj/V), where C_{r,s}(φ) = (e^{irφ}, e^{isφ})/√2, and h = 2π/V. Only r, s mod V matter. Use representatives with |r|, |s| < V/2; the cases r ≡ V/2 or s ≡ V/2 are excluded.

*Criterion.* For c in {r, s} put D_c(m) = c·m + V/2. Take an edge of K of step p·h and an edge of AL of step q·h, where K, L are among P, H, Q, the step is 1 for P and 2 for H, Q, and m = (start index of the AL edge) − (start index of the K edge). The open argument intervals of the two edges in the coordinate of frequency c overlap exactly when D_c(m) mod V lies in the open interval from −qc to pc, oriented by the sign of c. A coordinate with frequency 0 never meets. The bounds on |r|, |s| below make every sector narrower than π, so that coordinate never vanishes along an edge.

- (i) K = L = P, p = q = 1, |r|, |s| < V/2. If no m in Z/V gives an overlap in both coordinates, then P ∩ AP = ∅ and x(P) = rs.
- (ii) V even, K = P, L in {H, Q}, p = 1, q = 2, |r|, |s| < V/4. If no m gives an overlap in both coordinates, then P is disjoint from AH ∪ AQ and x₂(P) = 2rs.
- (iii) V even. Whenever H ∩ AH = ∅, σ(P) = 2·x(P(V/2; r, s)). In particular σ(P) = 2r̃s̃ when (i) holds for P(V/2; r̃, s̃), where r̃, s̃ are the representatives of r, s mod V/2 with |r̃|, |s̃| < V/4. This is not 2rs in general: on R_V (V ≥ 12) it is 4.

Signs are in the batch-89 convention. For the smooth curves, with g = gcd(r, s), r = gr′, s = gs′: if r′, s′ are not both odd, lk(C_{r,s}, AC_{r,s}) = rs; if both are odd, C = AC as sets and the criterion fails automatically. Tested for V = 5..41 (1296 cases for x, 276 for x₂, 196 for σ) with no violation. Theorem S does not reach x(R_V): the criterion already fails there, at m = 1 for V ≥ 10 and at m = 2 for V = 8.

**4.8 The congruence for screws (PROVED, batch 91; the transversality step is standard but not written in full).** Let P = P(V; r, s) be the exact screw with 0 < |r|, |s| < V/2 and P ∩ AP = ∅, and let v₂ be the 2-adic valuation.

- If v₂(r) ≠ v₂(s), then x(P) ≡ rs (mod 2V).
- If v₂(r) = v₂(s) and V is even, then disjointness forces v₂(V) ≤ v₂(r), and x(P) ≡ rs (mod 2V).
- If v₂(r) = v₂(s) and V is odd, then x(P) ≡ rs + Vs (mod 2V).

Negative frequencies and gcd > 1 are included. Also x₂(P) ≡ 2rs (mod V), not mod 2V, under these hypotheses (the referee's wording): V even; one frequency, say r, with |r| < V/4; |s| < V/2; v₂(r) ≠ v₂(s); P disjoint from A(H ∪ Q). P ∩ AP = ∅ is not needed for this part.

*Method.* Homotope each edge to its arc of a torus curve C_{r′,s′}, equivariantly under the rotation that shifts the vertices. Here (r′, s′) is (r, s) if v₂(r) ≠ v₂(s) and (r + V, s) otherwise: for equal valuations C_{r,s} is its own antipode, so it cannot serve as the endpoint. Crossings with the antipodal polygon come in families of 2V of one sign (V from the shift, doubled by the antipodal swap), and the smooth curves link r′s′ times; (r + V)s ≡ rs (mod 2V) when s is even. For x₂ only the shift acts, so the families have size V.

*Check.* Signed x on all 2278 exact screws with V = 7..40: no exception on the 1948 disjoint ones (residue rs on 1665 of them, rs + V on the 283 with V odd and r, s both odd). Examples with x ≠ rs: P(18; 5, 8) has x = 4 = 40 − 36; P(14; 2, 6) has x = −16 = 12 − 28; P(30; 4, 12) has x = −72 = 48 − 120.

**4.9 The record screws: what the congruence gave (PROVED, batch 91; superseded by 4.11).** R_V ∩ AR_V = ∅ for every even V. For even V ≥ 8, 4.1 and 4.6 applied to a small generic perturbation of R_V at that fixed V give x(R_V) ≤ (n − 1)(n − 2) + 3.5n with n = V/2, and 4.8 gives x(R_V) ≡ (n − 1)(n − 2) (mod 2V). So x(R_V) = (n − 1)(n − 2) − 2Vt with an integer t ≥ 0. Theorem A (4.11) proves t = 0 directly, without using 4.1 or 4.8; the two results are consistent.

**4.10 Lemma T: the torus projection (PROVED, batch 92).** Let C_z = {w = 0} and C_w = {z = 0} be the two core circles of S³ ⊂ C². On S³ ∖ (C_z ∪ C_w) let π(z, w) = (arg z, arg w), a map to the torus, and ρ = log(|z|/|w|). In this subsection only, K and L are curves, (a, b) and (c, d) are winding numbers and ρ is this coordinate; elsewhere a, b are the crossing counts of §0 or the numbers of 4.11, K is the constant of 4.11, and ρ is the integer of 4.12.

*Statement.* Let K and L be closed curves in S³ ∖ (C_z ∪ C_w) with π(K) ∩ π(L) = ∅, and let (a, b) and (c, d) be their winding numbers in (arg z, arg w). Then K ∩ L = ∅ and lk(K, L) = a·d = b·c, in the orientation of this note (the one in which lk(C_{r,s}, AC_{r,s}) = rs).

*Proof.* The map ρ ↦ ρ + T is a diffeomorphism of S³ ∖ (C_z ∪ C_w) that fixes π. Move K by +T and L by −T; the projections do not move, so the curves stay disjoint and the linking number does not change. For large T the moved K lies in the open solid torus {|z| > |w|}, which retracts onto C_z, so there it is homologous to a·C_z; likewise the moved L is homologous to d·C_w in {|w| > |z|}. The first solid torus does not meet the moved L and the second does not meet C_z, so linking numbers may be computed with these representatives, and lk(K, L) = a·d·lk(C_z, C_w). Sliding the other way gives b·c·lk(C_z, C_w), and indeed ad = bc, because disjoint closed curves on a torus have intersection number ad − bc = 0. The smooth curves C_{r,s} and AC_{r,s} lie on ρ = 0, have class (r, s) and disjoint projections when r/g, s/g are not both odd, and link rs times; so lk(C_z, C_w) = +1. ∎

A chord of S³ from a point with coordinate 1 to one with coordinate e^{iφ}, 0 < φ < π, does not pass through 0 in that coordinate. So an edge of a screw whose two step angles lie in (0, π) avoids both core circles, and the lemma applies to all polygons below.

Not proved: the version with crossings, lk(K, L) = a·d − (signed number of crossings of π(K) with π(L) at which ρ_K < ρ_L). The slide argument gives it in outline; the sign of each jump has not been derived.

**4.11 Theorem A: the adjacent screws (PROVED, batch 92).** Let V ≥ 5 and 1 ≤ r < V/2 − 1 (V odd or even), and P = P(V; r, r+1). Then π(P) ∩ π(AP) = ∅. Hence P ∩ AP = ∅ and x(P) = r(r+1).

*Setup.* Put ε = 2π/V, a = V/2 − r − 1 and b = a + 1 (half-integers when V is odd; nothing below uses integrality). Let z carry the frequency r + 1 and w the frequency r; exchanging the coordinates is an orientation-preserving isometry commuting with A. The step angles are φ₁ = π − aε and φ₂ = π − bε, both in (0, π). Define Ȳ: R → R increasing by tan Ȳ(y) = K·tan y, with K = tan(bε/2)/tan(aε/2) > 1, Ȳ(0) = 0, Ȳ(y + π) = Ȳ(y) + π. The point of the chord from 1 to e^{iφ} with parameter u ∈ [−1, 1] is e^{iφ/2}(cos(φ/2) + iu·sin(φ/2)), and both coordinates of an edge share the same u. Its argument is φ/2 + arctan(u·tan(φ/2)). With tan(φ₁/2) = cot(aε/2) and tan(φ₂/2) = cot(bε/2), the substitution y = π/2 + arctan(u·cot(aε/2)) turns the z-argument into (start) + y − aε/2 and the w-argument into (start) + Ȳ(y) − bε/2, because tan Ȳ = K·tan y. This gives

π(edge j of P) = j(φ₁, φ₂) − (aε/2, bε/2) + (y, Ȳ(y)), y ∈ J = [aε/2, π − aε/2],

with Ȳ(aε/2) = bε/2 (the start vertex) and Ȳ(π − aε/2) = π − bε/2 (the end vertex).

*Three facts.* (1) Ȳ′ = K/(cos²y + K²sin²y) = K/(1 + (K² − 1)sin²y) is even, π-periodic and strictly decreasing on [0, π/2]; so Ȳ is strictly concave there; Ȳ is odd, and Ȳ(π − t) = π − Ȳ(t). (2) For 0 < X < π the rise R(c) = Ȳ(c + X/2) − Ȳ(c − X/2) of a chord of horizontal extent X is decreasing in its centre c on (0, π/2) and increasing on (π/2, π), because R′(c) has the sign of −sin 2c·sin X. So among chords with both ends in J the rise is largest for the chord starting at aε/2 and smallest for the chord centred at π/2. (3) **Fact G.** Put g = Ȳ − id. For aε/2 < y ≤ π, g(y) < y/a. On (aε/2, π/2] this is strict concavity: the graph lies strictly below the line through (0, 0) and (aε/2, bε/2), so Ȳ(y) < (b/a)y. On [π/2, π], g ≤ 0: concavity with Ȳ(0) = 0 and Ȳ(π/2) = π/2 gives g ≥ 0 on [0, π/2], and g(π − t) = −g(t).

*Proof.* The rotation that shifts the vertices acts on the torus by the translation (φ₁, φ₂), and A by (π, π). So it is enough to exclude a common point of the closed edge 0 of π(P) (parameter y) with the closed edge m of π(AP) (parameter y″). Such a point means, mod 2π,

X := y − y″ ≡ (m + 1)π − maε and Y := Ȳ(y) − Ȳ(y″) ≡ (m + 1)π − mbε.

X = 0 would force Y = 0, then mε ≡ 0, then X ≡ π. So X ≠ 0, and exchanging the two points (which replaces m by −m) we may take 0 < X ≤ π − aε, hence 0 < Y ≤ π − bε. Subtracting, and using b − a = 1 (adjacency is used only here and in the step X ≠ 0 above), Y − X ≡ −mε with |Y − X| < π. So Y − X = −m̃ε with m̃ ≡ m (mod V) and 0 < |m̃| < V/2 (m̃ = 0 would give X ≡ π).

Case m̃ = −μ < 0. Then Y = X + με. By fact (2), Y ≤ Ȳ(y₁) − bε/2 with y₁ = X + aε/2 ∈ (aε/2, π − aε/2], that is g(y₁) ≥ (μ + ½)ε. The congruence for X gives y₁ ≡ (μ + ½)aε (mod π), and 0 < y₁ ≤ π forces y₁ = (μ + ½)aε − πj with j ≥ 0. Fact G gives g(y₁) < y₁/a ≤ (μ + ½)ε, a contradiction.

Case m̃ = μ > 0. Then Y = X − με. By fact (2), Y ≥ π − 2Ȳ(y*) with y* = (π − X)/2 ∈ [aε/2, π/2), that is g(y*) ≥ με/2. The congruence gives y* = μaε/2 − Nπ/2 with N an integer, N ≡ μ (mod 2), and N ≥ 0 because y* < π/2. If y* > aε/2, Fact G gives g(y*) < y*/a ≤ με/2, a contradiction. If y* = aε/2, then g(y*) = ε/2, which with g(y*) ≥ με/2 forces μ = 1 and y* = aε/2 forces N = 0, against N ≡ μ (mod 2).

So π(P) ∩ π(AP) = ∅. Both P and AP have class (r + 1, r), and Lemma T gives x(P) = (r + 1)·r. ∎

*Certificates (batch 92).* Interval arithmetic with exact rational angles certifies the disjointness of the two projections for all 9702 pairs (V, r) with V = 5..200, and again by a second method that does not use fact (2) for all 2352 pairs with V ≤ 100. The certified linking code of batches 90–91 gives x = r(r+1) on all 1482 adjacent screws with V = 5..80. The smallest separation is at the largest r and m = ±2, and shrinks like 1/V² relative to ε, so sampling in floating point is not reliable for large V; the proof does not depend on it.

*Consequences (PROVED, batch 92).*
- **x(R_V) = (n − 1)(n − 2) for every even V = 2n ≥ 6.** (R_V = P(V; n − 1, n − 2) is the case r = n − 2.) With 4.6, the record screws have (x, x₂(Γ\*)) = ((n − 1)(n − 2), 4) for V ≥ 10, so (x/V², x₂(Γ\*)/V²) → (¼, 0): **the record screws tend to the conjectured maximum.** Since R_V ∩ AR_V = ∅, the same x holds for every sufficiently small perturbation of R_V; how small depends on V.
- The exact polygon P(4k; k, k+1) is disjoint from its antipode and has x = k(k+1), for every k ≥ 2. So every sufficiently small perturbation of it has x = k(k+1): for the family Γ_k of 6.2 this value no longer depends on the perturbation.
- x(M_5) = 2, which 4.6 had only by computation.

**4.12 Theorem B: x₂ of the twists of adjacent screws (PROVED, batch 92).** Let V = 2n, ε = π/n, 2 ≤ ρ < n/2, and P = P(V; ρ − 1, ρ). Define G₂ = ε if 2ρ − 1 ≤ n/2, and otherwise G₂ = arctan((κ₂ − 1)/(2√κ₂)) with κ₂ = tan(ρε)/tan((ρ − 1)ε). If

G₂ < (n/(ρ − 1) − 2)·ε,

then π(P) is disjoint from π(AH ∪ AQ); hence P is disjoint from A(H ∪ Q) and x₂(P) = 2ρ(ρ − 1). The twist of P(V; r, r+1) is the conjugate of P(V; ρ, ρ − 1) with ρ = n − r; conjugation and the exchange of the two coordinates preserve orientation, commute with A and keep the vertex labels, hence the two halves. So under the same condition x₂(Γ\*) = 2ρ(ρ − 1) for the adjacent screw Γ = P(V; r, r+1).

*Proof outline.* Write φ₁ = (ρ − 1)ε, φ₂ = ρε. Edge 0 of P projects to (φ₁/2, φ₂/2) + (α, F₁(α)), |α| ≤ φ₁/2, with tan F₁ = κ₁tan α, κ₁ = tan(φ₂/2)/tan(φ₁/2). The skip edge [p_k, p_{k+2}] projects to (k + 1)(φ₁, φ₂) + (α′, F₂(α′)), |α′| ≤ φ₁, with tan F₂ = κ₂tan α′; this needs 2φ₂ < π, which is ρ < n/2. A common point with the antipodal skip edge means α − α′ ≡ (k + ½)φ₁ + π and F₁(α) − F₂(α′) ≡ (k + ½)φ₂ + π (mod 2π). With g_i = F_i − id, subtracting gives g₁(α) − g₂(α′) = (k̃ + ½)ε for some k̃ ≡ k (mod V). On the edge of P, g₁ is increasing with end value ε/2, so |g₁| ≤ ε/2; on the skip edge |g₂| ≤ G₂ (g₂ is monotone with end value ε when 2ρ − 1 ≤ n/2, and otherwise is bounded by its global maximum). So |k̃ + ½| ≤ ½ + G₂/ε. The first congruence needs (k̃ + ½)φ₁ within 3φ₁/2 of an odd multiple of π, which is impossible when (2 + G₂/ε)φ₁ < π; that is the stated condition. Each half has class (ρ − 1, ρ), and Lemma T gives lk(P, AH) = lk(P, AQ) = ρ(ρ − 1). ∎

*Range.* The condition holds for every ρ ≤ n/4 + ½ (PROVED: then G₂ = ε and ρ − 1 < n/3). In interval arithmetic it holds for all ρ up to 7, 16, 33, 129, 643 at n = 20, 50, 100, 400, 2000, about 0.32n, and the set of good ρ is an initial segment for every n ≤ 300. Theorem S(ii) (4.7) reached only about √(n/3). Together with 4.11, the points of the adjacent-screw curve of §8 are therefore theorems from the corner (¼, 0) down to x/V² of about 0.14 (the proved range ρ ≤ n/4 + ½), and for each n as far as the condition holds (in the computations, down to about 0.115).

*Limits.* Beyond the condition (ρ above about 0.32n) the projections are still disjoint in most computed cases: in 174 of the 182 cases with V ≤ 60, of which 129 satisfy the condition. At the largest ρ for V = 38, 42, 46, 50, 54, 56, 58, 60 they cross (8 cases; floating-point counts, on which the prover and the referee differ: 2V and 4V crossings). So pure disjointness of projections cannot cover the whole range ρ < n/2, although in those cases too the polygons are disjoint and x₂ = 2ρ(ρ − 1) (6.7). At ρ = n/2 (the twists of Γ_k) the skip edges pass through a core circle and the projection is undefined. Theorem B does not improve the threshold 29/18 of 5.2: asymptotically the points proved for all n (ρ ≤ n/4 + ½) refute (J_α) only for α > 3.5, and those covered by the condition at each n (ρ up to about 0.32n) only for α above about 2.6.

## 5. The family (J_α)

**Definition.** For even V let M_α(V) be the maximum of |x(Γ) + α·x₂(Γ\*)| over generic V-gons. (J_α): M_α(V) ≤ V²/4 + o(V²).

**5.1 (PROVED, batch 89; even V).** For any α > 0, (J_α) implies deg ≤ (1/8 + o(1))V². Given that, (J_α) implies (J_α′) for 0 ≤ α′ ≤ α. The ratio (x + α·x₂(Γ\*))/V² is exactly invariant under cabling.

**5.2 (PROVED, batch 89, on an exact computation confirmed by the referee).** (J_α) is false for every α > 29/18. Witness: the generic 40-gon Γ_10 obtained by perturbing screw(40; 10, 11) (integer coordinates in [data/gamma10_seed11.json](data/gamma10_seed11.json), which is the authoritative object), with x = 110 and x₂(Γ\*) = 180, and its cables. All 91,390 vertex minors of Γ_10 are nonzero. 110 + 180α > 400 exactly when α > 29/18, and both terms are positive, so the absolute-value form is violated too. The 2-fold cable (V = 80, generic) has x = 440, x₂(Γ\*) = 720, as the scaling law predicts. The statement for all cables rests on the scaling law, whose hypotheses are: V even, thin disjoint tubes around Γ, AΓ and the skip polygons, generic cable.

**5.3 (PROVED, batch 90; even V; rests on the cabling lemma of batch 89).** (J_α) holds if and only if |x + α·x₂(Γ\*)| ≤ V²/4 for every generic even-V polygon. The proof uses 1.4 (the twist commutes with cabling, which needs V even) and that cables can be taken generic. A single polygon above V²/4 therefore refutes (J_α). The exact form is stated non-strictly. No equality case is known for α ≤ 3/2 (Γ_k gives V²/4 − V/2 at α = 3/2); the equality 12 + 24 = 36 on Γ_3 (V = 12) occurs at α = 2, where the inequality itself fails on other polygons.

**5.4 Status (summary, no new claim).** (J_α) is open for 0 < α ≤ 29/18. Numerical evidence (6.2, 6.3) puts the threshold at 3/2.

## 6. Numerical results (exact integer arithmetic; NUMERICAL unless stated)

**6.1 Record screws R_V = screw(V; V/2 − 1, V/2 − 2).** PROVED (batch 88 and the referee's follow-up): R_V\* is exactly the conjugate of the trigonometric moment polygon M_V. The exact R_V is never generic: four of its vertices are dependent exactly when the elementary symmetric function e₂ of the corresponding four V-th roots of unity vanishes, and p_{j+V/2} lies on P_j for every j.

The linking numbers are nevertheless well defined on the exact polygon, because they need only disjointness of the curves involved. PROVED (4.6): x(R_V\*) = 2 for even V ≥ 8; x₂(R_V\*) = 4 for even V ≥ 10 (computed at V = 8); σ = 4 for even V ≥ 12 (computed at V = 10; σ(R_8) is undefined, since H meets AH). PROVED (4.9, 4.11): R_V is disjoint from AR_V and **x(R_V) = (V/2 − 1)(V/2 − 2) = V²/4 − 3V/2 + 2 for every even V ≥ 6**. So x/(V²/4) → 1, and the record screws are the near-extremal family on file. CERTIFIED NUMERICS (two referees, V = 8..40; not proved for all V; this includes the disjointness of R_V from AR_V⁽²⁾): x₂(R_V) = 4 − V.

A_j, B_j, β_j, a, b are not defined on the exact screw in the sense of Addendum 45. The values b = V/2, Σβ_j = V, max A_j(Γ\*) = 1 and λ = −V are those of small generic perturbations (five perturbations at three scales for each V = 8..40, no variation), whose linking numbers equal those of the exact polygon. Lemmas of Addendum 45 that assume all minors nonzero must be applied to a perturbation, not to the exact screw.

Four of the rows:

| V | x | x₂ | b | x(Γ\*) | x₂(Γ\*) | σ | λ |
|---|---|---|---|---|---|---|---|
| 14 | 30 | −10 | 7 | 2 | 4 | 4 | −14 |
| 18 | 56 | −14 | 9 | 2 | 4 | 4 | −18 |
| 20 | 72 | −16 | 10 | 2 | 4 | 4 | −20 |
| 24 | 110 | −20 | 12 | 2 | 4 | 4 | −24 |

**6.2 The family Γ_k: small generic perturbations of screw(4k; k, k+1)** (exact for k = 3..10; of the values below only x = k(k+1) is proved for general k, by 4.11, for all sufficiently small perturbations). The unperturbed screws are degenerate (at k = 10, 10,050 of the minors vanish), so the values below belong to the perturbed polygons. For each k = 3..10, five independent perturbations at three scales, all generic, give the same x and x₂(Γ\*). For x this is now a theorem (4.11); for x₂(Γ\*) it is evidence, not proof, that every small generic perturbation gives the same value (see also 6.7). Values: x = k(k+1), x₂(Γ\*) = 2k(k−1), A_j = 2k−1, B_j = β_j = 2k−3, λ_j = −(k−1), a = 4k² = V²/4, so Prop. 45.1 is an equality. Hence x + α·x₂(Γ\*) − V²/4 = (2α−3)k² − (2α−1)k, the critical value for Γ_k is (3k − 1)/(2(k − 1)), and (x, x₂(Γ\*))/V² tends to (1/16, 1/8).

The k = 3 invariants are those of the generic 12-gon P of batch 89, with (x, x₂, x(P\*), x₂(P\*), σ, b) = (12, −12, 6, 12, 4, 18):

P = [(-88,-1990,1746,-3466),(3459,1911,-829,166),(-2644,2155,-3996,1035),(-2827,-2363,3321,1218),(3786,-2078,2712,-858),(223,3035,-3733,-3463),(-2384,819,2437,2163),(3193,-3786,-221,3633),(-104,-2074,-2286,-2683),(785,2159,1963,-3452),(2124,3610,216,3935),(-2415,-2746,-1732,1675)]

**6.3 Screw scan.** 445 screws (V = 12–30 even, 1 ≤ r < s < V/2), three perturbations each; maxima are over all three perturbations of all 445. Only 192 screws have the same invariants on all three perturbations. Maximum of |x + α·x₂(Γ\*)|:

| V | V²/4 | α = 2 | at (r, s) | α = 1.5 | α = 1 |
|---|---|---|---|---|---|
| 12 | 36 | 36 | (3, 4) | 30 | 24 |
| 14 | 49 | 44 | (4, 5) | 38 | 34 |
| 16 | 64 | 68 | (4, 5) | 56 | 46 |
| 18 | 81 | 78 | (5, 6) | 66 | 60 |
| 20 | 100 | 110 | (5, 6) | 90 | 76 |
| 22 | 121 | 126 | (5, 7) | 102 | 94 |
| 24 | 144 | 162 | (6, 7) | 132 | 114 |
| 26 | 169 | 176 | (7, 8) | 146 | 136 |
| 28 | 196 | 224 | (7, 8) | 182 | 160 |
| 30 | 225 | 248 | (7, 9) | 200 | 186 |

At α = 1.5 no screw exceeds V²/4; at V = 4k the maximum is V²/4 − V/2, on Γ_k. At α = 1 the maximum is always attained by the record screw (at V = 12 it is tied by Γ_3). x = rs holds on 285 screws (all 85 adjacent ones (V; r, r+1) and 200 others) and fails on 160. Theorem A (4.11) proves x = rs for all adjacent screws; Theorem S (4.7) proves it for part of the others. In the referee's own family (V = 12..24, 210 screws) the failures are of three kinds: polygons that meet their antipodal copy at a vertex (undefined, perturbation-dependent); curves equal to their own antipode without such a coincidence (stable, with x ≠ rs, for example screw(14; 2, 6) with x = −16); and screws with wide sectors.

**6.4 Walks at large x (supporting evidence, not strong).** Random walks from record screws, constrained only by x ≥ floor:

| V | floor | proposals | accepted | samples | x on samples | (x(Γ\*), σ, x₂(Γ\*)) |
|---|---|---|---|---|---|---|
| 18 | 45 | 12,786 | 5,560 (43%) | 222 | 46 on all | (2, 4, 4) on all |
| 18 | 50 | 12,795 | 4,667 (36%) | 186 | 50 on all | (2, 4, 4) on all |
| 24 | 99 | 7,423 | 2,112 (28%) | 84 | 100 (83), 102 (1) | (2, 4, 4) on all |

x stays at the lowest even value above the floor. Constant invariants along a walk near a screw may only mean that no wall was crossed. At floors of 60–70% of the record the invariants do move.

**6.5 Large x₂(Γ\*) at positive x (PROVED, from 5.2).** The cables of Γ_10 have x/V² = 110/1600 = 0.06875 and x₂(Γ\*)/V² = 180/1600 = 0.1125 at every multiple of 40. So there is no unconditional o(V²) bound on x₂(Γ\*); any sufficient condition must use near-extremal x. (4.1 is itself an unconditional bound, of order V².) Numerically (6.2) the family Γ_k reaches x₂(Γ\*) ≈ V²/8 at x ≈ V²/16.

**6.6 Search-strength warning (observation).** The hill climbs used in this session miss known points. With single-vertex moves, at α = 2 and V = 16 they ended at 54, where screw(16; 4, 5) has 68. A stronger search (single-vertex moves, moves of 2–4 vertices, and a global screw-parameter move) reached 60 against the same 68. At V = 24 with x ≥ 88 the stronger search stayed at x₂(Γ\*) = 4, where screw(24; 9, 10) has (x, x₂(Γ\*)) = (90, 12). So every climbed value is a lower bound, and "no climb exceeded V²/4" is weak evidence. The scan (6.3) and the exact family (6.2) are the reliable numerical results.

**6.7 Checks made after Theorems A and B (NUMERICAL; runs of the linking code of batches 90–91 on exact polygons. Only the third item is in a referee report (batch 92); the other runs are not reviewed).**
- Twists of adjacent screws, V = 10..120 even, 2 ≤ ρ < n/2 (812 cases): every twist is disjoint from the antipodes of its skip halves and has x₂(Γ\*) = 2ρ(ρ − 1), inside and outside the condition of 4.12, including the 8 cases with V ≤ 60 where the torus projections cross. (For 60 < V ≤ 120 the crossing cases were not counted.)
- Twists of the exact P(4k; k, k+1), k = 2..20: disjoint from AH and AQ, with lk(Γ\*, AH) = lk(Γ\*, AQ) = k(k − 1), so x₂(Γ\*) = 2k(k − 1). (x(Γ\*) = k(k − 1) is not numerical: the twist is the conjugate of the adjacent screw P(4k; k, k − 1), so it is PROVED by 4.11 for every k ≥ 2.) H meets AH for every k, so σ is undefined on the exact polygon. If these runs are right, x₂(Γ\*) does not depend on the perturbation for k ≤ 20, and Γ_20 would lower the threshold of 5.2 from 29/18 to 59/38; this is not claimed here, because the runs are not reviewed.
- x ≤ rs on all 1948 screws of the batch 91 scan that are disjoint from their antipode (1 ≤ r < s < V/2, V = 7..40), with rs − x a multiple of 2V, except an odd multiple of V on the 283 with V odd and r, s both odd.
- The families P(V; r, r+2) and P(V; r, r+3), V = 7..60 (1458 screws, of which 1260 are certified disjoint from their antipode): x ≤ rs on all 1260, and x = rs − D, where D is the number of unordered coincidences of the torus projections of P and AP (D counted in floating point, a hit at a vertex counted once). For s = r + 2: with r odd and V even the polygon touches its antipode; with r odd and V odd, x < rs always; with r even, x = rs except in 23 cases, all with V odd and r near V/2 (the first is (21; 8, 10), x = 38 = 80 − 42). For s = r + 3: x = rs on 599, rs − 2V on 77, rs − 4V on 19, rs − 6V on 5; the first failure is (15; 4, 7). On every certified twist of these families |x + x₂(Γ\*)| is at least 18 below V²/4.

## 7. What is not claimed

- No improvement of the published constant 0.1352884.
- No proof of (T), of any (J_α), or of either sufficient condition in 4.4.
- Nothing for odd V about the twist, the lune formula, 4.1 or (J_α). (4.6 for x, 4.7, 4.8, 4.10, 4.11 and the scans of 6.7 do cover odd V.)
- x₂(R_V) = 4 − V and λ = −V on the record screws are certified numerics for V ≤ 40, not theorems. (x(R_V) is a theorem, 4.11.) The record screws tend to V²/4 slowly: 76% of it at V = 24, 81% at V = 30.
- "x ≤ rs for every screw disjoint from its antipode", and the formula x = rs − D, are not claimed. x ≤ rs holds on every case computed. x = rs − D holds on the families of 6.7 with the vertex convention stated there (an unreviewed floating-point count); the referee's own count, without that convention, agreed on the 629 screws with V ≤ 30 outside the class where r/g and s/g are both odd and was unreliable on the 71 inside it. The argument proposed for them has a gap where r/g and s/g are both odd (a vertex of the antipodal polygon then projects onto the midpoint of an edge) and rests on the unproved crossing version of Lemma T.
- x₂(Γ\*) = 2ρ(ρ − 1) on adjacent screws is claimed only under the condition of 4.12; beyond it, and on the twists of Γ_k, it is numerical (6.7).
- The sufficient conditions of 4.4 are supported only at the record screws (4.6) and on the adjacent screws P(V; n − ρ, n − ρ + 1) with ρ small against n (4.11, 4.12: x/V² → ¼ and x₂(Γ\*) = 2ρ(ρ − 1) = o(V²)). For other polygons near them there is no firm evidence: the walks of 6.4 may never have crossed a wall, and the searches are known to miss polygons elsewhere (at about 31% and 62% of V²/4, see 6.6), so their silence near the record screws is not evidence.
- Not claimed as theorems: any formula for x₂ of a screw with a parameter at or above V/4.
- REFUTED (batch 90) and not to be used: "if r and s are divisible by the same power of 2, then x of the screw is decided by the perturbation".
- Of the Γ_k formulas only x = k(k+1) is proved for general k (4.11); x₂(Γ\*) = 2k(k − 1) is not, and for it independence of the perturbation is not proved for any k. So "(J_α) fails for every α > 3/2" is not claimed; only α > 29/18 is, and that rests on the one stored polygon Γ_10 and the scaling law.
- Proposed in the session and not reviewed: the argument that 3/2 is critical on adjacent screws; the tangency of the adjacent-screw frontier at the corner; any use of the split x₂(Γ\*) = σ + m∥(Γ\*).

## 8. Open statements

1. Prove x₂(Γ\*) = 2ρ(ρ − 1) for the adjacent screws on the whole range ρ < n/2, and x₂(Γ\*) = 2k(k − 1) on the twists of Γ_k (ρ = n/2). The second would make "(J_α) is false for every α > 3/2" unconditional. Pure disjointness of torus projections cannot do it (4.12, Limits); it needs the crossing version of Lemma T with its sign, and a cancellation of the crossings. Also open: x ≤ rs for every screw disjoint from its antipode (6.7, §7).
2. How far above the adjacent-screw curve can (x, x₂(Γ\*)) rise as x approaches V²/4? The adjacent screws (V; r, r+1) have x = r(r+1) (4.11) and, under the condition of 4.12 and numerically beyond it, x₂(Γ\*) = 2(n − r − 1)(n − r) with n = V/2, which in the limit is the curve √(x/V²) + √(x₂(Γ\*)/2V²) = ½ from (¼, 0) to (1/16, 1/8). It is a lower bound on the frontier only: a climbed 14-gon has (20, 16) where the adjacent screw with x = 20 has 12.
3. Either sufficient condition of 4.4. The working form is (J_1).

## 9. Files

- `code/lkd.c`, `code/lkw.py`: the linking-number code of batches 90–91 (floating point with structural identifiers for exact zeros; it refuses to answer, instead of guessing, when two curves touch).
- `code/check_addendum48.py`: the checks of 6.7. Output: `logs/check_addendum48.log`.
- `data/gamma10_seed11.json`: the 40-gon Γ_10 of 5.2.
- `data/screw_scan_V7_40_signed.json`: the batch 91 scan (signed x, x₂, σ on 2278 exact screws).
- `data/screws_r_r2_and_r_r3_V7_60.csv`: the tabulation of 6.7, last item.
- `referee/`: the referee reports of batches 88–92 and their scripts, as the referees left them. The scripts contain the absolute paths of the sessions they ran in; they are kept as a record and are not arranged to run from this folder.
