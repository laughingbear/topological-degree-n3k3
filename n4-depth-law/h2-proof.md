# The depth law at h = 2: two vectors on one side of a hyperplane

Part of the seventh addendum ([README](README.md)). Found with Claude. Every step below was checked in two independent
cold reviews (`referee/pair-round1/`, `referee/pair-round2/`); this text applies all corrections from both. Not
peer-reviewed.

**Theorem H2.** Let C be a map on C(V,4), V ≥ 5, b = ⌊(V−3)/2⌋, and let {x, y} be a *half-space pair*: some linear
functional ℓ has ℓ(C_x) > 0, ℓ(C_y) > 0 and ℓ(C_k) ≤ 0 for every other k. Then **|deg C| ≤ 2b − 1.**

This is the case h = 2 of the depth law (H) of the [README](README.md), section 4: deg ≤ hb − h(h−1)/2 when only h of
the vectors lie on one side of a hyperplane. The bound is attained (referee's searches, V = 8, 9, 10, 12, 14).

By the half-space formula (README §2), deg C = S({x,y}) := w_x + w_y − w_xy for a half-space pair, so Theorem H2 is a
bound on S. Theorems 1, 2, 5 below bound S for every map, without the half-space; Theorems 3, 4 need it, and they
must: at even V and even cyclic distance there are maps with S = 2b (README §5).

| pair {x, y} | odd V | even V |
|---|---|---|
| cyclic distance ≥ 3 | Theorem 1 (every map) | Theorem 2: odd distance (every map); Theorem 3: even distance (half-space) |
| cyclic distance 2 | Theorem 1 (every map) | Theorem 4 (half-space) |
| adjacent | Theorem 5 (every map) | Theorem 5 (every map) |

## 0. Setting

- C(V,4): vertices 0, …, V−1 in cyclic order, indices mod V. Facets: all sets {i, i+1, j, j+1} with the two cyclic edges
  disjoint, **including the V blocks {i, i+1, i+2, i+3}**; V(V−3)/2 facets. Every pair of vertices is an edge.
- A **map** is C_0, …, C_{V−1} ∈ R⁴ with all 4×4 minors nonzero. s_G = sign det(C_i, C_{i+1}, C_j, C_{j+1}), rows in this
  order, the closing edge written (V−1, 0). For generic u, P_G(u) ⊆ G is the set of vertices whose coordinate of u in
  the basis C_G is negative; deg C = Σ_G s_G [P_G(u) = ∅].
- Link degree of a face T: w_T = Σ_{G ⊇ T} s_G [P_G(u) ⊆ T] (independent of generic u).
- C^{(U)}: the vectors of U negated.
- All quantities are unchanged under positive rescaling of the C_k and under linear maps of positive determinant, and
  they are locally constant on the open set of maps. So any **perturbation** that keeps all minors nonzero (and keeps a
  half-space pair a half-space pair) is free. A linear map of negative determinant (a **mirror image**) changes the
  sign of deg and of every w_T.

**Inputs** (README §§2–3): (A1) deg C − deg C^{(U)} = Σ_{∅ ≠ T ⊆ U face} (−1)^{|T|−1} w_T; applied on the link sphere of y it
gives **w_y(C^{(x)}) = w_y(C) − w_xy(C) for every x ≠ y**. (A2) deg C = S(U) for a half-space set U. (W) |w_v| ≤ b.

**The fan of Lemma W.** Fix y. The **slots** of y are the cycle edges (j, j+1), j = y+2, …, y−3, numbered 1, …, V−4
(slot i is the edge (y+1+i, y+2+i)). Take the test direction d = −C_{y+1} + εg (g generic, ε small). No facet through
y and y+1 is counted, so w_y = Σ_slots s_G [slot covers d], where G = {y−1, y, j, j+1} and "covers" means
d ∈ cone(C_{y−1}, C_j, C_{j+1}) + R·C_y. Mark a slot '+' or '−' if it covers d with s_G = ±1, '·' otherwise.
(Fold rule) Two neighbouring covering slots have opposite signs. Hence |w_y| ≤ ⌈(V−4)/2⌉ = b.
Since all 4×4 minors are nonzero, "slot covers d" is equivalent to "the coordinates of −C_{y+1} in the basis
(C_{y−1}, C_j, C_{j+1}, C_y) are positive at C_{y−1}, C_j, C_{j+1}": no limit argument is needed below.

## 1. Reduction to the triple (b, b, 0)

**Proposition 1.** For every map and every pair x ≠ y: |S({x,y})| ≤ 2b, and S = 2b iff (w_x, w_y, w_xy) = (b, b, 0).

*Proof.* S = w_x + w_y(C^{(x)}) by (A1), and both terms are at most b by (W) applied to C and C^{(x)}. Equality forces
w_x = b and w_y(C^{(x)}) = w_y − w_xy = b; by symmetry also w_y = b, so w_xy = 0. The lower bound is the mirror image. ∎

So it suffices to show that (b, b, 0) is impossible in each case of the table (the case (−b, −b, 0) is its mirror image).

## 2. The pattern lemma

**Lemma 2.** If w_y = b, the slot pattern of y is:
- odd V (2b − 1 slots): + · + · … · + (rigid);
- even V (2b slots): '+' exactly at slots 1, 3, …, 2k−1 and 2k+2, 2k+4, …, 2b for one k ∈ {0, …, b}, all others '·'.
  The **gap vertex** is g = y + 2 + 2k (for 1 ≤ k ≤ b−1 the vertex shared by the two neighbouring '·' slots 2k, 2k+1;
  g = y + 2 for k = 0 and g = y − 2 for k = b). Always g ≡ y (mod 2).

*Proof.* The covering slots form runs of consecutive slots; by the fold rule each run contributes −1, 0 or +1, and +1
only if it has odd length and starts with '+'. Runs are separated by at least one '·'. To reach b we need at least b
runs contributing +1, which take at least b slots plus b − 1 separating slots. At odd V that is all 2b − 1 slots, so
every run is a single '+'. At even V one slot is left over; a longer run, a run contributing ≤ 0, or a further run would
each need at least one more slot than that, so the spare slot is a '·': at the start (k = 0), at the end (k = b), or
doubling one gap (1 ≤ k ≤ b−1). ∎

**Negating a vertex.** Let x be a vertex other than y ± 1. Negating C_x changes only the slots that contain x (one slot
if x = y ± 2, two neighbouring slots otherwise); the test direction is the same, and the pattern of C^{(x)} computes
w_y(C^{(x)}). **The same slot is never '+' in both patterns:** if the slot (x, j) covered d in both maps, the coordinate of
d at C_x in the basis (C_{y−1}, C_x, C_j, C_y) would have to be positive and negative.

## 3. Odd V: Theorem 1

**Theorem 1.** V odd, x and y not adjacent. Then S({x,y}) ≤ 2b − 1 for every map.

*Proof.* Under (b, b, 0) both patterns of y (for C and for C^{(x)}, whose link degree at y is w_y − w_xy = b) are the rigid
pattern. A slot containing x is '+' in it: if x = y ± 2 the only such slot is slot 1 or 2b − 1, both odd; otherwise x
lies in two neighbouring slots, one of which is odd. That slot is '+' in both patterns, which is impossible. ∎

*Remark (Edge Lemma at odd V).* If w_y = b and x is not adjacent to y, then w_xy = 1: the argument gives w_y(C^{(x)}) ≤ b−1,
so w_xy ≥ 1, and |w_xy| ≤ 1 because the link of a non-adjacent edge is a cycle of length 3 or 4. At even V this fails
(README §5).

## 4. Even V, odd cyclic distance: Theorem 2

At even V under (b, b, 0) both patterns of y are extremal (Lemma 2) and agree outside the slots of x. Let n be the
number of '+' among the slots of x in the pattern of C (it is the same for C^{(x)}, since both have b '+' in total).
Neighbouring '+' are impossible, so n ≤ 1, and when x ≠ y ± 2:
- **n = 1:** the two patterns are k and k + 1 for some k (two extremal patterns that differ by moving one '+' by one
  place), the slots of x are 2k + 1, 2k + 2, so x = y + 3 + 2k: **x ≢ y (mod 2)**;
- **n = 0:** two neighbouring '·' slots occur only as the pair 2k, 2k + 1 with 1 ≤ k ≤ b − 1, so the slots of x are that
  pair, **x is the gap vertex**, and x ≡ y (mod 2).

**Theorem 2.** V even, x − y odd, x ≠ y ± 1. Then S({x,y}) ≤ 2b − 1 for every map.

*Proof.* Assume (b, b, 0); by parity n = 1 at y and, symmetrically, at x. Work in the plane R⁴/span(C_x, C_y), p_k := the
image of C_k, and let K_y := the open cone spanned by p_{y−1}, p_{y+1} (a proper sector: det(C_x, C_y, C_{y−1}, C_{y+1}) ≠ 0)
and K_x likewise.
*Fact.* If the slot (x−1, x) covers d in C or in C^{(x)}, then p_{x−1} ∈ −K_y: covering means
−C_{y+1} = αC_{y−1} + βC_{x−1} ± γC_x + δC_y with α, β, γ > 0; reducing modulo C_x, C_y gives
p_{x−1} = −(p_{y+1} + αp_{y−1})/β. The same holds for the slot (x, x+1) and p_{x+1}.
With n = 1 the slot (x−1, x) is '+' in one pattern and (x, x+1) in the other, so p_{x−1}, p_{x+1} ∈ −K_y: the sector K_x lies
in −K_y with both generators in the interior. By the same argument at x, K_y lies in −K_x with both generators inside,
i.e. −K_y ⊂ K_x strictly. Two open sectors of angle < π cannot each strictly contain the other. ∎

So at even V the triple (b, b, 0) needs an even distance, and then x is the gap vertex of y and y the gap vertex of x.

## 5. The affine picture

Let {x, y} be a half-space pair. Perturb so that ℓ < 0 strictly on the other vectors, rescale and change coordinates
(determinant > 0; for determinant < 0 use the mirror image) so that

  **C_k = (P_k, 1) for k ≠ x, y,  C_x = −(X, 1),  C_y = −(Y, 1)**,  with P_k, X, Y ∈ R³.

Z := the closed polygon P_0 P_1 … P_{V−1} with P_x = X, P_y = Y. For a corner v: n_v := (P_{v−1} − P_v) × (P_{v+1} − P_v),
Π_v := the plane of P_{v−1}, P_v, P_{v+1}, and the **wedge opposite the corner**

  W_v := {P_v − s(P_{v−1} − P_v) − t(P_{v+1} − P_v) : s, t > 0}.

ω_v(Z) := the signed number of slot edges (P_j, P_{j+1}) of v crossing W_v, counted + when crossing from the side
n_v < 0 to the side n_v > 0. X* := 2Y − X, Y* := 2X − Y (reflections through the other point).

**Proposition 3 (affine form).** w_y(C^{(x)}) = ω_y(Z) and w_y(C) = ω_y(Z with X replaced by X*), and the same with x and y
exchanged. Slot by slot: a slot of y is '+' in the pattern of C^{(x)} (of C) iff that edge of Z (of Z^{X*}) crosses W_y
from n_y < 0 to n_y > 0. Hence **(b, b, 0) ⟺ ω_y(Z) = ω_y(Z^{X*}) = ω_x(Z) = ω_x(Z^{Y*}) = b**, and (−b, −b, 0) ⟺ all four
equal −b (the mirror image: reflecting R³ flips every n_v).

*Proof.* First let all V vectors be lifted points, C′_k = (P_k, 1). For the fan facet G = (v−1, v, j, j+1), subtracting the
row of v from the others gives det C′_G = det(a, e_j, e_{j+1}) with a := P_{v−1} − P_v, e_k := P_k − P_v. Modulo C′_v the
vector (q, t) becomes q − tP_v, so the slot covers d ≈ −C′_{v+1} iff −a′ ∈ open cone(a, e_j, e_{j+1}), a′ := P_{v+1} − P_v; writing
the cone condition as −a′ − αa = βe_j + γe_{j+1}, this says that the segment P_jP_{j+1} meets W_v. If it meets W_v at
q = −sa′ − ta (s, t > 0), then det(a, e_j, e_{j+1}) has the sign of det(a, e_j, q) = s·e_j·(a × a′) = s·(n_v·e_j). So
s_G = +1 iff P_j is on the side n_v > 0, i.e. iff the crossing is counted −; the link degree of C′ at v is −ω_v(Z),
slot by slot.
Now C^{(x)} differs from the lifted configuration only by the sign of C_y; negating C_y flips the sign of every facet
through y and leaves every cone condition at y unchanged, so w_y(C^{(x)}) = ω_y(Z), slot by slot. In C, also C_x = −(X, 1);
modulo C_y this vector has the same image as (X*, 1), and every determinant through y is unchanged when −2·(row of y) = 2(Y, 1)
is added to the row of x, which turns −(X, 1) into (X*, 1). So the data of C at y are those of the lifted Z^{X*} with C_y negated:
w_y(C) = ω_y(Z^{X*}). ∎

**Fact (F).** Project R³ along the line XY to a plane (X, Y ↦ O); p_k := the image of P_k. W_y maps bijectively onto −K_y,
K_y := the open sector spanned by p_{y−1}, p_{y+1}. For a point P with image p: if p ∈ −K_y, exactly one of the segments PX,
PX* crosses W_y; if p ∉ −K_y, neither does.
*Proof.* Both segments project onto the segment from p to O, which meets −K_y iff p ∈ −K_y. In that case the plane of
the triangle P X X* meets W_y in an open ray from Y, the midpoint of the side XX*, pointing into the triangle (its
projection points from O towards p); such a ray leaves the triangle through exactly one of the two other sides. ∎

(The projection along XY is the plane R⁴/span(C_x, C_y) of section 4, so the sectors K_x, K_y are the same as there.)

## 6. Even V, even distance ≥ 4: Theorem 3

**Theorem 3.** V even, {x, y} a half-space pair at even cyclic distance ≥ 4. Then |deg C| ≤ 2b − 1.

*Proof.* Assume (b, b, 0), so all four wedge counts equal b (Proposition 3). By section 4, n = 0: x = y + 2 + 2k with
1 ≤ k ≤ b − 1 is the gap vertex of y, and y is the gap vertex of x.

*What is forced.* At y the slots 2k − 1 = (x−2, x−1) and 2k + 2 = (x+1, x+2) are '+': those edges cross W_y from n_y < 0 to
n_y > 0. So **(i) P_{x−1} is on the positive and P_{x+1} on the negative side of Π_y**, and both edges cross W_y. At x the
gap vertex is y, so the first and last slots of x are '+': P_{x+2} is on the negative and P_{x−2} on the positive side of
Π_x. As P_{x±1} ∈ Π_x, the open edge (P_{x+1}, P_{x+2}) lies on the negative and (P_{x−2}, P_{x−1}) on the positive side of Π_x,
and both meet W_y: **(ii) W_y has points on both sides of Π_x**, so the line λ* := Π_x ∩ Π_y meets W_y. Symmetrically
**(i′)** P_{y−1} is on the positive and P_{y+1} on the negative side of Π_x, and **(ii′)** λ* meets W_x. Finally, the slots of
x are '·' in both patterns at y, so by (F): **(a) p_{x−1}, p_{x+1} ∉ −K_y, and p_{y−1}, p_{y+1} ∉ −K_x.**
(Distance exactly 4 is included: then x − 2 = y + 2 is used once as the first slot of y and once as the last slot of x.)

**Lemma 4 (six points).** (i), (i′), (ii), (ii′) contradict (a).
*Proof.* Right-handed coordinates (p, τ), p ∈ R² the projection along XY, τ the height along XY, X = (O, 0), Y = (O, L) with
L > 0. Π_x and Π_y are not vertical (a vertical Π_x would make P_{x−1}, X, P_{x+1}, Y coplanar, a zero minor), so
Π_x = {τ = μ_x·p}, Π_y = {τ = L + μ_y·p}. For a corner plane spanned by vectors (u, μ·u), (u′, μ·u′) the cross product is
det(u, u′)·(−μ, 1); hence, with D_x := det(p_{x−1}, p_{x+1}) and D_y := det(p_{y−1}, p_{y+1}) (both nonzero),
 a point (p, τ) is on the positive side of Π_x iff D_x(τ − μ_x·p) > 0, and of Π_y iff D_y(τ − L − μ_y·p) > 0.
Put f(p) := (μ_x − μ_y)·p − L, the height of Π_x minus that of Π_y; f(O) = −L < 0, and λ := {f = 0} is the projection of
λ*. For P_{x±1} ∈ Π_x and P_{y±1} ∈ Π_y, (i) and (i′) read
 D_y f(p_{x−1}) > 0 > D_y f(p_{x+1}),   D_x f(p_{y−1}) < 0 < D_x f(p_{y+1}).
(ii) and (ii′) say that λ meets −K_y and −K_x (W_v projects onto −K_v).
The points of λ are seen from O in an open half-circle H of directions. Let the generator of K_x with f > 0 be p⁺ (it
lies in H) and the other p⁻. λ meets −K_x, so K_x is not contained in H; hence p⁻ ∉ H (otherwise the short arc from p⁺ to
p⁻, which is K_x, would stay in H), and K_x contains exactly one end direction of H: the one reached by turning from p⁺
towards p⁻. Call the counter-clockwise end of H "west". Then K_x contains the west end iff det(p⁺, p⁻) > 0. By (i),
p⁺ = p_{x−1} if D_y > 0 and p⁺ = p_{x+1} if D_y < 0, so det(p⁺, p⁻) has the sign of D_x·D_y. By (i′) in the same way
(p⁺ = p_{y+1} if D_x > 0, p_{y−1} if D_x < 0), K_y contains the west end iff −D_x·D_y > 0.
So K_x and K_y contain opposite ends of λ, and −K_x and K_y contain the same direction: two open sectors of angle < π
overlap. Equal sectors would make some p_{x±1} parallel to some p_{y±1}, a zero minor. So a generator of one lies inside
the other: some p_{y±1} ∈ −K_x or some p_{x±1} ∈ −K_y, against (a). ∎

This proves Theorem 3. For opposite signs (ω_x = −ω_y) the lemma is false; such configurations exist
(`verify/numerics/lemmaA.py`, control). ∎

## 7. Even V, distance 2: Theorem 4

**Theorem 4.** V even, {x, y} a half-space pair at cyclic distance 2. Then |deg C| ≤ 2b − 1.

*Proof.* Exchanging the names if necessary, x = y + 2. M := P_{y+1} (the common neighbour), A := P_{x+1}, B := P_{y−1},
Q_i := P_{x+i} for i = 1, …, 2b+1 (Q_1 = A, Q_{2b+1} = B), edge i := (Q_i, Q_{i+1}). Assume all four wedge counts are b.

**Step 1 (the zigzag).** The slots of y are (X, A), edge 1, …, edge 2b−1; the slots of x are edge 2, …, edge 2b, (B, Y).
At y only the slot (X, A) differs between Z and Z^{X*}. If it were '+' in one of the two patterns, the other would have it
'·' and so be the pattern k = 0, with '+' at slot 2, and slot 2 would be '+' in both: two neighbouring '+'. So it is '·'
in both, both patterns are k = 0, and **the odd edges 1, 3, …, 2b−1 cross W_y positively**. In the same way at x (the
slot (B, Y), k = b): **the even edges 2, 4, …, 2b cross W_x positively.** Consequently Q_i is on the negative side of Π_y
for odd i ≤ 2b − 1 and on its positive side for even i; on the negative side of Π_x for even i and on its positive side
for odd i ≥ 3. A ∈ Π_x is on the negative side of Π_y, and B ∈ Π_y on the positive side of Π_x.

**Step 2 (coordinates through M).** Π_x and Π_y both contain M and meet in a line λ* through M. Take M as origin and
coordinates (e; α, β): e along λ*, Π_x = {β = 0}, Π_y = {α = 0}, α > 0 on the side of Π_y containing A, β > 0 on the side
of Π_x containing B; h = ±1 the handedness of this basis. Then A = (e_A; a, 0), a > 0; B = (e_B; 0, β_B), β_B > 0;
X = (e_X; α_X, 0); Y = (e_Y; 0, β_Y), with α_X, β_Y ≠ 0 (they are block-facet minors); and by Step 1
Q_i ∈ {α > 0, β > 0} for odd i, Q_i ∈ {α < 0, β < 0} for even i (2 ≤ i ≤ 2b). On Π_x write φ := e/α, on Π_y write ψ := e/β.
After a perturbation no edge line meets λ*.
- **(S1)** n_x = A × X and n_y = Y × B. Expanding, n_x·(B − X) = det(A, X, B) = h·β_B·a·α_X·(φ_A − φ_X) > 0 and
  n_y·(A − Y) = det(Y, B, A) = h·a·β_Y·β_B·(ψ_B − ψ_Y) < 0. So **h·α_X(φ_A − φ_X) > 0 and h·β_Y(ψ_B − ψ_Y) < 0.**
- **(S2)** Edge i meets Π_x in one point (sky coordinate φ_i) and Π_y in one point (ψ_i). φ_1 = φ_A, ψ_{2b} = ψ_B.
- **(S3)** If a line through Q meets Π_x at sky coordinate φ and Π_y at ψ, then e_Q = α_Q φ + β_Q ψ. Edges i and i+1 pass
  through Q_{i+1}, so **φ_{i+1} − φ_i = −r_i(ψ_{i+1} − ψ_i), r_i := β/α of Q_{i+1} > 0** (i = 1, …, 2b−1).
- **(S4)** Seen along λ* (the (α, β)-plane), an odd edge runs from quadrant I to III and passes through IV (**type a**: its
  point on Π_y has β < 0) or through II (**type b′**); an even edge runs from III to I through II (**type b**: its point on
  Π_x has α < 0) or through IV (**type a′**). A segment missing the origin turns by less than π, so **types a and b raise
  the slope β/α from one end to the other, types a′ and b′ lower it**: r_i > r_{i−1} iff edge i is of type a or b.
  Edge 1 (from A, where β = 0, into β < 0) is of type a; edge 2b (into B, where α = 0, from α < 0) is of type b.
- **(S5)** An even edge meets Π_x at a point d ∈ W_x; with M = 0, d = (1+s+t)X − tA (s, t > 0), so
  φ_d − φ_A = (1+s+t)·α_X(φ_X − φ_A)/α_d and, by (S1), **h(φ_d − φ_A) has the sign of −α_d**. An odd edge meets Π_y at
  c ∈ W_y, c = (1+s+t)Y − sB, and **h(ψ_c − ψ_B) has the sign of β_c.** So: type b ⟹ h(φ − φ_A) > 0, type a′ ⟹ < 0; type
  a ⟹ h(ψ − ψ_B) < 0, type b′ ⟹ > 0.

**Step 3 (chain lemma).** n := 2b − 1, T_i := h(ψ_{i+1} − ψ_i), G_k := Σ_{i ≤ k} r_i T_i, S_k := Σ_{i ≥ k} T_i (G_0 = S_{n+1} = 0).
By (S2), (S3): h(φ_{2j} − φ_A) = −G_{2j−1} and h(ψ_{2j+1} − ψ_B) = −S_{2j+1}. By (S5):
 even edge i+1 of type b ⟹ G_i < 0, of type a′ ⟹ G_i > 0;  odd edge i of type a ⟹ S_i > 0, of type b′ ⟹ S_i < 0.
Put **D_i := G_{i−1} + r_i S_i = G_i + r_i S_{i+1}** (i = 1, …, n). Then
1. D_1 = r_1 S_1 > 0 (edge 1 is of type a);
2. if i + 1 is odd: D_{i+1} − D_i = (r_{i+1} − r_i) S_{i+1} ≥ 0 (type a: slope up and S_{i+1} > 0; type b′: down and S_{i+1} < 0);
3. if i + 1 is even: D_{i+1}/r_{i+1} − D_i/r_i = (1/r_{i+1} − 1/r_i) G_i ≥ 0 (type b: up and G_i < 0; type a′: down and G_i > 0).
So D_n > 0. But D_n = G_n, and edge 2b is of type b, so G_n < 0. Contradiction. ∎
(V = 6: n = 1, D_1 = r_1 S_1 > 0 and D_1 = G_1 < 0.)
Geometrically, −h·D_i is the value at Q_{i+1} of (e − αφ_A − βψ_B)/α, whose numerator vanishes on the plane (M, A, B): the
vertices of the zigzag stay on prescribed sides of that plane, which the first and the last edge contradict. All 2b
inequalities are needed (dropping any one makes them solvable; referee, round 2).

## 8. Adjacent pairs: Theorem 5 (argument of the round-1 referee)

**Theorem 5.** For every map, every V ≥ 5 and x = y + 1: S({x,y}) ≤ 2b − 1.

*Proof.* Assume (b, b, 0). The fan facets {y−1, y, j, j+1} of y do not contain x = y + 1, so negating C_x changes neither
the cones nor the signs, but it turns the test direction d = −C_x + εg of Lemma W into its negative: the pattern p of C
is taken at d and the pattern p′ of C^{(x)} (link degree w_y − w_xy = b) at −d, on the same cones. A cone
cone(C_{y−1}, C_j, C_{j+1}) + R·C_y does not contain both d and −d (modulo C_y it is a pointed simplicial cone), so p and p′ are
extremal patterns with disjoint supports.
- Odd V: both are the rigid pattern. Contradiction.
- Even V: patterns k < k′ share the even slots ≥ 2k′ + 2 unless k′ = b and the odd slots ≤ 2k − 1 unless k = 0. So they are
  k = 0 and k = b, and every slot cone contains C_x or −C_x (modulo C_y). In the plane R⁴/span(C_x, C_y) this reads
  −p_{y−1} ∈ cone(p_j, p_{j+1}) for every slot j (p_j, p_{j+1} independent: {y, y+1, j, j+1} is a facet), so consecutive p_j lie on
  opposite sides of the line R·p_{y−1}. Over the 2b + 1 points p_{y+2}, …, p_{y−2} the side changes 2b times: p_{y+2} and p_{y−2}
  are on the same side, and −p_{y−1} ∉ cone(p_{y+2}, p_{y−2}).
  Now Lemma W at x for the reversed cyclic order (apex x + 1, test direction ≈ −C_y, slots j = x+2, …, x−3, none
  containing y): in the same way every slot cone contains ±C_y modulo C_x. Its last slot (y−2, y−1) gives
  −p_{x+1} ∈ cone(p_{y−2}, p_{y−1}), i.e. (x + 1 = y + 2) −p_{y−1} ∈ cone(p_{y+2}, p_{y−2}). Contradiction. ∎

*Remark.* At odd V ≥ 7 the round-2 referee's searches never found S above 2b − 2 for adjacent pairs; the bound may
not be sharp there.

## 9. Checks

Exact (integer and rational arithmetic), in `verify/`:
| check | script | result |
|---|---|---|
| Proposition 3, slot sums at x and y with and without the reflection, distances 1–6, V = 6–12 | `check_affine.py` | 2,994 configurations, no failure (`logs/check_affine.txt`) |
| half-space formula (pairs, and random sets of size ≤ 4), Lemma W | `check_affine.py` | no failure |
| maps with S = 2b at even V | `check_even_pairs.py` | 43 maps (V = 8, 10), all at even distance, all (b, b, 0) |
| identities of the short chain lemma | `numerics/chainlemma.py` | 3,000 random exact cases |

Floating point, in `verify/numerics/` (each a test of one step on configurations satisfying that step's hypotheses):
`lemmaA.py` (Lemma 4: (a) in 0 of 123,824 samples; signs at x reversed: 91,439 of 124,408), `chainlemma.py`
((S1), (S3), (S4) with (S5) on 60,000 configurations), `dist2d.py` (V = 8: three alternating positive crossings occur,
a fourth never), `dist2c.py` (opposite-sign zigzags exist).

The two referees wrote their own code (`referee/pair-round1/`, `referee/pair-round2/`): annealing searches for
counterexamples at V = 5–14 in R⁴ and in R³ (none; positive controls found), exact tests of every step, the chain lemma
as a linear program (infeasible in 4,000 of 4,000 cases up to b = 12, feasible after dropping any one inequality).
Search evidence is strong up to V = 12 and weak at V = 14; above that the theorem rests on the proofs.
