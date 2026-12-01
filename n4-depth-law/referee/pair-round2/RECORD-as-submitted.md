# The last pair case: cyclic distance 2 at even V (2026-11-30, 17:45–18:00 PT, Fable)

**Status: pen-and-paper proof written today; every ingredient checked numerically (section 5); NOT cold-reviewed, NOT
published.** With Theorems 1–3 (cold-reviewed 11-30, `topdeg-pair-theorem-affine-2026-11-30.md` + outcome record) and
the referee's adjacent-pair argument (outcome record; read here, not independently reviewed) this would complete
**(H) at h = 2 for every V**. Asked by Bear 17:41 PT. Code: `claude/code/topdeg4/pairproof/` (`chainlemma.py`,
`dist2cases.py`, `dist2d.py`, `dist2.py`, `walk2.py`).

## 0. Statement
**Theorem 4.** V even, C a map on C(V,4), {x, y} a half-space set with x = y ± 2. Then |deg C| ≤ 2b − 1, b = (V−4)/2.

Used (all reviewed): Lemma W; A1; A2; C1 (S = 2b ⟺ (b, b, 0)); the pattern lemma C2; Proposition A in its corrected
form: write C_k = (P_k, 1) for k ≠ x, y and C_x = (−X, −1), C_y = (−Y, −1) (half-space, perturbed to general
position); Z = the closed polygon of the V points; then w_y(C) = ω_y(Z^{X*}), w_y(C^{(x)}) = ω_y(Z) and likewise at x, where
ω_v = signed number of polygon edges crossing the wedge W_v opposite the corner v (+ from n_v < 0 to n_v > 0,
n_v = (P_{v−1} − P_v) × (P_{v+1} − P_v)), X* = 2Y − X, Y* = 2X − Y. By mirror image it is enough to exclude
ω_y(Z) = ω_y(Z^{X*}) = ω_x(Z) = ω_x(Z^{Y*}) = +b. By reversing the cycle we may take x = y + 2. M := the common neighbour
y + 1; A := P_{x+1}; B := P_{y−1}; Q_i := P_{x+i} for i = 1, …, 2b+1 (so Q_1 = A, Q_{2b+1} = B); edge i := (Q_i, Q_{i+1}),
i = 1, …, 2b. Π_x = plane (M, X, A), Π_y = plane (M, Y, B).

## 1. What (b, b, 0) forces: the zigzag
Slots of y: (X, A), then edges 1, …, 2b−1. Only the first contains X, and the patterns of Z and Z^{X*} are both extremal
and agree elsewhere, so the slot (X, A) is '·'; hence (pattern lemma, k = 0) **the odd edges 1, 3, …, 2b−1 cross W_y
positively** and Q_i is on the negative side of Π_y for odd i ≤ 2b−1, on the positive side for even i.
Slots of x: edges 2, …, 2b, then (B, Y). In the same way (k = b) **the even edges 2, 4, …, 2b cross W_x positively**,
Q_i is on the negative side of Π_x for even i and on the positive side for odd i ≥ 3.
So Q_1 = A ∈ Π_x is on the negative side of Π_y, Q_{2b+1} = B ∈ Π_y on the positive side of Π_x, and the path alternates
between two opposite quadrants of the pair of planes, every edge crossing one wedge.

## 2. Coordinates through M
Π_x and Π_y meet in a line λ* through M. Take M as origin and coordinates (e; α, β): e along λ*, Π_x = {β = 0},
Π_y = {α = 0}, **α > 0 on the side of Π_y containing A, β > 0 on the side of Π_x containing B.** Then
A = (e_A; a, 0) with a > 0, B = (e_B; 0, β_B) with β_B > 0, X = (e_X; α_X, 0), Y = (e_Y; 0, β_Y) (signs of α_X, β_Y not
known), **Q_i ∈ {α > 0, β > 0} for odd i and Q_i ∈ {α < 0, β < 0} for even i** (2 ≤ i ≤ 2b).
"Sky coordinates": φ := e/α for points of Π_x, ψ := e/β for points of Π_y. h := ±1 the handedness of the basis.
(S1) **Signs.** Expanding the two determinants: n_x·(B − X) = h β_B a α_X (φ_A − φ_X) > 0 and
 n_y·(A − Y) = h a β_Y β_B (ψ_B − ψ_Y) < 0. So h α_X (φ_A − φ_X) > 0 and h β_Y (ψ_B − ψ_Y) < 0.
(S2) **Each edge line** (a line missing M) meets Π_x in one point, with sky coordinate φ_i, and Π_y in one point,
 ψ_i. φ_1 = φ_A (edge 1 starts at A) and ψ_{2b} = ψ_B (edge 2b ends at B).
(S3) **Perspectivity.** If a line passes through Q = (e_Q; α_Q, β_Q) then e_Q = α_Q φ + β_Q ψ (the plane through M and
 the line contains Q). Edges i and i+1 both pass through Q_{i+1}, hence
 **φ_{i+1} − φ_i = − r_i (ψ_{i+1} − ψ_i), r_i := β/α of Q_{i+1} > 0** (i = 1, …, 2b−1).
(S4) **Types.** An odd edge goes from {+,+} to {−,−}; call it type a if it passes through {α > 0, β < 0} (its point
 on Π_y has β < 0) and type b′ otherwise. An even edge goes from {−,−} to {+,+}; type b if it passes through
 {α < 0, β > 0} (its point on Π_x has α < 0), type a′ otherwise. Looking along λ*: **types a and b increase the slope
 β/α from one end of the edge to the other, types a′ and b′ decrease it.** So r_i > r_{i−1} iff edge i is of type a
 or b (2 ≤ i ≤ 2b−1). Edge 1 is of type a (β is 0 at A and negative after); edge 2b is of type b.
(S5) **Wedges.** An even edge meets Π_x in a point d ∈ W_x, d = (1+s+t)X − tA with s, t > 0 (vectors from M). So
 α_d = (1+s+t)α_X − t a and φ_d − φ_A = [(1+s+t)α_X/α_d]·(φ_X − φ_A). With (S1): **type b ⟹ h(φ_d − φ_A) > 0;
 type a′ ⟹ h(φ_d − φ_A) < 0.** In the same way for an odd edge and its point c ∈ W_y:
 **type a ⟹ h(ψ_c − ψ_B) < 0; type b′ ⟹ h(ψ_c − ψ_B) > 0.**

## 3. The chain lemma
Put n := 2b − 1, T_i := h(ψ_{i+1} − ψ_i), G_k := Σ_{i ≤ k} r_i T_i, S_k := Σ_{i ≥ k} T_i (i = 1..n). By (S2), (S3):
h(φ_{2j} − φ_A) = −G_{2j−1} and h(ψ_{2j+1} − ψ_B) = −S_{2j+1}. By (S5):
 even edge 2j of type b ⟹ G_{2j−1} < 0, of type a′ ⟹ G_{2j−1} > 0  (j = 1..b);
 odd edge 2j+1 of type a ⟹ S_{2j+1} > 0, of type b′ ⟹ S_{2j+1} < 0  (j = 0..b−1).
Define M_1 := 1, M_{2j} := (r_{2j−1}/r_{2j}) M_{2j−1}, M_{2j+1} := M_{2j}, M_{n+1} := 0, N_0 := 0, N_i := r_i M_i (all M_i, N_i > 0),
μ_k := M_k − M_{k+1}, ν_k := N_k − N_{k−1} for odd k. Then N_{2j−1} = N_{2j} and
 **Σ_{k odd} μ_k G_k − Σ_{k odd} ν_k S_k = Σ_i T_i (r_i M_i − N_i) = 0.**
But μ_{2j−1} = M_{2j−1}(1 − r_{2j−1}/r_{2j}) is positive iff edge 2j raises the slope iff it is of type b (S4), and then
G_{2j−1} < 0; if it is of type a′ then μ_{2j−1} < 0 and G_{2j−1} > 0; μ_n = M_n > 0 and edge 2b is of type b. So every
μ_k G_k ≤ 0 and μ_n G_n < 0. Likewise ν_1 = r_1 > 0 with S_1 > 0 (edge 1 of type a), and
ν_{2j+1} = N_{2j}(r_{2j+1}/r_{2j} − 1) is positive iff edge 2j+1 is of type a, and then S_{2j+1} > 0; negative iff of type b′,
and then S_{2j+1} < 0. So every −ν_k S_k ≤ 0 and −ν_1 S_1 < 0. A sum of non-positive terms, two of them negative,
cannot be 0. **Contradiction; Theorem 4 follows.** ∎
(V = 6: n = 1, the two inequalities are r_1 T_1 < 0 and T_1 > 0.)
In words: seen from the common neighbour M, the path spirals around the line λ*; each edge has one foot on Π_x and
one on Π_y; crossing W_x pushes the Π_x-foot to one side of A, crossing W_y pushes the Π_y-foot to one side of B, and
the two pushes are tied together at every vertex by the slope of that vertex. A spiral that starts at A and ends at
B cannot satisfy all of them. For opposite signs (ω_x = −ω_y) the sign in (S1) flips and the argument gives nothing;
such zigzags exist (control below).

## 4. Where (H) at h = 2 stands
| pairs | odd V | even V |
|---|---|---|
| distance ≥ 3 | Theorem 1 (every map) | Theorem 2 (odd distance, every map), Theorem 3 (even distance, half-space) |
| distance 2 | Theorem 1 (every map) | **Theorem 4 (half-space) — this record, unreviewed** |
| adjacent | referee's argument (every map), not independently reviewed | the same |
At even V and even distance the half-space is needed: maps with S = 2b exist (distance 2 and 4 at V = 8, 10, 12).

## 5. Numerical checks
| check | script | outcome |
|---|---|---|
| (S1) both sign identities | `chainlemma.py` | 60,000 of 60,000 configurations |
| (S3) perspectivity | `chainlemma.py` | 1,966 of 1,966 |
| (S4)+(S5): type ↔ slope direction ↔ side of the foot | `chainlemma.py` | odd edges: type a always (−, slope up) 978, type b′ always (+, slope down) 988; even edges: type b always (+, up) 907, type a′ always (−, down) 1,013; no exception |
| the identity Σ μ_k G_k − Σ ν_k S_k = 0 | `chainlemma.py` | 2,000 random (r, T), n = 1..11 |
| the three sign cases of (α_X, β_Y) all occur locally; (+,+) never | `dist2cases.py` | (−,−) 39,302; (−,+) 13,278; (+,−) 13,347 |
| V = 8: three alternating positive crossings exist, the fourth never positive | `dist2d.py` | 41,244 samples: fourth '+' in 0, '−' in 235 |
| opposite-sign control: zigzag with W_y '+,+' and W_x '−,−' exists | `dist2c.py` (exploratory) | 239 samples |
| search for a counterexample in 3-space (all four counts = b), distance 2 | `aff2.py`; referee's annealing | none (ours ~300 restarts at V = 8, 10; referee V = 6–12) |
| walk inside {S = 2b} towards a half-space | `walk2.py`; referee | margin → 0⁻ only with a facet determinant → 0 |
Not checked numerically: the zigzag of section 1 on real examples of (b, b, 0) with a half-space — none exist. It is
derived from the reviewed pattern lemma; the slot facts were confirmed on one-sided examples (13 of 13).
