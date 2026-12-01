# The pair statement in ordinary 3-space: a proof for all pairs at cyclic distance ≥ 3 (2026-11-30, 15:05–16:10 PT, Fable)

**Status: pen-and-paper proofs written today, every intermediate claim checked numerically (section 6), NOT cold-reviewed,
NOT published. Open after this record: cyclic distance 2 at even V (section 5) and adjacent pairs.**
Continues `topdeg-even-pair-statement-2026-11-30.md` (its section 3, the planar form, is now confirmed numerically:
2,187 pairs, 442 half-space pairs, zero failures; `planar.py`). Code: `claude/code/topdeg4/pairproof/`.
Inputs used (all cold-reviewed 11-30): Lemma W (|w_v| ≤ b), twist-cost formula A1, half-space formula A2.

Notation: map C on C(V,4), b = ⌊(V−3)/2⌋, w_x link degree, w_{xy} edge-link winding, S({x,y}) = w_x + w_y − w_{xy},
C^{(x)} = C with C_x negated. Cyclic distance of x, y = distance in the cycle 0, 1, …, V−1.

## 0. Results
- **Theorem 1 (odd V, unconditional).** For every map and every non-adjacent pair: S({x,y}) ≤ 2b − 1.
  (The odd Pair Lemma for non-adjacent pairs; known by SAT for V ≤ 13, now proved for all odd V.)
- **Theorem 2 (even V, odd distance ≥ 3, unconditional).** S({x,y}) ≤ 2b − 1. So the referee's counterexamples to the
  even Pair Lemma can only occur at EVEN distance. (Prediction tested: section 6.)
- **Theorem 3 (even V, even distance ≥ 4, half-space pairs).** If {x,y} is a half-space set, then |deg C| ≤ 2b − 1.
- **Corollary.** (H) at h = 2 holds for every half-space pair at cyclic distance ≥ 3, all V; at odd V for every
  non-adjacent pair. This is statement (EP) except for distance 2.
- **Reformulation (Proposition A).** After negating a half-space set the map is a configuration of V POINTS in R³ (a
  closed polygon Z), and every link degree is a count of polygon edges crossing a planar wedge. This is the tool; it
  is not special to h = 2.

## 1. Reduction to the triple (b, b, 0)  (any V, any pair)
S = w_x + (w_y − w_{xy}) and w_y − w_{xy} = w_y(C^{(x)}) (formula A1 on the link sphere of y). Lemma W for C and C^{(x)}
gives S ≤ 2b, with equality iff w_x = b and w_y − w_{xy} = b; by symmetry also w_y = b. So
**S = 2b ⟺ (w_x, w_y, w_{xy}) = (b, b, 0)**, and S = 2b + 1 is impossible. (S ≤ −2b: mirror image.)

## 2. Pattern lemma (Lemma W with its equality case)
Fix y. Slots: the V − 4 cycle edges (j, j+1), j = y+2, …, y−3. Test direction d = −C_{y+1} (mod C_y); only the fan
triangles {y−1, j, j+1} can cover d; slot j is '+', '−' or '·' (covers with sign, or does not cover). Two neighbouring
covering slots have opposite signs (folded). Hence, if w_y = b:
- **odd V** (2b − 1 slots): the pattern is + · + · … + (rigid);
- **even V** (2b slots): exactly b slots are '+', none '−', no two neighbours: '+' at slots 1, 3, …, 2k−1 and
  2k+2, 2k+4, …, 2b for one k ∈ {0..b}. For 1 ≤ k ≤ b−1 the two free slots 2k, 2k+1 meet at the **gap vertex**
  g = y + 2 + 2k. In every case **g ≡ y (mod 2)**.
(Proof: runs of neighbouring covering slots alternate in sign, so each run contributes ≤ 1; b runs of total length
≤ b + 1 separated by gaps in 2b slots forces all runs to be single '+'.)

**Negating x** (x not adjacent to y) changes only the slots containing x, and w_y(C^{(x)}) = w_y − w_{xy}. If
(b, b, 0) holds, both patterns p (for C) and p′ (for C^{(x)}) are extremal and agree away from x. The same slot cannot
be '+' in both (d would lie in a 2-dimensional cone). Therefore:
- odd V: impossible (the rigid pattern has a '+' in a slot containing x, in both p and p′) — also for x = y ± 2,
  where only one slot contains x and it is an odd slot. **This proves Theorem 1** (and the Edge Lemma: w_y = b ⟹
  w_{xy} = 1 for every non-adjacent x, odd V).
- even V, distance ≥ 3: either **(n = 0)** both slots at x are '·' in p and in p′, then g = x and **x ≡ y (mod 2)**;
  or **(n = 1)** the slots at x are (+, ·) in one pattern and (·, +) in the other, then the gap vertex is x ± 1 and
  **x ≢ y (mod 2)**.

## 3. Odd distance: Theorem 2
Work in the plane R⁴ / span(C_x, C_y), p_k := image of C_k, K_y := open cone(p_{y−1}, p_{y+1}), K_x likewise.
Fact: the fan triangle {y−1, x−1, x} covers d for C or for C^{(x)} ⟹ p_{x−1} ∈ −K_y (reduce
d = αC_{y−1} + βC_{x−1} ± γC_x modulo C_x, C_y). Same for {y−1, x, x+1} and p_{x+1}.
In case n = 1 both slots at x are '+' in one of the two patterns, so p_{x−1}, p_{x+1} ∈ −K_y, i.e. K_x ⊂ −K_y with both
generators strictly inside. By symmetry K_y ⊂ −K_x strictly. Contradiction. ∎
So at even V, (b, b, 0) forces even distance, with g = x at y and g = y at x.

## 4. Even distance ≥ 4 with a half-space: Theorem 3
### 4.1 Proposition A (affine form)
Let {x,y} be a half-space set; perturb so that ℓ < 0 on all other vectors and scale: C_k = (P_k, −1) for k ≠ x, y and
C_x = (−X, 1), C_y = (−Y, 1) with points P_k, X, Y ∈ R³ in general position. Z := the closed polygon P_0 … P_{V−1} with
P_x = X, P_y = Y. For a corner v with neighbours v ± 1 let Π_v be the plane of the corner,
n_v := (P_{v−1} − P_v) × (P_{v+1} − P_v), and **W_v := {P_v − s(P_{v−1} − P_v) − t(P_{v+1} − P_v) : s, t > 0}** (the wedge
opposite to the corner). **ω_v(Z) := Σ over the slots of v of the signed crossings of W_v** (+ from n_v < 0 to n_v > 0).
- The link degree of v for a point configuration is −ω_v(Z) (one universal sign; the link is two cones over the
  polygon with the corner cut, and ω_v is its linking number with the two rays bounding W_v). Checked: 2,520
  vertices, ratio always −1.
- With X* := 2Y − X, Y* := 2X − Y (reflections): **w_y(C) = ω_y(Z with X replaced by X*), w_y(C^{(x)}) = ω_y(Z)**, and
  the same at x. So **(b, b, 0) ⟺ ω_y(Z) = ω_y(Z^{X*}) = ω_x(Z) = ω_x(Z^{Y*}) = b.**
- deg C = ω_x(Z) + ω_y(Z) + (winding of the link polygon of xy around the line XY) (checked on 240 configurations).
- In this language Lemma W is one line: two neighbouring edges that both cross the convex planar region W_v cross
  the plane Π_v in opposite directions.
Projection along the line XY (X ↦ O): p_k, K_x, K_y as in section 3; W_x ↦ −K_x, W_y ↦ −K_y bijectively.
(F) For a point P with p ∈ −K_y exactly one of the segments PX, PX* crosses W_y; if p ∉ −K_y neither does.

### 4.2 What (b, b, 0) forces (case n = 0, x = y + 2 + 2k, 1 ≤ k ≤ b − 1)
From the pattern of y: slots 2k−1 and 2k+2 are '+', so
 (i) P_{x−1} is on the positive side of Π_y, P_{x+1} on the negative side; the edges (P_{x−2}, P_{x−1}) and
 (P_{x+1}, P_{x+2}) cross W_y;
and from the pattern of x (gap vertex y, so its first and last slots are '+'): P_{x+2} is on the negative and P_{x−2}
on the positive side of Π_x. Since P_{x±1} ∈ Π_x, the open edge (P_{x+1}, P_{x+2}) lies on the negative side of Π_x and
(P_{x−2}, P_{x−1}) on the positive side. Hence
 (ii) W_y contains points on both sides of Π_x; so the line λ* := Π_x ∩ Π_y meets W_y. Symmetrically (i′), (ii′) with
 x and y exchanged.
 (a) By n = 0 and (F): p_{x±1} ∉ −K_y and p_{y±1} ∉ −K_x.

### 4.3 Lemma A (six points) — (i), (i′), (ii), (ii′) contradict (a)
Coordinates: axis from X (height 0) to Y (height L > 0), Π_x = {τ = μ_x·p}, Π_y = {τ = L + μ_y·p},
f(p) := (μ_x − μ_y)·p − L (so f(O) < 0), λ := {f = 0} = projection of λ*, D_x := det(p_{x−1}, p_{x+1}), D_y likewise.
A point (p, τ) is on the positive side of Π_x iff D_x·(τ − μ_x·p) > 0. Then (i), (i′) read
 D_y f(p_{x−1}) > 0 > D_y f(p_{x+1}),  D_x f(p_{y−1}) < 0 < D_x f(p_{y+1}),
and (ii), (ii′) say that λ meets −K_y and −K_x. As λ separates p_{x−1} from p_{x+1}, it also meets K_x; a line missing O
that meets K_x and −K_x is (ray in K_x) ∪ (segment) ∪ (ray in −K_x), and it enters K_x through the generator with
f > 0, turning towards the other generator. Put λ horizontal above O ("west" = counter-clockwise). Then
 K_x contains the west end of λ ⟺ D_x D_y > 0;  K_y contains the west end of λ ⟺ D_x D_y < 0
(the antisymmetry is the sign of f = height of Π_x minus height of Π_y). So K_x and K_y contain opposite ends, hence
−K_x and K_y contain the same end of λ: two open sectors (< π) that overlap. Then a generator of one lies inside the
other (equality is non-generic), which is the negation of (a). ∎
With opposite signs (ω_x = −ω_y) the argument does not apply — and such configurations exist (control in section 6).

## 5. Distance 2 at even V — OPEN, structure found
Let x = y + 2, M := the common neighbour. From (b, b, 0): k = 0 at y and k = b at x, so **all 2b edges of the path
P_{x+1} … P_{y−1} cross a wedge, alternately W_y, W_x, W_y, …, W_x**, the path vertices alternate between the two opposite
quadrants of (Π_x, Π_y), and λ* passes through M. (Worked out in ONE of the three possible sign cases only, D_x, D_y < 0,
and not checkable on examples because none exist: the path winds b times around λ*, all but one of its edges also
cross the plane (X, Y, M), and w_M(C) = b, i.e. three consecutive extremal vertices. Treat as a lead, not a result.)
The six- and seven-point conditions are satisfiable here (262,709 of 280,238 constructed samples), so no local lemma
exists: the obstruction is in the whole chain. At V = 8: three consecutive crossings W_x, W_y, W_x of the right sign are possible
(41,244 samples), the fourth never is (0 '+' in 41,244; '−' occurs). Known true for V ≤ 12 by SAT. Not proved.

## 6. Numerical checks (all in `pairproof/`)
| check | script | outcome |
|---|---|---|
| planar form of the even-pair record | `planar.py` | 2,187 pairs / 442 half-space pairs, all identities hold |
| link degree = −(wedge count); degree formula | `aff.py` | 2,520 vertices; 240 configurations; no mismatch |
| structure forced at y when ω_y(Z) = ω_y(Z^{X*}) = b | `aff2.py`, `chk1.py` | distance 4: slots (·,·), sides −,+,−,+, p_{x±1} ∉ −K_y (32/32); distance 3: (+,·)/(·,+), p_{x±1} ∈ −K_y (7/7); distance 2: slot '·' (13/13) |
| gap vertex in the (b,b,0) maps (4-space, no half-space) | `local.py` | 42 maps (V = 8, 10): distance even, gap vertex = the other vertex in all 168 fans |
| **Lemma A** by sampling | `lemmaA.py` | 123,824 samples with (i),(i′),(ii),(ii′): (a) holds in **0**; control with the sides at x reversed: (a) holds in 91,439 of 124,408 |
| **kill test for Theorem 2** (climb for S = 2b at fixed distance) | `climbfix.py` | V = 8 distance 3: 0 of 1,027; V = 10 distance 3: 0 of 615, distance 5: 0 of 623. Controls: V = 8 distance 4: 27, distance 2: 71; V = 10 distance 4: 1 |
| attack on (EP) in 3-space, all four counts = b | `aff2.py` | distance 2, 3, 4 at V = 8, 10: none (about 300 restarts each) |
| the six local vectors alone | `local.py` | {x,y} is a half-space set inside {x, x±1, y, y±1} in all 42 maps: second neighbours are needed, as in 4.2 |

## 7. What to do with it
1. Cold review (fresh chat): sections 1–4 are short and self-contained given A1, A2, Lemma W.
2. Distance 2 (section 5) and adjacent pairs, to finish (H) at h = 2.
3. h = 3: the same affine picture (three reflected points, wedges at three corners, pairwise lines λ*).
