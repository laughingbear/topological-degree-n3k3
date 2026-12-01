# Claims for cold review — the pair theorem (2026-11-30, 16:20 PT)

Everything here is UNPUBLISHED and has not been reviewed before. The full write-up with proofs is `RECORD.md`
(sections 0–4 are the claims; section 5 is an open case, not a claim; section 6 lists the numerical checks).
Scripts: `code/`. Logs produced by those scripts: `logs/`. Example data used by the scripts: `data/`.

## Setting
C(V,4) = cyclic 4-polytope with vertices 0..V−1; facets {i, i+1, j, j+1} (indices mod V, the two pairs disjoint and
not adjacent), ordered (i, i+1, j, j+1). A map is a choice of vectors C_0..C_{V−1} ∈ R⁴ with all facet determinants
non-zero; s_G = sign of the facet determinant; deg = Σ_G s_G·[u ∈ open cone(C_G)] for generic u (independent of u).
b = ⌊(V−3)/2⌋. For a face T: w_T = Σ_{G ⊇ T} s_G·[u ∈ cone(C_{G∖T}) + span(C_T)] (degree of the link map; independent
of generic u). w_x for a vertex; w_{xy} for an edge (every pair of vertices is an edge). C^{(U)} = C with the vectors
of U negated. {x,y} is a half-space set if some linear ℓ has ℓ(C_x), ℓ(C_y) > 0 and ℓ(C_k) ≤ 0 for all other k.
Cyclic distance = distance of x and y in the cycle 0, 1, …, V−1.

## Inputs to ASSUME (refereed 2026-11-30 in another review, unpublished; if one is wrong or mis-stated, say so first)
- **Lemma W.** |w_v| ≤ b for every vertex of every map. (Proof: v = 0; the link of 0 is the cone from vertex 1 over
  the cycle (2..V−1) together with the fan of triangles {V−1, j, j+1}, j = 2..V−3; evaluate at a direction close to
  −C_1 mod C_0: no triangle with vertex 1 covers it; two neighbouring fan triangles that both cover it are folded,
  hence of opposite sign; so the net count is at most ⌈(V−4)/2⌉ = b.)
- **A1 (twist-cost formula).** deg(C) − deg(C^{(U)}) = Σ_{∅ ≠ T ⊆ U, T a face} (−1)^{|T|−1} w_T, for any oriented simplicial
  sphere and vertex map. Used here on C itself and on the link sphere of a vertex:
  w_y(C^{(x)}) = w_y(C) − w_{xy}(C) for x ≠ y.
- **A2 (half-space formula).** If U = {k : ℓ(C_k) > 0} and ℓ ≤ 0 on the rest (ℓ ≠ 0), then deg(C) = Σ over faces
  T ⊆ U of (−1)^{|T|−1} w_T. For U = {x,y}: deg = w_x + w_y − w_{xy}.

## Claims (statements and proofs in RECORD.md)
- **C1 (RECORD §1).** For any map and pair: S := w_x + w_y − w_{xy} ≤ 2b, with equality iff (w_x, w_y, w_{xy}) = (b, b, 0).
- **C2 (RECORD §2, pattern lemma).** The equality case of Lemma W: rigid pattern at odd V; at even V b isolated '+'
  among 2b slots, one gap vertex g ≡ y (mod 2). Consequences of (b, b, 0) for the slots at x (cases n = 0 / n = 1).
- **C3 = Theorem 1 (RECORD §2).** Odd V, every map, every non-adjacent pair (including distance 2): S ≤ 2b − 1.
- **C4 = Theorem 2 (RECORD §3).** Even V, every map, odd cyclic distance ≥ 3: S ≤ 2b − 1.
- **C5 = Proposition A (RECORD §4.1).** Affine form: after negating a half-space pair the map is a point configuration
  in R³; link degree = −(signed number of polygon edges crossing the wedge opposite the corner), one universal
  sign; w_y(C) and w_y(C^{(x)}) are the wedge counts with X reflected through Y and with X itself; fact (F).
- **C6 = Lemma A (RECORD §4.3).** The six-point lemma: (i), (i′), (ii), (ii′) contradict (a).
- **C7 = Theorem 3 (RECORD §4).** Even V, {x,y} a half-space set at even cyclic distance ≥ 4: |deg C| ≤ 2b − 1.
- **C8 (Corollary).** For every half-space pair at cyclic distance ≥ 3, any V: |deg| ≤ 2b − 1.
- NOT claimed: cyclic distance 2 at even V; adjacent pairs. RECORD §5 is a description of an open case; the part
  marked "one sign case only" is a lead and need not be checked (say so if you see it is wrong).

## Where the authors think an error is most likely (attack these first)
1. **Signs in Lemma A (C6).** The whole of Theorem 3 hangs on "K_x contains the west end iff D_x D_y > 0, K_y iff
   D_x D_y < 0". The sampled check (`lemmaA.py`) uses its own implementation of the hypotheses; verify that the
   hypotheses coded there are exactly (i), (i′), (ii), (ii′) and that they are exactly what §4.2 derives.
2. **§4.2: are (i), (ii) really forced?** In particular the sides of P_{x±2} with respect to Π_x, the case of distance
   exactly 4 (x + 2 = y − 2), and the range of k (1 ≤ k ≤ b − 1).
3. **Proposition A's universal sign** and the translation (b, b, 0) ⟺ four wedge counts = b with the SAME sign at x
   and at y. If the signs at x and y could differ, Lemma A would not apply (the control in `lemmaA.py` shows that).
4. **Genericity.** The proofs perturb to general position ("the same slot cannot be '+' in both patterns", "equality
   of sectors is non-generic", ℓ < 0 strictly). Is every perturbation legitimate (deg and the half-space property
   preserved)?
5. **C2 at the ends:** x = y ± 3 (a slot at x is the first or last slot), and at odd V x = y ± 2.
6. **Theorem 2 without a half-space:** the fact "p_{x−1} ∈ −K_y" in the quotient plane R⁴/span(C_x, C_y).

## Numerical evidence supplied (script → log)
| claim | script | log |
|---|---|---|
| planar identities of the earlier record | `planar.py` | `planar.txt` |
| C5: link degree = −wedge count; degree formula | `aff.py` | `aff.txt` |
| C2/C5: structure forced at y (one-sided examples) | `aff2.py` (finds them), `chk1.py` | `aff2.txt`, `chk1.txt` |
| C2: gap vertex and parity in 42 maps with (b, b, 0) | `climbpair.py` (finds them; `data/found*.json`), `local.py` | `local.txt` |
| C6: Lemma A by sampling, with sign-reversed control | `lemmaA.py` | `lemmaA.txt` |
| C4: kill test at fixed distance, with even-distance controls | `climbfix.py` | `climbfix.txt` |
| C7/C8: attack in 3-space (all four counts = b) | `aff2.py` mode two, `affclimb.py` | `aff2.txt`, `affclimb.txt` |
| §5 (open case): local conditions satisfiable; chain at V = 8 | `dist2.py`, `dist2d.py` | `dist2.txt`, `dist2d.txt` |
All climbs are hill-climbs: finding nothing is weak evidence. Independent facts: (H) at h = 2 was proved by SAT in the
chirotope relaxation for V ≤ 12 by an earlier referee (not included here); the earlier referee also found the pair
bound false at even V for general pairs (examples at V = 8, 10, 12, 14), which C4 says must be at even distance.
Helper modules: `ep.py` (link degrees, half-space LP), `fr.py` (facets, deg). Other scripts in `code/` (`obs.py`,
`dist2b.py`, `dist2c.py`, `dist2e.py`) are exploratory and support no claim.
