# Claims for cold review, round 2 — distance 2 and adjacent pairs (2026-11-30, 18:10 PT)

UNPUBLISHED, not reviewed before. Round 1 (today, another referee) confirmed the results listed under "Inputs";
its report is in `background/` together with the round-1 claims and record. This round has two claims:
**D1 = Theorem 4** (cyclic distance 2 at even V; proof in `RECORD-distance2.md`) and **D2** (adjacent pairs; an
argument proposed by the round-1 referee, restated below; nobody independent has checked it).
Scripts: `code/`. Logs produced by them: `logs/`. Data: `data/`.

## Setting (corrected after round 1)
C(V,4) = cyclic 4-polytope on vertices 0..V−1; facets = ALL sets {i, i+1, j, j+1} (indices mod V) with the two pairs
disjoint — including the V blocks {i, i+1, i+2, i+3} — ordered (i, i+1, j, j+1). A map = vectors C_0..C_{V−1} ∈ R⁴ with
all facet determinants non-zero; s_G = sign of the facet determinant; deg = Σ_G s_G·[u ∈ open cone(C_G)], generic u.
b = ⌊(V−3)/2⌋. w_T = Σ_{G ⊇ T} s_G·[u ∈ cone(C_{G∖T}) + span(C_T)] (link degree). C^{(U)} = C with the vectors of U negated.
{x,y} is a half-space set if some linear ℓ has ℓ(C_x), ℓ(C_y) > 0 and ℓ(C_k) ≤ 0 for the other k.
S({x,y}) := w_x + w_y − w_{xy}.

## Inputs to ASSUME (all cold-reviewed today; say so first if one looks wrong)
- Lemma W: |w_v| ≤ b. A1: deg(C) − deg(C^{(U)}) = Σ_{∅≠T⊆U face} (−1)^{|T|−1} w_T (also on link spheres:
  w_y(C^{(x)}) = w_y − w_{xy}). A2: for a half-space set {x,y}: deg = S({x,y}).
- C1: S ≤ 2b for every pair, with equality iff (w_x, w_y, w_{xy}) = (b, b, 0).
- C2 (pattern lemma): fix y; slots = cycle edges (j, j+1), j = y+2..y−3; test direction d ≈ −C_{y+1} (mod C_y); only
  fan triangles {y−1, j, j+1} cover d; neighbouring covering slots have opposite signs. If w_y = b: at odd V the
  pattern is + · + · … +; at even V exactly b slots are '+', none '−', no two neighbours: '+' at slots 1, 3, …, 2k−1
  and 2k+2, …, 2b for one k ∈ {0..b}. Negating a non-neighbour x changes only the slots containing x.
- Proposition A (corrected): for a half-space pair write C_k = (P_k, 1) (k ≠ x, y), C_x = (−X, −1), C_y = (−Y, −1), points
  in general position, Z = closed polygon P_0…P_{V−1}. W_v := {P_v − s(P_{v−1} − P_v) − t(P_{v+1} − P_v) : s,t > 0},
  n_v := (P_{v−1} − P_v) × (P_{v+1} − P_v), ω_v(Z) := signed number of slot edges crossing W_v (+ from n_v < 0 to n_v > 0).
  Then w_y(C) = ω_y(Z with X replaced by X* = 2Y − X), w_y(C^{(x)}) = ω_y(Z), same at x; hence
  (b, b, 0) ⟺ the four wedge counts are all +b (and the mirror case all −b). In ω-language the pattern lemma reads:
  slot '+' ⟺ that edge crosses W_y from the negative to the positive side of the corner plane.
- Theorems 1–3 of round 1 (pairs at distance ≥ 3; odd V non-adjacent).

## D1 = Theorem 4 (proof: RECORD-distance2.md, sections 1–3)
V even, {x, y} a half-space set with x = y ± 2. Then |deg C| ≤ 2b − 1.

## D2 (adjacent pairs; argument of the round-1 referee, restated)
**For every map, every V ≥ 5 and x = y + 1: S({x,y}) ≤ 2b − 1.** Argument: suppose (b, b, 0). Use Lemma W at y with apex
y − 1: slots j = y+2..y−3, fan triangles {y−1, j, j+1}, test direction ≈ −C_x (mod C_y). Negating x leaves these
cones and their signs unchanged (no fan facet contains x) and replaces the test direction by ≈ +C_x; so the pattern
p of C and the pattern p′ of C^{(x)} (both extremal, since w_y(C^{(x)}) = w_y − w_{xy} = b) live on the same cones at
opposite directions, and a simplicial cone cannot contain both (perturb so that the coordinates of C_x in every fan
basis are non-zero): p and p′ have disjoint supports. Odd V: both equal the rigid pattern — contradiction. Even V:
two extremal patterns with disjoint supports are k = 0 and k = b, so every slot cone contains C_x or −C_x. Reduce
modulo C_x in the plane R⁴/span(C_x, C_y) (p_k := image of C_k): −p_{y−1} ∈ cone(p_j, p_{j+1}) for every slot j. So
consecutive p_j lie on opposite sides of the line R·p_{y−1}; over the 2b + 1 points p_{y+2}, …, p_{y−2} the side changes 2b
times, so p_{y+2} and p_{y−2} are on the same side and −p_{y−1} ∉ cone(p_{y+2}, p_{y−2}). Now the mirrored Lemma W at x (apex
x + 1, test direction ≈ −C_y, slots j = x+2..x−3, and y negated): in the same way every slot cone contains ±C_y; its
last slot j = x − 3 = y − 2 gives −p_{x+1} ∈ cone(p_{y−2}, p_{y−1}), i.e. (x + 1 = y + 2) −p_{y−1} ∈ cone(p_{y+2}, p_{y−2}).
Contradiction. ∎

## Where the authors think an error is most likely (attack these first)
1. **D1, (S5):** the claim "type ⟹ side of the foot" in all three sign cases of (α_X, β_Y), and the two determinant
   expansions in (S1). The whole proof is a sign argument.
2. **D1, section 1:** is the zigzag really forced (k = 0 at y, k = b at x; sides of every Q_i; which edges are slots
   of which corner)? Check V = 6 (b = 1) and V = 8 by hand.
3. **D1, (S4):** "type ⟺ slope goes up/down", including edge 1 (starts on Π_x) and edge 2b (ends on Π_y).
4. **D1, chain lemma:** the multipliers; that every term is ≤ 0 and two are < 0; the case r_{2j} = r_{2j−1}.
5. **D1, genericity and the reductions** "x = y + 2 by reversing the cycle" and "all four counts +b by mirror image".
6. **D2:** "no fan facet contains x"; the perturbation; the mirrored Lemma W at x (is the fan sum with apex x + 1 at
   direction −C_{x−1} really w_x, and with y negated really w_x − w_{xy}?); V = 5, 6, 7.
7. Is D1 perhaps true for a trivial reason we missed, or false for V ≥ 14 where no search reaches?

## Numerical evidence supplied (script → log)
| claim | script | log |
|---|---|---|
| D1 (S1), (S3), (S4)+(S5), and the multiplier identity | `chainlemma.py` | `chainlemma.txt` |
| D1: the three sign cases occur locally | `dist2cases.py` (imports `dist2.py`) | `dist2cases.txt`, `dist2.txt` |
| D1 at V = 8: three alternating positive crossings exist, four do not; opposite-sign zigzags exist | `dist2d.py`, `dist2c.py` | `dist2d.txt`, `dist2c.txt` |
| slot facts at distance 2 on one-sided examples | `aff2.py`, `chk1.py` | `aff2.txt`, `chk1.txt` |
| walk inside {S = 2b} towards a half-space (distance 2) | `walk2.py` | `walk2.txt` |
No script of ours tests D2; the round-1 referee's numbers for it are in his report (§6.1), not reproduced here.
No example of the configuration excluded by D1 exists, so its proof cannot be tested on examples: test each step
on configurations satisfying that step's hypotheses, and search for a counterexample to the statement.
