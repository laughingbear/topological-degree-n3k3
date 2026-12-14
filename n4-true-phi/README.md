# n = 4: the parity LP and the grid game exceed k² on real paths, but R1\* holds on every one of them; the edge rule is a valid relaxation (2026-12-13)

> **Status: published 2026-12-13. Not peer-reviewed.** Every statement below is taken from the outcome registers of
> cold-review batches 14, 15 and 16 (`records/register-batch14.md` … `register-batch16.md`; the referees' reports and code are in
> `referee/`), which win over the frozen records. A separate cold review of this write-up (`referee/REPORT-writeup-addenda32-34-2026-12-13.md`)
> found it ready after fixes, which are applied. §8 reports evidence only and is labelled as such. `python3 verify32.py` reruns the
> key exact checks (§10).

Thirty-second addendum. **It corrects the thirtieth and thirty-first addenda** ([n4-parity-faces/](../n4-parity-faces/README.md),
[n4-grid-game/](../n4-grid-game/README.md)), which stated two open conjectures that are now refuted (§7 is the erratum):

- **Conjecture P is false.** On real generic paths the parity-face LP Φ_P exceeds k²: Φ_P = 37 > 36 at k = 6 (V = 15) and Φ_P = 82 > 81
  at k = 9 (Theorem 32.1).
- **"Game ≤ 0" is false, and so are "game ≤ 1" and "game ≤ 2".** Real paths have exact game value 1 (k = 6, 9), 2 (k = 7, 8) and 3
  (k = 9), with Φ_P = k² + game exactly from both sides (Theorems 32.1, 32.2). No argument from face types and the tables alone gives
  game ≤ C for any C ≤ 9 (Theorem 32.3).

**None of this touches Conjecture R1\*** (x_v ≤ k² at every vertex for odd V = 2k + 3; it would give the constant 1/8 on C(V,4),
Corollary 28.10(c)). The chain x_v ≤ Φ_true ≤ Φ_P runs one way only, and on every one of these paths the true quantity Φ_true — the
maximum of the signed crossing count over real heights — is at most k², by exact certificates (Theorem 32.4). On the k = 6 path,
Φ_true = 21 exactly against k² = 36. Two further results point the way the thirty-third addendum takes:

- **A weaker hypothesis suffices:** Φ_true ≤ k² + 1 for every generic path would already give deg ≤ D(V) at odd V and the constant 1/8
  at every V (Theorem 32.5).
- **The edge rule is a valid relaxation:** Φ_true ≤ Φ_edge for every generic path, by a short planar argument (Theorem 32.6). Unlike
  Φ_P, this relaxation sees every positive 4-set, not only the parity faces.

No novelty is claimed beyond the statements themselves. Found with Claude.

## 1. Setting

As in the twenty-ninth to thirty-first addenda. Fix odd V = 2k + 3 and a vertex v of a vertex map on C(V,4); projecting from C_v gives a
planar path of N = 2k + 2 generic vectors g_0, …, g_{N−1} in R³ with heights h ∈ R^N (Theorem 29.1, open-path form). For a pair
(i, j), j ≥ i + 2, the 4-set S = {i−1, i, j−1, j} is a **crossing pair** when its Cramer vector
(det(g_b, g_c, g_d), −det(g_a, g_c, g_d), det(g_a, g_b, g_d), −det(g_a, g_b, g_c)), S = {a < b < c < d}, has all four entries of one
sign σ_S (S is "positive": its vectors have a strictly positive linear dependence α_S); ι_S = −σ_S is its planar sign. For generic h
the signed count is

  X(h) = Σ over crossing pairs of ι_S · η_S(h),  η_S(h) = sign ℓ_S(h), ℓ_S(h) = α_S · h_S (Theorem 29.2(b)),

and **Φ_true** = max over generic h of X(h). U is the number of crossing pairs, so X(h) = U − 2·#(pairs with η_S ≠ ι_S) (the **flip
form**). x_v, the signed count of crossing facets at v (twenty-eighth addendum), equals X(h) at the map's own heights, so x_v ≤ Φ_true,
and R1\* at V is "Φ_true ≤ k² for every generic path of N = 2k + 2 vectors" (Theorem 29.2(d)).

*Names.* Φ_true is the quantity written Φ(γ) in Theorem 29.2(d) and Φ in the thirtieth addendum. Φ_edge (§5) is the Φ_face of the
twenty-ninth addendum §7 and the thirtieth addendum §1. (The twenty-ninth addendum §7 wrote "Φ_LP" for the exact maximum over heights,
i.e. for Φ_true; from the thirty-third addendum on, Φ_LP denotes a different quantity, the LP over the polytope Q.) "Theorem C" is the
family of maps of the twenty-eighth addendum §4, with x_v = k² at every vertex. Φ_P (thirtieth addendum) is the LP
with only the 4-term relations of the parity faces; Proposition 31.3 gives Φ_P ≤ k² + game.

**Exactness.** Every path below is given by rational coordinates; all its minors are computed exactly and are nonzero (the smallest
normalised |det| over all 317 stored hits of Theorem 32.2 is 1.4·10⁻⁶; batch 15 E2). Every LP value below is exact from both sides (a rational feasible point and a rational dual
vector), unless it is marked as a floating-point bound.

## 2. Counterexamples to Conjecture P and to "game ≤ C"

**Theorem 32.1 (batch 14).** (a) **k = 6, V = 15.** The real path `data/kill_k6.json` (census path #12610 of the thirty-first addendum's
§7 with its first two vectors replaced; record P398) has exact game value **+1**, U0 = 1, and **Φ_P = 37 > 36 = k²**, with an exact
feasible η. Its isolated B3 blocks are (1,3), (1,4), (1,5), all in row 1 with Xup on the cycle; it has no interior hexagram. Here
U = 37, so the LP optimum is η = ι on every crossing pair.
(b) **k = 9.** The batch-14 referee's real path with 3-decimal coordinates (the first of the nine certificates in `data/kill_k9.json`)
has exact game **+1**, U0 = 3, and **Φ_P = 82 = k² + 1**, exact from both sides (a feasible η, batch 14, and a rational dual vector,
batch 15); Proposition 31.3 holds with equality, Φ_P = k² + game. All nine game-1 certificates the referee found have an interior
port-free B3 (a hexagram pair) at (5,8), three of them also at (4,8); (a) shows that an interior hexagram is not needed.

So **Conjecture P and "game ≤ 0 for every generic path" are false.**

**Theorem 32.2 (batch 15).** Real generic paths with exact game **2 at k = 7 and k = 8** and exact game **3 at k = 9** exist
(`data/game2_k7.json`, `data/game2_k8.json`, `data/game3_k9.json`; records P400–P404). The game was checked in all four orientations, and
U0 = game on all 317 stored hits. The referee's own LP gives Φ_P exactly, from both sides and without Proposition R: **51, 66, 84 =
k² + 2, k² + 2, k² + 3**, and on the four P401 paths 101, 101, 122, 122 (k = 10, 10, 11, 11: k² + 1); on the paths of Theorem 32.1,
37 and 82. Hence **Φ_P ≤ k² + 2 and game ≤ 2 are false.** (Batch 15 E1: 7 of the 277 stored k = 8 hits have 4-decimal coordinates and
their 3-decimal copies have game 0; all 277 stored paths have game 2.)

**Theorem 32.3 (mutation no-go; batch 15, stronger than first claimed).** Mutating port-free B2/B4 blocks to B3 gives abstract data that
obey every table entry and every shared-facet rule. On every subset of one, two or three such blocks that was tried (up to 60 subsets
each), the game rose by exactly the number mutated; mutating all of them at once raises the game from 1 to 10 on the path s911 (and
1 → 9 on s914, 3 → 7 on the k = 9 game-3 path). Hence no proof that uses only face types, shared facets and the two tables of the thirty-first addendum
can give game ≤ C for any C ≤ 9. (The excess is real, not an artefact of the tables: Theorem 32.2.)

## 3. R1\* holds on all of these paths

**Lemma 32.4a (the flip method; batch 15).** If every sign pattern with at most m flips (η_S ≠ ι_S on at most m crossing pairs) is
unrealisable by heights, then Φ_true ≤ U − 2(m + 1). Unrealisability of a pattern is certified by Gordan's lemma: a nonnegative rational
combination of the signed height forms that vanishes. Non-generic h do not matter: the supremum over all h equals the maximum over
generic h, and that maximum is attained by a real vertex map.

The conventions were checked against the four-dimensional count pair by pair (291 random (g, h); 1,676 map vertices where x_v from R⁴
equals X(h)). **Positive control:** on Theorem C maps, k = 3–9, X(h) = x_v = k², and the flip method certifies nothing below k². A
negative control (signs without σ) breaks the match, so the check has teeth.

**Theorem 32.4 (batches 15–16).** On every path of Theorems 32.1–32.2 and on the paths s911–s914 and all 317 stored hits, **Φ_true ≤ k²**,
by exact Gordan certificates (the referee's own certificates, a second algorithm by hitting-set tree, and a solver-free recheck). Exact
values and ranges:

| path | k | U | Φ_P | Φ_true | k² |
|---|---|---|---|---|---|
| k = 6 kill (32.1 a) | 6 | 37 | 37 | **21 exactly** | 36 |
| game-2 path | 7 | 53 | 51 | **29 exactly** (batch 16) | 49 |
| game-2 path | 8 | 68 | 66 | 36 – 40 (batch 16) | 64 |
| game-3 path | 9 | 86 | 84 | 42 – 78 | 81 |
| k = 9 kill (32.1 b) | 9 | 86 | 82 | 46 – 78 | 81 |
| s911 | 10 | 103 | 101 | 55 – 95 | 100 |
| s912 | 10 | 107 | 101 | ≤ 99 | 100 |
| s913 | 11 | 128 | 122 | ≤ 120 | 121 |
| s914 | 11 | 126 | 122 | ≤ 118 | 121 |

Lower bounds come from exact heights rechecked in R⁴; upper bounds from exact certificates. Φ_true(K6) = 21 was decided by a new exact
solver (MILP lower bound with h rechecked in R⁴, cutting planes from Gordan certificates, and a solver-free depth-first search); the
k = 8 upper bound 40 excludes depth 13 by 9,766 exact certificates.

**Remark.** The one- and two-flip certificates only exclude the top corner of pattern space (on K6 the realisable optimum sits 8 flips
from ι), and their supports spread over the whole path. They are not a guide to a local proof.

## 4. A weaker hypothesis suffices

**Theorem 32.5 (batch 15).** (a) For odd V, if x_v ≤ k² + 1 at one vertex v of a vertex map on C(V,4) and at the corresponding vertex
of its mirror map, then |deg| ≤ D(V). (b) Hence, if **Φ_true ≤ k² + 1 for every generic planar path of N = 2k + 2 vectors**, then
deg ≤ D(V) at every odd V, and, through Corollary 28.10(c) and Lemma A, the constant 1/8 holds at every V.

The chain x_v ≤ Φ_true ≤ Φ_P ≤ k² + game is correct. In (a) the mirror hypothesis is needed for |deg| (batch 15 E16); the universal form
in (b) supplies it.

## 5. The edge rule is a valid relaxation

**Theorem 32.6 (batch 16).** For every generic planar path and every generic h, the height pattern η = η(h) has **at most two cyclic sign
changes on the positive 4-subsets of every 6-set** (the "edge rule"). Hence Φ_true ≤ Φ_edge, the maximum of X over sign patterns on
all positive 4-sets that obey the edge rule.

This is the rule (D4) of the twenty-ninth addendum (Theorem 29.4), and Φ_true ≤ Φ_edge is the inequality Φ ≤ Φ_face of the thirtieth
addendum §1; what is new here is a direct planar proof and the check that the implementation used below is exactly this rule.

*Proof (the batch-16 referee's planar argument).* Fix a 6-set T that contains a positive 4-subset (otherwise there is nothing to
prove). The nonnegative dependences of g_T form the cone D₊ = ker(G_T) ∩ R^T_{≥0} in the 3-dimensional space ker(G_T). It is pointed,
since it lies in the orthant, and 3-dimensional, since a positive 4-set S has 0 ∈ int conv(g_S), so g_S positively spans R³ and g_T has a
strictly positive dependence. Its extreme rays are the nonnegative dependences of minimal support; for generic g these are exactly the
rays of α_S for the positive 4-subsets S. Two extreme rays are adjacent iff they lie on a common proper 2-face {λ_l = 0}, i.e. iff
S ∪ S′ ⊆ T ∖ {l}, i.e. iff |S ∩ S′| = 3 (each such face is the nonnegative dependence cone of 5 generic vectors: 2-dimensional, with two
extreme rays). So the positive 4-subsets, read around the boundary of D₊, form one cycle with adjacency "share three labels". For heights
h, η_S = sign(α_S · h_S) = sign⟨λ_S, h_T⟩ for one fixed linear functional ⟨·, h_T⟩ on ker(G_T), nonzero on every ray for generic h. A
plane through the apex of a pointed 3-cone splits its cyclic sequence of extreme rays into at most two arcs of constant sign. ∎

An independent check by facet-normal angles from the Gale dual agrees on 7,737 of 7,737 cycles. Every Φ_edge upper bound is therefore an
upper bound on Φ_true. On the k = 8 game-2 path, Φ_edge = 44 (MILP solved to optimality: the incumbent, rechecked exactly against all 12,242
cycles, gives Φ_edge ≥ 44 exactly; the matching upper bound 44 is the solver's floating-point dual bound), against Φ_P = 66 and k² = 64. The edge rule is a statement about the chirotope (signs of 3 × 3 minors) alone. The thirty-third addendum builds
the relaxation chain on it.

**Theorem 32.7 (exact Φ_true on samples; batch 16).** On all 600 sample paths of records P407 (360 paths, k = 4, 5) and P408 (240
paths, k = 4, 5, 6, found by a local search that maximises X), Φ_true was computed exactly by two independent exact solvers, with 0
disagreements. On the paths with U > k² the minimum slack k² − Φ_true is 3, 4, 9 at k = 4, 5, 6 (3, 5, 9 on the P408 paths alone; 3
and 4 on the P407 paths). On Theorem C maps, k = 3–7, x_v = U = Φ_true = k² at all 65 vertices; the V = 11 map (vertex 3) and the V = 9 map of the
twenty-eighth addendum (vertex 4, in that addendum's orientation; batch 16 E1) have tight vertices with U = Φ_true = k².

## 6. Lemmas about the grid game (batch 14)

These are proved and are recorded here because the game remains a valid upper bound (Proposition 31.3), even though it does not give k².
Notation of the thirty-first addendum §§1–3: blocks B(s, t) and windows W(s), block types Bc (c crossing tile pairs), ports (shared
X/Y facets on a face's cycle; Xlo, Xup, Ylo, Yup by position), singleton weights μ_s with window weights sl, su, prices π, U0 (the game
with all prices 0). BT(c, P, π) and WT(…, π, sl, su) are the entries of Tables 31.1 and 31.2 (key, ports P on the cycle, priced set π).

**Theorem 32.8 (reversal).** Reversing the path maps the game to itself under the name map: blocks ab ↔ a1b1, with ab1 and a1b fixed,
Xlo ↔ Yup, Xup ↔ Ylo; windows a3 ↔ b4, with a4 and b3 fixed, Sl ↔ Su, Xup ↔ Ylo; and μ′_{k+1−s} = 1 − μ_s, so (sl, su) ↦ (su, sl).
The crossing structure reverses up to a global sign ε (the Cramer tuple). Proof: record P394 §1 with the three additions the batch-14
referee lists.

**Theorem 32.9 (peeling and the exact boundary form).** Write T = {t : X(1,t) is a crossing pair} and R₁ for the row-1 chain game.
(a) game(P) ≤ R₁ + game(P′), where P′ is P with g_0, g_1 removed (a facet of a row-1 face that avoids labels 0 and 1 is the complement
of {0,1}, so it is X(1,t) or S(2)). (b) **Exactly:** game(P) = min over μ₂ ∈ {0,1} and x ∈ {0,1}^T of [R₁(x, μ₂) + Γ(P′; x, μ₂)],
where Γ is P′'s game with the Xup port of B′(1, t−1) (W′(1) for t = 3) priced iff x_t = 1 and W′(1)'s Sl weight set to μ₂. Checked on
14,981 + 60 states.

**Theorem 32.10 (structural lemma).** A port is partnerless iff it is Xup in row 1 or Ylo in column k. Hence an isolated B3 with a port
on its cycle lies in row 1, column k or the corner; only port-free blocks with three crossing tile pairs (hexagram pairs) can be interior.

**Theorem 32.11 (table parity law).** BT ≡ BT(∅) + |π| (mod 2), except B2 with all four ports priced. WT ≡ WT(∅,0,0) + |π| +
[Sl ∉ cycle]·sl + [Su ∉ cycle]·su, except exception windows with both ports priced **and** sl = su = 1 (this refines Proposition 31.14).
Hence cost(L) ≡ π(P) + #odd faces(L).

## 7. Erratum to the thirtieth and thirty-first addenda; what does not work

**Erratum.**
- Addendum 30, §4 (Conjectures P and P′), §7 (Conjecture P‴, Proposition 30.19) and §8: **Conjecture P is false** (Theorem 32.1).
  Conjectures P′ and P‴ (which imply P) are false with it. In §5, "No counterexample to F5 or to Conjecture P is known" now holds for F5
  only, and the intro's "a proof of R1\* becomes a pricing (discharging) rule on a k × k grid" no longer applies. The §8 evidence (parity
  LP ≤ k² on the walks and stored states) remains true of those states. All proved statements of Addendum 30 stand, including R1\* on
  Z_k for every k (Theorem 30.4) and the proofs at V = 9.
- Addendum 31: **"game ≤ 0 for every path" is false**, and so are game ≤ 1 and game ≤ 2 (Theorems 32.1, 32.2). So is **(C″)** (U0 ≤ 2ν₄,
  §7): the k = 9 path of Theorem 32.1 (b) has 2ν₄ − U0 = −1 (batch 14 §0). Proposition 31.3 and every other proved statement stand;
  Proposition 31.14 is refined by Theorem 32.11. The intro's sentence that game ≤ 0 "holds on every state examined", and the §7
  evidence (game ≤ 0 and (C″) on the census, k ≤ 7, and on the searches at k = 8, 9, 10), are superseded; §7's "none lies in the
  interior" is a statement about the census only (the k = 9 path has an interior port-free B3). (L_iso) still holds on every path here
  (slack 5 on the k = 9 path).
- Addendum 31's route "game ≤ 0 ⇒ P ⇒ R1\* ⇒ 1/8" is therefore closed. R1\* itself is open and holds on every known path (§3).

**What does not work (proved, batches 14–16).**
- Lemma 2 of record P394 with "gap 0 or 2": false as a general statement; gaps 4 and 6 occur on real paths.
- "The minimum of the two end-peel bounds is ≤ 0", and "the first-end bound is ≤ 0 everywhere": false (the k = 9 kill, where both
  bounds are +1; for the first-end bound also the abstract census states #12383, #12749 and the real k = 10 states
  `w393_N22_s412.json` top24/top25).
- Lemma 2⁺ with μ₂ = 1 fixed: false (census #2657, #2660: game −2, formula 0). The correct form is Theorem 32.9 (b).
- **Fixed-budget peeling** (record P409): the statements (P1min), (AC), (P2end) and (P2both) — peel one or two vertices or both ends,
  charge a fixed budget per column, induct — are false as universal statements, decided exactly on real paths (P408 k = 4 #7, #13, #47,
  #50 and others; (P2end) on three search paths). They are not all sparse: all five (P1min) failures, (AC) #13 and four of the (P2both)
  failures have U > k², while (AC) #47 (U = 16 = k²), (P2both) #50 (U = 12) and the three P407 (P2both) failures have U ≤ k² (batch 16
  E13).
- L2 and L3 of record P407 are false (P407 k = 4 #111; L3 also on P408 k = 4 #86 and k = 5 #93).
- **No linear great-circle identity** (record P411): on 1,849 (path, arc) cases, no integer combination of the window sums of one great
  circle that contains the crossing window is invariant in h. This is proved in that linear form only; other weights, nonlinear
  identities, the adjacent arcs and a closing of the path are not excluded. (The "15 single-window sums that vanish identically" of the
  record are sampling artefacts; batch 16 E10.)

## 8. Evidence (not theorems)

- The game grows with k (roughly with the length of the column-k stack); game = O(k) is not proved.
- (J) and (E) of records P407–P410 hold on all data: the referee's hunt for (J) at k = 4 proposed 126,141 moves (each move that kept
  U > k² was scored by exact Φ_true), best slack 3, and its hunt for (E) at k = 5 found best Φ_edge = 25 = k², never with U > k².
  Φ_edge (MILP, floating point) is 25, 33, 44 on the k = 6 kill and the k = 7, 8 game-2 paths, against k² = 36, 49, 64; on the k = 9
  game-3 path and s911 the dual bounds are 56 and 71 against 81 and 100.
- "R1\* holds on every known violating path" now covers every path in §3 and all 317 stored hits. Of the nine batch-14 k = 9
  certificates in `data/kill_k9.json`, only the first was checked for Φ_true.

## 9. What is not claimed

R1\* for any V beyond those proved earlier (V = 7, 9 and the family Z_k; V = 11 and 13 are proved in the thirty-third addendum); Φ_true ≤ k² + 1 in general; (E) or (J) in general; any bound
on the game in general. The values in §3 are exact only where stated; the ranges are exact bounds on both sides.

## 10. Files

- `records/` — the outcome registers of batches 14, 15 and 16 (`register-batch14.md` … `register-batch16.md`), and the records
  P390–P413 exactly as the referees received them (without the correction headers added afterwards). **The registers win over the
  records.**
- `referee/` — the batch-14, 15 and 16 cold-review reports with the referees' code zips (their exact Φ_true solver `lib15.py`, the flip
  certificates, the edge-rule check).
- `data/` — the paths of Theorems 32.1 and 32.2 with exact rational coordinates.
- `code/` — drivers, logs and command lines of records P390–P413, as shipped to the referees (files over 2 MB left out).
- `verify32.py` — Python 3 only, seconds (log in `verify32.log`): for each path in `data/`, all minors exact and nonzero and the crossing
  count U as stated; and the batch-15 referee's Gordan certificate for the k = 6 path (`data/certs_k6.json`): on its support of 11
  crossing pairs the signed dependence vectors have a 1-dimensional, strictly positive rational null space, so η = ι on all 37 crossing
  pairs is unrealisable and Φ_true ≤ 35 < 36. The game values, Φ_P from both sides, Φ_true(K6) = 21 and the Theorem C positive control are
  rerun by the referees' code in `referee/*.zip`.

## 11. How this was done

Found in the Math Discovery sessions of 2026-12-11 and 12-12 (records P390–P411) by Claude (Opus 5.5; P404 and P409 by Fable 5.2), with
prereg entries before every computation. Checked by independent cold reviews in fresh sessions run by Laughing Bear: batch 14
(P390–P397, with the k = 9 kill found by the referee), batch 15 (P398 kill, P400–P405) and batch 16 (P406–P411, P413). The reviewers wrote
their own code; their corrections are applied here. Reviewer contributions used here: the k = 9 path of Theorem 32.1 (b), the exact form
of Theorem 32.9 (b), the structural lemma, the refined parity law, the exact Φ_true solver and Φ_true(K6) = 21, the planar proof of
Theorem 32.6, and the stronger mutation no-go. Not peer-reviewed. Responsibility for errors is ours.
