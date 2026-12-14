## Appendix A. Exact replacements (old → new), in the order applied

Each OLD string occurs exactly once in the draft; the corrected copies in `out/fixed/` are the drafts with exactly these replacements applied.

### Addendum 32

**R32.1**

OLD:
```
(i, j), j ≥ i + 2, the 4-set S = {i−1, i, j−1, j} is a **crossing pair** when its four 3 × 3 minors alternate (it is "positive");
ι_S = −σ_S is its planar sign. For generic h the signed count is

  X(h) = Σ over crossing pairs of ι_S · η_S(h),  η_S(h) = sign of the height combination on S,

```
NEW:
```
(i, j), j ≥ i + 2, the 4-set S = {i−1, i, j−1, j} is a **crossing pair** when its Cramer vector
(det(g_b, g_c, g_d), −det(g_a, g_c, g_d), det(g_a, g_b, g_d), −det(g_a, g_b, g_c)), S = {a < b < c < d}, has all four entries of one
sign σ_S (S is "positive": its vectors have a strictly positive linear dependence α_S); ι_S = −σ_S is its planar sign. For generic h
the signed count is

  X(h) = Σ over crossing pairs of ι_S · η_S(h),  η_S(h) = sign ℓ_S(h), ℓ_S(h) = α_S · h_S (Theorem 29.2(b)),

```

**R32.2**

OLD:
```
form**). x_v ≤ Φ_true, and R1\* at V is "Φ_true ≤ k² for every generic path of N = 2k + 2 vectors".
```
NEW:
```
form**). x_v, the signed count of crossing facets at v (twenty-eighth addendum), equals X(h) at the map's own heights, so x_v ≤ Φ_true,
and R1\* at V is "Φ_true ≤ k² for every generic path of N = 2k + 2 vectors" (Theorem 29.2(d)).

*Names.* Φ_true is the quantity written Φ(γ) in Theorem 29.2(d) and Φ in the thirtieth addendum. Φ_edge (§5) is the Φ_face of the
twenty-ninth addendum §7 and the thirtieth addendum §1. (The twenty-ninth addendum §7 wrote "Φ_LP" for the exact maximum over heights,
i.e. for Φ_true; from the thirty-third addendum on, Φ_LP denotes a different quantity, the LP over the polytope Q.) "Theorem C" is the
family of maps of the twenty-eighth addendum §4, with x_v = k² at every vertex.
```

**R32.3**

OLD:
```
normalised |det| is 1.4·10⁻⁶; batch 15 E2)
```
NEW:
```
normalised |det| over all 317 stored hits of Theorem 32.2 is 1.4·10⁻⁶; batch 15 E2)
```

**R32.4**

OLD:
```
(b) **k = 9.** The batch-14 referee's real path with 3-decimal coordinates (`data/kill_k9.json`) has exact game **+1**, U0 = 3, and
**Φ_P ≥ 82 = k² + 1** (exact feasible η); Proposition 31.3 holds with equality, Φ_P = k² + game. Every game-1 certificate the referee
found has an interior port-free B3 (a hexagram pair) at (5,8) or (4,8); (a) shows that an interior hexagram is not needed.
```
NEW:
```
(b) **k = 9.** The batch-14 referee's real path with 3-decimal coordinates (the first of the nine certificates in `data/kill_k9.json`)
has exact game **+1**, U0 = 3, and **Φ_P = 82 = k² + 1**, exact from both sides (a feasible η, batch 14, and a rational dual vector,
batch 15); Proposition 31.3 holds with equality, Φ_P = k² + game. All nine game-1 certificates the referee found have an interior
port-free B3 (a hexagram pair) at (5,8), three of them also at (4,8); (a) shows that an interior hexagram is not needed.
```

**R32.5**

OLD:
```
obey every table entry and every shared-facet rule, with game raised by one unit per mutation; mutating all of them on the path s911
raises the game from 1 to 10.
```
NEW:
```
obey every table entry and every shared-facet rule. On every subset of one, two or three such blocks that was tried (up to 60 subsets
each), the game rose by exactly the number mutated; mutating all of them at once raises the game from 1 to 10 on the path s911 (and
1 → 9 on s914, 3 → 7 on the k = 9 game-3 path).
```

**R32.6**

OLD:
```
| k = 9 kill (32.1 b) | 9 | 86 | ≥ 82 | 46 – 78 | 81 |
| s911 | 10 | — | — | 55 – 95 | 100 |
| s912 | 10 | — | — | ≤ 99 | 100 |
| s913 | 11 | — | — | ≤ 120 | 121 |
```
NEW:
```
| k = 9 kill (32.1 b) | 9 | 86 | 82 | 46 – 78 | 81 |
| s911 | 10 | 103 | 101 | 55 – 95 | 100 |
| s912 | 10 | 107 | 101 | ≤ 99 | 100 |
| s913 | 11 | 128 | 122 | ≤ 120 | 121 |
| s914 | 11 | 126 | 122 | ≤ 118 | 121 |
```

**R32.7**

OLD:
```
**Theorem 32.6 (batch 16).** For every generic planar path and every generic h, the height pattern η = η(h) has **at most two cyclic sign
changes on the positive 4-subsets of every 6-set** (the "edge rule"). Hence Φ_true ≤ Φ_edge, the maximum of X over sign patterns that
obey the edge rule.

*Proof (the batch-16 referee's planar argument).* For a 6-set T, the nonnegative linear dependences among its six vectors form a pointed
3-dimensional cone. Its extreme rays are the positive 4-subsets of T, two rays are adjacent exactly when the two 4-sets share three
labels, so the rays lie in a cyclic order, and the heights define a linear functional on the cone whose sign on the extreme rays is η.
A plane through the apex of a pointed 3-cone cuts its cyclic ray sequence into at most two arcs. ∎
```
NEW:
```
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
```

**R32.8**

OLD:
```
On the k = 8 game-2 path, Φ_edge = 44 (MILP solved to optimality; the incumbent rechecked exactly), against
Φ_P = 66 and k² = 64.
```
NEW:
```
On the k = 8 game-2 path, Φ_edge = 44 (MILP solved to optimality: the incumbent, rechecked exactly against all 12,242
cycles, gives Φ_edge ≥ 44 exactly; the matching upper bound 44 is the solver's floating-point dual bound), against Φ_P = 66 and k² = 64.
```

**R32.9**

OLD:
```
**Theorem 32.7 (exact Φ_true on samples; batch 16).** On all 600 random paths of records P407/P408 (k = 4, 5, 6), Φ_true was computed
exactly by two independent exact solvers, with 0 disagreements. On the paths with U > k² the minimum slack k² − Φ_true is 3, 5, 9 at
k = 4, 5, 6.
```
NEW:
```
**Theorem 32.7 (exact Φ_true on samples; batch 16).** On all 600 sample paths of records P407 (360 paths, k = 4, 5) and P408 (240
paths, k = 4, 5, 6, found by a local search that maximises X), Φ_true was computed exactly by two independent exact solvers, with 0
disagreements. On the paths with U > k² the minimum slack k² − Φ_true is 3, 4, 9 at k = 4, 5, 6 (3, 5, 9 on the P408 paths alone; 3
and 4 on the P407 paths).
```

**R32.10**

OLD:
```
- Addendum 30, §4 and §8: **Conjecture P is false** (Theorem 32.1). Conjectures P′ and P‴ (which imply P) are false with it. All proved
  statements of Addendum 30 stand, including R1\* on Z_k for every k (Theorem 30.4) and the proofs at V = 9.
- Addendum 31: **"game ≤ 0 for every path" is false**, and so are game ≤ 1 and game ≤ 2 (Theorems 32.1, 32.2). Proposition 31.3 and every
  other proved statement stand. The §7 evidence (game ≤ 0 on the census, k ≤ 7, and on the searches at k = 8, 9) is superseded.
```
NEW:
```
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
```

**R32.11**

OLD:
```
- "The minimum of the two end-peel bounds is ≤ 0", and "the first-end bound is ≤ 0 everywhere": false (the k = 9 kill; census #12383,
  #12749).
```
NEW:
```
- "The minimum of the two end-peel bounds is ≤ 0", and "the first-end bound is ≤ 0 everywhere": false (the k = 9 kill, where both
  bounds are +1; for the first-end bound also the abstract census states #12383, #12749 and the real k = 10 states
  `w393_N22_s412.json` top24/top25).
```

**R32.12**

OLD:
```
#50 and others; (P2end) on three search paths). All five (P1min) failures and the others listed have U > k² (batch 16 E13).
```
NEW:
```
#50 and others; (P2end) on three search paths). They are not all sparse: all five (P1min) failures, (AC) #13 and four of the (P2both)
  failures have U > k², while (AC) #47 (U = 16 = k²), (P2both) #50 (U = 12) and the three P407 (P2both) failures have U ≤ k² (batch 16
  E13).
```

**R32.13**

OLD:
```
- (J) and (E) of records P407–P410 hold on all data: the referee's hunt for (J) at k = 4 scored 126,141 moves exactly, best slack 3, and
  its hunt for (E) at k = 5 found best Φ_edge = 25 = k², never with U > k². Φ_edge on the game paths (MILP, floating point) is
  k² − 3 or lower wherever solved; at k = 8, 9, 10 the dual bounds are 44, 56, 71 against 64, 81, 100.
```
NEW:
```
- (J) and (E) of records P407–P410 hold on all data: the referee's hunt for (J) at k = 4 proposed 126,141 moves (each move that kept
  U > k² was scored by exact Φ_true), best slack 3, and its hunt for (E) at k = 5 found best Φ_edge = 25 = k², never with U > k².
  Φ_edge (MILP, floating point) is 25, 33, 44 on the k = 6 kill and the k = 7, 8 game-2 paths, against k² = 36, 49, 64; on the k = 9
  game-3 path and s911 the dual bounds are 56 and 71 against 81 and 100.
```

**R32.14**

OLD:
```
- "R1\* holds on every known violating path" now covers every path in §3 and all 317 stored hits. The batch-14 k = 9 certificates 1–8
  were not checked.
```
NEW:
```
- "R1\* holds on every known violating path" now covers every path in §3 and all 317 stored hits. Of the nine batch-14 k = 9
  certificates in `data/kill_k9.json`, only the first was checked for Φ_true.
```

**R32.15**

OLD:
```
R1\* for any V beyond those proved earlier (V = 7, 9 and the family Z_k);
```
NEW:
```
R1\* for any V beyond those proved earlier (V = 7, 9 and the family Z_k; V = 11 and 13 are proved in the thirty-third addendum);
```

**R32.16**

OLD:
```
These are proved and are recorded here because the game remains a valid upper bound (Proposition 31.3), even though it does not give k².
```
NEW:
```
These are proved and are recorded here because the game remains a valid upper bound (Proposition 31.3), even though it does not give k².
Notation of the thirty-first addendum §§1–3: blocks B(s, t) and windows W(s), block types Bc (c crossing tile pairs), ports (shared
X/Y facets on a face's cycle; Xlo, Xup, Ylo, Yup by position), singleton weights μ_s with window weights sl, su, prices π, U0 (the game
with all prices 0). BT(c, P, π) and WT(…, π, sl, su) are the entries of Tables 31.1 and 31.2 (key, ports P on the cycle, priced set π).
```

### Addendum 33

**R33.1**

OLD:
```
So each of the statements **(E_H)** Φ_H ≤ k², **(E)** Φ_edge ≤ k², and **(E_LP)** Φ_LP ≤ B(n) implies R1\*. (E_LP) is stated for every
uniform rank-3 chirotope on N labels, not only for real paths.
```
NEW:
```
So, at N = 2k + 2, each of the statements **(E_H)** Φ_H ≤ k², **(E)** Φ_edge ≤ k², and **(E_LP)** Φ_LP ≤ B(n) implies R1\*. At
other N, (E) and (E_H) mean Φ_edge ≤ B(n) and Φ_H ≤ B(n). (E_LP) and (E) are stated for every uniform rank-3 chirotope on N labels, not
only for real paths. (E) is the "natural conjecture" of the twenty-ninth addendum §7 (Φ_face ≤ k²; Φ_edge = Φ_face, see the
thirty-second addendum §1).
```

**R33.2**

OLD:
```
**Lemma 33.2 (4-term form).** A cyclic ±1 sequence has at most two sign changes iff |η_p − η_q + η_r − η_s| ≤ 2 for all positions
p < q < r < s. Hence the edge-rule patterns are exactly the ±1 points of Q, and Φ_edge ≤ Φ_LP.
*Proof.* The expression is ±4 exactly when the four entries alternate. Four alternating entries give at least four changes, and deleting
entries never creates changes; conversely, at least four changes give at least four maximal runs, and one entry from each of four
consecutive runs alternates. ∎
```
NEW:
```
**Lemma 33.2 (4-term form; this is Fact 30.1 of the thirtieth addendum, reproved).** A cyclic ±1 sequence has at most two sign changes
iff |η_p − η_q + η_r − η_s| ≤ 2 for all positions p < q < r < s. Hence the edge-rule patterns are exactly the ±1 points of Q, and
Φ_edge ≤ Φ_LP.
*Proof.* The expression is ±4 exactly when the four entries alternate. Four alternating entries give four changes on the cyclic
subsequence, and restricting to a cyclic subsequence never increases the number of cyclic changes; conversely, the number of cyclic
changes is even, so more than two changes means at least four maximal runs, and one entry from each of four cyclically consecutive runs
alternates. Both conditions are invariant under rotating or reversing the cyclic listing. ∎
```

**R33.3**

OLD:
```
(b) **directly, without any induction: (E_LP) for every chirotope on
N = 2k + 2 labels implies R1\* at k** (batch 19).
```
NEW:
```
(b) **directly, without any induction or minors: (E_LP) for every
chirotope on N = 2k + 2 labels implies R1\* at k** (batch 19; Theorem 33.1 and B(2k + 1) = k²).
```

**R33.4**

OLD:
```
**Lemma 33.5 (L-del).** (a) *Count.* The five vectors of a 5-set have a 2-dimensional dependence space whose nonnegative part is {0} or a
pointed planar cone with two extreme rays; so a 5-set has 0 or 2 positive 4-subsets. (b) *Signs.* The Cramer position rule
σ_S σ_S′ = (−1)^{pos_S(x) + pos_S′(x′)}. Both parts were also checked exhaustively over all 384 uniform chirotopes on 5 labels.
```
NEW:
```
**Lemma 33.5 (L-del, the deletion lemma).** (a) *Count.* The dependences of five generic vectors form a 2-dimensional space D. Its
nonnegative part is {0} or a pointed 2-dimensional cone: if a positive dependence λ on a 4-subset exists, then λ + tμ, for a dependence
μ that is nonzero at the label x where λ vanishes, is strictly positive for small t of the right sign. The extreme rays of the cone are
the dependences of minimal support, i.e. the positive 4-subsets. So a 5-set has 0 or 2 positive 4-subsets. (b) *Signs (Cramer position
rule).* Let S, S′ be positive 4-sets sharing three labels R, with S = R ∪ {x}, S′ = R ∪ {x′}, and let pos_S(x) ∈ {1, …, 4} be the position
of x in S sorted. Then σ_S σ_S′ = (−1)^{pos_S(x) + pos_S′(x′)}: the determinant of R (sorted) is (−1)^{pos_S(x)+1} times the Cramer entry
of x in S, whose sign is σ_S, and likewise in S′. (Applied to the 4-sets that contain an arc j inside the 5-set formed by arc j and the
vertices l − 1, l, l + 1, it controls how deleting vertex l changes arc j's contribution; hence the name.) Both parts were also checked
exhaustively over all 384 uniform chirotopes on 5 labels.
```

**R33.5**

OLD:
```
**Lemma 33.6 (grid rule).** If (i, j), (i+1, j), (i, j+1), (i+1, j+1) all cross, the complements of their 4-sets in
```
NEW:
```
**Lemma 33.6 (grid rule; called "Lemma G" in the records).** If (i, j), (i+1, j), (i, j+1), (i+1, j+1) all cross (this needs j ≥ i + 3),
the complements of their 4-sets in
```

**R33.6**

OLD:
```
m = ι·η is not constant on a full 2 × 2 block (Lemma G of the thirtieth addendum, from the cell side).
```
NEW:
```
m = ι·η is not constant on a full 2 × 2 block, and on Q the four terms satisfy Σ ι·η ≤ 2. (For the block tiles of the parity tiling
this is Lemma 30.14 (L4) of the thirtieth addendum; it is not the thirtieth addendum's "Lemma G", which is Lemma 30.5.)
```

**R33.7**

OLD:
```
**Theorem 33.7 (cells with four or more crossing pairs).** Such a cell has one of three shapes
```
NEW:
```
**Theorem 33.7 (cells with four or more crossing pairs; exhaustive enumeration of every candidate cell, batch-17 report §1.3).** Such a
cell has one of three shapes
```

**R33.8**

OLD:
```
**Theorem 33.8 (the 5-set rule).** The 5-set rule is equivalent to its 3-element form (BSY, "Extension-lifting bijections for oriented
matroids", Lemma 2.6(2), via Gordan and Carathéodory in R²), and the 5-set rule implies the edge rule, modulo Las Vergnas localization and the Folkman–Lawrence representation
theorem (a pseudocircle argument); the Goodman–Pollack route also works. ⟨check: authors of BSY and the exact statement of the 5-set rule, from the
batch-17 report §5⟩
```
NEW:
```
**The 5-set rule.** Let η be a sign pattern on all 4-sets S (for generic vectors every 4-set is a circuit, with dependence vector α_S;
for heights, η_S = sign(α_S · h_S)). For a 5-set F, the dependences of g_F form a 2-dimensional space; fix a basis κ₁, κ₂ and write
α_{F∖x} = c_{x,1} κ₁ + c_{x,2} κ₂ with c_x ∈ R² (x ∈ F). Heights realise on F exactly the patterns x ↦ sign⟨c_x, u⟩ with
u = (κ₁·h, κ₂·h) ∈ R², i.e. the 10 patterns for which the five vectors η_{F∖x} c_x lie in an open half-plane. The **5-set rule** asks
that η restricted to the five 4-subsets of every 5-set be one of these 10 patterns; Φ_OM is the maximum of X over such η (record
P414). Equivalently, η is the circuit signature of a single-element lifting on every 5-element restriction.

**Theorem 33.8 (the 5-set rule; batch 17).** (a) The 5-set rule on F holds iff the restriction of η to every three of the five 4-subsets
of F is one of the 6 patterns realisable on those three (the "3-element form"). This is the setting of Lemma 2.6(2) of Backman, Santos
and Yuen (circuit signatures of single-element liftings are characterised by their restrictions to uniform rank-one minors on three
elements; they attribute the lemma to Las Vergnas); here these minors are the three circuits through a common pair inside a 5-set.
*Proof of (a).* The vectors η_{F∖x} c_x lie in an open half-plane iff 0 is not in their convex hull (Gordan), and by Carathéodory in R²,
if 0 is in the hull of the five it is in the hull of some three. ∎
(b) The 5-set rule implies the edge rule, so Φ_true ≤ Φ_OM ≤ Φ_edge. *Proof, modulo two classical theorems.* By Las Vergnas'
localization theorem (dual form), η obeying the 5-set rule on the six 5-subsets of a 6-set T is the signature of a single-element lifting
of the oriented matroid of g_T; by the Folkman–Lawrence topological representation theorem this is an arrangement of seven pseudocircles
on S², in which the new pseudocircle meets the boundary of the positive region in at most two points, so η has at most two sign changes
around the cell (batch-17 report §5.2). Alternatively, rank-3 oriented matroids on at most 8 elements are realisable (Goodman–Pollack),
and Theorem 32.6 applies. ∎ Checked on all 5,904 liftings of 40 random 6-vector configurations (0 violations). Neither Las Vergnas'
paper nor the corresponding chapter of Björner–Las Vergnas–Sturmfels–White–Ziegler was read by the referees.
Reference: S. Backman, F. Santos, C. H. Yuen, *Extension-lifting bijections for oriented matroids*, Discrete Comput. Geom. 75 (2026),
969–994, doi:10.1007/s00454-026-00834-w; arXiv:1904.03562 (v3, 13 Dec 2023, Lemma 2.6; earlier versions were titled "Topological
bijections for oriented matroids"). The batch-17 referee read arXiv v3. Heights on a fixed configuration give only BSY's *acyclic*
signatures (their Remark 1.2), a strict subset of the liftings even when every lifting is realisable (batch 17 E1).
```

**R33.9**

OLD:
```
is blocked; every other table ("hard") is enumerated chirotope by chirotope and bounded by an exact LP certificate (Lemma 33.3). Each level
ends when its formula is UNSAT; a stopping formula shows that no larger U exists.
```
NEW:
```
is blocked; every other table ("hard") is bounded over all its chirotopes by exact LP certificates (Lemma 33.3): at N = 10 chirotope by
chirotope; at N = 12 by certificate classes (a certificate depends only on χ on the triples inside the 6-sets whose rows it uses, so it
bounds every chirotope with the same table that agrees there; that class is then blocked, and the per-group formula is UNSAT once every
chirotope is covered). Each level ends when its formula is UNSAT; a stopping formula shows that no larger U exists. Fixing χ(012) = +
loses nothing: a global sign flip keeps the positive 4-sets, the cells and Q, and X(η; −ι) = X(−η; ι) with Q = −Q.
```

**R33.10**

OLD:
```
a table that contains need(u) = ⌈(u − B(n))/2⌉ crossing-disjoint full 2 × 2 blocks satisfies the bound (Lemma G: each block saves 2) and
```
NEW:
```
a table that contains need(u) = ⌈(u − B(n))/2⌉ crossing-disjoint full 2 × 2 blocks satisfies the bound (Lemma 33.6: each block saves 2) and
```

**R33.11**

OLD:
```
*What the proof rests on:* the reviewed model (the twenty-ninth addendum and batch 15), Theorem 32.6, Lemmas 33.2–33.4, Lemma G, the
necessity of the 3-term Grassmann–Plücker relations, and the drat-trim-verified enumeration. Every other link has two independent
implementations.
```
NEW:
```
*What the proof rests on:* the reviewed model (the twenty-ninth addendum and batches 15–19), Theorem 32.6, Lemmas 33.2 (⟹) and 33.3,
Lemma 33.6, the global sign flip, the soundness of certificate classes (k = 5), the necessity of the 3-term Grassmann–Plücker relations,
and the drat-trim-verified enumeration. Every other link has two independent implementations; the independence is of code, encoding,
solver version and proof checker, not of authorship (all were written by Claude models; batch-20 register §0).
```

**R33.12**

OLD:
```
- **(E_H) is false** (batch 17, record P416): 473 distinct real paths at k = 4 have **Φ_H = 17 > 16 = k²**, all with U = 17, confirmed by
  the referee's own cell code and integer branch and bound. On five of them, spread over the 473, Φ_edge = Φ_OM = Φ_true = 13 exactly
  (Gordan certificates for X = 17 and 15; exact heights at X = 13).
```
NEW:
```
- **(E_H) is false** (batch 18, record P416): real paths at k = 4 have **Φ_H = 17 > 16 = k²**, with U = 17. The batch-18 referee
  confirmed it on all five stored paths with its own cell code and brute force over all 2^17 patterns; the record's count of 473 distinct
  such paths was not checked. On these five, Φ_edge = Φ_true = 13 exactly, hence also Φ_OM = 13 (Gordan certificates for X = 17 and 15;
  exact heights at X = 13).
```

**R33.13**

OLD:
```
- **(AV2)**, the averaged two-vertex form Σ_l D2_l ≤ n(n − 2), is false: 103 > 99 on Theorem C at k = 5 (and at N = 6 already).
```
NEW:
```
- **(AV2)**, the averaged two-vertex form Σ_l D2_l ≤ n(n − 2), is false: 103 > 99 on Theorem C at k = 5 (batch 17).
```

**R33.14**

OLD:
```
- (E), (E_LP) and (V2_LP) for N ≥ 13: no failure in about 158,000 LP-scored walk states (record P417) and on every stored path.
```
NEW:
```
- (V2) for N ≥ 8, and (V2_LP) for N ≥ 6: no failure in the LP-scored walks of record P417 (about 158,000 states; the walks were not
  rechecked by a referee, batch 18 item 2f) nor on any stored path. (E) and (E_LP) for N ≥ 13: no failure on any stored path (the game
  paths to k = 11, Theorem C).
```

**R33.15**

OLD:
```
R1\* at V ≥ 15; (E), (E_LP) or (V2) for N ≥ 13;
```
NEW:
```
R1\* at V ≥ 15; (E) or (E_LP) for N ≥ 13; (V2) for N ≥ 8 or (V2_LP) at any N ≥ 6;
```

**R33.16**

OLD:
```
Lemma 2.6; earlier versions were titled "Topological
bijections for oriented matroids")
```
NEW:
```
Lemma 2.6; the records cite it under an earlier
title, "Topological bijections for oriented matroids")
```

### Addendum 34

**R34.1**

OLD:
```
- **Five natural induction steps are false, all on real paths** (§6): (D-end), (PEEL), (FB) with its one-sided and degree forms, and the
  slack hypothesis C_max. The end-minor route through Lemma 34.3 has no live form at present.
```
NEW:
```
- **The end-minor route through Lemma 34.3 fails in five forms** (§6): (D-end), (PEEL), (LOCAL), (FB) with its one-sided and degree
  forms, and the slack hypothesis C_max. (D-end), (FB) and C_max fail on real paths (explicit integer vectors); (PEEL) and (LOCAL) are
  refuted on chirotopes whose realisability was not tested. The route has no live form at present.
```

**R34.2**

OLD:
```
Everything is stated for uniform rank-3 chirotopes satisfying the 3-term Grassmann–Plücker relations; every
counterexample in §6 is also realised by integer vectors (exact determinants), so it is a counterexample for real planar paths.
```
NEW:
```
Everything is stated for uniform rank-3 chirotopes satisfying the 3-term Grassmann–Plücker relations. The
counterexamples to (D-end), (FB), one-sided (FB), (DEG1), (DEG2) and C_max in §6 are also realised by integer vectors (exact
determinants), so they are counterexamples for real planar paths; (SUB) lives on 8 labels, where every uniform rank-3 chirotope is
realisable (Goodman–Pollack); the (PEEL) and (LOCAL) chirotopes were not tested for realisability.
```

**R34.3**

OLD:
```
**Lemma 34.1 (Lemma G, thirtieth addendum).**
```
NEW:
```
**Lemma 34.1 (the grid rule, Lemma 33.6; "Lemma G" in the records, not Lemma 30.5).**
```

**R34.4**

OLD:
```
(Of the other four 4-subsets of the six pairs, three are chirotope-dependent and {13, 14, 25, 35} has value 4 on both of its chirotopes;
batch 21 E2.)
```
NEW:
```
(Of the 15 four-element subsets of the six pairs {13, 14, 15, 24, 25, 35}, five are gadgets (G1, G2, G2′, G1′ and the block
{14, 15, 24, 25}), six never all cross, three save on one of their two chirotopes only, and {13, 14, 25, 35} has value 4 on both of its
chirotopes; batch 21 E2.)
```

**R34.5**

OLD:
```
*Proof.* η restricted to the 4-sets avoiding D_e lies in Q(γ_e) (the minor's cells are cells of γ with the same orders), which gives the
first inequality; the second is Lemma 34.1 inside E_e. ∎
```
NEW:
```
*Proof.* A 6-set avoiding D_e has the same positive 4-subsets, cell and cyclic order in γ and in γ_e (positivity uses only χ on the
4-set's own triples, and the relabelling keeps the order), so η restricted to the 4-sets avoiding D_e lies in Q(γ_e). The crossing pairs
of γ_e are exactly those of γ outside E_e, with the same ι (a pair's 4-set meets D_L iff i ≤ 2, and meets D_R iff j ≥ n − 1). So
X_γ(η) = X_{γ_e}(η restricted) + Σ_{E_e} ι·η ≤ Φ(γ_e) + ℓ_e for every η ∈ Q(γ), which is the first inequality. For the second, each of
b_e disjoint blocks inside E_e contributes at most 2 (Lemma 34.1) and every other end pair at most 1. ∎
```

**R34.6**

OLD:
```
**Proposition 34.8a (the table of C_t; on paper).** C_t has crossing table T_t: the checkerboard {(i, j) : j − i even} with the parity
flipped on the rows i ≤ 2t × columns j ≥ 2t + 2. Since that block has 2t rows and 2k − 2t columns (both even), U = k². For 1 ≤ t ≤ k − 1 the mirror image of
C_t is C_{k−t}, and C_0 is its own mirror.
```
NEW:
```
**Proposition 34.8a (the table of C_t; on paper, batch 22).** C_t has crossing table T_t: the checkerboard {(i, j) : j − i even} with the
parity flipped on the rows i ≤ 2t × columns j ≥ 2t + 2, and U = k².
*Proof.* Four points in convex position on a conic have a unique affine dependence, with signs alternating around the conic; so a 4-set
of C_t is positive iff its signs (−1)^i alternate in circular order. For the pair (i, j), S = {i−1, i, j−1, j}: if j ≤ 2t or i ≥ 2t + 2,
the circular order of S is monotone and S alternates iff j − i is even; if i ≤ 2t and j ≥ 2t + 2, the order is i−1, i, j, j−1 and S
alternates iff j − i is odd; if i = 2t + 1 (order 2t, j, j−1, 2t+1) or j = 2t + 1 (order i−1, i, 2t, 2t+1), alternation forces j − i even.
The checkerboard {1 ≤ i, i + 2 ≤ j ≤ 2k + 1, j − i even} has C(k+1, 2) + C(k, 2) = k² pairs, and the flipped block has 2t rows and
2k − 2t columns, both even, so it holds as many pairs of each parity and the flip keeps the count. ∎
For 1 ≤ t ≤ k − 1 the mirror image of C_t is C_{k−t}, and C_0 is its own mirror; this was checked from the vectors for N = 6, …, 24
(batch 22), not proved on paper.

*Relation to earlier addenda.* Every free ±1 point is an edge-rule pattern (Lemma 33.2), so Φ_face(C_t) = Φ_edge(C_t) = k². At N = 8
the three C_t are therefore exactly the three odd-tail labellings of ∂C(8,4) with Φ_face = 9 (Theorem 29.6, Theorem 30.2). For larger
N, C_t presumably corresponds to the reversed tail of length 2k + 1 − 2t in the odd-tail family of Proposition 30.13 (U = Φ_face = k²
there for N ≤ 12); this identification has not been checked.
```

**R34.7**

OLD:
```
*Proof.* Call the type of a 6-set the pair (|T ∩ B|, the parities of its labels in the linear order). The type fixes the positions of
T's labels on the conic and their signs, hence the chirotope on T,
```
NEW:
```
*Proof.* Call the type of a 6-set the pair (|T ∩ B|, the parities of its labels in the linear order). Since B is an initial segment,
T ∩ B consists of the b = |T ∩ B| smallest labels of T, so in the order 0, …, 2t, n, …, 2t + 1 the labels of T appear as l_1 < … < l_b
followed by l_6 > … > l_{b+1}. So the type fixes the relative positions of T's labels on the conic and their signs, hence the chirotope on T,
```

**R34.8**

OLD:
```
pairs gives Φ(γ) ≤ B(n) − 1 (complete at N = 8, 10, 12; batch 22 confirmed the counts at N = 8, 10).
```
NEW:
```
pairs gives Φ(γ) ≤ B(n) − 1 (complete at N = 8, 10, 12; batch 22 confirmed the counts at N = 8, 10; at N = 14 only the extensions of
C_0 were run, batch 22 E1).
```

**R34.9**

OLD:
```
## 6. What does not work (proved; the quoted counterexamples are realised by integer vectors)
```
NEW:
```
## 6. What does not work (proved)
```

**R34.10**

OLD:
```
- **One-sided (FB), (DEG1) c_i + c_{i+1} ≤ n − 2 for all i, and (DEG2) c_1 + c_n ≤ n − 1** (c_i the number of crossing pairs through arc i;
  together they would give 4U ≤ (n − 1)²) are false for free chirotopes at N = 7, 7, 8.
```
NEW:
```
- **One-sided (FB)** (every free chirotope has a_L ≤ n − 2) is false at N = 7. **(DEG1)** c_i + c_{i+1} ≤ n − 2 for all i is false at
  N = 7 (i = 1) and N = 8 (i = 2), and **(DEG2)** c_1 + c_n ≤ n − 1 is false at N = 7, where c_i is the number of crossing pairs through
  arc i. All these counterexamples are free and realised by integer vectors (batch 22 §1). (The records' remark that (DEG1) and (DEG2)
  together would give 4U ≤ (n − 1)² was not checked by a referee.)
```

**R34.11**

OLD:
```
- **C_max** — "Φ ≤ B(n) and Φ + ℓ_e ≤ B(n) + n − 2 at each end", a slack hypothesis whose induction step through Lemma 34.3 closes
  except in one core case — **is false at N = 9** (batch 22, record P436): exactly 69 free chirotopes (χ(012) = +) with U = 11 ≤ B(8) = 12,
  a_L = 8 = n, a_R = 6 and three crossing corner pairs have Φ + ℓ_L = 19 > 18. They lie exactly in the core case, over a minor that is
  tight for C_max(7). There are none among free chirotopes at N = 10 and 11 (complete). No constant-slack, corner-corrected or one-end
  variant closes the step.
```
NEW:
```
- **C_max** — "Φ ≤ B(n) and Φ + ℓ_e ≤ B(n) + n − 2 at each end", a slack hypothesis whose induction step through Lemma 34.3 closes
  except in one core case (with x_e = ℓ_e − (n − 2) and κ the number of crossing corner pairs, capped at 2 when all four cross: a heavy
  left end with 2 − κ < x_R < 2x_L + κ − 2; batch-22 report §4a) — **is false at N = 9** (batch 22, record P436): exactly 69 free
  chirotopes (χ(012) = +) violate it at the left end (and 69 at the right end, by mirror symmetry). All 69 have U = 11 ≤ B(8) = 12,
  a_L = 8 = n, a_R = 6, three crossing corner pairs and Φ + ℓ_L = 19 > 18. They lie exactly in the core case (κ = 3), over a minor that
  is tight for C_max(7). There are none among free chirotopes at N = 10 and 11 (complete). The constant-slack, corner-corrected and
  one-end variants do not close the step as it stands (it then gives only Φ ≤ B(n) + 1, or is not inductive; batch-22 report §4e);
  they are not refuted.
```

**R34.12**

OLD:
```
not an induction step. It is not refuted: it holds on all 28,985 N = 8 chirotopes with U ≥ 10, on every hard chirotope at N = 10 and 11,
and on 6,911 + 1,058 random-phase chirotopes at N = 12.
```
NEW:
```
not an induction step. It is not refuted: it holds on all 28,985 N = 8 chirotopes with U ≥ 10 and on 6,911 + 1,058 random-phase
chirotopes at N = 12 (batch-21 referee), and on every hard chirotope at N = 10 and 11 (record P428).
```

**R34.13**

OLD:
```
- `data/` — every counterexample mask with integer vectors; the saturated masks for N = 6–14.
```
NEW:
```
- `data/realisations.json` — the fifteen masks with integer vectors used in §6 (four (D-end), four (FB), three (DEG), four C_max).
```

**R34.14**

OLD:
```
own code; their corrections are applied here. Reviewer contributions used here: the abstract (N-independent) proof of Theorem 34.8,
```
NEW:
```
own code; their corrections are applied here. Reviewer contributions used here: Lemma 34.3 (Lemma E, the batch-20 referee's), the
abstract (N-independent) proof of Theorem 34.8,
```

**R34.15**

OLD:
```
besides the 2 × 2 blocks of Lemma G, four
```
NEW:
```
besides the 2 × 2 blocks of Lemma 34.1, four
```

