# n = 4: parity faces — R1\* on the family Z_k for every k, two new proofs at V = 9, and the local layer of a grid argument (2026-12-11)

> **Status: published 2026-12-11. Not peer-reviewed.** Every statement below is taken from the outcome registers of cold-review
> batches 6, 8 and 9 (`records/register-batch*.md`; the referees' reports and code are in `referee/`), which win over the frozen records
> in `records/`. A separate cold review of this write-up (`referee/`) found it ready after fixes, which are applied.
> `python verify30.py` reruns the key finite checks (§9).
>
> **Erratum (2026-12-13):** Conjecture P and its strengthenings P′ and P‴ stated here are **false** (Φ_P = 37 > 36 at k = 6 on a real
> path). R1\* is not affected. See §7 of the thirty-second addendum, [n4-true-phi/](../n4-true-phi/README.md).

Thirtieth addendum. The twenty-eighth addendum ([n4-vertex-calculus/](../n4-vertex-calculus/README.md), Corollary 28.10(c)) shows that
**Conjecture R1\*** (x_v ≤ k² at every vertex, odd V = 2k + 3) would give the conjectured constant 1/8 for the degree on C(V,4). The
twenty-ninth addendum ([n4-gale-dual/](../n4-gale-dual/README.md)) reduced R1\* to a statement about one planar path with free heights,
and proved it at V = 7 and V = 9. Here:

- R1\* is proved on the explicit family **Z_k for every k** (Theorem 30.4), the family with the most crossing pairs known
  (U = 2k² − 2k + 1). The bound is k² − k + 1 < k².
- The LP that bounds the count can be restricted to one face per tile of a tiling of the pairs (the **parity faces**). Two parity
  faces share at most one facet, and only grid neighbours do (**Lemma G**, 30.5). So a proof of R1\* becomes a pricing (discharging)
  rule on a k × k grid.
- **R1\* at V = 9** gets two short new proofs, each by a list of weight-1 linear certificates (30.2, 30.6).
- The local layer of a grid argument is proved for every k: a bound by excess minus deficit (Lemma S), the conflict lemma for two
  adjacent over-full blocks, the block–window lemma (Theorem W), the gluing lemma, and the reduction P‴ ⇒ P (§7).
- Several natural strengthenings are false (§5): the conjecture F\* for every k ≥ 6, a packing statement, and an unrestricted sign law.

Nothing here proves R1\* for V ≥ 11 in general. The results were checked in three independent cold reviews (batches 6, 8, 9; reports,
code and logs in [referee/](referee/)). No novelty is claimed beyond the statements themselves. Found with Claude.

## 1. Setting

Notation of the twenty-ninth addendum (§2, the planar model, and §4, Gale duality). N = 2k + 2 generic vectors g_0, …, g_{N−1} ∈ ℝ³
(the planar path; every three independent), arcs 1, …, n with n = 2k + 1. A facet of the Gale polytope is named by its complement, a
4-set of labels.

- A 4-set Q of labels is **crossing** if 0 ∈ int conv g_Q.
- The **pair** (i, j), j ≥ i + 2, has the 4-set S_ij = {i−1, i, j−1, j}; the pair crosses if S_ij is crossing. Its sign is
  ι_ij = −sign det(g_i, g_{j−1}, g_j). U = number of crossing pairs.
- **Faces.** Δ_a = {a−1, a, a+1}; T(a, b) = Δ_a ∪ Δ_b for b ≥ a + 3. A face with b = a + 3 is a **window**, otherwise a **block**.
- By the Gale dictionary (Theorem 29.4 (D1), (D3), (D4), reviewed in batch 5), the crossing 4-sets are the complements of the facets of
  one simplicial polytope P (the Gale polytope), the crossing pairs are its H-facets, and ι is the facet orientation up to one global
  sign. For a 6-set T = [N] ∖ E with E a face of P with 2k − 4 vertices, the facets around E are E ∪ {u, v} with T ∖ {u, v} crossing,
  and they form a cycle (the **face cycle** of T).
- By Theorem 29.2(d) and Theorem 29.4, **R1\* at V = 2k + 3 holds iff Φ ≤ k² for every generic planar path**, where
  Φ = max over heights of Σ_{crossing pairs} ι_ij η_ij and η_ij = sign ⟨x_F, y⟩ is the realisable (visibility) pattern.
- **Admissible sign patterns** η (signs on all facets) have at most two sign changes around every face cycle; by (D4) every realisable
  pattern is admissible. So Φ ≤ Φ_face := max over admissible η of Σ ι η, and Φ_face ≤ k² for every path implies R1\* (it is the natural
  conjecture of the twenty-ninth addendum §7, there misprinted with C(2k+2, 2k) for C(2k+2, 2k−2)).

**Fact 30.1 (batch 6).** For ±1 vectors around a cycle, "at most two sign changes" is equivalent to all cyclically ordered 4-term
relations |η_{F1} − η_{F2} + η_{F3} − η_{F4}| ≤ 2 (and 6-term relations only tighten). Hence Φ ≤ Φ_face ≤ the value of the LP with
the 4-term relations of any family of faces, and a smaller family gives a larger LP. If four facets in cyclic order around one face have
alternating ι, their contribution Σ ι η is at most 2. **Weak duality** for certificates (a nonnegative combination of such relations
covering the crossing pairs) gives upper bounds on the LP (batch 6, reviewed).

**The parity tiling (batch 8).** The pairs are partitioned into **tiles** C(s,t) = {2s−1, 2s} × {2t, 2t+1} for 1 ≤ s < t ≤ k (nominal
value 2) and **singletons** S(s) = (2s−1, 2s+1) for 1 ≤ s ≤ k (nominal value 1). The nominal values sum to k². Each tile lies in exactly
one **parity face**: the window T(2s−1, 2s+2) for t = s + 1 (which also contains S(s) and S(s+1)), and the block T(2s−1, 2t) for
t ≥ s + 2.

## 2. R1\* at V = 9 by weight-1 certificates

**Theorem 30.2 (batch 6, second proof of R1\* at V = 9).** Let k = 3, N = 8. For every labelled simplicial 3-sphere on at most 8 of
the labels 0, …, 7 with U ≥ 10 (241 labelled complexes), a list of weight-1 4-term relations on windows and on the end block
{0,1,2,5,6,7} certifies Φ_face ≤ 8 = k² − 1 (exact check, max certified cost 8; costs 6, 7, 8 on 186, 31, 24 complexes). Complexes
with U ≤ 9 satisfy Φ_face ≤ U ≤ 9 = k² trivially. So R1\* holds at V = 9, and the bound is sharp: Φ_face = 9 exactly on the three
odd-tail labellings of ∂C(8,4) and nowhere else (batch-6 referee, by an exact decision over all 1,030 complexes with U = 9).

The proof rests on the reviewed Gale dictionary and on the list of simplicial 3-spheres on ≤ 8 vertices (1, 2, 5, 39, matching the
literature; certified complete by the batch-5 reviewer, twenty-ninth addendum §6). The batch-6 referee enumerated all 1,821,120
labellings of these spheres independently and found exactly the 241 complexes with U ≥ 10. It is the same theorem as the last
sentence of Theorem 29.6; the new content is that the proof is a short list of linear certificates
([records/P360.md](records/P360.md), `code/p360/out/cert_V9_Fstar.json`, checked by `code/p360/check_cert.py`).

## 3. The family Z_k: R1\* for every k

Let p(l) = l + 1 for even l and l − 1 for odd l, ε_l = (−1)^l, and
g_l = ε_l (1 + τ²)(cos θ, sin θ, 1) with τ = p(l) + 1 and θ = 2 arctan τ ∈ [π/2, π).
So g_l = ε_l c_l u_{p(l)} with c_l > 0, where u_0, …, u_{N−1} are the lifts (y, 1) of points y_0, …, y_{N−1} in counter-clockwise order
on an arc of the unit circle. Three such points in counter-clockwise order are positively oriented, so

**(O)** sign det(g_i, g_j, g_l) = ε_i ε_j ε_l · (sign of the permutation sorting p(i), p(j), p(l)); in particular every three g's are
independent.

**Lemma 30.3a.** A 4-set Q is crossing iff the signs ε_l, read in increasing order of p(l), alternate.
*Proof.* Σ λ_l g_l = 0 iff (λ_l ε_l c_l) is an affine dependence of the four points y_{p(l)}. Four points in strictly convex position have
a unique affine dependence up to scale, and its signs alternate around the quadrilateral. So the dependence of g_Q is one-signed iff ε
alternates in circle order; every three g's being independent, a one-signed dependence means 0 ∈ int conv g_Q. ∎

**Lemma 30.3b.** The pair (i, j) crosses iff it is not of the form (2m, 2m + 2). (Lemma 30.3a applied to S_ij.)

**Lemma 30.3c (windows of Z_k).** For a = 2s − 1, 1 ≤ s ≤ k − 1, the face cycle of the window W(s) = T(a, a+3) is the hexagon
(a+1, a+4), (a, a+4), (a, a+3), (a, a+2), n{a−1, a+1, a+2, a+4}, (a+2, a+4)
(pairs denote H-facets, n{…} the non-H facet with that complement), and ι = −, +, −, + on the first four.

**Lemma 30.3d (blocks of Z_k).** For a = 2s − 1, b = 2t, s + 2 ≤ t ≤ k, the face cycle of T(a, b) is (a+1, b+1), (a, b+1), (a, b), (a+1, b)
and ι = −, +, −, +.

*Proofs of 30.3c, 30.3d.* Read the positions p(l) and signs ε_l of the six labels, use Lemma 30.3a to list the pairs {u, v} with
T ∖ {u, v} crossing, and compute ι from (O). The full case check is in [records/P364.md](records/P364.md) §2 and is verified exactly for
k = 3, …, 16 by `code/p364/check_partA.py` (integers, no libraries).

**Theorem 30.4 (batch 8).** For every k ≥ 2, the LP with the 4-term relations of the parity faces is at most k² − k + 1 on Z_k. Hence
Φ(Z_k) ≤ Φ_face(Z_k) ≤ k² − k + 1 < k², and R1\* holds on Z_k for every k. Z_k has U = 2k² − 2k + 1 crossing pairs.
*Proof.* By Lemma 30.3b the crossing pairs split into disjoint groups: the four pairs of each block tile C(s, t), t ≥ s + 2 (all
cross); for s ≤ k − 1 the group G(s) = {(2s−1, 2s+1), (2s−1, 2s+2), (2s−1, 2s+3), (2s, 2s+3)} (the three crossing pairs of the window
tile C(s, s+1), whose fourth pair (2s, 2s+2) does not cross, plus the singleton S(s)); and the leftover singleton S(k). With the
k − 1 non-crossing pairs (2m, 2m + 2) these are exactly the parity tiling. By Lemma 30.3d each block group, and by Lemma 30.3c each
G(s) (four consecutive facets of the window cycle), is the facet set of one cyclically ordered 4-term relation along which ι alternates,
so contributes at most 2 (Fact 30.1); the leftover contributes at most 1. With (k−1)(k−2)/2 block groups and k − 1 window groups:
Σ ι η ≤ 2·((k−1)(k−2)/2 + (k−1)) + 1 = k² − k + 1. ∎

*Remarks.* The exact value k² − k + 1 of this LP on Z_k (computed for k ≤ 24) is not proved. Φ_face(Z_k) = 29 < 31 at k = 6 (MILP,
P361; a computation, not reviewed), so the theorem does not give the exact R1\* value of Z_k.

## 4. The parity faces: Lemma G and Conjecture P

**Lemma 30.5 (Lemma G; batch 8, with the uniqueness argument corrected).** Two different parity faces share a facet only in these cases:
- T(a, b) and T(a, b+2) share Y = Δ_a ∪ {b+1};
- T(a, b) and T(a+2, b) share X = {a+1} ∪ Δ_b;
- consecutive windows T(a, a+3) and T(a+2, a+5) share the singleton facet H(a+2, a+4).

Each shared facet lies in exactly these two parity faces; every other facet of a parity face is private to it within the family. In tile
coordinates (a = 2s − 1, b = 2t), X(s, t) lies on the grid edge (s, t)–(s+1, t) and Y(s, t) on (s, t)–(s, t+1), with the windows on the
diagonal.
*Proof.* A shared facet lies in T ∩ T′, so |T ∩ T′| ≥ 4. With a, a′ odd and b, b′ even: |Δ_x ∩ Δ_y| is 3 if x = y, 1 if |x − y| = 2 and
0 if |x − y| ≥ 3 (same parity), and 2 if |x − y| = 1, 0 otherwise (opposite parity). If a = a′, then |T ∩ T′| = 3 + |Δ_b ∩ Δ_{b′}| ≥ 4
forces |b − b′| = 2 and the intersection is Y; b = b′ symmetrically gives X. If a ≠ a′ and b ≠ b′, both cross terms cannot be 2 (b′ = a ± 1
and a′ = b ± 1 would give a′ > b′), so |T ∩ T′| ≤ 4 with equality only if |a − a′| = |b − b′| = 2 and one cross term is 2, which forces two
consecutive windows T(a, a+3) and T(a+2, a+5), meeting in {a+1, a+2, a+3, a+4}, the 4-set of the pair H(a+2, a+4). In each case the
intersection has four elements, so it is the only possible shared facet. **Uniqueness:** by the case list, the parity faces meeting T = T(a, b)
in four labels are T(a, b ± 2), T(a ± 2, b) (whenever these are faces) and, if T is a window, the two neighbouring windows; the
intersections Δ_a ∪ {b ± 1}, {a ± 1} ∪ Δ_b and the two sets of four consecutive labels are pairwise different. So a 4-set of T lies in
at most one other parity face, and no shared facet lies in three parity faces. (The batch-8 referee also checked this by brute force
for N = 8, …, 20.) ∎

**Conjecture P.** For every generic path, the LP with the 4-term relations of the parity faces only (its value is written Φ_P, the
**parity LP**) has value ≤ k². P implies R1\* (a
smaller family of relations gives a larger LP). **Conjecture P′** (integral form): the parity faces always admit a *clean packing* of
cost ≤ k², i.e. weight-1 relations, each oriented to match ι on its H-facets, covering each H-facet at most once, with all non-H facets
cancelling exactly; its cost is 2·(number of relations) + (number of uncovered crossing pairs).

**Theorem 30.6 (batch 8; third proof of R1\* at V = 9).** Conjectures P and P′ hold at V = 9: every labelled simplicial 3-sphere on at
most 8 of the labels 0, …, 7 with U ≥ 10 has a clean packing of cost ≤ 8 in the three parity faces T(1,4), T(3,6), T(1,6) (241
complexes; costs 6, 7, 8 on 186, 31, 24 of them; the certificates are LP-optimal, so the parity LP maximum at V = 9 is exactly 8);
complexes with U ≤ 9 satisfy the bound trivially. Certificates `code/p364/out/cert_V9_par.json`, accepted by `code/p360/check_cert.py`,
by the batch-6 referee's `check_certs.py` and by the batch-8 referee's own checker, which also verifies that every relation lies on a
parity face.

**Consequence (LP duality).** By Lemma G the parity LP is a grid of local polytopes (each face cycle has at most six facets) glued along
single shared facets. So Φ_P = min over prices λ on the shared facets of Σ_faces max over the face's local polytope of (tile weight +
prices). A proof of P is a price rule — a discharging scheme on the tile grid, with the point-in-triangle facets X, Y as currency and
the singletons linking the diagonal.

## 5. Negative results

**Lemma 30.7 (uncovered pairs; any family of faces, any path).** Let 𝓕 be a set of faces and Φ_𝓕 the LP with the alternating 4-term
relations on their cycles. Then Φ_𝓕 is at least the number of crossing pairs whose H-facet lies on no cycle of 𝓕.
*Proof.* Put η = ι on those H-facets and 0 elsewhere: every relation of 𝓕 evaluates to 0, |η| ≤ 1, and the objective is their number. ∎

**Conjecture F\*** (stated in our earlier records P359/P360, never published): the LP with the 4-term relations of the windows and of
the **end blocks** (Δ_1 = {0, 1, 2} or Δ_{n−1} = {N−3, N−2, N−1} against a corner triangle at gap ≥ 5) is ≤ k². It holds at V ≤ 13 on all data and at V = 9 exactly.

**Theorem 30.8 (batch 8).** F\* is false for every k ≥ 6, already on real paths: on Z_k the F\* LP exceeds k².
*Proof.* On Z_k every pair crosses except the k − 1 pairs (2m, 2m + 2) (Lemma 30.3b), so U = 2k² − 2k + 1. An H-facet (i, j) lies
around a window iff j − i ≤ 4, and around an end block iff (i ≤ 2 and j ≥ 6) or (j ≥ n − 1 and i ≤ n − 5) (corrected in batch 8). So the
uncovered pairs include all **free** pairs 3 ≤ i, j ≤ n − 2 with j − i ≥ 5, and on Z_k all of them cross. For k ≥ 4 there are
U_free = Σ_{d≥5} (2k − 3 − d) = (k − 4)(2k − 7) of them, and (k − 4)(2k − 7) > k² iff k² − 15k + 28 > 0, which holds for k ≥ 13; Lemma
30.7 finishes these cases. For 6 ≤ k ≤ 12, an exact integral primal solution η (|η| ≤ 1, every F\* relation satisfied) has objective 37,
55, 77, 103, 133, 167, 205 > k² = 36, …, 144; it is verified by the library-free checker `code/p361/check_z.py` (integer coordinates,
exact Gale complex and orientations) and re-checked with the batch-8 referee's own code. ∎

*Remarks.* The LP values on Z_k fit 2k² − 8k + 13 for k = 3, …, 14 (floating-point LP, not proved; the batch-8 referee's own LP gives
the same values for k = 3, …, 10). Adding 6-term relations, end blocks of every gap, or all gap-4 blocks does not repair F\* (LP values
37 at V = 15 and 53 > 49 at V = 17; floating-point, not reviewed). By Lemma 30.7, any LP relaxation that is to prove R1\* must keep
relations reaching crossing pairs at every gap; the parity faces (§4) and the larger family F5 (windows and all blocks of gap ≥ 5) do.
No counterexample to F5 or to Conjecture P is known (evidence: §8). Theorem 30.8 does not contradict R1\*: Theorem 30.4 gives
k² − k + 1 for every k (and Φ_face(Z_k) = 7, 13, 21, 29 for k = 3, …, 6 by MILP, P361).

**Proposition 30.9 (batch 6; pure packing is not enough).** Call ν the largest number of pairwise H-disjoint 4-sets of crossing pairs,
each usable as an alternating 4-term relation inside one window or end block. The statement "U − 2ν ≤ k²" is false for real paths at
V = 9: the Gale dual of the moment curve C(8,4), relabelled by p = (6, 1, 0, 5, 4, 3, 2, 7), is a real path with U = 10 and ν = 0,
while Φ_face = Φ_LP = 8. So certificates must use non-H facets (point-in-triangle and chord facets). The batch-6 referee rebuilt the
example exactly, found Φ_face = 8 by exhaustion and Φ_LP = 8 with a Farkas certificate ([records/P360.md](records/P360.md),
`code/p360/realise_fail9.py`).

**Proposition 30.10 (batch 6; Φ_LP is not an invariant of the chirotope).** Along a straight-line motion of a real path, the LP value
Φ_LP can change between two consecutive mutations (where no triple determinant changes sign), at events where a set of crossing forms
of full size becomes linearly dependent. The batch-6 referee's refined test confirms a genuinely new dependence at every such event
([records/P357.md](records/P357.md) as corrected in the batch-6 register, E7). Φ_face, by contrast, depends only on the face lattice.

**Proposition 30.11 (batch 9; the unrestricted sign law is false).** In a 4-term relation whose H-coefficients are ε·ι, a shared facet
Q need not carry the coefficient −D_Q on its lower face and +D_Q on its upper face (D_Q the orientation sign of the shared triangle):
on the stored states (`code/p371/lawall371.py --every 40 --max 100` on `bw369_stored.json`) it fails at 394 non-anchored occurrences and
holds at all 1,342 anchored ones, and one failure was redone by hand by the batch-9 referee. It does hold whenever Q is *anchored*
(Theorem 30.18 below).

## 6. The cell identity and the over-full classification

**Proposition 30.12 (batch 6, all k).** Call a pair (i, j) with 1 ≤ i, j ≤ n, j ≥ i + 2 *valid*, and add phantom arcs 0 and n + 1.
For 0 ≤ a < b ≤ n the **cell** (a, b) is the set of valid pairs among (a, b), (a, b+1), (a+1, b), (a+1, b+1). Its **nominal value** is
2 if it has 3 or 4 valid pairs, 1 if it has 1 or 2, and 0 if it has none (only the cells (0, 1) and (n−1, n)). Every valid pair lies in
exactly four cells, and the nominal values sum to 4k². For a colouring η put x = ι η on crossing pairs and x = 0 on other valid
pairs, and σ(cell) = Σ x over the cell. Then 4Φ(η) = Σ_cells σ(cell), where Φ(η) = Σ_{crossing pairs} ι η. For every admissible η,
every cell has σ ≤ nominal + 1, with equality only for an **interior cell** (b ≥ a + 3) with exactly three crossing pairs, all good
(x = +1), or an **end half-cell** {(1, b), (1, b+1)} or {(a, n), (a+1, n)} with both pairs crossing and good. Hence, for every
admissible colouring, **Φ(η) ≤ k² iff the number of over-full cells is at most the total deficit of the other cells.** (Cells with
b = a + 2 have σ ≤ 2 because the complement of five consecutive labels is a ridge or not a face, so at most two of its three 4-sets
cross; batch-6 E9.)
*Correction from the review (batch-6 E1):* the odd-tail types (Proposition 30.13) are **not** at nominal on every cell. Only the
standard labelling is; for odd 3 ≤ t ≤ N − 3 the all-good colouring has exactly four cells off nominal (the end half-cells (0, N − t)
and (N − t − 1, n) are over-full, the cells (0, n) and (N − t − 1, N − t) have deficit 1). The parity tiling of §1, by contrast, *is*
at nominal on every tile for every odd tail (Proposition 30.13).

**Proposition 30.13 (batch 6/8: the odd-tail family; exact computation, N ≤ 16).** Let ∂C(2k+2, 2k−2) be labelled by the standard
order with a tail of length t reversed. For N = 6, …, 12 these complexes have U = Φ_face = k² for odd t and k² − k + 1 for even t (k
distinct complexes each); at N = 8 the three complexes with Φ_face = 9 are exactly the odd tails (exhaustive decision over all 1,030
complexes with U = 9). For N = 8, …, 16, every odd-tail type has U = k² and, in the parity tiling, **every tile exactly at its nominal
value**. None of this is proved for general k. An explicit convex-position
realisation gives Φ_LP = k² for odd tails only for V ≤ 11; at V = 13 and 15 sharpness is shown by realisations found by search (batch-6
E2).

## 7. The local layer, all k

All statements in this section hold for every k and every generic path; they were checked line by line in batches 8 and 9.

**Lemma 30.14 (local theory of a face with two corner triangles; batch 8).** Let T = Δ_a ∪ Δ_b = (t_0, …, t_5) and E = [N] ∖ T.
- **(L1)** If E is a face of P, the facets around E are E ∪ {t_u, t_v} for the edges uv of the convex hull of the Gale dual of the six
  vectors g_T (a planar point set). So every face cycle depends only on g_T.
- **(L2)** Let σ(F) be the orientation sign of the facet F (so ι = ±σ on H-facets, with one global sign; Theorem 29.4 (D3)). Then
  σ(E ∪ {t_u, t_v}) = δ_T · dir(u → v) · (−1)^{e(u,v)}, where δ_T = ±1 depends only on T, dir = +1 if the counter-clockwise boundary
  runs from the smaller to the larger label, and e(u, v) is the number of labels of E strictly between t_u and t_v.
- **(L3)** For a block, σ alternates along the cross edges (one endpoint in each triangle); the H-facets are the cross edges between
  outer points. For a window, the sign that is σ on the mixed edges {even < odd} and −σ on {odd < even} alternates along the mixed
  edges.
- **(L4)** If all four pairs of a block tile cross, the face cycle is exactly these four H-facets and ι alternates around it, so their
  ι-weighted sum is at most 2.
- **(L5)** If exactly three of the four cross, they are three consecutive cross edges, and the next cross edge (a chord facet) completes
  an alternating 4-term relation. Moreover, for consecutive cycle edges uv, vw, σ(uv) = σ(vw) iff [v between u and w] + e(u, w) is
  **odd** (this follows from L2; the record's last sentence of L5 had the parity reversed — batch-8 E2).
Proofs: [records/P361.md](records/P361.md) §3; the corrected parity rule: batch-8 report, E2.

Write c_f for the number of crossing pairs in the tile of a block f (the block is a "Bc"), cap(c) = c for c ≤ 3 and cap(4) = 2. Let
W_d = max Σ ι η over the crossing pairs of the window tiles and the singletons S(1), …, S(k), subject to |η| ≤ 1 and the 4-term
relations of the window cycles only (the window chain alone). Put E_B = #B3 − #B1 − 2·#B0 (the **block excess**) and
D_W = (3k − 2) − W_d (the **window-row deficit**).

**Lemma 30.15 (Lemma S; batch 9).** For every generic path, Φ_P ≤ Σ_{blocks f} cap(c_f) + W_d. Hence **Φ_P − k² ≤ E_B − D_W**, and
Conjecture P holds on every path with E_B ≤ D_W. Proof: [records/P366.md](records/P366.md) §1. (The record's remark that this is "the
zero-price Lagrangian value" holds only on the data, since cap is an upper bound on the block's local LP; the lemma is unaffected.)

**Theorem 30.16 (the conflict lemma, Conjecture C; batch 9).** Let B, B′ be grid-adjacent parity blocks — B(s, t), B(s+1, t) with
t ≥ s + 3 sharing X(s, t) = {2s, 2t−1, 2t, 2t+1}, or B(s, t), B(s, t+1) sharing Y(s, t) = {2s−2, 2s−1, 2s, 2t+1} — whose tiles have
**exactly three** crossing pairs each, with the shared 4-set crossing. In each face take its three crossing H-facets and the shared
facet in cycle order with coefficients +, −, +, −. Then the H-coefficients are ε_f·ι for one sign ε_f per face, and the shared facet
appears with opposite normalised coefficients in the two faces. Adding the two relations, **the six H-facets contribute Σ ι η ≤ 4 for
every admissible η.** Proof (cycle order, Corollary M, the row and column rules R2, C1, C2, Lemma D): [records/P368.md](records/P368.md).

**Theorem 30.17 (Theorem W, the block–window lemma; batch 9).** Let the parity block B = B(s, s+2) have exactly three crossing tile
pairs, with its shared 4-set S with the adjacent window crossing (X(s, s+2) with W(s+1), or Y(s, s+1) with W(s)). If on the window's
cycle S is followed (in one direction) by two window H-facets, and later in the same direction by two adjacent window H-facets (or the
third facet is itself a window H-facet), then the block's relation and one window relation add up to a sum over six H-facets, so **that
sum is ≤ 4**. Ingredients, each proved: the gap-2 diagonal rule — *if (i+1, i+3) crosses, then ι(i+1, i+3) = −ι(i, i+2)* (stronger
form, batch-9 fix 1); window alternation; first-edge signs. Proof: [records/P370.md](records/P370.md).

**Theorem 30.18 (the gluing lemma and propagation; batch 9).** In a relation whose H-coefficients are ε·ι, a shared facet Q gets
normalised coefficient −D_Q on Q's lower face and +D_Q on its upper face whenever Q's neighbour in the relation is an H-facet whose edge
touches Q's edge (**anchored**). The law transfers between two same-kind shared facets of one face (they share D), and between an
X-kind and a Y-kind facet whenever the face's crossing pattern forces D_X·D_Y. The latter is a finite table: over all 23,808 uniform
rank-3 chirotopes on 6 labelled elements — **all of them realisable** (batch-9 referee: four orbits under relabelling and reorientation,
each realised by integers; counts confirmed against Finschi–Fukuda and OEIS A172144) — the product is forced in 114 of the 198 crossing
patterns. Propagation is **one step** only (the source facet must itself be anchored; batch-9 fix 2). Moreover (batch-9 referee),
through every three-crossing block the relation (H₁, H₂, H₃, F) is guaranteed for every non-H facet F on its cycle. Proof and table:
[records/P371.md](records/P371.md), `code/p371/chirotable371.json`.

**Proposition 30.19 (P‴ ⇒ P; batch 9).** Call a packing **guaranteed** if it has weights in {0, 1} and every shared-facet link is
covered by Theorem 30.18. **Conjecture P‴:** every generic path admits a guaranteed packing of cost ≤ k². Then P‴ ⇒ P′ ⇒ P (weak
duality), and hence R1\*.

## 8. What is not claimed, and evidence

- **Not proved:** R1\*, Φ_face ≤ k², Conjecture P, P′ or P‴ for any V ≥ 11 in general; the exact values of the LPs on Z_k; the
  odd-tail values for general k, and their uniqueness as extremal types for k ≥ 4; any global discharging rule.
- **Evidence only** (computations on states found by search; not theorems):
  - parity LP ≤ k² on 175,944 configurations of adversarial walks on real paths at V = 11–17 (P364; reproduced by the batch-8
    referee), and on 3,464 stored states (2,000 abstract flip-walk spheres, 1,464 real states);
  - clean packings of cost ≤ k² (hence parity LP ≤ k²) on 75,006 further walk configurations at V = 11–15;
  - 165 exact weight-1 parity certificates for the hardest stored V = 11 states (163 clean);
  - guaranteed packings of cost ≤ k² on 129 + 992 + 1,134 tested states.
- **Reviewers' warnings carried forward** (batch 9): when these lemmas were proved no tested state was tight (parity LP = k²); the
  integral optimum can exceed the parity LP by 1 (7 of 200 sampled V = 17 states), so P′ is strictly stronger than P pointwise; about
  39 % of three-crossing blocks have no shared facet on their cycle (all on row 1 or column k: batch-8 E1), so their excess cannot be
  passed along locally. Later searches (P372, evidence) found real tight states with U > k² at V = 13, 15, 17 (607 states); on all of
  them both the best integral certificate and the best guaranteed packing cost exactly k². So "k² is reached only at U = k²", true on
  the P364 walks, is false in general. These states are used in the thirty-first addendum.

## 9. Files

- `records/` — the records P357, P358, P360, P361, P362 (with P363), P364, P366, P368, P370, P371 as they were reviewed, and the three
  outcome registers (`register-batch6.md`, `register-batch8.md`, `register-batch9.md`). **The registers win over the records**: every
  correction applied in this README is listed there.
- `referee/` — the batch-6, batch-8 and batch-9 cold-review reports with the referees' code zips (each runs from an empty folder), and the
  write-up review of this addendum.
- `code/` — the drivers with their logs and command lines: `p360/check_cert.py` (library-free certificate checker) with
  `p360/out/cert_V9_Fstar.json` (Theorem 30.2) and `p360/realise_fail9.py` (Proposition 30.9); `p361/check_z.py` (library-free checker
  of Theorem 30.8 for k = 6–12) with `p361/out/Zprimal_N*.json`; `p364/check_partA.py` (Lemmas 30.3a–d, k ≤ 16), `p364/cert9_par.py`
  and `p364/out/cert_V9_par.json` (Theorem 30.6); `p362/tiling_tails.py`; `p366/`, `p368/`, `p370/`, `p371/` (with
  `chirotable371.json`, Theorem 30.18). Large data files are omitted; the referee zips rebuild what they need.
- `verify30.py` — reruns, in about a minute (Python 3 + numpy): Lemmas 30.3a–d and the groups of Theorem 30.4 for k ≤ 16; the 241
  certificates of Theorem 30.2 and the 241 of Theorem 30.6 with the library-free checker; Theorem 30.8 for k = 6–12; and the counts of
  the mixed-propagation table (198 patterns, 114 forced). Proposition 30.9 and the remaining computations are rerun by the batch-6, 8 and
  9 referee zips.

## 10. How this was done

The statements were found and proved in the Math Discovery sessions of 2026-12-10/11 (records P355–P371), by Claude (Opus 5.5; P358 by
Fable) with prereg entries before every computation. Each was checked by an independent cold review in a fresh session (Fable, run by Laughing
Bear): batch 6 (P355–P360), batch 8 (P361–P365), batch 9 (P366–P371). The reviewers wrote their own code; their corrections are applied
here and listed in `referee/`. Reviewer contributions used here: the corrected uniqueness argument in Lemma G, the corrected end-block
condition in Theorem 30.8, the corrected parity in L5, the stronger form of the gap-2 rule, the realisability of all 23,808 face
chirotopes, and the guaranteed relation through every three-crossing block. Not peer-reviewed. Responsibility for errors is ours.
