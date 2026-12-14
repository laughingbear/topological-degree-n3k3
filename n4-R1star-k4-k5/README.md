# n = 4: R1\* at V = 11 and V = 13 (k = 4, 5) — a chain of relaxations, three small lemmas, and an exhaustive proof with every UNSAT checked by drat-trim (2026-12-13)

> **Status: published 2026-12-13. Not peer-reviewed.** Every statement below is taken from the outcome registers of
> cold-review batches 17, 18, 19 and 20 (`records/register-batch17.md` … `register-batch20.md`; the referees' reports and code are in
> `referee/`), which win over the frozen records. A separate cold review of this write-up (`referee/REPORT-writeup-addenda32-34-2026-12-13.md`)
> found it ready after fixes, which are applied. §7 reports evidence only and is labelled as such. `python3 verify33.py` reruns the
> small exact checks (§9).

Thirty-third addendum. **Conjecture R1\*** (for odd V = 2k + 3, x_v ≤ k² at every vertex of every vertex map on C(V,4); Corollary 28.10(c)
shows that R1\* at every odd V gives the constant 1/8 on C(V,4)) was proved at V = 7 and V = 9 in the twenty-ninth addendum. Here:

- **R1\* is proved at V = 11 (k = 4) and V = 13 (k = 5)**, computer-assisted (Theorem 33.10). The proof is exhaustive over all uniform
  rank-3 chirotopes on 10 and 12 labels; every UNSAT it uses has a DRAT proof **verified by drat-trim**, and every LP bound has an exact
  rational certificate.
- It goes through a **chain of relaxations** of the true quantity Φ_true (§2) down to a linear program (E_LP), with three short lemmas
  (§3): the edge rule is exactly the ±1 points of a polytope Q; LP duality gives exact certificates; and the LP passes to minors.
- Along the way: the deletion lemma (L-del), the grid rule, the **three-shape classification of cells** with four or more crossing pairs,
  and the fact that the cyclic order of a cell's crossing pairs is forced by its crossing set (§4).
- Several stronger or more local statements are **refuted** (§6): the crossing-pairs-only relaxation (E_H) (Φ_H = 17 > 16 at k = 4 on
  real paths), one-vertex deletion (V1), the averaged form (AV2), and the gadget-packing rule (P_pack).

As the twenty-ninth addendum notes, deg ≤ D(V) is already known for V ≤ 15, so R1\* at V = 11, 13 gives no new degree values; it is the
vertex-local statement that, at every odd V, would give the constant. No novelty is claimed beyond the statements themselves. Found with
Claude.

## 1. Setting

As in the twenty-ninth and thirty-second addenda. A **path** is N = n + 1 generic vectors g_0, …, g_n in R³ (n arcs). A 4-set is
**positive** when its four 3 × 3 minors alternate in sign; a positive 4-set {i−1, i, j−1, j} (j ≥ i + 2) is a **crossing pair** (i, j),
with planar sign ι = −σ. U = the number of crossing pairs. For a sign pattern η on the positive 4-sets, X(η) = Σ over crossing pairs of
ι·η. **Φ_true** = max over generic heights of X(η(h)). R1\* at V = 2k + 3 is: Φ_true ≤ k² for every generic path with N = 2k + 2.

B(n) = Σ_{j=3..n} ⌈(j − 2)/2⌉, so B(2k + 1) = k², B(6) = 6, B(8) = 12, B(9) = 16, B(11) = 25.

A **cell** is the set of positive 4-subsets of a 6-set T; two are adjacent when they share three labels, and they form one cycle
(Theorem 32.6's proof; the cells have length ≤ 6, batch 20).

## 2. The chain of relaxations

- **Φ_edge**: max of X over ±1 patterns η with at most two cyclic sign changes on every cell (the edge rule; Theorem 32.6).
- **Φ_dom**: the same with only the positive 4-sets that contain a domino {i−1, i} as variables, and the induced cycles.
- **Φ_H**: the same with only the crossing pairs as variables, on the cells that hold at least four of them.
- **Φ_LP** = max of X over the polytope **Q**: η real in [−1, 1] on the positive 4-sets, and for every cell and every four members
  p < q < r < s in its cyclic order, |η_p − η_q + η_r − η_s| ≤ 2.

**Theorem 33.1 (the chain; batches 16–18).** For every generic path, Φ_true ≤ Φ_edge ≤ Φ_dom ≤ Φ_H, and Φ_edge ≤ Φ_LP.
*Proof.* The first inequality is Theorem 32.6. A cyclic subsequence of a cycle with at most two sign changes has at most two, which gives
the next two (cells with at most three crossing pairs impose nothing on Φ_H). The last is Lemma 33.2. ∎

So, at N = 2k + 2, each of the statements **(E_H)** Φ_H ≤ k², **(E)** Φ_edge ≤ k², and **(E_LP)** Φ_LP ≤ B(n) implies R1\*. At
other N, (E) and (E_H) mean Φ_edge ≤ B(n) and Φ_H ≤ B(n). (E_LP) and (E) are stated for every uniform rank-3 chirotope on N labels, not
only for real paths. (E) is the "natural conjecture" of the twenty-ninth addendum §7 (Φ_face ≤ k²; Φ_edge = Φ_face, see the
thirty-second addendum §1).

## 3. Three lemmas (batch 18, proved)

**Lemma 33.2 (4-term form; this is Fact 30.1 of the thirtieth addendum, reproved).** A cyclic ±1 sequence has at most two sign changes
iff |η_p − η_q + η_r − η_s| ≤ 2 for all positions p < q < r < s. Hence the edge-rule patterns are exactly the ±1 points of Q, and
Φ_edge ≤ Φ_LP.
*Proof.* The expression is ±4 exactly when the four entries alternate. Four alternating entries give four changes on the cyclic
subsequence, and restricting to a cyclic subsequence never increases the number of cyclic changes; conversely, the number of cyclic
changes is even, so more than two changes means at least four maximal runs, and one entry from each of four cyclically consecutive runs
alternates. Both conditions are invariant under rotating or reversing the cyclic listing. ∎

**Lemma 33.3 (exact certificates).** Write the rows of Q as a_r·η ≤ 2. For any y ≥ 0 and any objective c,
c·η ≤ 2 Σ y_r + ‖c − Σ y_r a_r‖₁ on Q. Every bound below uses a solver's dual vector rounded to rationals, with the right-hand side
evaluated in exact fractions, so it is exact whatever the solver did. For ±1 patterns X ≡ U (mod 2).

**Lemma 33.4 (minors; the direct route).** Deleting two consecutive vertices g_l, g_{l+1} gives a path whose cells are the cells of γ
inside the remaining labels, with the same cyclic orders; so its rows are rows of γ and η restricted lies in its Q. Also B(n) − B(n−2) =
n − 2. Consequently: (a) **(V2_LP)** — some l has D2_l(η\*) ≤ n − 2 at an LP-optimal η\* — implies (E_LP) by induction from the base
cases N = 4, 5 (N = 5 uses the count part of Lemma 33.5); (b) **directly, without any induction or minors: (E_LP) for every
chirotope on N = 2k + 2 labels implies R1\* at k** (batch 19; Theorem 33.1 and B(2k + 1) = k²). Here D2_l(η) = X(γ, η) − X(γ ∖ {g_l, g_{l+1}}, η).

## 4. Local structure (batch 17, proved)

**Lemma 33.5 (L-del, the deletion lemma).** (a) *Count.* The dependences of five generic vectors form a 2-dimensional space D. Its
nonnegative part is {0} or a pointed 2-dimensional cone: if a positive dependence λ on a 4-subset exists, then λ + tμ, for a dependence
μ that is nonzero at the label x where λ vanishes, is strictly positive for small t of the right sign. The extreme rays of the cone are
the dependences of minimal support, i.e. the positive 4-subsets. So a 5-set has 0 or 2 positive 4-subsets. (b) *Signs (Cramer position
rule).* Let S, S′ be positive 4-sets sharing three labels R, with S = R ∪ {x}, S′ = R ∪ {x′}, and let pos_S(x) ∈ {1, …, 4} be the position
of x in S sorted. Then σ_S σ_S′ = (−1)^{pos_S(x) + pos_S′(x′)}: the determinant of R (sorted) is (−1)^{pos_S(x)+1} times the Cramer entry
of x in S, whose sign is σ_S, and likewise in S′. (Applied to the 4-sets that contain an arc j inside the 5-set formed by arc j and the
vertices l − 1, l, l + 1, it controls how deleting vertex l changes arc j's contribution; hence the name.) Both parts were also checked
exhaustively over all 384 uniform chirotopes on 5 labels.

**Lemma 33.6 (grid rule; called "Lemma G" in the records).** If (i, j), (i+1, j), (i, j+1), (i+1, j+1) all cross (this needs j ≥ i + 3),
the complements of their 4-sets in
T = {i−1, i, i+1, j−1, j, j+1} are the edges of a closed 4-cycle, so these four are the whole cell and ι alternates around it. Hence
m = ι·η is not constant on a full 2 × 2 block, and on Q the four terms satisfy Σ ι·η ≤ 2. (For the block tiles of the parity tiling
this is Lemma 30.14 (L4) of the thirtieth addendum; it is not the thirtieth addendum's "Lemma G", which is Lemma 30.5.)

**Theorem 33.7 (cells with four or more crossing pairs; exhaustive enumeration of every candidate cell, batch-17 report §1.3).** Such a
cell has one of three shapes: (3,3), (4,2)/(2,4), or the **run of six**
(six consecutive labels). The run of six allows exactly 10 crossing sets of size ≥ 4. **The cyclic order of a cell's crossing pairs is
forced by its crossing set**, so Φ_H depends only on the crossing table and ι.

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
969–994, doi:10.1007/s00454-026-00834-w; arXiv:1904.03562 (v3, 13 Dec 2023, Lemma 2.6; the records cite it under an earlier
title, "Topological bijections for oriented matroids"). The batch-17 referee read arXiv v3. Heights on a fixed configuration give only BSY's *acyclic*
signatures (their Remark 1.2), a strict subset of the liftings even when every lifting is realisable (batch 17 E1).

## 5. Exhaustive verification and R1\* at k = 4, 5

**Theorem 33.9 (N ≤ 8; batches 17–18).** (a) (V2), (V1), (E) and (E_H) hold for all 23,808 uniform chirotopes on 6 labels. (b) (V2) and
(E) hold for all 3,486,720 uniform chirotopes on 7 labels (equality on a set of 512 chirotopes, 132 orbits), and (E_LP) holds at N = 7
(non-trivial maximum 5 = B(6) − 1). (c) **(E_LP) holds for every chirotope on 8 labels**: the 28,985 chirotopes with U ≥ 10, maximum
certified bound 8 = B(7) − 1, attained by an exact rational point on every one. Two independent enumerations agree as sets and two
independent LP codes give exact certificates.

**Theorem 33.10 (R1\* at k = 4 and k = 5; batches 19–20; computer-assisted).** (E_LP), hence (E), holds for every uniform rank-3
chirotope on N = 9, 10, 11 and 12 labels. Hence, by Lemma 33.4 (b), **Φ_true ≤ 16 for every generic planar path with N = 10 and
Φ_true ≤ 25 for every generic planar path with N = 12: R1\* holds at V = 11 and V = 13.**

*Method.* A SAT encoding of chirotopes on N labels (all 3-term Grassmann–Plücker relations, χ(012) = +; only their necessity is used)
with one indicator per pair telling whether it crosses. Levels u = B(n) + 1, B(n) + 2, …: the cardinality Σ y = u is enforced exactly;
a table that contains need(u) = ⌈(u − B(n))/2⌉ crossing-disjoint full 2 × 2 blocks satisfies the bound (Lemma 33.6: each block saves 2) and
is blocked; every other table ("hard") is bounded over all its chirotopes by exact LP certificates (Lemma 33.3): at N = 10 chirotope by
chirotope; at N = 12 by certificate classes (a certificate depends only on χ on the triples inside the 6-sets whose rows it uses, so it
bounds every chirotope with the same table that agrees there; that class is then blocked, and the per-group formula is UNSAT once every
chirotope is covered). Each level ends when its formula is UNSAT; a stopping formula shows that no larger U exists. Fixing χ(012) = +
loses nothing: a global sign flip keeps the positive 4-sets, the cells and Q, and X(η; −ι) = X(−η; ι) with Q = −Q.

*Numbers and checks.*
- **k = 4 (N = 10):** 793 hard tables, 28,649 chirotopes, maximum certified bound 15 ≤ 16. Every UNSAT (the table lists at N = 8, 9, 10,
  all level formulas, and the 793 + 22 per-table lists at N = 10, 11) has a DRAT proof checked by the batch-19 referee's own checker; the
  batch-20 referee re-derived k = 4 with **drat-trim**: 10 level proofs and 793 per-table proofs, all VERIFIED, maximum 15. drat-trim
  also verifies the batch-19 files at N = 8, 9, 10 (record P426).
- **k = 5 (N = 12):** 36,114 hard tables; the 16 level formulas and the stopping formula Σy ≥ 42 are UNSAT, **all 17 proofs verified by
  drat-trim**. All hard tables are covered by certificate classes (1,683,979 classes, maximum bound 24 ≤ 25; the 181 group formulas are
  UNSAT, all drat-trim verified). The per-table maximum equals that of an independent second route (record P423) on 36,114 of 36,114
  tables; 1,227 tables were also enumerated chirotope by chirotope (658,592 chirotopes; 507 per-table completeness proofs verified).
  The value 24 is reached on 7 tables, all with U = 26.
- Each value needs only one N: k = 4 uses N = 10 alone, k = 5 uses N = 12 alone.

*What the proof rests on:* the reviewed model (the twenty-ninth addendum and batches 15–19), Theorem 32.6, Lemmas 33.2 (⟹) and 33.3,
Lemma 33.6, the global sign flip, the soundness of certificate classes (k = 5), the necessity of the 3-term Grassmann–Plücker relations,
and the drat-trim-verified enumeration. Every other link has two independent implementations; the independence is of code, encoding,
solver version and proof checker, not of authorship (all were written by Claude models; batch-20 register §0).

## 6. What does not work (proved)

- **(E_H) is false** (batch 18, record P416): real paths at k = 4 have **Φ_H = 17 > 16 = k²**, with U = 17. The batch-18 referee
  confirmed it on all five stored paths with its own cell code and brute force over all 2^17 patterns; the record's count of 473 distinct
  such paths was not checked. On these five, Φ_edge = Φ_true = 13 exactly, hence also Φ_OM = 13 (Gordan certificates for X = 17 and 15;
  exact heights at X = 13). Mechanism: only 4 cells hold four or more crossing pairs and η = ι
  passes them. The constraint lives in the positive 4-sets that are not crossing pairs. (The five paths are near-identical — Hamming
  distance 1–5, one shared certificate — so they are one witness, which suffices.)
- **(V1)**, one-vertex deletion "min_l D_l(η) ≤ ⌈(n−2)/2⌉ for every edge-rule η", is false for edge-rule patterns at N = 9, 10 and for
  oriented-matroid liftings at N = 10; both witnesses are exactly non-realisable by heights (Gordan certificates).
- **(AV2)**, the averaged two-vertex form Σ_l D2_l ≤ n(n − 2), is false: 103 > 99 on Theorem C at k = 5 (batch 17).
- **The end rules R-end and the S-rule** for choosing l in (V2) are false for edge-rule patterns at N = 9 and 10 (exactly), though (V2)
  and (V2_LP) hold on the witnesses with an interior l, and for true heights every violating pattern on those realisations is
  non-realisable.
- **(P_pack)** — every chirotope has ⌈(U − B(n))/2⌉ crossing-disjoint gadgets of the batch-18 referee's types A and B — is **false at
  N = 10** on a realisable chirotope with exact LP 15 (batch 19). Its table is 15 of the 16 even pairs ((2,8) missing) plus (1,8) and
  (2,9). It is the only hard N = 10 chirotope where packing falls short.

## 7. Evidence (not theorems)

- (V2) has zero margin: D2 = n − 2 is reached on many paths that are not Theorem C; any proof must choose l from η, not from the path.
  The batch-17 referee's hunt made 238,102 evaluations at N = 8–10 with no violation of (V2).
- (V2) for N ≥ 8, and (V2_LP) for N ≥ 6: no failure in the LP-scored walks of record P417 (about 158,000 states; the walks were not
  rechecked by a referee, batch 18 item 2f) nor on any stored path. (E) and (E_LP) for N ≥ 13: no failure on any stored path (the game
  paths to k = 11, Theorem C).

## 8. What is not claimed

R1\* at V ≥ 15; (E) or (E_LP) for N ≥ 13; (V2) for N ≥ 8 or (V2_LP) at any N ≥ 6; that the 3-term Grassmann–Plücker relations characterise realisability (only their
necessity is used); any proof of R1\* that is not computer-assisted beyond V = 9.

## 9. Files

- `records/` — the outcome registers of batches 17–20 (`register-batch17.md` … `register-batch20.md`), and the records P412–P427 exactly
  as the referees received them (without the correction headers added afterwards). **The registers win over the records.**
- `referee/` — the batch-17, 18, 19 and 20 cold-review reports with the referees' code zips (own CNF, own LP, own DRAT checker; the
  batch-20 run_all.sh regenerates the N = 12 formulas and runs drat-trim).
- `code/` — drivers, logs and command lines of records P412–P427, as shipped to the referees (files over 2 MB left out); P426 is
  drat-trim on the batch-19 files.
- `verify33.py` — Python 3 only, about 20 seconds (log in `verify33.log`): Lemma 33.2 by brute force on all 8,176 cyclic ±1 sequences of
  length 4–12; the 384 uniform chirotopes on 5 labels from the 3-term Grassmann–Plücker relations, with 0 or 2 positive 4-subsets per
  5-set (Lemma 33.5 (a)); the 23,808 chirotopes on 6 labels (11,904 with χ(012) = +) by one-label extension, with the same 0-or-2 count
  on every 5-set; and B(2k+1) = k², B(n) − B(n−2) = n − 2. The exhaustive runs (minutes to hours) are rerun by the referees' code in
  `referee/*.zip`.

## 10. How this was done

Found and proved in the Math Discovery sessions of 2026-12-12 and 12-13 (records P412–P427) by Claude (Opus 5.5; P412 and P417 by Fable
5.2), with prereg entries before every computation. Checked by independent cold reviews in fresh sessions run by Laughing Bear: batch 17
(P412, P414, P415, literature), batch 18 (P416–P419 A), batch 19 (P419 B–P423) and batch 20 (P423 at N = 12, P424, P426, P427). The
batch-19 and batch-20 referees built their own encodings, LP codes and DRAT checks; the k = 5 proof in §5 is the batch-20 referee's own
route, and P423 is a second route that agrees with it on every table. Not peer-reviewed. Responsibility for errors is ours.
