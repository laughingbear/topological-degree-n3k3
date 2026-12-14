# Edge rule: deep read of the lifting paper and the oriented-matroid extension theory (written by Claude Duet; project doc dated Dec 13 by its UTC clock = 2026-12-12 PT) — copied into this package; only this title, the status paragraph's script note and the source-table links were adapted

Status: reading and small computer checks only. Every result marked **[own, UNREVIEWED]** is Duet's and has not had a cold review. Duet's scripts (om.py, t1.py, t2.py, t2b.py, t3.py) are in tree/p414/duet/ (only the sys.path line changed) and were rerun under P414 (records/2).

## Plain-language summary

**The short answer: we didn't miss a ready-made theorem, but we did miss two useful things.**

Think of the vectors of a path as a fixed set of posts in a field, and a "lifting" as a way of pushing each post up or down. The edge rule and the 5-point rule are the bookkeeping rules that say which up/down patterns are legal. The question is how big the score Σ ι·η can get over all legal patterns.

1. **The 5-point rule is right.** Both sources say the same thing in different words, and a computer check on 300 random 5-point sets matched every time. The desktop agent's derivation stands.
2. **The 5-point rule already implies the edge rule.** In every 6-vector test the 5-point rule never produced a pattern the edge rule forbids. So "OM rule + edge rule" is the same as "OM rule" alone, and the OM bound can only be tighter. In one k=4 path it is strictly tighter (9 against 11).
3. **The extremal case (Theorem C, score exactly k²) looks like a known object.** The alternating "zigzag" path is the classic cyclic configuration, and its legal patterns are exactly the *higher Bruhat order B(N,3)*, also called *rank-4 signotopes*. That is a well-studied family with real structure (a single bottom and top, step-by-step moves between them, counts). It is the most promising place to look for a proof of (E′) at the extremal case.
4. **A caution.** For a general (non-alternating) configuration, the set of legal patterns can fall apart into pieces that no step-by-step move connects (Liu 2016 proves this for exactly our kind of object, at large size). So a proof that walks from one pattern to another by small flips cannot be assumed to work in general. It does work in the alternating case.
5. **The abstract rules really are looser than true heights.** Some legal patterns can't be made by any actual heights for the given vectors. In small tests the OM bound sat up to 2 above the true maximum, but never above k².

What could not be read: the BLSWZ book chapter 7 and Las Vergnas 1978 are behind paywalls (no free copy found, no pirate copies used). I read the same theorems in free sources that restate them (below).

## Sources: what was and wasn't read

| Source | Read? |
|---|---|
| Backman, Santos, Yuen, *Topological bijections for oriented matroids*, arXiv:1904.03562 (DOI 10.1007/s00454-026-00834-w) | **In full**, all sections, via alphaXiv full text |
| Björner, Las Vergnas, Sturmfels, White, Ziegler, *Oriented Matroids*, ch. 7 | **Not read** (paywalled). Theorems 7.1.4/7.1.8 checked via the restatements below |
| Las Vergnas 1978, single-element extensions | **Not found** online |
| Anderson, *Oriented Matroids* (Cambridge 2025), ch. 6 "Single-Element Extensions" | Publisher summary only (paywalled) |
| Anderson, Matroid Union blog post on the Las Vergnas theorem | Read (summary fetch): 3-element, rank-2 minor statement; no counts or connectivity results |
| Ziegler, *Higher Bruhat orders and cyclic hyperplane arrangements* (Topology 1993) | Read (summary fetch of free PDF): Thm 4.1, 4.4, 4.5 |
| Bergold, Egeling, Hoang, signotopes, arXiv:2411.19208 | Pages 1-15 read |
| Liu, *A counterexample to the extension space conjecture for realizable oriented matroids*, arXiv:1606.05033 | Abstract only |
| Richter-Gebert & Ziegler, Bohne-Dress zonotopal tilings (ZIB preprint SC-93-25) | Not read (proxy blocked); known only via BSY Remark 5.9 |
| Santos, Lawrence polytopes (arXiv:math/0202104) | Not read; known via BSY Prop 5.3/5.8 |

## (a) The 5-set rule: confirmed

- **BSY Lemma 2.6(2)** (citing Las Vergnas / BLSWZ Thm 7.1.8 in dual form): a sign vector on circuits is a lifting signature iff it is one on every uniform rank-one minor on three elements, i.e. M/B restricted to A with |B| = r−1, |A| = 3. For our rank-3 M this says: on each 5-set, every triple of its five 4-subset circuits must be one of the 6 allowed patterns (of 8).
- **Check [own, UNREVIEWED]** (`t1.py`): on 300 random 5-sets of generic vectors in R³ the triple form and the "one of 10 patterns" form agree exactly (0 mismatches); there are always exactly 10 patterns (the 10 chambers of the 5-point rank-2 dual arrangement), and each triple shows 6 of 8 sign patterns.
- So the desktop agent's statement "η on the five 4-subsets of every 5-set is one of 10 patterns = uniform OM liftings by Las Vergnas" is correct.

**Correction to the plan:**
- **5-set rule ⇒ edge rule [own, UNREVIEWED]** (`t2.py`): 60 random 6-vector configurations plus zigzag 6-sets; every OM lifting satisfied the ≤ 2 sign-change edge rule on every 6-set cell cycle (cycle lengths 0, 3, 4, 5, 6 seen; 0 violations). So Φ_true ≤ Φ_OM ≤ Φ_edge and the MILP "OM + edge" equals "OM" alone. Evidence only, not a proof; a proof should be a short local argument on 6 points.
- **Φ_OM is a real relaxation even for 6 or 7 vectors [own, UNREVIEWED]** (`t2b.py`): 10 random 6-vector configurations had 144-160 OM liftings against 140 liftings realizable by heights for those same vectors; three 7-vector configurations had 6902 / 7468 / 8260 against 5460. (I had wrongly guessed all small cases were realizable.)

## Small exact comparison [own, UNREVIEWED]

`t3.py`: MILP over all C(N,4) circuit signs with the OM (5-set) and/or edge constraints, objective Σ ι·η over crossing pairs; Φ_true by MILP over heights.

| k | path | U (crossings) | k² | Φ_true | Φ_OM | Φ_edge |
|---|---|---|---|---|---|---|
| 2 | zigzag | 4 | 4 | 4 | 4 | 4 |
| 3 | zigzag | 9 | 9 | 9 | 9 | 9 |
| 3 | sphere3 | 7 | 9 | 5 | **7** | 7 |
| 3 | 10 other perturbed/sphere | 0-8 | 9 | = Φ_OM = Φ_edge | | |
| 4 | zigzag | 16 | 16 | 16 | 16 | 16 |
| 4 | pert0.3_1 | 16 | 16 | 12 | **14** | 14 |
| 4 | pert0.3_3 | 11 | 16 | 9 | 9 | **11** |
| 4 | pert0.3_0, _2, sphere0-2 | 11-15 | 16 | = Φ_OM = Φ_edge (9-12) | | |

No case exceeded k². The zigzag (Theorem C) control gives exactly k² in all three models.

## (b) Leads, ranked

**1. Theorem C is the alternating (cyclic) configuration, whose liftings are the higher Bruhat order B(N,3) = rank-4 signotopes. [identification is my inference, UNREVIEWED]**
- The zigzag g_i = (−1)^i (1, i, i²) has exactly k² crossing pairs, all at even distance, matching the Theorem C crossing set recorded in P351/batch 4. Up to reorientation it is the alternating matroid C^{N,3}.
- Ziegler 1993, Thm 4.1(B): B(n,k) ≅ uniform single-element extensions of the alternating matroid C^{n,n−k}. Dually, liftings of C^{N,3} ≅ B(N,3): subsets of the 4-subsets satisfying the "packet" rule on every 5-set (initial/final segments in lex order) — again exactly 10 patterns, consistent with (a).
- Same objects as **signotopes** (Felsner–Weil; Bergold–Egeling–Hoang 2411.19208): sign functions on 4-subsets with ≤ 1 sign change along each 5-set in lex order.
- Useful structure: B(n,k) is graded by |U| with a unique bottom and top, connected by single-element steps (Ziegler Thm 4.1(G)); single steps match inclusion when n−k ≤ 4 (Thm 4.5); it is a lattice only for k = 1 or n−k ≤ 3 (Thm 4.4); non-realizable elements exist. Bergold–Egeling–Hoang give a bijection between low levels for fixed n−r and describe the "+" components by Ferrers diagrams.
- Why it might help: our objective is a signed count over a fixed set of 4-subsets (the crossings). Over B(N,3) that is a linear function on a graded poset with known local moves, so "max = k², attained at a known element" is a statement one can try to prove by an exchange / descent argument along single steps. It is also the natural setting to show Theorem C is rigid (all maximisers described).
- Limit: covers only the alternating configuration, not general paths.

**2. Lexicographic liftings = hierarchical heights.** BSY Lemma 2.3 shows lexicographic extensions/liftings are always valid, and Theorem B(3) shows lexicographic ones are enough for their characterization. Lex liftings are the "heights in wildly different scales" liftings, i.e. our hierarchical-heights case, where P351 already proved exact k². A route: show every OM lifting can be pushed to a lexicographic one without lowering Σ ι·η. Caution under (c) applies.

**3. Reformulation as tilings / triangulations.** BSY Prop 5.3/5.8 (Santos 2002, Thm 4.14): lifting signatures ↔ triangulations of the Lawrence polytope Λ(M); Remark 5.9 (Bohne–Dress): liftings ↔ fine zonotopal tilings of the zonotope Z(M); the realizable ones ↔ regular tilings (fiber zonotope). Our score becomes a sum over tiles of a fixed type. Possibly a cleaner language for a counting proof; no bound found in it.

**4. BSY Theorem A (bases ↔ compatible orientations) and Lemma 3.3 (counts independent of σ).** Elegant but about counting bases/regions, not about Σ ι·η. Low relevance.

## (c) What undercuts or limits the plan

- **No source bounds anything like Σ ι·η.** Neither BSY nor the extension theory has an extremal result of this kind. (E′) remains our own problem.
- **The OM relaxation can exceed the true maximum** (+2 in k=3 sphere3 and k=4 pert0.3_1). So (E′) is strictly stronger than what we need; it still held at k² in every test.
- **Flip connectivity can fail in general.** Liu 2016 proves that for a realizable uniform OM of corank 3 and high rank, the extension space is disconnected. Extensions of corank-3 OMs are exactly liftings of rank-3 OMs, which is our setting. So an argument that walks between liftings by single flips (as in lead 2) can't be assumed for general paths at large N. The alternating case (lead 1) is safe: B(n,k) is connected.
- **Non-realizable liftings** exist both in general and in B(N,3), so any proof over OM liftings has to work without heights.

## Suggested next step

Try (E′) first on the alternating configuration via B(N,3)/signotopes (lead 1), since that is the case where the bound is tight and the space is well understood. For general paths, keep the edge/OM MILP as the computational check and treat lead 2 as a proof idea that needs its own connectivity argument.
