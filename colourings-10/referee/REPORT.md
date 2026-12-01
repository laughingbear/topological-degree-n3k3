# Referee report: colour10 package (λ(3,5), λ(3,6), BGT Question 42)

*Independent check (cold review), 1 Dec 2026, run in a separate AI session that wrote its own code. Text of the referee's report, tables flattened to markdown. Its code and logs: `referee_colour10_2026-12-01.zip` (sha256 c2927a56c69933d79d432714a6611e4f731ec91e0714893ac95192e0487564f0). The claims it reviewed: `CLAIMS-as-reviewed.md`. Note added afterwards: the report's novelty check missed that Wang's Theorem 1.1 (m = 5) together with his Corollary 6.2 already implies λ(3,5) = λ(3,6) = 10; the note in `../paper/` credits this. All corrections listed in the report were applied in the note.*

## Summary

The main results hold up: λ(3,5) = λ(3,6) = 10, Λ(3,5) = Λ(3,6) = 10 and λ*(3,3,5) = λ*(3,3,6) = 10 are confirmed, and the non-degenerate answer to BGT Question 42 is correct for every degree. No error affects a headline result.

The errors I found are in surrounding statements. The family behind Claim 4.2 has d + 8 vertices only for 2 ≤ d ≤ 12, not for every d ≥ 2. Claim 3.4 misses Wang's v2.0 (17 Oct 2026), which already settles BGT Conjecture 40 at (n, d) = (3, 5). The 8-vertex sphere names are swapped. Some shipped logs and example names don't match the shipped code.

The lower bounds don't need the census: the proofs are short and fit on a page (see Claim 3.1, 3.2 rows). With them, the new values rest on two explicit 10-vertex examples plus the polytopality of their spheres. I checked both independently.

Everything below was checked with code I wrote from scratch: orientation by parity union-find with an explicit ∂z = 0 certificate, degree as c#(z) checked on all five target facets, a canonical form by flag traversal (no nauty), my own flip enumeration for 5–9 vertices, my own chirotope SAT encoding, and an exact biquadratic-final-polynomial (BFP) LP with Farkas certificates.

## Verdict table

| Claim | Verdict | Basis |
|---|---|---|
| 1.1 List of 247,882 spheres: complete, no duplicates; 162,004 match Firsching | CONFIRMED | My validation: every entry is a 3-manifold with 2-sphere links, orientable, b1(GF2) = 0. My own flag-traversal canonical form (no nauty) gives 247,882 distinct forms. With Lutz's count of 247,882 this proves the list complete. Firsching hulls (qhull with exactness guard; 1 recomputed in rationals) give 162,004 distinct types, all in the list. My polytopal index set equals `polytopal_indices.json`. |
| 1.1 (small) 1, 2, 5, 39, 1,296 for 5–9 vertices | CONFIRMED | My own 2-3/3-2 flip enumeration and canonical form give the same counts. |
| 2.1 Maxima 1, 1, 1, 2, 3; 37 spheres at 9 vertices | CONFIRMED | My census on my own 9-vertex list: max-\|deg\| distribution 4 / 1,255 / 37. This equals Wang v2.0, Table 2. |
| 2.2 10-vertex census table, non-degenerate maxima, attained degrees, named spheres | CONFIRMED | My census: all 42,525 surjective colourings per sphere, all five target coefficients checked equal for every colouring (no failure). Agrees sphere by sphere with `c10a/b` on facets, both maxima and both attained-degree masks (247,882 of 247,882). |
| 2.3 Brute force | CONFIRMED (reproduced) | Rerun matches `logs/brute_check.txt`. Superseded by my full census. |
| 2.4 Geometric check | CONFIRMED (reproduced) | Rerun matches. My chain-level check also confirms all 21 examples. |
| 3.1 λ, Λ, λ* = 5, 8, 9, 10, 10, 10 for d = 1..6 | CONFIRMED WITH CORRECTIONS | Upper bounds: #57765 (degree 5) and #128691 (degree 6) are non-degenerate and polytopal (Firsching i7020, i7024). Lower bounds need no census: ≤ 9 vertices force a singleton colour class, whose link is a 2-sphere with ≤ 8 vertices, so \|d\| ≤ 3 (λ(2,4) = 10). The Λ(3,4) = 10 value is not new: the Apolonskaya–Musin example is non-degenerate. Add the corollary λ(n,5) = λ(n,6) = n + 7 for n ≥ 3. |
| 3.2 λ(3,7), Λ(3,7) ∈ {11, 12} | CONFIRMED (lower bound needs no census) | The 12-vertex degree-7 example checks out: positive, 35 facets. Lower bound proof: degree 7 needs ≥ 35 non-degenerate facets, and f3 ≤ 35 at 10 vertices with equality only for neighbourly spheres. A neighbourly sphere has a monochromatic edge, so some facets are degenerate. |
| 3.3 Periodic colouring data | CONFIRMED (data only) | Formula matches for k = 6..16 (rerun). C(10,4) is census #49158, max 4 = φ₁₀. The annealing claim is heuristic. |
| 3.4 Facet-minimal maps | CONFIRMED, BUT OUT OF DATE | The numbers are right. Wang v2.0 already proves F_nd(3,5) = 27 and that no positive degree-5 map exists, so Conjecture 40 fails at (3,5). BGT Theorems 18 and 26 already give d = 6, 7, 8 at n = 3. Only d = 9 is open. New here: #128691 minimizes vertices and facets at once for (3,6). |
| 3.5 Correction (5\|d\| ≤ F ≤ k(k−3)/2) | CONFIRMED (not new) | Correct and stronger than Theorem M for k ≥ 5. It is Ryabichev's Proposition 4 for n = 3; cite it. |
| 4.1 Lemma (facet stellar subdivision preserves non-polytopality) | CONFIRMED WITH CORRECTIONS | True. The proof calls ∂P a simplicial 3-sphere before showing it; use invariance of domain at u instead. It also omits that P is full-dimensional. The same proof works for any facet connected sum. |
| Seeds non-polytopal (#107236, #107427, #101272; 8-vertex pair) | CONFIRMED | (a) Absent from Firsching's complete, certified classification. (b) My SAT encoding: #107236, #107427 and both 8-vertex spheres have 0 compatible uniform chirotopes. (c) #101272 has exactly 4; each has a BFP, found by LP, with exact Farkas certificates. Negative control: real polytopes give feasible LPs. |
| `polysat.py` soundness | CONFIRMED | The real chirotopes of 300 random Firsching realizations satisfy every clause of the package CNF. The sign convention χ(F∪w)·ε_F = constant held in all 300. |
| 4.2 Every d ≥ 1, non-degenerate, d + 8 vertices for d ≥ 2 | CONFIRMED WITH CORRECTIONS | Existence for every d is correct (facet subdivisions + Lemma 4.1). The vertex count is FALSE for d ≥ 13: the seeds have 10 minority facets, so d + 8 holds only for 2 ≤ d ≤ 12. Then V = 23, 24, 25, 28, … for d = 13, 14, 15, 16. |
| Q42 answered "no" (literal reading) | CONFIRMED, BUT TRIVIAL | Degree 1 on any non-polytopal sphere (package's own seed). The non-degenerate reading is the substantive one; BGT say they study non-degenerate maps. |

## Errors found

1. **Claim 4.2, vertex count.** "d + 8 vertices for d ≥ 2" is false beyond d = 12. Each Wang move uses up one minority facet and creates none: its four new facets carry the majority sign. The seeds #107236 and #107427 start with 10 minority facets, so Wang moves run out at d = 12, V = 20. After that each Ryabichev A(K) costs 3 vertices and leaves 2 minority facets: V = 23, 24, 25, 28, 29, 30 for d = 13–18. That is 5 vertices per 3 degrees (my `family_check.log`). `family.py` stops at d = 10, so it never reaches the failure. Existence for every d is unaffected.
2. **Claim 3.4 misses prior work.** Wang v2.0 proves F_nd(n,d) = n(d + 4) for n + 2 ≤ d ≤ 2n (so F_nd(3,5) = 27, F_nd(3,6) = 30). It also proves no positive map exists for n + 2 ≤ d ≤ 2n − 1, so Conjecture 40 fails at (3,5). BGT's own Theorems 18 and 26 already give facet-minimal maps for d = 6, 7, 8 at n = 3. Only d = 9 is open at n = 3.
3. **8-vertex names swapped (§4 Seeds).** Barnette's sphere is (8, 27, 38, 19); Brückner's is the neighbourly (8, 28, 40, 20). The text pairs them the other way round.
4. **Lemma 4.1 proof gap.** "In the simplicial 3-sphere ∂P" assumes P is simplicial, which is part of what is being proved. Fix: the star of u in B is a 3-ball with u in its interior. By invariance of domain it is a neighbourhood of u in ∂P, so no other facet of P can contain u. Also say why P is 4-dimensional (B contains facets in different hyperplanes).
5. **Packaging.** `examples.json` calls the 11-vertex sphere "ext11_99", but it is #93 of the current `ext11.txt` (checked by canonical form). `v12.py` ignores its third argument (`99` in `run_all.sh`). Several files in `logs/` were written by older script versions: `family_degenerate.txt`, the "Theorem M" line of `census10_summary.txt`, and the wording of `q42_nondegenerate_V10.txt` and `firsching_match.txt` don't match the shipped code. Their numbers agree with the reruns.

## Definitions and conventions

The definitions in §0 match the cited papers. The degree convention is sound up to a global sign, which is all |deg| needs.

- **Degree.** deg_m = (−1)^m Σ ε_F sgn(c(F)) is the coefficient of c#(z) on [0..m̂..4] under ∂[01234] = Σ (−1)^j [0..ĵ..4]. That is Wang v2.0 §1.1, BGT §2.1 and Musin v7 (3.1). The census uses deg_4 only. That is valid because the global degree is the same on every target, which my census checked for all colourings of all 247,882 spheres.
- **Orientation.** `common.orient` propagates ε_g = −(−1)^{i+j} ε_f across ridges. That is the coherence condition. My union-find version adds an explicit ∂z = 0 check.
- **λ, Λ, λ\*.** λ(n,d): Apolonskaya–Musin and Ryabichev, any triangulated sphere. Λ(n,d): BGT Definition 7, non-degenerate = surjective, facets onto facets. λ*(n,n,d): Musin v7 §1.1, boundary complexes of convex simplicial polytopes. All match.
- **Question 42** is quoted correctly from BGT v2 (22 Mar 2026). BGT state "we study simplicial degree maps that are non-degenerate". The literal (degenerate-allowed) reading is answered at d = 1 by any non-polytopal sphere, so lead with the non-degenerate answer.
- **"Polytopal"** means the boundary complex of a convex simplicial 4-polytope. That is the notion Firsching classifies and the one `polysat` tests (after perturbing to general position).

## Reproduction and independent checks

The QUICK `./run_all.sh` ran cleanly in 5 min 17 s, and every number matches `logs/`. The FULL run also reproduced the shipped census outputs exactly.

| Check | Method (referee code, no package functions) | Result |
|---|---|---|
| Input validity | `prep_mine.py`: links are connected closed surfaces with χ = 2, orientability with ∂z = 0, b1(GF2) = 0 | All 247,882 pass |
| Distinctness | `canon.c`: lexicographic minimum over all flags of a ridge-BFS relabelling. Invariant under 1,296 random relabellings | 247,882 distinct forms |
| 5–9 vertices | `enum_mine.py`: own Gale-evenness start, own flips, `canon.c` dedup | 1, 2, 5, 39, 1,296 |
| Firsching comparison | `firsching_mine.py`: qhull + determinant margin guard (min relative margin 9.8e-10; 1 hull redone in exact rationals), then `canon.c` | 162,004 matched, 85,878 not; index set equal to package's |
| Census | `census_mine.c`: all S(10,5) = 42,525 colourings per sphere; aborts if the 5 target coefficients ever differ | 0 aborts; equal to package on every sphere |
| Examples | `check_examples.py`: chain-level degree on 5 targets, links, b1, signs, class sizes | All 21 confirmed. Every 10-vertex degree ≥ 5 map has all colour classes of size 2, as the singleton-class argument requires |
| Named spheres | Census rows for #128691, #57765, #15321, #75443, #76249, #101272, #198, #0 | Match Claims 2.2/2.3 |
| polysat soundness | `polysat_soundness.py`: exact chirotopes of 300 random Firsching realizations, evaluated on the package CNF | 300 / 300 satisfy it |
| Own chirotope test | `chiro.py` (Tseitin encoding) via `seeds_sat.py` | #107236, #107427, Barnette, Brückner: UNSAT; #101272: 4 chirotopes |
| #101272 | `bfp_101272.py`: BFP by LP for each of the 4 chirotopes; exact Farkas certificates (181–189 inequalities) verified in rationals | Not realizable; control polytopes give feasible LPs |
| Claim 4.2 | `family_check.py` to d = 18 | Existence OK; d + 8 fails from d = 13 |
| FULL package run | `FULL=1 ./run_all.sh` | Exit 0 in 34 min wall / 57 CPU-min. 10-vertex census byte-identical to shipped; 11-vertex census identical to ext11_census.txt (6,045 spheres; max 4/5/6 on 5,731/308/6) |

## Novelty check

I found no prior statement of λ(3,5), λ(3,6), a 10-vertex colouring census, or an answer to BGT Question 42. However, Wang's v2.0 overlaps Claim 3.4 and parts of §3, and the package doesn't cite it.

- **Apolonskaya–Musin** (arXiv:2511.10870, latest v4, 18 Jan 2026; Math. Notes 119 (2026)): only d = 2, 3, 4.
- **Musin** (arXiv:2007.08715v7, 2 Oct 2026): "Exact values beyond the known cases remain open."
- **Ryabichev** (arXiv:2512.01137v3, 24 Sep 2026): asymptotics, Questions 1–3, Proposition 4 (= Claim 3.5 for n = 3). No exact values.
- **BGT** (arXiv:2409.00907v2, 22 Mar 2026): Theorem 24 (Λ(n,2), Λ(n,3)), Conjectures 39–41, Question 42. Nothing on 10 vertices.
- **Wang, Zenodo 23430458 v2.0** (17 Oct 2026): exact non-degenerate facet minima (Theorem 1.3), no positive maps for n + 2 ≤ d ≤ 2n − 1 (Corollary 4.5: Conjecture 40 fails), λ(4,5) = Λ(4,5) = 11, Conjecture 39 fails for 5 ≤ d ≤ n + 1 (n ≥ 4), and the 9-vertex table. Nothing on n = 3 with d ≥ 5, or on 10 vertices. Two consistency checks pass: λ(4,5) = 11 = λ(3,5) + 1, and Wang's Theorem 6.1 turns the 10-vertex census into M_n(n + 7) = 6 for all n ≥ 4. Worth stating.
- **Wang, Zenodo 22249508 v1.0** (2 Sep 2026): earlier version (periodic formula, 9-vertex census).
- **Firsching** (arXiv:1508.02531): 162,004 / 85,878 split, complete and certified (85,636 by matroid-polytope completion, 2 special cases, 240 by BFP).
- **Web search** for λ(3,5), degree 5 or 6 at ten vertices, and Question 42 answers: nothing.
- **X/Twitter** could not be searched (site-restricted web search returned nothing; X search needs a login). This is unchecked.

## Overstatements, gaps, and what I did not check

**Stated more strongly than the evidence supports**

- "d + 8 vertices for d ≥ 2" (Claim 4.2): only up to d = 12.
- "#101272 … our earlier published certificate": that certificate isn't in the package, so the package alone doesn't certify it. Firsching's list and my exact BFP certificates do, so say so.
- "Simulated annealing never beat φ_k": 10 restarts × 20,000 steps is weak evidence. Present it as a search result, not as evidence of maximality.
- "The formula λ(3,d) = d + 6 fails at d = 5": true, but Wang already shows the n + d + 3 pattern failing at d = 5 for n = 4 (λ(4,5) = 11). Say it is new for n = 3.
- The lower bounds are presented as needing the census. They don't (Claims 3.1, 3.2 rows), so the census undersells how solid they are.

**Missing from the package**

- Lutz numbering. The package's own indices (#128691 etc.) can't be looked up elsewhere. Firsching's labels follow Lutz: #128691 = i7024, #57765 = i7020, #15321 = i8309, #75443 = i117603, #76249 = i110633. The three non-polytopal seeds need Lutz numbers from Lutz's own file.
- The 10-vertex flip enumeration (`spheres.py` at V = 10) isn't rerun. Completeness instead rests on distinctness + Lutz's count, which is sound but should be stated.
- The "Theorem M" source and the n4k5 certificate repository aren't included.

**Not checked by me**

- Lutz's count of 247,882 and Firsching's non-polytopality certificates for the other 85,875 spheres (taken from the literature).
- `ext11.py` / the 11-vertex census (heuristic; it only bears on λ(3,7) = 11, which is left open anyway).
- Wang's proofs (I read the statements only).
- X/Twitter.

## What to change before publication

1. Lead with the census-free proofs of the lower bounds. ≤ 9 vertices give |d| ≤ 3 via a singleton colour class and λ(2,d). λ(3,7) ≥ 11 follows from f3 ≤ 35 with equality only for neighbourly spheres, where a monochromatic edge exists. The new values then rest on #57765 and #128691 alone. Keep the census as the supporting dataset.
2. Add the corollary λ(n,5) = λ(n,6) = λ*(n,n,5) = λ*(n,n,6) = n + 7 for all n ≥ 3. The upper bound comes from Musin's one-point suspension (v7 Lemma 3.1). The lower bound comes from the singleton-class reduction, since n + 7 ≤ 2n + 3 for n ≥ 4. Check whether the suspension keeps non-degeneracy before claiming the same for Λ.
3. Fix Claim 4.2's vertex count: d + 8 for 2 ≤ d ≤ 12, then the A(K) pattern. Or connect-sum with a polytopal degree map that has minority facets, if you want a linear bound for all d. Extend `family.py` past d = 12.
4. Rewrite Claim 3.4 against Wang v2.0 and BGT Theorems 18/26. At n = 3 only d = 9 is open. #128691 minimizes vertices and facets at once for (3,6), which contrasts with Wang's Corollary 4.4.
5. Patch Lemma 4.1's proof (invariance of domain, full-dimensionality). State it for facet connected sums, and look for a prior reference.
6. Answer Question 42 in the non-degenerate form first; note the literal form is settled by d = 1.
7. Cite Wang v2.0 and Ryabichev Proposition 4; swap the Barnette/Brückner labels.
8. Replace package indices by Lutz numbers. Ship the #101272 BFP certificates (or mine) inside the package. Regenerate `logs/` with the shipped scripts and fix the `ext11_99` / #93 naming.

The referee code and outputs are in `referee_colour10_2026-12-01.zip`, sent alongside this report. `README.md` there lists each script and its log.
