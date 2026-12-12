# Referee report — batch 6 (P355–P360), 2026-12-10

Package: `batch6-review-2026-12-10-package.zip`, SHA256 `5b7fb24405f88e20b9152531c67184d784340d48ce567cae5170979155f64c55` (verified).
Read in the README order: CLAIMS.md, records 5, 6, 4, 2, 3, 1. I used no other context. Every item marked OWN in the brief was done with my own code (`reflib.py` and the scripts in `referee-batch6-2026-12-10.zip`; standard library + numpy + scipy only, no project library). The authors' scripts were run only as oracles, from a copy of the package; their outputs are in `logs/oracle/`.

**Result in one paragraph.** The central V = 9 result holds. Every certificate file checks out exactly under my own checker. The coverage is exactly 241 = 241. The Fact and weak duality are correct. So R1\* at V = 9 now has a second, short proof by weight‑1 window/end‑block certificates. It depends on the batch‑5 dictionary and on the 47‑sphere enumeration (which matches the literature count 1/2/5/39). Claims 1b and 5b are confirmed in full with my own constructions. I found **one false statement in the hand results** (record 4 §5.1: the odd tails do **not** have every cell at its nominal value). I also found **one overclaim** (record 4 §0/§5.2: the explicit parabola realisation gives Φ_LP = k² only up to N = 10; at N = 12 and 14 it gives less, proved exactly). Arguments in §5.3 and §5.4 are incomplete as written (fixes below). Smaller issues: a wrong weight count in record 6, an imprecise "N − 3 forms" statement in record 3, and one README reproduction that cannot run.

---

## 1. Verdicts

| Claim | Verdict | Basis |
|---|---|---|
| 1a `fliplib.phi_face` = Φ_face | **CONFIRMED** | oracle rerun of `control_vs_f9_hiU.py`: 864/864, 0 mismatches; my own MILP (different formulation, 4‑term inequalities) gives the same (U, Φ) value set on the 241 complexes; own exhaustive values on the tails agree |
| 1b odd‑tail family | **CONFIRMED** (sharpened) | own Gale evenness + own Φ_face, N = 6, 8, 10, 12; U = Φ_face = k² (odd t) and U = Φ_face = k² − k + 1 (even t); k distinct complexes for odd t **and** k for even t; at N = 8 exactly the three Φ_face = 9 complexes (own exhaustive decision over all 1,030 complexes with U = 9) |
| 1c V = 11 flip walk | EVIDENCE ONLY | `summarise.py` reproduces 62,576 states and the max‑by‑U table from the stored tallies; the 3 stored Φ = 16 complexes re‑analysed by my code: U = Φ_face = 16, tails 1, 3, 7 |
| 2a `mutlib.phi_lp` = reviewed Φ_LP | **CONFIRMED** (own comparison) | the shipped control `control_phi_hiU.py` **fails** (missing `../p353/climb9b_s36*.json`); instead: own exact‑witness Φ_LP = `mutlib.phi_lp` on 1,046 V = 9 paths (U 0–9), 0 mismatches |
| 2b Φ_LP not a chirotope invariant | **CONFIRMED WITH FIXES** | 8/8 events: identical exact chirotope, different exact Φ_LP (both values proved exactly). Fix: the degeneracy is "a rank‑size set of crossing forms becomes dependent"; at 2 of 8 events the forms have rank 4 < N − 3, and the authors' all‑(N−3)‑subsets diagnostic is vacuous whenever a block quadrilateral is present (error E7) |
| 2c jump laws | EVIDENCE ONLY | `jumps2.py` reproduces every table entry from stored data (8,152 = 5,941 + 2,211); the U part of the explanation is correct |
| 2d monotone climbs | EVIDENCE ONLY, NOT CHECKED | — |
| 3a the Fact (+ converse) | **CONFIRMED** | proof checked (one elided step, E10); brute force over all 510 cyclic ±1 sequences of length ≤ 8, subsequence lengths 2, 4, 6, 8 |
| 3b certificate soundness | **CONFIRMED** | weak duality, §3 below; also tested on 2,240 random admissible colourings |
| 3c P358 V = 9 file | **CONFIRMED** | own checker: 864 certificates, 241 complexes, 0 rejections, max cost 8 |
| 3d §5.1 cell identity | **CONFIRMED WITH FIXES** | identity, total 4k² and over‑full classification proved; **"every odd tail has every cell nominal" is false** (E1) |
| 3d §5.2 realisation | **CONFIRMED WITH FIXES** | rule, count and Gale complex correct (N = 6…14); Φ_LP = k² holds for N ≤ 10 only; **fails at N = 12, 14** (E2); chord rule unstated (E3) |
| 3d §5.3 viewpoint bound | **CONFIRMED WITH FIXES** | ∂Z formula exact; the stated reason gives 8k, the antipodal argument gives 4k (E4) |
| 3d §5.4 mutations | **CONFIRMED WITH FIXES** (as an explanation, not a proof) | ΔU and ι rules proved and checked on 17,779 events; "fixed‑height sum unchanged" is false at \|ΔU\| = 1; "hence Φ moves ≤ 2" does not follow (E5) |
| 3e Φ_tri samples | EVIDENCE ONLY | not rerun |
| 4a checker + coverage | **CONFIRMED** | own checker + own coverage: 241 = 241 |
| 4b family F\* | **CONFIRMED** (V = 9 part) | own checker: weight‑1 F\* certificates for all 241; `fam9.py` rerun reproduces `fam9.log` line by line (smaller families fail); V = 11 violators of the smaller families re‑evaluated by own LP (100/100 agree) |
| 4c F\* at V = 11, 13 | EVIDENCE ONLY | spot check: the same 100 violators all have exact F\* certificates with cost ≤ 15 |
| 5a F\* certificates | **CONFIRMED WITH FIXES** | own checker: 241 + 11,601 accepted, 0 rejected; negative control reproduced; weight counts in record 6 wrong (E6) |
| 5b packing counterexample | **CONFIRMED** | own exact construction: every sub‑claim verified, §6 below |
| P355 (record 1) | NOT CHECKED | context only, scripts not shipped |

---

## 2. What is PROVED now

**(P1) R1\* at V = 9, second proof.** For every generic open path of 8 vectors in ℝ³ and every height vector, Σ ι·sign ℓ ≤ 9. The chain of steps:
1. **Dictionary (batch 5, assumed).** Φ_LP ≤ Φ_face for the Gale complex. That complex is a labelled boundary of a simplicial 4‑polytope on ≤ 8 of the labels 0..7, or there are no facets (U = 0).
2. **Enumeration (batch‑5 referee list, assumed).** Every simplicial 3‑sphere on ≤ 8 vertices is one of the 47 in `spheres_own.json`. The list has 1, 2, 5, 39 spheres on 5, 6, 7, 8 vertices, which matches the published classification (Grünbaum–Sreedharan, Barnette; Lutz's table: 1, 2, 5, 39).
3. **U ≤ 9:** Φ_face ≤ U ≤ 9, trivially.
4. **U ≥ 10:** these are exactly 241 labelled complexes (own enumeration of all 1,821,120 labellings). Each has an exact F\* certificate of cost ≤ 8, with all weights 1, using only 4‑term relations on windows and the end block {0,1,2,5,6,7}. Verified by my own checker and, independently, by the authors' two checkers.
5. **The Fact** (proved; brute‑forced for cycles of length ≤ 8, which covers every T‑cycle since T‑cycles have length ≤ 6).

This is logically the same theorem as batch 5's F9 bound. What is new is that the proof is now a short list of weight‑1 linear certificates instead of an enumeration of colourings. I also reproduced F9's sharp form with my own code: **Φ_face = 9 exactly on the three odd‑tail labellings of ∂C(8,4)** (sphere index 45 in the referee list), and nowhere else.

**(P2) Hand lemmas, valid for every k and every labelled sphere / admissible colouring:**
- the Fact and its converse;
- weak duality for certificates;
- the cell identity 4Φ = Σ σ(cell);
- the nominal total 4k²: the counts are (n−4)(n−3)/2 cells with 4 valid pairs, n − 3 with 3, 2(n − 3) with 2, n + 1 with 1 and 2 with 0, which gives n(n − 3) + n + 1 = (n − 1)² = 4k²;
- the over‑full classification: every cell has σ ≤ nominal + 1, with equality only for an interior cell with exactly three crossing pairs, all good, or an end half‑cell with both pairs good;
- hence, for every admissible colouring, Φ ≤ k² ⟺ #over‑full cells ≤ total deficit.

**(P3) Exact computations.** The odd/even‑tail values at N = 6…12 (Φ_face = U, witnessed by an exactly verified admissible colouring; Φ_face ≤ U is trivial). The packing counterexample, all exact. The off‑mutation events of P357, exact.

**Not proved:** R1\* for any V ≥ 11; Conjectures F\* and T; that the odd tails are the only extremal types for k ≥ 4; that every odd‑tail type has a real realisation with Φ_LP = k² for k ≥ 5 (see E2).

---

## 3. Errors, with locations

- **E1 (record 4 §5.1; CLAIMS 3d) — false.** *"every extremal type (all odd tails) has every cell at its nominal value."* This holds only for the standard labelling (t = 1, equivalently t = N − 1). For t = 3, 5, …, N − 3, the all‑good colouring (Φ = U = k²) has exactly four cells off nominal, with n = N − 1:
  - over‑full: the end half‑cells (0, N − t) and (N − t − 1, n);
  - deficient: the 1‑cells (0, n) and (N − t − 1, N − t).

  Example, N = 8, t = 3: (0,5) has both of (1,5), (1,6) crossing; (4,7) has both of (4,7), (5,7) crossing; (0,7) and (4,5) have no crossing pair. Checked for every odd t at N = 6, 8, 10, 12, 14 (`cells.log`). The identity and the classification are unaffected. But a discharging rule must allow end‑cell excess paid by the corner cells (0, n) and (N − t − 1, N − t). That is probably useful information for the hand step.
- **E2 (record 4 §0 and §5.2; record 2 §4 bracket "all are realised with Φ_LP = k²") — overclaim.** The explicit construction is y on a parabola, g_l = (−1)^l (y_{π(l)}, 1). It gives Φ_LP = k² for every odd t at N = 6, 8, 10, as stated. It does not do so in general. My parabola (p, p²) is an affine image of the authors' `linspace(−1, 1)` parabola, so the linear dependences and hence Φ_LP are identical. Results (`tails12.log`):
  - N = 12: t = 5 and t = 7 give **Φ_LP = 23 < 25**;
  - N = 14: t = 5 and t = 7 give **32 < 36**, and t = 9 gives **34**.

  Each value is proved: an exact Farkas certificate refutes every larger pattern, and an exact rational height vector realises the value. The N = 12, t = 7 certificate uses only four forms: (3/56)·ℓ₂₄ − (1/112)·ℓ₂,₁₁ − (1/392)·ℓ₃₅ + (1/392)·ℓ₅,₁₁ = 0 identically, with ι = +, −, −, +. So the four cannot all be good. Other convex positions do realise these types with Φ_LP = k² (random circle points, exact witnesses: N = 12 t = 5 41/280, t = 7 30/279; N = 14 t = 5 19/267). So the types are realisable with k² where tested, but no explicit general construction is proved. §0's "an explicit real realisation of every odd‑tail extremal type with Φ_LP = k²" should be restricted to V ≤ 11.
- **E3 (record 4 §5.2) — incomplete.** The stated rule ("same parity, same sense, or different parity, opposite sense") covers side–side pairs only. The chord has no rotation sense. Derived and checked: the chord (arc 2a + 1) crosses exactly the odd‑numbered arcs, which gives the a + b chord crossings that the count uses. With that addition the count a(a−1) + a + b(b−1) + b + 2ab = (a + b)² = k² is correct. I checked it line by line and against the realisation at N = 6…12: 0 disagreements over all pairs.
- **E4 (record 4 §5.3) — gap in the reason, bound correct.** Φ(p) involves both D(p) and D(−p). With the orientation sign det(G_σ) = ι·sign ℓ one gets Φ = D(p) − D(−p); "+" is a convention. Crossing counts for the arc p → p′ alone bound only the change of D(p). Adding the arc −p → −p′ gives 8k. The correct argument: both arcs lie on one great circle. A great circle meets each great 2‑sphere in one antipodal pair, and a spherical triangle contains at most one point of an antipodal pair. So the two arcs together cross each of the 4k boundary triangles at most once, giving |ΔΦ| ≤ 4k. General position needed: the lifted vectors are generic, and the great circle through p, p′ avoids the edges of ∂Z and does not lie in a triangle's great 2‑sphere. The formula ∂Z = Σ_i [i−1, i, n] − Σ_j [0, j−1, j] (4k triangles) is verified exactly for N = 6…12. Numerical tests (random and hill‑climbed lifts) found spreads of at most 5 against bounds of 12 and 16: no violation, weak test.
- **E5 (record 4 §5.4) — partly wrong, conclusion unproved.**
  - What holds: only a positively dependent triple changes crossing 4‑sets, and for H‑sets the triple is (m, m+1, c). A slide keeps ι: with n = g_{m+1} × g_c, det(g_{m+1}, g_{c−1}, g_c) = −n·g_{c−1} and det(g_{m+1}, g_c, g_{c+1}) = n·g_{c+1}. A created pair has opposite ι. ΔU ∈ {0, ±1, ±2}.
  - Checked on 17,779 move boundaries of P357's data: 1,250 slides, 1,076 creations, 186 destructions, 1,467 single changes, 0 violations.
  - What is wrong: "with fixed‑height sum unchanged" holds for slides and pairs but is **false for the 1,467 |ΔU| = 1 events**, where the sum changes by ±1 for every h, as it must.
  - What does not follow: "the max over heights then moves by at most 2". Slides keep the sum for every fixed generic h, yet change Φ_LP by ±2 in 25 of 1,250 events. Cells can vanish at the event. All observed jumps lie in [−2, 2] (creations 0/+2, destructions 0/−2, singles ±1, slides 0/±2), but the bound needs a separate argument.
- **E6 (record 6 §0) — wrong counts.** "30,560 equal 1, 173 equal ½, 24 equal ⅓" should read **30,557 equal 1, 173 equal ½, 15 equal ⅓, 9 equal ⅔**. The total 30,754 equals the relation total 15,715 + 15,039.
- **E7 (record 3 §0/§3, `offmut.py`) — imprecise statement, vacuous diagnostic.** "N − 3 crossing forms become linearly dependent": at 2 of the 8 events I located, the crossing forms have rank 4 < 5. Moreover, four forms supported in one 6‑set (a block quadrilateral) are always dependent, so a minimum over all (N−3)‑subsets can be ≈ 10⁻¹⁷ far from the event. I saw this at t₁ for several events. My refined test uses subsets of rank size that are independent away from the event. It finds a genuine new dependence at every event: σ_min falls from 10⁻³–10⁻² to 10⁻¹¹–10⁻¹⁰. The authors' "σ_min ≤ 3·10⁻¹⁰" evidence is uninformative for events with structural dependences.
- **E8 (README) — packaging.** `cd code/p357 && python3 control_phi_hiU.py` stops with an empty‑list error: `../p353/climb9b_s36*.json` is not in the package.
- **E9 (record 4 §5.1) — missing justification.** "At most two of the three 4‑sets of five consecutive points cross" is true. The reason is that the complement of a 5‑set is either a ridge (exactly 2 facets) or not a face (0 facets); for real paths it is also Gale duality of 5 vectors. That reason should be stated. The two 0‑valid cells (0, 1) and (n − 1, n) need nominal value 0.
- **E10 (record 4 §1) — elided step.** The Fact's proof should say a_q = 2·(alternating sum over the + block). This uses even length, so the total alternating sum is 0 and the alternation is well defined cyclically. Then |a_q| ≤ 2.
- Not an error: 4 of the 241 F\* certificates contain a relation that saves nothing (the cost is unchanged when it is dropped). They are harmless and non‑minimal.

---

## 4. Item‑by‑item

### Item 1 (OWN) — exact certificate checker (`check_certs.py`)
From the facet list alone, the checker does the following:
- checks the closed, connected, orientable pseudomanifold property (every ridge in exactly 2 facets; BFS coherent orientation with σ_G = −σ_F(−1)^{p_F+p_G}, so ι is fixed up to one global sign ε, and both signs are tried);
- recomputes the link of every face used and checks it is a single cycle, ordered by walking the link vertices;
- checks that every relation's facets meet in a face with N − 6 labels whose complement is a corner‑triangle pair, of window or end‑block type in F\* mode;
- checks that the relation is a cyclically ordered subsequence (rotation/reflection) of that cycle, with allowed length, μ > 0 and s = ±1;
- checks the stored (a, b), U and U > k²;
- computes the exact Fraction residual r = ει·1_H − Σ μ s a_q and the cost 2Σμ + Σ|r|, which must equal the stored cost and be ≤ the bound.

| file | mode, bound | accepted / total | distinct complexes | max cost | notes |
|---|---|---|---|---|---|
| `certificates_V9_U10.json` | tri, 8 | 864 / 864 | 241 | 8 (6: 628, 7: 116, 8: 120) | window‑4 1,097, block‑4 183, end‑block‑4 457, window‑6 220, end‑block‑6 16; weights 1, ½, ⅓, ⅔ |
| `cert_V9_Fstar.json` | fstar, 8 | 241 / 241 | 241 | 8 (6: 186, 7: 31, 8: 24) | window 343, end block 174, **all μ = 1** (517 relations) |
| `cert_flip_scramble.json` | fstar, 15 | 4,817 / 4,817 | 4,817 | 15 | |
| `cert_flip_tail3.json` | fstar, 15 | 4,978 / 4,978 | 4,978 | 15 | |
| `cert_real.json` | fstar, 15 | 1,806 / 1,806 | 1,806 | 14 | |
| all three V = 11 files | fstar, 15 | 11,601 / 11,601 | 11,268 | 15 | end block 15,715, window 15,039; 3 certificates have cost 37/3 |

ε = +1 for every certificate: the authors' sign convention matches "first facet positive".

Negative controls:
- P358's file under F\* rules: 321 of 864 rejected (174 off‑family faces, 147 with a 6‑term relation). This is consistent with the authors' relation counts: 183 non‑end blocks and 236 6‑term relations.
- Corrupted copies of the 241 V = 9 certificates: swapping two facets of a relation, moving a relation to another facet, and lowering the stored cost are each rejected 241/241. Flipping one s is rejected 218/241; the 23 accepted are exactly the one‑relation certificates, where flipping s is the same as flipping ε. Dropping one relation is rejected 237/241; the 4 accepted dropped a relation with zero saving.

**CLAIMS 4a and 5a: confirmed.** The only error is E6's count.

### Item 2 (OWN) — coverage at V = 9 (`coverage9.py`)
All injective labellings of the 47 spheres: 1,821,120. Distinct labelled complexes: U = 9: 1,030; U = 10: 205; U = 11: 30; U = 12: 5; U = 13: 1. So **241 with U ≥ 10**, equal as sets to the complexes of both certificate files (0 missing, 0 extra). My own MILP on these 241 gives (U, Φ_face) ∈ {(10,6): 198, (10,8): 7, (11,5): 10, (11,7): 20, (12,6): 5, (13,7): 1}: maximum 8, the same value set as P354's table. On all 1,030 complexes with U = 9 I decided exactly, by exhausting the non‑H facets, whether the all‑good H‑colouring extends to an admissible one. It does for exactly 3 complexes, all on sphere 45 (= ∂C(8,4)), and they equal the odd‑tail complexes order(1), order(3), order(5). What this proves, and on what it depends, is in §2 (P1).

### Item 3 — the Fact, its converse, soundness
- **Fact.** If η has ≤ 2 cyclic changes, its restriction to an even cyclically ordered q has ≤ 2 changes. Write a_q = Σ(−1)^s η_s = 2 Σ_{s∈P}(−1)^s, where P is the + block (a cyclic interval), using Σ(−1)^s = 0 for even length. The alternating sum over a cyclic interval of an even cycle is in {−1, 0, 1}, so |a_q| ≤ 2.
- **Converse.** If η has ≥ 4 changes, take the first element of four consecutive blocks; this gives + − + −, so |a_q| = 4.
- **Consequence.** For ±1 vectors the 4‑term inequalities alone are the rule; 6‑term relations only tighten the LP relaxation.
- **Weak duality.** Σ_H ι_F η_F = Σ μ_q s_q a_q(η) + Σ r_F η_F ≤ Σ μ_q |a_q(η)| + Σ |r_F| ≤ 2Σμ + Σ|r|, using μ ≥ 0, |η_F| ≤ 1 and the Fact. This holds for every admissible ±1 colouring, and for every LP‑feasible η. The admissible set is symmetric under η → −η, so a certificate for ει bounds |Σ ιη|.
- **Brute force** (`fact.py`): all 510 cyclic sequences of length 1–8, subsequences of length 2, 4, 6, 8: Fact true (max |a_q| = 2 at every length), converse true, |a_q| invariant under rotation and reflection. Random admissible colourings never exceed the certificate cost (2,240 tested).

### Item 4 (OWN) — odd‑tail family (`oddtail.py`, `tail_aut.py`, `tails12.py`)
I built ∂C(N, N−4) by Gale evenness (complement {x₁<x₂<x₃<x₄} with all consecutive gaps odd, cross‑checked against the general evenness rule) and relabelled it by order(t).

| N (k) | odd t: U = Φ_face | even t: U = Φ_face | distinct complexes odd / even | method |
|---|---|---|---|---|
| 6 (2) | 4 | 3 | 2 / 2 | exhaustive over all colourings |
| 8 (3) | 9 | 7 | 3 / 3 | exhaustive (2²⁰) |
| 10 (4) | 16 | 13 | 4 / 4 | own MILP, optimum colouring re‑verified exactly |
| 12 (5) | 25 | 21 | 5 / 5 | own MILP, optimum colouring re‑verified exactly |

Since Φ_face ≤ U trivially, every value is proved exactly by the verified admissible colouring. The values are k² (odd t) and k² − k + 1 (even t); note U itself equals k² − k + 1 for even t. t = 1 and t = N − 1 give the same complex, hence k distinct for odd t. The odd and even sets are disjoint. At N = 8 each tail complex has 16 = 2N label automorphisms. The hand realisation (§5.2) is checked in Item 5.

### Item 5 — hand results (`cells.py`, `viewpoint_search.py`, `mutation54.py`, `tails12.py`)
- **§5.1** (hardest look): every valid pair lies in exactly four cells, and the nominal total is 4k², both proved above and checked for k = 2…10. The over‑full classification is proved:
  - a 4‑valid cell with all four pairs crossing: E = [N] ∖ T is a face whose link contains the 4‑cycle a−1, b−1, a+1, b+1. So the link **is** that cycle, consecutive facets share ridges, ι alternates (D3′; checked combinatorially for all adjacent H‑pairs, N = 6…16), and σ = ±a_q ≤ 2;
  - 3‑valid cells: E9;
  - 2‑valid half‑cells and 1‑valid cells are immediate.

  Tested on 27,771 colourings: MILP optima of all 1,271 V = 9 complexes with U ≥ 9, MILP optima of 400 V = 11 complexes, and realisable patterns of random real paths at N = 8, 10, 12. Result: 0 violations; 946 interior over‑full cells and 6,845 end half‑cells, nothing else. **E1** is the one false statement.
- **§5.2:** see E2, E3. The Gale complex equals the tail complex, the configuration is generic, and ι(path) = ε × orientation for N = 6…14.
- **§5.3:** see E4.
- **§5.4:** see E5.

### Item 6 (OWN) — packing counterexample (`packing9.py`)
- **Construction.** Exact rational kernel of the 5 × 8 Vandermonde matrix (t = 1..8), scaled to integers; Gale vector i becomes label p[i], p = (6,1,0,5,4,3,2,7). Resulting vectors:
  - g₀ = (−10, −45, −126), g₁ = (5, 24, 70), g₂ = (0, 1, 0), g₃ = (1, 0, 0);
  - g₄ = (−5, −15, −35), g₅ = (10, 40, 105), g₆ = (−1, −5, −15), g₇ = (0, 0, 1).
- **Basic checks.** Generic (all 56 determinants ≠ 0). The Gale complex has 20 facets and equals ∂C(8,4) relabelled by p. ι(path) = ε·orientation.
- **Crossing set.** (1,3), (1,5), (1,6), (1,7), (2,4), (2,7), (3,5), (3,7), (4,6), (5,7): **U = 10**.
- **ν = 0.** Only the window (3,6) and window (1,4) cycles carry four H‑facets, and their ι along the cycle is (+, +, +, −). So there is no usable 4‑set at all.
- **Φ_face = 8**, exhaustive over all 2²⁰ colourings, and the same with the own MILP.
- **Φ_LP = 8 exactly.** The value‑10 pattern is refuted by an exact Farkas certificate on the forms (1,5), (1,6), (1,7), (2,7), (3,5), (4,6). A value‑8 pattern (flip (1,6)) is realised by exact rational heights.
- **Labellings.** 16 labellings of C(8,4) give this labelled complex, including (6,7,2,3,4,5,0,1).
- **The certificate on file** uses the non‑H facet with complement {2,5,6,7}, shared by the window (3,6) relation and the end‑block (1,6) relation.

**CLAIMS 5b confirmed.**

### Item 7 (OWN) — P357 off‑mutation changes (`p357check.py`)
For the first 8 intervals with a non‑constant stored Φ_LP (files V9_thmC_s35732/34/41/42), I converted the two sample configurations exactly to rationals. Results:
- chirotopes identical (all 56 signs, none zero);
- Φ_LP differs: 6 → 4, 5 → 7, 5 → 7, 4 → 6, 6 → 4, 5 → 7, 3 → 5, 5 → 7. Each value is proved by exact witness heights plus exact Farkas refutation of every larger value;
- own bisection locates each change; there, a rank‑size subset of crossing forms that is independent away from the event becomes dependent (σ_min 10⁻¹¹–10⁻¹⁰), while min |det₃| stays at 4·10⁻⁴–6·10⁻³.

So **Φ_LP is not determined by the chirotope**, while Φ_face is: its facets are the one‑signed 4‑sets, read off the determinant signs. Effect on reviewed statements: none. No §0 statement says Φ_LP is an oriented‑matroid invariant. The batch‑5 inequality Φ_LP ≤ Φ_face, which every proof route uses, is unaffected. It only rules out proving Φ_LP ≤ k² by an oriented‑matroid argument applied to Φ_LP directly.

### Item 8 — evidence claims, spot checks
- Oracle reruns from a package copy (`logs/oracle/`):
  - `check_cert9.py` and `check_cert.py` (V = 9, V = 11): agree with my checker;
  - `tails.py`: agrees with my table;
  - `realise_fail9.py`: agrees;
  - `control_vs_f9_hiU.py`: 864/864;
  - `fam9.py`: identical to `fam9.log` apart from timing;
  - `summarise.py 10`: reproduces 1c;
  - `jumps2.py`: reproduces every 2c table entry;
  - `control_phi_hiU.py`: **fails** (E8).
- Own spot checks:
  - stored Φ = 16 complexes (1c), above;
  - P359's saved violators for four smaller families (W4 + gap‑5 blocks, W4 + far block, W4 + gap ≥ 6, W4 + start blocks): own family LP equals the stored value on 100/100 sampled states, and F\* gives ≤ 15 on all of them with exact certificates (supports 4b's failure table and 4c).
- Evidence only, by design: 1c, 2c, 2d, 3e, 4c, the V = 11/13 parts of 4b, record 6's packing table at V = 11/13, and everything in record 1.

---

## 5. Reproduction
Unzip `referee-batch6-2026-12-10.zip` anywhere and run `./run_all.sh`. This needs python3 + numpy + scipy ≥ 1.9 and takes about 4–5 minutes on 2 cores. To also run the oracle comparison: `PKG=/path/to/batch6-review-2026-12-10/code ./run_all.sh`. All logs in the zip were produced by a clean run from an empty folder.

## 6. Suggested next steps
1. **Patch the records** (E1–E10): restrict record 4 §0/§5.2 and record 2's bracket to V ≤ 11, correct §5.1's extremal remark, add the antipodal step to §5.3, recast §5.4 as an explanation, fix record 6's weight counts and record 3's "N − 3", ship the p353 climb files or drop that README line.
2. **Hand step on Conjecture F\*:** start from the 241 weight‑1 V = 9 certificates. Use E1 constructively: in the non‑standard extremal tails the two end half‑cells (0, N−t) and (N−t−1, n) are over‑full and are paid by (0, n) and (N−t−1, N−t). A discharging rule must route excess from an end half‑cell to these corner cells.
3. **Low priority:** an explicit realisation of every odd tail with Φ_LP = k² for all k, since the parabola fails from k = 5. Only needed if sharpness at every V is to be stated as proved. Random convex positions suggest such realisations exist.
