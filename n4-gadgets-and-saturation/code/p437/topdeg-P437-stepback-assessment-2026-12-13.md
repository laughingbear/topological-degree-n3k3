# P437 — step back: why the inductions failed, what the counterexamples really are, and a way forward (2026-12-13, 15:44–15:57 PT by the clock tool, Fable 5.2 for Bear)

**Status: UNREVIEWED.** Brief: `claude/fable-brief-P437-stepback-2026-12-13.md`. Prereg: `math-lab/g1arch/prereg11.txt`, P437 at 15:44 PT, NOTE 1 (15:48), NOTE 2 (15:52), NOTE 3 (15:54). Code, logs and command lines: `math-lab/p437/` (`jobs437.cmd`, `logs/`). All runs were in Fable's cloud container (2 cores); Bear's PC and the Instabox were not used. Library: an unchanged copy of the reviewed `referee-batch22/code/rlib22.py`.

**How to read this.** §1 is the result of this round's tests. §2 is the diagnosis. §3 gives four directions. §4 is the ranked recommendation. §5 is the plain-language summary. Sections marked *(hand)* are reasoning, not computation, and have not been checked by anyone.

---

## 0. Headline

1. **Most of the counterexamples that killed the induction hypotheses are artefacts of the LP polytope Q.** They are "free" (or fractionally large) in Q, but no oriented-matroid lifting, and so no height assignment on any realisation, produces them.
   - All **69** C_max violators at N = 9: the all-ι pattern is not a lifting (three SAT solvers agree). Their true value at the lifting level is Φ_OM = 9, not 11.
   - P428's four (D-end) counterexamples at N = 12: the LP value is the fraction 64/3; Φ_OM = 20, and at that level (D-end) holds on all four.
   - Two of the four (FB) counterexamples (N = 11 `0xad4a…`, N = 13) are not liftings either.
2. **Not everything is an artefact.** (FB) and (D-end) are false for real heights: the (FB) masks N = 11 `0x152a…` and N = 12 are truly free, with explicit integer heights. So are the three (DEG) masks.
3. **C_max is the one hypothesis that loses every known counterexample.** Given the completeness of the LP-level lists (referee, P436), C_max holds at the lifting level for every chirotope with N ≤ 9 *(hand, conditional; see §1.5)*.
4. **No one-vertex induction with the uniform budget exists**, at any level: a real, truly free path at N = 7 has every one-vertex deletion costing more than B(n) − B(n−1).
5. **Recommendation:** stop testing hypotheses against Q. Work one level up (liftings), re-open C_max there, and extract the small lifting gadget that Q misses (§1.6). In parallel, test the bipartite form of the bound (§3 B), which needs no exact extremal family.

---

## 1. Tests of this round (all numbers from the logs named)

### 1.1 T1 — any-vertex deletion (`t1.py`, `sum1.py`; `logs/sum1_a.log`, `logs/sum1_b.log`)
For a vertex m, γ∖m is the path with m removed. budget(n) = B(n) − B(n−1) = ⌈(n−2)/2⌉. drop_m = Φ(γ) − Φ(γ∖m). δ_m is the local LP bound on drop_m (the objective of γ minus that of γ∖m, maximised over Q(γ)). **(V-del):** some m has drop_m ≤ budget. **(V-loc):** some m has δ_m ≤ budget. Every LP value below is exact (0 undecided).

| set | instances | (V-del) fails | min over m of drop − budget | who reaches the budget |
|---|---|---|---|---|
| S1 saturated C_t, N = 6, 8, 10, 12 | 14 | 0 | 0 on all 14 | end vertices only, on all 14 |
| S2 (DEG) N = 7, 7, 8 | 3 | **1** (`0x2873e308a`) | 0, **+1**, −1 | |
| S2 (FB) N = 11, 11, 12, 13 | 4 | 0 | −1, 0, −1, −2 | N = 13: only a middle vertex |
| S3 the 69 C_max violators, N = 9 | 69 | **69** | **+1 on all 69** | nobody |
| S4 one-vertex minors of saturated N = 10 | 39 | 0 | −3 on 32, 0 on 7 | |
| S4 one-vertex minors of saturated N = 12 | 59 | 0 | −4 on 50, 0 on 9 | |

- (V-loc) failed exactly where (V-del) failed (S1–S3; δ was not computed on S4).
- **T1c (registered follow-up, `logs/t1c.log`):** on the 69, some vertex *pair* is within the pair budget n − 2 = 6 on all 69, the end pairs among them. 0 failures.
- **What this excludes.** An induction that charges each deleted vertex at most the uniform budget. The mask `0x2873e308a` (N = 7, Φ = U = 6 = B(6)) is truly free (§1.2), so this holds for real heights too. It does not exclude a SPLIT-type step Φ(γ∖m) + δ_m ≤ B(n); my prereg's KILL line overstated this and NOTE 1 corrects it.

### 1.2 T2 — are the "free" counterexamples free for real heights? (`t2.py`, `logs/t2.log`)
On the given integer vectors: is there a height vector with every crossing 4×4 determinant positive? The verdict is exact either way: integer heights with all determinants recomputed, or an exact Gordan certificate.

| mask | N | U | verdict on its vectors |
|---|---|---|---|
| (DEG1) `0x34ae306e2` | 7 | 5 | truly free |
| (DEG2) `0x2873e308a` | 7 | 6 | truly free |
| (DEG1) `0x6b3599d4caccda` | 8 | 7 | truly free |
| (FB) `0x152ada56…` | 11 | 15 | truly free |
| (FB) `0x5694ab4b…` | 12 | 18 | truly free |
| (FB) `0xad4aab55…` | 11 | 18 | **not** truly free (Gordan, 8 pairs) |
| (FB) `0x34addb6a…` | 13 | 21 | **not** truly free (Gordan, 11 pairs) |
| C_max `0x2b416ac5a4a9b4ac346ea` | 9 | 11 | **not** truly free (Gordan, 7 pairs) |

### 1.3 PH1 (post-hoc) — is the all-ι pattern a lifting at all? (`t3.py ph1`, `logs/ph1.log`, `logs/sum3.log`)
A lifting is a uniform rank-4 chirotope on the labels plus one point at infinity, whose contraction at infinity is the given chirotope. All 3-term Grassmann–Plücker relations are imposed and every crossing domino is forced to sign +. UNSAT means: not truly free in any realisation.
- **All 69 C_max violators: UNSAT.** (FB) `0xad4a…` (N = 11) and (FB) N = 13: UNSAT.
- All 19 controls SAT: the 14 saturated C_t, the three (DEG) masks, (FB) `0x152a…`, (FB) N = 12.
- cadical153, glucose4 and minisat22 agree on all 90 instances.
- Encoding check (`logs/t3_validate.log`): 40 real lifted configurations satisfy every clause, and the five exact truly-free height vectors of T2 satisfy the forced signs.
- **Not done:** no DRAT check. The UNSAT answers are solver output, not checked certificates.

### 1.4 PH2, PH3 (post-hoc) — values at the lifting level (`t3.py ph2`, `t4.py`; `logs/sum3.log`, `logs/ph3.log`)
Φ_OM = maximum of the signed crossing count over all liftings (MaxSAT, RC2).
- **The 69:** Φ_OM = 9 = U − 2 on all 69 (LP: 11). The best one-vertex minor has Φ_OM = 7 on all 69, so at this level the deletion drop is 2 ≤ 3 and (V-del) holds on all 69.
- **P428's four (D-end) masks, N = 12:**

| | Φ(γ) | Φ(γ_L), Φ(γ_R) | drops | (D-end), budget 9 |
|---|---|---|---|---|
| LP (exact) | 64/3 on all four | 12, 12 (one mask); 11, 12 (three) | 28/3, 28/3; 31/3, 28/3 | fails on all four |
| liftings | 20 on all four | same | 8, 8; 9, 8 | **holds on all four** |

### 1.5 What follows for C_max *(hand, conditional)*
Φ_OM ≤ Φ and ℓ_OM ≤ ℓ, so a lifting-level violation of C_max must be an LP-level one. At N = 9 the LP-level violators are exactly the 69 (referee: complete among free; P436: complete among all, **P436 is unreviewed**), and their mirrors at the other end. On them Φ_OM + ℓ_L ≤ 9 + 8 = 17 ≤ 18. At N ≤ 8 there is no LP-level violation (referee, complete). So **C_max holds at the lifting level for N ≤ 9**, and at N = 10 wherever P436 finishes with 0 violations.

(D-end) does not recover: on a truly free path the drop at an end is exactly a_e, because "free" passes to end minors. The truly free (FB) masks have a_L = a_R = n − 1 > n − 2. So (D-end) and (FB) are false for real heights at N = 11 and 12.

### 1.6 PH4 (post-hoc) — where the lifting obstruction sits (`t5.py`, `logs/ph4.log`)
For every label subset T of the nine labels (|T| ≥ 6): restrict the chirotope to T and force sign + only on the crossing dominoes of γ inside T. Inclusion-minimal UNSAT subsets were re-solved with all three solvers.
- **Every one of the 69 has a proper subset that already has no lifting.** The smallest has 7 labels on 36 masks and 8 labels on 33.
- **36 masks, two 7-label gadgets each, five pairs each:**
  - T = {0, 1, 2, 3, 5, 6, 7} with pairs (1,3), (1,6), (1,7), (2,6), (3,7);
  - T = {0, 1, 2, 3, 6, 7, 8} with pairs (1,3), (1,7), (1,8), (2,8), (3,7).
- **33 masks, two 8-label gadgets each, seven pairs each:**
  - T = {0, …, 7} with pairs (1,4), (1,6), (1,7), (2,4), (2,5), (2,6), (3,7);
  - T = {0, 1, 2, 3, 4, 6, 7, 8} with pairs (1,4), (1,7), (1,8), (2,4), (2,8), (3,7), (4,8).
- **Reading *(hand)*.** The second 7-label gadget contains exactly the three crossing corner pairs (1,7), (1,8), (2,8) of P433's core case, plus (1,3) and (3,7). So the lifting level sees a saving of 2 in the corner configuration where Q sees none. This is a candidate for the unit the C_max step was missing.
- **Not established:** that these five (or seven) pairs are non-liftable for *every* chirotope in which they cross. That is the next test (a "Lemma OM7": all 7-label chirotopes with the five sets positive), in the style of Lemma R7.

### 1.7 Predictions
| prediction | outcome |
|---|---|
| T1 (a) (V-del) holds on all of S1–S4 (60 %) | **FAILED** (70 failures) |
| T1 (b) saturated: only ends reach the budget (80 %) | MET |
| T1 (c) (V-loc) fails somewhere (V-del) holds (70 %) | **FAILED** |
| T1 (d) on the four (FB) masks an end vertex is within budget (75 %) | **FAILED** (3 of 4) |
| T2 all 8 truly free (75 %) | **FAILED** (5 of 8) |
| PH1 all 69 UNSAT (65 %); two (FB) UNSAT (50 % each); controls SAT (95 %) | MET, MET, MET |
| PH2 Φ_OM = 9 on all 69 (60 %); lifting-level (V-del) on all 69 (70 %) | MET, MET |
| PH3 LP failure reproduces (90 %); lifting-level (D-end) on all 4 (55 %) | MET, MET |
| PH4 every mask has an UNSAT subset with ≤ 8 labels (70 %); with ≤ 7 labels (40 %) | MET (69 of 69); **FAILED** (36 of 69) |

My two confident wrong calls (T1 (a), T2) both came from treating Q-free as free. That is the same mistake the diagnosis below is about.

---

## 2. Diagnosis: why the induction routes failed *(hand, with §1 as evidence)*

**2.1 The hypotheses were judged at the wrong level.** Since batch 16 every hypothesis has been tested against Q, because Q gives exact certificates. But Q is loose in two ways, and both produced "counterexamples":
- *fractional optima* (64/3 on the (D-end) masks);
- *±1 patterns that satisfy every cell row but are not liftings* (the 69; two (FB) masks). P414 already measured this gap at k = 4 (the 5-set rule closes about half of it), but the induction search never moved up.

"Every counterexample since P428 was realisable" (brief §5.3) was true of the chirotopes and false of the patterns. The referee's verdict "the core case contains genuine failures" is true in Q and false one level up.

**2.2 What is genuinely false, at every level.** (FB), one-sided (FB), (DEG) and (D-end) fail for real heights. Their common content: *an end band can carry more than its share (a_e ≥ n − 1 at both ends) while everything is free.* So no statement of the form "some end is cheap" survives. This part of the batch-22 verdict stands.

**2.3 The budget is not earned vertex by vertex.** Each crossing pair is lost by exactly four vertex deletions, so the losses sum to 4U. Near the bound that is about 2k per vertex, twice the budget of about k. On the saturated family only the two end vertices are cheap enough (S1), and at odd N a real saturated path has no cheap vertex at all (§1.1). Any induction must therefore carry *slack* from the minor, not just its value. Lemma E discards exactly that: it maximises band and minor separately, and the coupling rows between them are where the saving sits.

**2.4 The target has zero margin.** (E_LP) is tight on the family and within 1 on a large, unclassified set. Fifteen hypotheses have now died by exactly one unit. In Q that near-tight set is polluted by artefacts: the 69 look like "Φ = B − 1, free" and are really Φ_OM = B − 3. A stability classification done in Q would classify noise.

**2.5 Accounting.** R1\* at k ≤ 5 gives the degree bound for V ≤ 13. The published SAT proofs already cover V ≤ 15 (synthesis of 12-02). So (E_LP) at N = 14 by computation would reach V = 15 and add nothing to the degree theorem. The proved constant for all V is still 1/6 (Addendum 27). The last four days produced structure (Theorem S, R6, R7, the classification), not range.

---

## 3. Directions

### A. One level up: test and prove at the lifting level, starting with C_max
- **Statement.** (E′): Φ_OM ≤ B(n) for every uniform chirotope. Working hypothesis: C_max at the lifting level, Φ_OM + ℓ_OM,e ≤ B(n) + n − 2 at each end.
- **Why it might work.** P433's step uses only restriction to minors, Lemma G and (E) at N − 2; all three hold for liftings (batch 17). Its core case was declared unclosable because of the 69, and the 69 are gone. What is missing is one extra unit when three corner pairs cross over a tight minor; §1.6 is the search for the gadget that supplies it.
- **Cheapest decisive test.** (i) "Lemma OM7": enumerate every 7-label chirotope in which the five pairs of a §1.6 gadget cross, and test the all-ι lifting on each. If it is UNSAT on all of them it is a new table-level gadget saving 2, which Q cannot see. (ii) Lifting-level C_max at N = 10 and 11: free from P436 if it ends with 0 LP violations; otherwise MaxSAT on its violators only. (iii) Rerun P433's core-case instances with the gadget counted: does the step close on all of them? One failure at the lifting level kills C_max for good.
- **Cost.** Hours, small machines. A Fable hand session for the step once the gadget is known.
- **Risk.** A live hypothesis is not a proof. The core case may need more than one new gadget.

### B. The bipartite form (divide and conquer) — a target with no exact family
- **Statement.** For two disjoint sub-paths with a and b arcs: Bip(a, b) := max of Σ ιη over their a × b block of pairs ≤ ab/2 + C(a + b).
- **Why.** *(hand)* Split the path in half: Φ(γ) ≤ Φ(γ₁) + Φ(γ₂) + Bip. With the bound above, Φ ≤ n²/4 + C·n·log₂ n, which is the constant 1/8. No end effects, no parity lattice, no margin-1 cases: errors of order a + b are allowed. For real heights this is the stick-linking question lk ≤ ab/4 + O(a + b), for which Addendum 25 has SAT values ⌊a/2⌋⌊b/2⌋ − [both even] on small closed polygons.
- **Cheapest decisive test.** Exact Bip at the lifting level for (a, b) up to (4, 4) and (2, b), (3, b) for b ≤ 6: one MaxSAT each over chirotope plus lifting (at most 11 points). Kill: the excess Bip(a, a) − a²/2 growing faster than linearly.
- **Cost.** An afternoon for the table. The proof is a real research problem; a rectangular transfer argument (fixed a, all b) is the natural first rung and gives explicit constants on the way (C below).

### C. Bank a constant below 1/6 (the ladder)
- **Statement** *(hand; my reading of Addenda 26–27, not checked against them)*. A band of a consecutive rows against any b arcs has value ≤ (a + 1)b/2 + c_a. Stacking bands gives deg ≤ ((a + 1)/(8a))·V² + O(V): 1/6 at a = 3 (this is Addendum 27), **3/20 at a = 5**, 1/7 at a = 7.
- **Why.** It turns finite work into a theorem for every V, which the exact route has not done since 12-09. The heptagon values L_7 = 3, 5, 6, 8, 9, 11 fit a = 5.
- **Cheapest decisive test.** Lifting-level maximum of a 5-row band for b = 2…6 (MaxSAT). Kill: growth faster than 3b.
- **Cost.** Days; the all-b step needs a chain or a periodic dual certificate with a finite type check, as in Theorem S.

### D. Stability and dual covering (the referee's suggestion), moved up a level
Classify Φ_OM = B(n) − 1, not Φ = B(n) − 1. I rank this below A–C: it presupposes the level shift, and its output is a description, not a step.

**Not recommended:** new end-minor hypotheses tested in Q; (E_LP) at N = 14 for its own sake (§2.5).

---

## 4. Ranked recommendation

1. **A, now.** Cold-review this record's PH1–PH4 first (they are post-hoc, SAT-based and unchecked by DRAT; everything in A depends on them). Then the two tests of A. Opus can run them; switch to Fable for the hand step on the core case.
2. **B's table in parallel** (Opus, one afternoon). It decides whether the clean asymptotic target is worth a Fable session.
3. **C as the fallback** if A's step does not close within two sessions: it is the only route here that is sure to end in a published all-V theorem.
4. Let P436 finish; its N = 10 result now doubles as lifting-level evidence. Keep P434 on hold.

---

## 5. Plain-language summary for Bear

- We have been trying to prove the bound by peeling the path from its ends and showing each step costs no more than its share. Every version of that failed on some explicit example.
- I checked what those examples really are. To get exact proofs, the project has been working in a simplified model of "which over/under patterns are possible". That model allows some patterns that no real curve can have.
- **Most of the killing examples are of that impossible kind.** The 69 examples that killed the last hypothesis (C_max) cannot occur for any real path, and neither can the four that killed (D-end) in the model. So C_max was never actually refuted; it was refuted only inside the simplified model.
- Some failures are real: (FB) and (D-end) fail for genuine paths, which I confirmed with explicit numbers. "Some end is always cheap" is truly false.
- I also tested a new idea, removing any single point instead of an end pair. It fails, and it fails for a genuine path, so that door is closed.
- **Way forward:** test ideas against the stricter model (the one real curves obey), where C_max is alive again; find the small rule the simplified model is missing; and in parallel try a version of the problem that only needs the answer "to leading order", which is all Bihan's constant requires.
- **What is not proved today:** nothing new about the degree. This round changes which road to take, not how far we are along it.
- **Caution:** the key findings come from SAT solvers without proof checking, and were chosen after seeing earlier results. They need a cold review before anything is built on them.

## 6. Files (`math-lab/p437/`)
`t1.py`, `sum1.py`, `t1c.py` (T1, T1c); `t2.py` (T2); `t3.py`, `sum3.py` (PH1, PH2, validation); `t4.py` (PH3); `t5.py` (PH4); `rlib22.py` (copy, sha256 37a78847596b1703…); `data/` (inputs copied from `referee-batch22` and `p431`); `logs/`; `jobs437.cmd` (every command line).
