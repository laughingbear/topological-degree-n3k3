# Referee report — batch 12 (P382, P383, P384), 2026-12-11

Package: `batch12-review-2026-12-11-pkg.zip`, SHA256 `9579a4fe3bc046e1ac0677358f3a5f413ec11324b7b994478ed4d551fb5e1e54` (computed on receipt).
Referee code and logs: `referee-batch12-2026-12-11.zip` (SHA256 in §9). Every number below comes from a logged script in that zip.
Each log starts with its command line. `run_all.sh` reruns everything from the unpacked zip, in any folder, in about 8 minutes.

I used the package only as follows:
- **Data:** the reviewed tables `own_block_table.json` / `own_window_table.json`, and the shipped outputs that carry coordinates or chirotopes.
- **Specification:** the batch-10 library `rlib10.py` / `item3_game_vs_lp.py`, for the definitions and the names of edges and ports.
- **Oracles:** the authors' own drivers, which I reran as checks of reproducibility (§6).

All OWN items use my own code (`code/own12.py`, `code/own12_game.py` and the `s*` drivers). None of it imports package code.

---

## 0. Verdicts at a glance

| claim | verdict | one-line reason |
|---|---|---|
| 1a pair table 6,662 / 1,418; inconsistent all UNSAT | **CONFIRMED (stronger)** | SAT-free exhaustive enumeration agrees key by key; the SAT side is also realised by real vectors, so Goodman–Pollack is not even needed |
| 1b checks (witnesses, data, random) | **CONFIRMED** | own: 6,662/6,662 witnesses, 292 data pairs, 2,162 own random pairs, none outside the table |
| 1c undecided counts | **CONFIRMED (reproduced)** | the four counts reproduce exactly from the shipped driver; not recomputed by own code; see §1.4 for what they mean |
| 1d 200/200 joint SAT, 170 realised | **CONFIRMED** | 170/170 recomputed exactly; the 30 others are SAT with my encoding, and 22 of them are now realised too (192/200) |
| 1e same 5-window context gives −1 and +1 in real paths | **CONFIRMED WITH FIXES** | own extensions: 45/60 witnesses; 45 pairs of full real paths saved and re-verified. Fix: "non-local" means "not bounded radius". The answer **is** decided by the keys of the window's *run* (§2.3) |
| 2a automaton conventions, closure covers all lengths | **CONFIRMED** | conventions match the reviewed game; own, differently built automaton gives identical outcome sets |
| 2b one port ±1; two ports −1, 0, +2 | **CONFIRMED — PROVED** | short hand proof (§2.2) from four table facts checked over the whole reviewed window table; the pair table is **not** needed |
| 2c (B′) false; 34 classes; 25 realised | **CONFIRMED WITH FIXES** | 25/25 recomputed exactly; the 9 unrealised witnesses are SAT and 4 more are now realised. Fixes: "34 classes" = 17 classes × 2 distance bins; every non-additive case has both windows in **one run**; across runs additivity is a theorem |
| 3a definition, census route ≤ 0 on 2,362 | **CONFIRMED** | faithful to the batch-11 register; own route computation gives ≤ 0 on 2,362/2,362 |
| 3b 16 kills, 9 realised, game −1, LP 35 | **CONFIRMED** (wording fix) | all exact: own game solver (two methods) and LP with a rational certificate. All 16 come from one walk with one optimal shape: one family, not 16 independent examples |
| 3c B1 three-port +1, tree optimal, net −2 | **CONFIRMED WITH FIXES** | table fact and optimality confirmed. W(3) is a window **relay** (change 0), not a tree end; its quoted per-window costs depend on a tie in μ |
| 3d existence form false; game ≤ 0 not refuted | **CONFIRMED (stronger)** | exact: on all 16 kill states, **no face-disjoint path family of any length or type** reaches ≤ 0; a B1 with three priced ports is necessary |
| P384 walk bookkeeping | **CONFIRMED (evidence)** | sums check; the walks are time-limited, so their move counts cannot be reproduced exactly |

Nothing is refuted.

---

## 1. Item 1 (OWN): the pair table

### 1.1 Own encoding — no SAT solver, no GP formula in the main path
- **5-label patterns** (`s1_patterns.py`):
  - the allowed sign patterns of a uniform rank-3 chirotope on 5 labels were obtained **from real configurations**: random rational 5-vector sets, exact signs, closed under S₅ × Z₂⁵. This gives **384** patterns;
  - independently, my own reading of the 3-term GP condition (all pivots, all 24 orders) also gives exactly the same **384**.
  - For uniform rank 3, the chirotope axioms reduce to the 3-term GP relations, each of which lives on 5 labels. So a sign map is a chirotope iff every 5-restriction is allowed.
- **6 labels:** testing all 2²⁰ sign vectors gives **23,808** chirotopes (χ and −χ both counted). A direct GP test agrees on 5,500 sampled vectors.
- **Key map, from the definitions:**
  - edge e of the face T lies on the cycle iff T − e crosses;
  - crossing of {a<b<c<d} means ([bcd], −[acd], [abd], −[abc]) all have one sign (Cramer);
  - the names are those of `WIN_H` / `WIN_PORT`. I re-derived them: Sl and Su are the singletons S(2s−1, 2s+1) and S(2s+1, 2s+3); Xup = X(s−1, s+1); Ylo = Y(s, s+1).
  - The 6-label chirotopes give exactly **124** keys, the same 124 as the reviewed window table.
- **8 labels, exhaustive, in C** (`pair8.c`):
  - enumerate every pair (A on labels 0..5, B on 2..7) of 6-label chirotopes that agree on the 4 triples of {2,3,4,5}. There are **35,426,304** such pairs;
  - for **every** pair, a depth-first search over the 20 remaining triples looks for a full 8-label chirotope, i.e. all 56 five-restrictions allowed.
  - **Result: all 35,426,304 pairs amalgamate (0 failures).** So a key pair occurs on 8 labels iff it occurs in a pair of 6-label chirotopes that agree on {2,3,4,5}.

### 1.2 Result — key by key
- **Counts:**
  - consistent pairs: 8,080 (Su of the lower key = Sl of the upper; this is the same 4-set {2,3,4,5});
  - occurring: **6,662**; never occurring: **1,418**;
  - inconsistent pairs that occur: **0** of 7,296.
- **Comparison with `pairtable382.json`:** own − package = 0 and package − own = 0. The table is identical key by key.
- **The UNSAT side is the robust side.** "Cannot occur" is now a 6-label statement: no two 6-label chirotopes with those keys agree on the 4 shared labels. No amalgamation and no solver are involved.
- **The SAT side:**
  - all 6,662 witnesses pass a direct 8-label GP test, with keys recomputed;
  - **all 6,662 key pairs were realised by 8 real vectors**: a hinge-loss fit, accepted only if the exact rational signs of the float coordinates reproduce the witness, with the two keys recomputed from those exact signs (`s1_realise.py`, 6,662/6,662).
  - So "SAT ⇔ occurs for 8 real vectors" is now verified directly, without the cited theorem.

### 1.3 The cited theorem
The citation is correct for this use:
- a uniform rank-3 oriented matroid on n elements is (up to reorientation) a simple arrangement of n pseudolines in the projective plane;
- every arrangement of at most 8 pseudolines is stretchable: J. E. Goodman, R. Pollack, *Proof of Grünbaum's conjecture on the stretchability of certain arrangements of pseudolines*, J. Combin. Theory Ser. A **29** (1980) 385–390, doi:10.1016/0097-3165(80)90038-2;
- the smallest non-stretchable simple arrangement has 9 pseudolines (Ringel's non-Pappus perturbation). See also Felsner–Goodman, *Pseudoline arrangements*, Handbook of Discrete and Computational Geometry, ch. 5, and Björner et al., *Oriented Matroids*, §8.3.

Caution: the "8 affine pseudolines" non-stretchable examples in the literature are projective 9-arrangements. They do not apply here.

Since §1.2 realises every pair directly, the theorem is only a cross-check.

### 1.4 Checks 1b, and what 1c measures
- **Own data check** (`s6_checks.py`): 11,246 data states, 292 distinct consecutive pairs, none outside the table.
- **Own random check:** 20,000 real 8-vector configurations (my own generator: Gaussian and two alternating-circle families) give 2,162 distinct pairs, none outside. Union with data: 2,234.
- **Rerun of the package's `check382.py`:** identical (2,091 random; union 2,161).
- **1c:** the four counts (radius 1: 6,632 / 7,832; radius 2: 52,720 / 62,832, interior 39,584 / 47,296) and the L1c/R1c count of 10,056 reproduce exactly from the shipped (patched) driver, including the radius-1 runs that were originally made with the pre-patch version. I did not recompute these counts with own code. Instead, §2.3 gives the exact structural reason behind them.

---

## 2. Item 2 (OWN): the window row

### 2.1 Conventions (2a): CONFIRMED
- **Bits.** In the reviewed game, sl = 1 if s = 1 else μ_s, and su = 1 if s = k−1 else 1 − μ_{s+1}. With the chain bit b_s = μ_s, this gives σ_l(s) = incoming bit and σ_u(s) = 1 − outgoing bit, with σ fixed to 1 at both ends. This is exactly `auto383.step`.
- **Boundary ports:**
  - Xup of W(1) is X(0,2): no block B(0,2) exists;
  - Ylo of W(k−1) is Y(k−1,k): its partner would be B(k−1,k+1), which does not exist;
  - so both lie on one cycle and are never priced.
- **Interior windows:** Xup = X(s−1,s+1) is automatically Xlo of B(s−1,s+1), and Ylo = Y(s,s+1) is automatically Yup of B(s,s+2). So an interior window port is priceable iff it is on the window's cycle.
- **Closure.** `auto383.py` keeps a deduplicated set of normalised states, explores every transition from every reached state, and records the terminal outcome on every transition. The reached set is closed under the transfer, so every key chain of every length ≥ 2 maps to a walk in that finite graph. The rerun reproduces 17,594 states and 123 outcomes.
- **Own automaton** (`s2_window.py`, built differently): left states and right states closed separately (128 each, left differences {0, 1, 2}), joined at the priced window, then a joint middle closure (690 states). It gives **identical** outcome sets, over free chains and over pair-table chains:
  - single window: {−1, +1} for one port, at first / interior / last positions;
  - two ports on one window: {−1, 0, +2};
  - the same 6 / 10 / 10 / 8 / 16 classes per bin as `summary383.log`.

### 2.2 2b is PROVED — a short hand proof
Let W′(x,y) = W(x,y) + x + y, where x = σ_l and y = σ_u. The following table facts were checked over **every** (key, priced set) entry of the reviewed window table: 239 entries, 96 single-port, 19 two-port (`s2_window.py`).
- **(T0)** W′ depends on x only if Sl is on the cycle, and on y only if Su is on the cycle: 239/239. This is the reviewed structural fact.
- **(T1)** W′(x,y) ≡ c + [Sl]·x + [Su]·y (mod 2): 237/239. The two exceptions are the two-port entries of the keys `a3,b4|Sl,Su|Xup,Ylo` and `a4,b3|Sl,Su|Xup,Ylo`.
- **(T2)** One priced port: Δ = W′(pr) − W′(∅) has all four entries in {−1, +1}: 96/96.
- **(T3)** Two priced ports: Δ has all entries in {0, 2} (19/19), except those same two keys. There the base W′ is ((0,1),(1,2)) and Δ = ((2,0),(0,−1)).

**Proof.**
1. **Reduce to W′.** Σ_s(σ_l + σ_u) = 1 + 1 + Σ_{interior bits}(b + 1 − b) = k for every μ. So F(P) = −k + min_μ Σ_s W′_s.
2. **Runs (by T0).** Su of W(s) and Sl of W(s+1) are the same 4-set. So bit μ_{s+1} enters the sum iff singleton s+1 is on both cycles. Cut the row at every off-cycle singleton into **runs**. Then F(P) = −k + Σ_runs M_run(P), and pricing ports on one window changes only its own run's minimum.
3. **Parity (by T1).** Inside a run, each internal bit contributes (1 − b) to one window and b to the next, so ≡ 1. Run ends are fixed or absent. So **every** assignment of a run has the same parity, and pricing one port flips it (T2: Δ is odd everywhere).
4. **One port.** Δ ∈ {−1, +1} entrywise, so the run minimum moves by an amount in [−1, +1]. By step 3 that amount is odd. So it is **−1 or +1**.
5. **Two ports, Δ ∈ {0, 2} entrywise.** The change lies in [0, 2] and is even (T1 holds for these entries). So it is **0 or +2**.
6. **The two exception keys** (interior window, so both x and y are free). Write v_xy = L(x) + W′(x,y) + R(y); by step 3 all four values have one parity. The new values are v₀₀+2, v₀₁, v₁₀, v₁₁−1, so the change lies in [−1, +2]. Suppose the change were +1:
   - then v₁₁ = m+2 and v₀₀ = m;
   - v₀₁ ≥ m+2 forces ΔR ≥ 1, and v₁₀ ≥ m+2 forces ΔL ≥ 1;
   - but v₁₁ − v₀₀ = ΔL + ΔR + 2 = 2 forces ΔL + ΔR = 0. Contradiction.
   So the change is in **{−1, 0, +2}**. ∎

**Achievability.** All values occur: the automaton shows this in the relaxation. Among real configurations, the realised viol383 states include −1 and +1 for one port and −1, 0 and +2 for two ports.

**Assumptions of 2b:** only the reviewed window table, used through T0–T3, and the definition of the window row. The **pair table is not needed**: the result holds over every consistent chain, of every length ≥ 2, at every position.

### 2.3 Consequences the authors should have (both PROVED by §2.2)
- **Run lemma.** The window row is a sum of independent run minima. Two consequences:
  - pricings in **different runs add up exactly** (this replaces (B′));
  - the chain change of a port is a **function of the keys of its own run**, plus whether the run touches a chain end.
- **Run parity.** Inside a run, the parity of the cost is the same for all μ. Pricing one port (or an odd number of ports, outside the two exception keys) flips it.
- **Bounded radius cannot work even in the relaxation.** Key `a3,a4,b4|Sl,Su|` can follow itself in the table, and its unpriced transfer is the identity on the left differences {0,1,2} (`s2b_copykeys.py`). Repeating it carries outside information through any radius. So in the pair-table relaxation, no radius-r key context decides, for any r. For real paths this is shown only at radius 2 (§4).

---

## 3. Item 3 (OWN): the realised counterexamples, recomputed with exact rational signs

All coordinates were read as floats and turned into exact rationals before any determinant (`s3_realised.py`, `s3b_jointsat.py`, `s5_kills.py`).

**ctx382** (200 contexts):
- 170/170 realised contexts: all five window keys match;
- the centre port is an E option;
- the four hard-outer-bit changes reproduce `recheck_vals` = {−1, +1}, so 170/170 are undecided.
- The 30 unrealised contexts are all jointly SAT under my own encoding (5-restriction clauses), and **22 of them are now realised**, with keys and both values re-verified. That makes 192/200 realised.

**viol383** (34 witnesses):
- 25/25 realised full chains: keys match, and (d1, d2, d12) recomputed by brute force over all μ (and by a DP) equal the claimed values;
- this includes (−1, −1, 0) on 3 windows (distance 2) and on 4 windows (distance 3);
- in **25/25** non-additive realised cases, both priced windows lie in **one run**, as §2.3 requires.
- The 9 unrealised witnesses are SAT under my encoding, and 4 more are now realised (5–6 windows). That makes 29/34.

**kills384:**
- the 9 realised coordinate sets have exact sign vectors equal to kill chirotopes of the walk (the package extracted signs in floating point with a 1e−9 margin; the exact check agrees);
- on all 9 states:
  - U0 = 1;
  - exact game = −1, by own min-sum variable elimination **and** by an own one-hot MILP, which agree;
  - LP = **35** exactly: the rounded primal solution and the rational dual certificate give the same value, so LP = k² − 1 and game = LP − k² (tight);
  - own partner-path enumeration from 3a: **0 candidates**, route cost 1.
- All 16 distinct kill chirotopes in the walk files pass my own chirotope test, with the same numbers. Nothing failed to reproduce.

---

## 4. Item 4 (OWN): non-locality with full real paths
`s4_nonlocal.py` takes the first 60 realised undecided contexts (same order as `ext382`). For each, it draws my own Gaussian extensions: 4 vectors per side, so N = 22 and k = 10, with up to 80 tries. For every extension it computes:
- all nine window keys, from exact signs;
- the exact full-chain change of the centre port (brute force over 2⁸ μ, and a DP; they agree).

**Results:**
- the 5-window context is unchanged in every extension (60/60);
- **45/60 witnesses** give one full path with −1 **and** one with +1, both with the same context;
- the 45 pairs of coordinate sets are saved (`out/s4/s4_pairs.json`), re-read and re-verified from scratch: **45/45**.
- The package's own `ext382.py`, rerun with seed 382, reproduces its 34/60.

**Claim 1e as worded (radius-2 key context, real paths) is CONFIRMED.** By §2.3, what decides the answer is the window's run.

---

## 5. Item 5 (OWN): the P384 mechanism and the definition

**B1 table fact: CONFIRMED.** For every B1 key with ≥ 3 ports in the reviewed table (4 keys):
- each single port: +1;
- each pair of ports: +2;
- all three ports: **+1**.

Two related junction entries:
- B2 with four ports: three priced give +1, all four give +1;
- B3 with two priced ports gives 0.

**Tree labelling: CONFIRMED optimal.** On all 16 kill states:
- the exact optimum (two solvers) is the tree listed in `diag384.log`: priced facets W(3)·Ylo = B1(3,5)·Yup, B1(3,5)·Ylo = B3(3,6)·Yup, W(3)·Xup = B3(2,4)·Xlo, B3(2,5)·Xlo = B1(3,5)·Xup;
- its value −1 equals LP − k², the Proposition R lower bound, so no labelling can do better.

**Fix to the description (3c):** W(3) is **not an end** of the tree. Pricing either of its ports alone raises F by **+1**, and pricing both gives **0** (`s5_mechanism.py`). So W(3) is a legal *window relay*. The tree is a spider:
- centre B1(3,5), the junction (+1);
- legs to B3(2,5) and B3(3,6);
- a third leg through the relay W(3) to B3(2,4).

The accounting is −3 (three B3 ends) + 0 (window row) + 1 (junction) = −2. The quoted per-window costs "W1/1: −1 → −2, W2/1: −1 → 0, μ₃: 0 → 1" are correct for one of the **16 tied U0-optimal μ vectors**. With another tie both window costs are unchanged. Only the window-row change, 0, is invariant.

The nearest partner path, B3(2,4)–W(3)–B1(3,5)–B3(3,6), costs exactly U0 = 1. It is not a candidate because the B1 relay changes by +2, not 0. Even if that relay were allowed, the path would only reach 1.

**Faithfulness of 3a: CONFIRMED.**
- **Ends:** B3 blocks (any port; every B3 single-port change is −1 in the table), or window ports with chain change −1. By 2b, this is the same as "< 0", i.e. "chain-over-full".
- **Relays:** blocks with table change 0 for the two path ports; windows with chain change ≤ 0 for the two path ports.
- **Size:** at most 4 facets.
- **Families:** face-disjoint, other τ = 0, μ re-optimised.

All of this matches the register's definition as quoted in the brief. `route384.py` implements it as stated, and my own implementation gives the same 0 candidates and the same route values.

**Would a wider path-based definition rescue the route? No — proved exactly on all 16 kill states** (`s5_kills.py`, exact constrained minima by variable elimination):
- **At most two priced ports per face:** this covers **every face-disjoint family of paths of any length with any end and relay types**, and also cycles. The minimum is **1 = U0** on 16/16. Typed paths up to 8 facets: 0 candidates.
- **Degree ≤ 2 everywhere except at B1:** reaches −1.
- **Degree ≤ 2 except at B2:** stays at 1.
- **Degree ≤ 2 at B1 only, everything else free:** minimum 1 > 0.

So **every labelling with cost ≤ 0 on these states has a B1 block with three priced ports.** A repair structure succeeds only if paths may **share a face** (facet-disjoint families) and the shared face is costed jointly. That is a junction or tree structure, not a path decomposition.

---

## 6. Item 6: spot checks and reproducibility
- **lemma382:** all four driver runs reproduce exactly, including L1c/R1c +1 = 10,056 (SAT chains); `reruns/l_r*.log`.
- **check382:** rerun identical (`reruns/check_rerun.log`). Own check: §1.4.
- **pair382 / auto383 / ext382 / check384:** reruns identical:
  - pair table 6,662 / 1,418 / 0 / 7,296;
  - 17,594 automaton states and 34 non-additive classes;
  - 34/60 with seed 382;
  - 2,362/2,362 route ≤ 0, none capped.
- **Census (own):** on the 2,362 states with U0 > 0, own route ≤ 0 on **2,362/2,362**; every state has at least one partner path; own exact game ≤ 0 on all.
- **Walk bookkeeping:**
  - moves 79,622 + 48,125 + 72,530 + 41,781 = **242,058**;
  - U0 > 0: 8,953 + 5,662 + 15,855 + 13,210 = **43,680**;
  - kills 17 + 0 + 0 + 0, of which 16 are distinct. Correct.
- **Not reproducible from the shipped command lines:**
  - (a) the four walks are **time-limited** (argument 480 s), so move counts, U0 > 0 counts and possibly the set of kills depend on machine speed; only the kill states themselves are checkable (and were checked);
  - (b) the `.cmd` files use the authors' kernel interpreter path; the README's path mapping works;
  - (c) the radius-1 lemma logs come from the pre-patch script; the patched script reproduces them, so this blemish is harmless.

---

## 7. Errors and overstatements, by location
- **E1 — record 1 §0 and §1 ("Real sampling sees only about a third … which is why the referee's sample gave 3,227").** This is a non sequitur. According to the batch-11 referee report (project register, not in this package), its 3,227 came from a different and larger sample (60,000 real 10-vector configurations), and 3,227 > 2,161. Correct reading: every sampled count is a lower bound for the exact 6,662. Minor.
- **E2 — record 1 §0 bullet "No finite local rule decides whether a window can end a partner path, even for real paths"; record 1 §0 "Consequence"; CLAIMS 1e as a reason to drop local arguments.**
  - Shown for real paths only at radius 2.
  - For every radius, it holds only in the pair-table relaxation (§2.3, copy key).
  - The answer **is** an exact function of the window's run (§2.3).
  - Moderate: this matters for the planned global argument.
- **E3 — record 1 §4 ("The hand route stands as the batch-11 register §4 states it").** Stale: P383 and P384 supersede it on the same day. Minor.
- **E4 — CLAIMS 2c, record 2 §0 and the prereg RESULT ("34 non-additive outcome classes at distance ≥ 2").** These are 17 distinct (|A|, |B|, d1, d2, d12) classes, each occurring in both the distance-2 and the distance-≥ 3 bins. Also missing: all non-additivity is within one run, and across runs additivity is exact. Minor wording plus a missing positive statement.
- **E5 — CLAIMS 3c, record 3 §0 and §2, and the prereg RESULT.** W(3) is a relay (change 0), not a tree end. The per-window cost changes quoted depend on a μ tie (16 tied U0 μ vectors). The net −2 is right. Minor, but correct it before 3c is used as a lemma.
- **E6 — record 3 §0 ("the path-decomposition approach … has now failed in three independent ways").** Overstated:
  - P382 refutes bounded-radius end criteria;
  - P383 refutes (B′) **within a run** (across runs it is a theorem);
  - only P384 refutes the existence form.
  - The stronger statement that *is* true (§5): no face-disjoint path family of any kind works.
- **E7 — CLAIMS 3b ("16 distinct states").** True, but all 16 come from one walk, are neighbours, and share one optimal shape. Count them as one family.
- **E8 — prereg P382 RESULT (2).** "Pair realisability removes most of the referee's 276" was tested in the authors' unit (side-function classes): SAT removes about 16 % of the interior cases. The batch-11 referee's 276 is in a different unit (min-normalised profiles). The verdict "prediction FAILED" stands, but the raw numbers are not comparable. Minor.
- **E9 — reproducibility (§6).** Time-limited walks; interpreter paths in the `.cmd` files. A note, not an error.

No numerical claim was found wrong.

---

## 8. What is now PROVED, what is evidence, and what is safe to build on

**PROVED (exact, independently checked):**
- **1a pair table**, both sides:
  - UNSAT is a 6-label statement found by exhaustive enumeration;
  - SAT is realised by real vectors for all 6,662 pairs;
  - Goodman–Pollack is applicable but no longer needed.
- **2b**, with the short hand proof in §2.2, from the reviewed window table via T0–T3. No pair table is needed.
- **Run lemma and run parity** (§2.3): exact additivity across runs, the chain change is a function of the run, and the parity invariant within a run.
- **2c** as statements about the relaxation (exact automaton), plus 29 exactly realised real instances.
- **3b–3d**, exactly on 9 real V = 15 paths:
  - the existence form of the partner-path route fails;
  - stronger: every face-disjoint path family fails;
  - every winning labelling uses a B1 with three priced ports;
  - game −1 = LP − k² there.
- **1e** at radius 2 for real paths (45 verified pairs of full paths).

**Evidence only:**
- the census statement "route ≤ 0 on 2,362 states" (finite data);
- the walks: they do not support "no state with game > 0", because the game value was computed only on kill states (record 3 says so itself);
- game ≤ 0 in general remains **open**;
- the counts in 1c are exact for the relaxation with hard outer bits. As evidence they show many undecided contexts; they are not a geometric statement.

**Safe to build on for a global argument:**
- 1a;
- 2b;
- the run lemma, and the run parity with its two listed exceptions;
- the B1 table row (1 port +1, 2 ports +2, 3 ports +1) and the B2 four-port row, i.e. *sub-additive junction faces*;
- the fact that game = LP − k² on the kill states (tight).

**Do not conclude:**
- **from 1e** that run-level (transfer-matrix) arguments are hopeless. The window row is exactly a sum of independent 2-state min-plus products, one per run;
- **from 2c** that the window row is non-additive in general. It is additive across runs;
- **from 3b–3d** that decomposition arguments are dead. What is dead is the face-disjoint *path* decomposition. A decomposition into trees, or a potential that charges junction faces (B1 with three ports, B2 with three or four) at their table value, is not touched by these examples.

---

## 9. Files (`referee-batch12-2026-12-11.zip`)
- **`run_all.sh`:** runs everything from the unpacked folder. Needs python3 with numpy, scipy and python-sat, and a C compiler.
- **`code/`:**
  - `own12.py`, `own12_game.py`: core and game library;
  - `s1_patterns.py`, `s1_prep8.py`, `pair8.c`, `s1_compare.py`, `s1_realise.py`: item 1;
  - `s2_window.py`, `s2b_copykeys.py`: item 2;
  - `s3_realised.py`, `s3b_jointsat.py`: item 3;
  - `s4_nonlocal.py`: item 4;
  - `s5_kills.py`, `s5_mechanism.py`: item 5;
  - `s6_checks.py`: item 6.
- **`inputs/`:** package files copied unchanged: the reviewed tables, `ctx382.json`, `pairtable382.json` (for comparison only), `viol383.json`, `kills384.json`, the four walk jsons, `starts384.json`, and `data/`.
- **`out/s1 … out/s6`:** all logs and outputs, including:
  - the C enumeration with one witness per key pair (`pair8_raw.txt`);
  - the all-pairs amalgamation run (`pair8_all.txt`);
  - the real realisations (`s1_realised.json`);
  - the 45 path pairs (`s4_pairs.json`).
- **`reruns/`:** the package's own drivers rerun from `setup.sh`'s `./run` (oracle use only), with `rerun_package_drivers.sh`.
- SHA256 of the zip: `49600690a7cbf5c0d54af48db83c539033adc60ca407e5be976a54903d2e4aa6` (the copy of this report inside the zip predates this line).
