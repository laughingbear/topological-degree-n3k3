# P414 — the oriented-matroid 5-set rule (Φ_OM) at k = 4: it closes about half the edge-rule gap, never exceeds k², and agrees with Duet's code; k ≥ 5 not reached (2026-12-12, 13:40–14:16 PT, Opus 5.5)

**Status: UNREVIEWED.** Prereg `math-lab/g1arch/prereg11.txt`: P414 at 13:40; NOTE at 13:43 (objective sign bug, fixed before any result); NOTE 2 at 13:59 (rescoped to k = 4); RESULT at 14:16.
- Code and logs: `math-lab/p414/p414_code_logs.tar.xz` (SHA256 c0e7815c…a57a), extracted in `math-lab/p414/`. Duet's five scripts are in `p414/duet/` (only the path line changed).
- Summary: `p414/sum414.py` → `p414/out/sum414.log`.
- Context: records/4 (literature check) and records/5 (Duet's deep read).

## Method
- **Φ_OM** = max over signs η on *all* circuits (4-sets) of Σ over crossing pairs ι·η, subject to: on every 5-set the five circuit signs form one of the 10 realisable patterns. This is the Las Vergnas localization rule in dual form (BSY Lemma 2.6(2)), i.e. η ranges over all uniform oriented-matroid liftings.
- **Exact tables:** the five Cramer dependencies are written in a basis of their 2-dimensional span with Fractions. A pattern is allowed iff its signed vectors lie in an open half-plane.
- **Solver:** MILP (HiGHS) with 22 no-good rows per 5-set. Floating point; not an exact certificate.

## Results (`p414/out/sum414.log`)
**Controls:**
- **Tables:** 1 mismatch in 50 against 2,000 random heights. The diagnostic (`c5diag414.py`) shows it is a thin cell the sampling missed; with 200,000 more heights, seen = table.
- **Random heights per path:** 200 each, and every 5-set table is obeyed (0 violations everywhere).
- **Theorem C k = 3, 4, 5:** Φ_OM = k². The configurations are the alternating oriented matroid.
- **Zero-gap paths:** on 10 P407 k = 4 paths, Φ_OM = Φ_true.

**The 36 k = 4 gap paths** (Φ_edge = Φ_true + 2 on each; 20 P408 paths with U > k² and 16 from P413):

| | paths |
|---|---|
| Φ_OM = Φ_true (gap closed) | 19 |
| Φ_OM = Φ_edge = Φ_true + 2 (gap stays) | 17 |
| Φ_OM > Φ_edge | 0 |
| Φ_OM > k² | 0 |
| OM optimum violates the edge rule | 0 |

So the 5-set rule closes 38 of the total gap of 72 (53 %).

**Duet's scripts, rerun:**
- **t1:** the 3-element form equals the 10-pattern form on 300 sets.
- **t2:** across 60 six-vector configurations, no oriented-matroid lifting violates the edge rule.
- **t2b:** 140 realisable of 144–160 OM liftings for 6 vectors, and 5,460 of 6,902–8,260 for 7 vectors.
- **t3** (k = 3, 4, seed 7, n 6; 26 configurations) with exact Φ_true from lib15 (`duet414.py`):
  - Duet's height-MILP Φ_true equals the exact value on all 26;
  - our Φ_OM equals Duet's Φ_OM on all 26;
  - Φ_OM = Φ_true on all 26, while Φ_edge is higher on 5.
- **Not reproduced:** the numbers in Duet's deep-read table. Its "k = 3 sphere3: Φ_OM 7" is 5 here for the same name and seed, and its "k = 4 pert0.3_1" has U = 16 there but U = 4 here. The configurations or the code version must differ. Its "OM sits 2 above true" cases are therefore not confirmed on its own configurations. They are confirmed on our 17 paths, with exact Φ_true.

**k ≥ 5:** the no-good MILP found no feasible point within 300 s on any instance tried, including easy controls. Not evaluated; it needs a stronger formulation.

**Predictions:** (1) MET. (2) MET at k = 4. (3) Half the gap closed: MET narrowly (53 %); Φ_OM = Φ_true on ≥ 2/3: FAILED (19 of 36). (4) MET at k = 4. (5) MET (26/26).

## Reading
- **The 5-set rule is a genuinely tighter relaxation than the edge rule**: it never exceeds Φ_edge, and its optima always obey the edge rule (with Duet's t2, evidence that the 5-set rule implies the edge rule). It closes about half the gap at k = 4.
- **On 17 of 36 gap paths, abstract (non-realisable) liftings still beat every real height assignment by 2.** So (E′) "Σ ι η ≤ k² over all OM liftings" is a strictly stronger statement than R1\*, but it held at k² on everything tested, including Theorem C.
- **Target choice for a proof:**
  - (E′) has the classical structure behind it (Las Vergnas rule, lexicographic liftings), and its relaxation is tighter than (E);
  - (E) has much more evidence (k up to 10).
  - Both are open.
- **Next (proposed):** a stronger Φ_OM formulation for k ≥ 5, e.g. a sign-change encoding of the 5-set rule with a realisable warm start, or a lift-and-check loop over crossing-pair patterns. Then test (E′) on the P408 k = 5, 6 paths and K6.
