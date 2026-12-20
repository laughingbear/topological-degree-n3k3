# n = 4: a heptagon gains on average at most 3/2 per column — the topological degree on a cyclic 4-polytope is at most (3/20)V² + O(V) (2026-12-17)

> **Status:** cold-reviewed. The mathematics was reviewed in batch 42 (CONFIRMED; no critical or moderate error; wording fixes
> applied), the write-up in batch 44 (CONFIRMED WITH FIXES, applied). The referees' reports, scripts and logs are in
> [referee/](referee/).

*(Update 2026-12-19, later: the forty-fifth addendum improves this to 23/168 ≈ 0.1369;
[n4-skip-planes-23-168/](../n4-skip-planes-23-168/README.md). Update 2026-12-20: the forty-sixth addendum improves it to
(497 − 5√265)/3072 ≈ 0.13529; [n4-balanced-tilt/](../n4-balanced-tilt/README.md).)*

*(Update 2026-12-19: the constant 3/20 is superseded. The forty-fourth addendum proves |deg| ≤ (9/64)V² ≈ 0.1406·V² for every V, by
a different method (lune identities on S³); see [n4-self-lune-9-64/](../n4-self-lune-9-64/README.md). U38(V) remains the better
bound for V ≤ 16 and V = 18, and equals ⌊9V²/64⌋ at V = 17, 20 and 21. The statement that 3/20 is the best constant for heptagon
blocks (§5) is unaffected.)*

Thirty-eighth addendum. It completes the heptagon blocks of Addendum 37 ([n4-heptagon-blocks/](../n4-heptagon-blocks/README.md)).
Addendum 37 bounded a heptagon's windows by a finite table whose best ratio was 23/14 per column. Here the heptagon's window value is
bounded for **every** length at once, at the rate **3/2**, by a finite certificate: a partition of all heptagon sign patterns into
cubes, each with an integer potential, every one of them checked by a SAT solver with a DRAT proof checked by drat-trim. This improves
the constant of Theorem 37.1 from 23/140 ≈ 0.1643 to **3/20 = 0.15**. The rate 3/2 is optimal for the relaxation used (§5), so 0.15 is
the best constant heptagon blocks can give by this method. It is still above the conjectured 1/8. No novelty is claimed. Found with
Claude.

## 1. Statement

Notation as in Addendum 37, §2: the **window value** L(k) is the largest total gain of k consecutive columns of a heptagon in the
**span-1 relaxation** (sign maps χ on the 4-subsets satisfying the 3-term Grassmann–Plücker relations of every 6-subset of each 9-set
{h₀, …, h₆, c_{q−1}, c_q}; column points +C_j; rows h_r h_{r+1}, r = 1, …, 5; sinks relative to h₀). It bounds every real window.

**Theorem 38.1 (window rate).** For every k ≥ 1,

    2·L(k) ≤ 3k + 5,     i.e.  L(k) ≤ ⌊(3k + 5)/2⌋.

The constant 5 is attained: 2·L(9) = 3·9 + 5 and 2·L(11) = 3·11 + 5 (Addendum 37's models).

**Theorem 38.2.** Take any vertex map on the boundary complex of the cyclic polytope C(V,4), V ≥ 7, with 0 outside the convex hull of
the image of every facet; in particular, any map in general position. Then |deg| ≤ U38(V), where U38 is Addendum 37's U7 computed
with G(k) = min(G₃₇(k), ⌊(3k + 5)/2⌋), G₃₇ being Addendum 37's G (the subadditive closure of Proposition 37.4) (`u7_rate.py`), and

    |deg| ≤ U38(V) ≤ (3/20)V² + V/20 + 17/5     for every V ≥ 7.

- U38(V) ≤ U7(V) (Theorem 37.1) for every V ≥ 7, since G ≤ G₃₇; and U38(V) < U7(V) for every V ≥ 23, because the t = 0 block has
  k = V − 8 ≥ 15 and G(k) < G₃₇(k) for every k ≥ 15 (checked to k = 5000; beyond k = 400, G₃₇ grows by 23 per 14);
- U38(V) < ⌊(V − 4)(V + 1)/6⌋ (Theorem 27.1) for every V ≥ 25 (Theorem 37.1 needed V ≥ 46). From V = 41 on the closed form alone suffices; the range 25 ≤ V < 41 is checked directly by `u7_rate.py`.

| V | U38(V) | Theorem 37.1: U7(V) | Theorem 27.1 | conjectured maximum D(V) at odd V | U38(V)/V² |
|---|---|---|---|---|---|
| 25 | 90 | 91 | 91 | 66 | 0.1440 |
| 46 | 313 | 327 | 329 | — | 0.1479 |
| 61 | 554 | 585 | 589 | 435 | 0.1489 |
| 101 | 1526 | 1634 | 1649 | 1225 | 0.1496 |
| 201 | 6056 | 6553 | 6632 | 4950 | 0.1499 |
| 1001 | 150296 | 164199 | 166499 | 124750 | 0.1500 |
| 20000 | 59999996 | 65705999 | 66656666 | — | 0.1500 |

(D(V) = (V − 1)(V − 3)/8, attained at every odd V; [n4-same-sign/](../n4-same-sign/README.md).) Like Theorems 27.1 and 37.1, this
is about cyclic polytopes only.

**Proof of Theorem 38.2 from Theorem 38.1.** Addendum 37's proof (Lemma 37.2, the block cut; Lemma 37.3, splitting; the mirror) uses
only upper bounds on L(k) for k = V − 5t − 8 ≥ 1. Theorem 38.1 is such a bound for every k. G = min(G₃₇, ⌊(3k + 5)/2⌋) is a
valid bound, being the minimum of two valid bounds. It is also closed under splitting: 2G(a) ≥ 3a + 3 for every a, so any split
costs at least (3k + 6)/2 > G(k). (As a consistency check, ⌊(3k + 5)/2⌋ is never below a value of Proposition 37.4, which are
attained.) With G(k) ≤ (3k + 5)/2 and the
leftover ≤ 6,

    U38(V) ≤ h(B) := Σ_{t<B} [ (3(V − 5t − 8) + 5)/2 + 6 ] + 6 = B(3V − 7)/2 − (15/4)B(B − 1) + 6,    B = ⌊(V − 4)/5⌋.

h′(B) = (3V − 7)/2 − (15/4)(2B − 1) equals 25/4 > 0 at B = (V − 4)/5, so h is increasing on [0, (V − 4)/5] and
U38(V) ≤ Q(V) := h((V − 4)/5) = (3/20)V² + V/20 + 17/5. Against Theorem 27.1: (V − 4)(V + 1)/6 − 2/3 − Q(V) = V²/60 − 11V/20 − 71/15 > 0
for V ≥ 41. `u7_rate.py` checks all of this in exact arithmetic (about 70 s). ∎

Consequences for the table of Proposition 37.4: ⌊(3k + 5)/2⌋ equals the published L(k) at k = 2, 4, 6, 8, 9, 10, 11, 12 and 14.
With the lower bounds L(13) ≥ 22 and L(15) ≥ 25 stated in Addendum 37, §3–4 (not re-checked in batch 42 or here), it gives
L(13) = 22 and L(15) = 25.

## 2. The certificate

**Classes.** Fix a list FS of triples T ⊂ {h₀, …, h₆}. The *class* of a column point c is the vector of signs χ(T ∪ {c}), T ∈ FS.
Four levels are used: FS11 (the fan signs (0,1,2), (0,2,3), (0,3,4), (0,4,5), (0,5,6), plus (0,1,6), the consecutive triples
(1,2,3), (2,3,4), (3,4,5), (4,5,6), plus (0,2,5)); FS13 = FS11 + (0,2,4), (0,3,5); FS19 (the 15 triples containing h₀ and the 4
consecutive ones); FS35 (all 35 triples: the exact state of the column point).

**Cubes.** The 2³⁵ sign vectors of the heptagon (its 35 signs χ(S), S ⊂ {h₀, …, h₆}) are split by a binary tree into *cubes*
(partial assignments). A leaf records its cube, its level FS and an integer potential φ ≥ 0 on classes (0 on classes not listed).

**Leaf condition.** For every sign map on the 126 4-subsets of nine points {h₀, …, h₆, J, K} satisfying all 3-term GP relations of
all 6-subsets, whose heptagon signs satisfy the cube,

    2·gain(J, K) − 3 + φ(class of J) − φ(class of K) ≤ 0.

**Soundness (Theorem 38.1 from the leaves).** Take a span-1 window with heptagon H and column points c₀, …, c_k. By Lemma S
below we may assume χ(0,2,3,4) = + on H; then H lies in exactly one leaf of pp or pm (the two files partition that half; §3). Column q, restricted to {h₀, …, h₆, c_{q−1}, c_q} and relabelled in
order, is a 9-point map as above with heptagon in that cube, and its gain is the window's column gain. The class of c_q is the same
whether c_q is read as K of column q or as J of column q + 1 (it is a function of the signs χ(T ∪ {c_q}) alone). Summing the leaf
condition over q = 1, …, k telescopes:

    2·(window gain) ≤ 3k + φ(c_k) − φ(c₀) ≤ 3k + max φ = 3k + 5.

The start and the end are free; nothing else is assumed about the window. Merging states into classes and quantifying over every
heptagon of a cube can only add walks, never remove one, so any certificate found is valid. ∎

**Lemma S (reversal symmetry).** Reverse the order of the column points and negate χ. This maps span-1 windows to span-1 windows with the same
gain (column q becomes column k + 1 − q with the same sinks and signs; the replacements of entries 2 and 3 swap roles), and it maps the heptagon H to −H,
which flips χ(0,2,3,4). So the maximum over heptagons with χ(0,2,3,4) = − equals the maximum over those with χ(0,2,3,4) = +, and a
certificate for the + half proves Theorem 38.1. Proof by hand in `referee/REPORT.md`, §C5; numerical test on 127 windows (all span-1
relations of the window), with a control: without the negation, 0 of 69 sampled windows pass, and the column-gain identity fails in all 24 with non-zero gain.

## 3. The files and their verification

| file | root cube | leaves | GP heptagons covered | max φ | depth (cube length, incl. the 2 root signs) | levels FS11 / 13 / 19 / 35 | verification |
|---|---|---|---|---|---|---|---|
| `certificate/leaves_3_2_pp.jsonl.gz` | χ(0,2,3,4) = +, χ(0,1,2,3) = + | 13,815 | 871,680 | 5 | 8–34 | 13,699 / 24 / 32 / 60 | 691 / 691 batches UNSAT + `s VERIFIED` (twice) |
| `certificate/leaves_3_2_pm.jsonl.gz` | χ(0,2,3,4) = +, χ(0,1,2,3) = − | 4,973 | 871,680 | 5 | 9–28 | 4,936 / 17 / 2 / 18 | 249 / 249 (twice) |
| `certificate/leaves_3_2_mp.jsonl.gz` | χ(0,2,3,4) = −, χ(0,1,2,3) = + | 4,779 | 871,680 | 5 | 9–31 | 4,735 / 21 / 3 / 20 | 239 / 239 (referee; twice) |
| `certificate/leaves_3_2_mm.jsonl.gz` | χ(0,2,3,4) = −, χ(0,1,2,3) = − | 16,222 | 871,680 | **6** | 9–32 | 16,099 / 25 / 33 / 65 | 812 / 812 (main session) |

- sha256 of the uncompressed files: mm `28df47301cb1658b36bcd02da1e4d7e422dd266c83ca7f838ce69def86e2bd89`, pp `6a19abf0d5a8e010dd4c0b6287516e25c8e59ada1792bcdc18442245e7d6a5ec`, pm `0a2f46b73c3bab58e7d3231ae0d60d957bfcefb5d5f17ea4f84b634ae00c4e8d`, mp `86699eeabe0d512439dc86ec99b09d3b1abf56c5d971f0f2802cab07aca45da8`.
- **pp + pm** cover the half space χ(0,2,3,4) = + exactly; with Lemma S they prove Theorem 38.1.
- **mp + mm** are direct certificates for the other half, without Lemma S, found by the same search. In mm the search ended with
  max φ = 6 in two leaves, so on that quarter the direct certificate gives 2·gain ≤ 3k + 6; the four files together prove
  2·L(k) ≤ 3k + 6 **without Lemma S**, and Theorem 38.1 (+5) uses pp + pm and Lemma S. The mm file was verified after the
  write-up review (812 of 812 batches UNSAT + `s VERIFIED`, partition OK, the project checker unchanged, the batch-42 solver
  builds; logs in `verify_logs/mm/`); it has not been re-checked by a referee.
- 3,486,720 = the number of GP heptagons (sign vectors satisfying the heptagon's own GP relations); each quarter holds a quarter of
  them, and each of these is in exactly one leaf (checked). Leaves whose cube contains no GP heptagon (2,295 in pp, 530 in pm, 600 in
  mp, 2,722 in mm) are kept; their UNSAT is trivial.

**Checker** (`src/verify_leaves.py`, using `src/col9.py` for the 9-point GP clauses and sink literals). For each batch of 20 leaves it
writes one CNF "some leaf of the batch has a 9-point map violating its condition", solves it with CaDiCaL (rel-2.1.3, f13d744) writing
a DRAT proof, and checks the proof with drat-trim (2e3b2dc). It also checks that the leaves form an exact partition of the root cube
(split-tree check). Re-check one file (batches of 20; about 50 core-minutes for pp and 10–30 for pm or mp; the optional arguments
FIRST LAST check a range of leaves, so a file can be split into chunks; proofs are deleted after checking; set
PYTHONDONTWRITEBYTECODE=1 to keep src/ clean):

    gunzip -k certificate/leaves_3_2_pm.jsonl.gz
    PYTHONPATH=src python3 src/verify_leaves.py certificate/leaves_3_2_pm.jsonl vdir PATH/TO/cadical PATH/TO/drat-trim 20

The checker needs only the Python standard library (it writes plain DIMACS). `verify_logs/` has the original runs' logs (pp, pm:
the author's run; mp: the referee's run). The checker imports `col9.py` from the search code; the referee's independent encoder (§4)
covers this. The checker reads the class lists from the header; any list gives a sound certificate, because a class only has to be
a function of the column point's state.

**Search** (`src/tree.py`; not part of the proof). A lazy longest-path search with an incremental SAT oracle on one column: start
with φ = 0, ask for a column that violates the leaf condition, raise φ at its K-class, repeat; when φ passes a trigger, split the cube
on a heptagon sign taken from a refuting walk, or move the cube to the next FS level. Search parameters only affect the cost; the
checker sees only the final files. The pp and pm files took about 1.5 core-hours, the mp file about 25 core-minutes.

## 4. Checks by the referee (batch 42, `referee/REPORT.md`)

- **Re-run of the checker** on pp and pm with the referee's own builds of CaDiCaL and drat-trim (same commits, built from source, not
  the shipped binaries): 940 of 940 batches UNSAT + `s VERIFIED`; partitions exact (own independent check: pairwise disjoint cubes of
  total volume exactly 1/4 each; every GP heptagon in exactly one leaf).
- **Independent encoder** (`referee/scripts/my9.py`, written from the definitions; validated on 300 real integer configurations, where
  every GP relation holds as a determinant identity): 184 of 184 sampled leaves UNSAT with verified DRAT proofs, including all 78 FS35
  leaves and all 12 leaves of maximal depth; on mp, 41 of 41. **Non-vacuity:** with 3 lowered to 2 (so a tight edge counts as a
  violation) the same CNFs are SAT for every non-empty leaf (172 of 172), and every model, decoded from scratch, is a GP map in the cube
  with an edge exactly tight. So the encoding is neither vacuous nor slack.
- **Exact chains:** for three heptagons the full exact chain (all 35 state signs; 55–59 million edges each) satisfies the leaf
  condition of the heptagon's leaf on every edge, with maximum exactly 0.
- **Tampering:** φ lowered by 1 at a tight edge, φ raised, a shortened class list, a widened cube, a deleted, flipped or duplicated
  leaf: every tampered file is rejected, by the project checker and by the referee's.
- **Below 3/2 the method must fail, and it does** (§5): the checker rejects the potentials ×10 at rate 29/20 and accepts them at
  30/20; the search returns a refuting walk at 29/20.
- **The statement is the one Addendum 37 needs:** span-1 relaxation, free start, +C_j, rows 1–5, sinks relative to h₀; the U7
  arithmetic and the closed form were recomputed independently (`referee/scripts/u7_new.py`).

## 5. 3/2 is the rate of the relaxation

The referee found explicit periodic span-1 windows (the state of the last column point equals that of the first) in the covered half:
heptagon 23804157237 with two columns of gains (3, 0), and heptagon 21295764907 with four columns of gains (2, 0, 1, 3)
(the sign maps are in `referee/cycles/`; format: k, gains, heptagon mask, χ on sorted 4-subsets with points 0–6 = heptagon and
7, …, 7 + k = column points. Checked in `referee/logs/c4_cycles.log`, and again in the write-up review with separate code: all
2,520 and 5,040 GP relations hold, the gains are as stated, and the last state equals the first). Repeating a cycle gives windows of every length, so L(2m) ≥ 3m and the
span-1 relaxation of the heptagon has rate exactly 3/2. Hence:

- 3/20 is the best constant that heptagon blocks with span-1 window bounds can give; going further needs other information
  (stronger window relations than span-1, such as all-GP windows or realizability; more polygons per block; or the whole
  polygon at once). Whether all-GP windows also have rate 3/2 is not known.
- Any certificate at a rate below 3/2 must fail on these cubes. The leaves of this release are exactly tight along both cycles.

## 6. Remarks

1. **What is used.** Addendum 37's block cut, Lemma 23.1(a), the splitting lemma and the mirror (negating χ); Lemma S; and the
   two leaf files pp and pm (mp and mm are a redundant direct check of the other half, at +6).
   Nothing about real attainment is claimed. The bound is the span-1 relaxation's; real windows may be smaller.
2. **Not claimed.** Nothing about non-cyclic polytopes and nothing about the exact maximum; 3/20 is what this method gives, not a
   conjecture about the truth (conjecturally 1/8, attained by the torus polygons).
3. **Search history.** The certificate was found by a Claude subagent; a cruder product quotient (heptagon signs × state signs) and
   fixed small state sets failed (78 leaves need the full 35-sign state). These failures are documented in the project record, not here.

## 7. Files

- `README.md` (this file); `u7_rate.py` (G, U38, comparisons with Theorems 27.1 and 37.1, the closed form; exact arithmetic, about
  70 s) and its output `u7_rate.log`;
- `certificate/`: the leaf files (gzipped JSON lines; header: P = 3, Q = 2, FSLIST (5 levels; level 0, 10 triples, is unused and
  is also the header's `FS`; levels 1–4 are FS11, FS13, FS19, FS35), root cube; one leaf per line: `cube` (signed variable numbers
  of the 4-subsets of 0..8 in lexicographic order, 1-based), `fs` (level index), `phi` ([class bitmask, value] pairs), `nH` (number
  of GP heptagons));
- `src/`: `col9.py` (9-point GP clauses, sink literals, gain), `verify_leaves.py` (the checker), `tree.py` and `quot.py` (the search;
  needs python-sat and numpy),
  `below_check.py` (search on one exact chain at a given rate), `lemmaS_check.py` (the author's numerical check of Lemma S on 3,000
  sampled 9-point maps);
- `verify_logs/pp`, `verify_logs/pm` (author's checker runs), `verify_logs/mp` (referee's run), `verify_logs/mm` (main session's
  run, two lanes; batch logs only);
- `referee/REPORT.md` (batch 42), `referee/REPORT-writeup.md` (batch 44), `referee/scripts/` (independent encoder `my9.py` and its
  tests, partition check, cycle search, tamper tests, Lemma S tests, U7 recomputation), `referee/logs/`, `referee/cycles/` (the two
  periodic windows of §5). The scripts keep the referee's working paths and are not runnable as shipped. The report also cites
  working files that are not included (per-chunk logs `c3a/`, `c3b/results.jsonl`, the `c3c/` chain outputs, `rate_ref_dump.c`,
  `run_c3a.sh`, `c3b_ctrl_unsat_detail.log`, `c7_threshold_theirs.log`); their summaries are in `referee/logs/`. In
  `c4_checker_rates.log`, "partition FAILED" is expected (single-leaf test files);
- `SHA256SUMS`.

## 8. Review

The cold review (batch 42, 2026-12-17) confirmed every item: soundness, the checker line by line, the re-run, the independent
encoder, the exact chains, the tamper and below-3/2 controls, Lemma S by hand, and the constant (wording fixes only, applied here).
The write-up review (batch 44, `referee/REPORT-writeup.md`) re-checked every number of this README, re-ran the checker on pm and
mp (249/249 and 239/239, identical CNFs and proof sizes), checked the partitions independently and re-checked the two §5 windows.

## 9. References inside this repository
Block cut, splitting, Proposition 37.4, Theorem 37.1: [n4-heptagon-blocks/](../n4-heptagon-blocks/README.md) (Addendum 37).
Theorem 27.1: [n4-pentagon-blocks/](../n4-pentagon-blocks/README.md). Lemma 23.1: [n4-window-law/](../n4-window-law/README.md).
Sinks: [n4-pentagon-chain/](../n4-pentagon-chain/README.md). D(V): [n4-same-sign/](../n4-same-sign/README.md).
