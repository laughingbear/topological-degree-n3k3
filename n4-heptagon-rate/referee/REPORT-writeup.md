# Write-up review of Addendum 38 (`n4-heptagon-rate/`), 2026-12-17

Cold write-up referee, cloud container. Inputs: `/home/claude/review44/docs` (read-only; `sha256sum -c docs.SHA256SUMS` all OK at
start and at end, no `__pycache__` written into docs). Work: `/home/claude/review44/work` (scripts `scripts/`, logs `pm/`, `mp/`,
`u7_rate.rerun.log`). Solvers: the batch-42 builds CaDiCaL rel-2.1.3 (f13d744) and drat-trim (2e3b2dc). All jobs `nice -n 19`,
each under 7 min. No network, no edits under docs/.

## Verdict table

| Item | Verdict |
|---|---|
| **W1 Numbers and claims** | **CONFIRMED WITH FIXES (minor).** Every number in README.md and the front-page entry matches my recomputation, the logs and the batch-42 report. One front-page sentence attaches the V ≥ 23 threshold to the closed form, which only drops below Theorem 37.1 at V = 40 (E1). |
| **W2 Mathematics as written** | **CONFIRMED WITH FIXES (wording).** Theorem 38.1, the soundness argument, Lemma S and the reduction 38.2 ⇐ 38.1 are correct. G = min(G₃₇, ⌊(3k+5)/2⌋) is valid and subadditive-closed for every k, though the README's stated reason does not follow (E5). Three wording problems: the front-page optimality claim is unqualified (E1); the soundness paragraph does not restrict H to the covered half (E4); "the three leaf files" in §6 (E8). Nothing from A37 is misquoted. |
| **W3 Release integrity** | **CONFIRMED WITH FIXES.** SHA256SUMS: 79/79 OK, and every file except SHA256SUMS itself is listed. Uncompressed sha256 match the README. pm re-checked as the README says: **249/249 batches UNSAT + `s VERIFIED`, partition OK, max φ 5**. Every CNF hash and every proof size is identical to the author's log. I also re-checked mp: **239/239**, identical to the referee's log. Two problems: README §8 points to a file that does not exist yet (E2), and the §5 witnesses are not shipped (E3). No secrets. |
| **W4 Wording and house style** | **FIXES SUGGESTED** (E6–E16). Status line, "No novelty is claimed", "Found with Claude" and the section structure are present. |

**Overall: publishable after the fixes below.** E1–E3 are moderate. All others are minor or info. None affects the
mathematics.

## What I ran

| run | what | time |
|---|---|---|
| `u7_rate.py` (in docs, `PYTHONDONTWRITEBYTECODE=1`) | all asserts pass; output **byte-identical** to the shipped `u7_rate.log` | 67 s |
| `scripts/extra_u7.py` | extra arithmetic (below) | ~70 s |
| `scripts/stats.py` | decompress all 3 files, recount everything in the §3 table | ~20 s |
| `scripts/mypart.py` | own partition check: bitmask pairwise disjointness and exact volume, all 3 files | ~1 min |
| `src/verify_leaves.py` on pm | README command, batch 20, run in 8 chunks of ≤ 773 leaves (FIRST/LAST args) on 2 lanes | 1,002 s total chunk wall ≈ 17 core-min |
| `src/verify_leaves.py` on mp | same, 4 chunks | 1,088 s ≈ 18 core-min |
| `scripts/mycycle.py`, `scripts/mytight.py` | own re-check of the two §5 periodic windows from the README definitions | seconds |

Another job was running on the container's second core at the same time, so my timings are inflated: a verification of
`leaves_3_2_mm.jsonl` that I did not start and did not touch. The checker ran from a byte-identical copy of `src/`
(`diff -r` clean). That way no `__pycache__` was written into docs.

## W1 — numbers

**u7_rate.py.** All asserts hold. Every printed value equals the shipped log.

| README claim | check |
|---|---|
| Table rows V = 25, 46, 61, 101, 201, 1001, 20000: U38, U7, Thm 27.1, ratio | all equal the log. Ratios round correctly (0.14792 → 0.1479, etc.). |
| D(V) = (V−1)(V−3)/8 | 66, 435, 1225, 4950, 124750 correct |
| U38 < U7 for V ≥ 23 (first strict at 21) | log; = at V = 7..20 and 22 |
| U38 < Thm 27.1 for V ≥ 25 | log (max failure V = 24) |
| Thm 37.1 needed V ≥ 46 | A37 u7.py `max(bad) == 45` |
| h(B) = B(3V−7)/2 − (15/4)B(B−1) + 6 | re-derived by hand. Σ_{t<B}[(3(V−5t−8)+5)/2 + 6] = Σ[(3V−7)/2 − 15t/2]. |
| h′((V−4)/5) = 25/4 | by hand: (3V−7)/2 − 3(2V−13)/4 = 25/4. h is concave, so it is increasing on [0, (V−4)/5]. |
| h((V−4)/5) = (3/20)V² + V/20 + 17/5 | asserted at 33 points; a quadratic identity, so 3 points suffice |
| (V−4)(V+1)/6 − 2/3 − Q = V²/60 − 11V/20 − 71/15 > 0 for V ≥ 41 | identity checked. Largest root ≈ 40.08. ⌊(V−4)(V+1)/6⌋ ≥ x/6 − 1/3 in fact (residues 0, 2 mod 6), so −2/3 is safe. |
| ⌊(3k+5)/2⌋ = published L(k) at k = 2,4,6,8,9,10,11,12,14 | correct |
| max_k G38(k) − 3k/2 = 5/2 | correct |

Additional findings from `extra_u7.py`:
- min_k 2·G38(k) − 3k = 3 (k ≤ 3000; beyond 400, G37 has slope 23/14). Hence G38 is subadditive-closed for every k (E5).
- G38(k) < G37(k) for every k ≥ 15 (checked to 5000, and for all k by the slope). The t = 0 term alone gives U38 < U7 for every
  V ≥ 23, all V (E6).
- The closed form Q(V) is below U7(V) only from V = 40 on, and below Theorem 27.1 also only from V = 40 on (Q(23) = 83.9 against
  U7(23) = 76) (E1).

**§3 table** (my own count from the decompressed files):

| file | leaves | other lines | depth (cube length incl. 2 root literals) | #max-depth | fs 1/2/3/4 | min/max φ | Σ nH | nH = 0 | batches of 20 |
|---|---|---|---|---|---|---|---|---|---|
| pp | 13,815 | 0 | 8–34 | 4 | 13,699/24/32/60 | 1/5 | 871,680 | 2,295 | 691 |
| pm | 4,973 | 0 | 9–28 | 8 | 4,936/17/2/18 | 1/5 | 871,680 | 530 | 249 |
| mp | 4,779 | 0 | 9–31 | 8 | 4,735/21/3/20 | 1/5 | 871,680 | 600 | 239 |

All of these match the README. 78 FS35 leaves in pp + pm, and 12 of maximal depth, match §4. 940 = 691 + 249. 18,788 =
13,815 + 4,973 (front page). 3,486,720 / 4 = 871,680. Uncompressed sha256 equal the README's three lines. The headers have
P/Q = 3/2 and roots [22,1], [22,−1], [−22,1]. var 22 = (0,2,3,4) and var 1 = (0,1,2,3) in col9's lexicographic numbering. FSLIST
has **5** levels: level 0 = the 10 triples without (0,2,5), unused, and the header's `FS` key is that level. Levels 1–4 are FS11,
FS13, FS19 and FS35 exactly as §2 describes them (FS19 = the 15 triples through h₀ + the 4 consecutive ones).

**Own partition check** (`mypart.py`, independent of the project's split-tree check). All three files: literals are distinct
heptagon variables; every cube lies inside its root; **0 overlapping pairs** (bitmask test over all pairs); total volume
**exactly 1/4** of 2³⁵ = the root volume. So each file is an exact partition of its quarter. I did not recount the GP heptagons:
H.bin is not shipped. Σ nH = 871,680 per file is consistent with the referee's count.

**Verification counts.** pm, mine: 249/249 UNSAT + `s VERIFIED`, partition OK, max φ 5. Its batch starts, CNF sha (first 16 hex)
and proof bytes are identical to `verify_logs/pm` in all 249 batches. Total proof bytes are 492,491,581, the figure in the
referee's report. mp, mine: 239/239, identical CNF hashes and proof bytes to `verify_logs/mp`. The §4 and §5 figures match
`referee/logs`: 940/940; 184/184; 172 SAT controls with edge value 0; 41/41 on mp; tamper T1–T7; checker SAT at 29/20 and UNSAT
at 30/20 on both cycle leaves; below_check WALK at 29/20.

**§5 witnesses, re-checked independently** (`mycycle.py`, `mytight.py`, my own code from the README definitions). They are the
referee's `c4/cycle_k2_T3_s1.json` and `cycle_k4_T6_s5.json`, which are not in the release (E3).
- k = 2: 2,520 GP relations, 0 violated. Gains [3, 0], periodic (all 35 state signs equal), χ(0,2,3,4) = χ(0,1,2,3) = +. The
  lexicographic heptagon mask is 23804157237, as in the README.
- k = 4: 5,040 relations, 0 violated. Gains [2, 0, 1, 3], periodic, mask 21295764907.
- Against the pp leaves #3916 and #12242: φ along the cycles is [0,3,0] and [3,4,1,0,3]. Every edge value 2g − 3 + φJ − φK = 0,
  so the cycles are exactly tight, as stated.

## W2 — mathematics as written

- **Theorem 38.1 and soundness:** correct. Leaf condition = checker's Q·gain − P + φ(J) − φ(K) ≤ 0, φ ≥ 1 on listed classes
  (asserted by the checker), telescoping with max φ = 5. Class consistency holds because the class depends only on χ(T ∪ {c}).
  Gap in wording: see E4.
- **Lemma S:** the paragraph is a correct sketch, and the full hand proof is in referee/REPORT.md §C5 (that section exists). The
  numerical claims match the logs: 127/127, and the control 0 of 69 windows pass, with 24 failing at non-zero gain. Wording: E10.
- **38.2 ⇐ 38.1:** correct. A37's U7 uses L only as an upper bound at k_t = V − 5t − 8 ≥ 1 (Lemma 37.2). The min of two valid
  upper bounds is valid, and no closure is needed for validity. Closure holds for every k because 2·G38(a) ≥ 3a + 3 for all a,
  so any split costs ≥ (3k + 6)/2 > ⌊(3k + 5)/2⌋ ≥ G38(k). The README's "never below a value of Proposition 37.4, so … valid and
  closed" does not follow. The u7_rate.py comment is also wrong: G38(1) = 3 < ⌊8/2⌋ (E5). The leftover bound ≤ 6, B, λ and
  "Lemma 37.2/37.3/Prop 37.4/Theorem 37.1/Lemma 23.1(a)" are all quoted correctly from A37.
- **§5:** shows exactly what the periodic span-1 windows give: L(2m) ≥ 3m, so the span-1 rate is 3/2, and no potential
  certificate (any cube or quotient containing these heptagons) below 3/2. In README §1 and §5 the claim is qualified ("by this
  method", "with span-1 window bounds"). On the front page it is not (E1). The windows are span-1 only, so whether all-GP or real
  windows also have rate 3/2 is open (E16).
- **Unreviewed material presented as reviewed:** none, apart from L(13) = 22 and L(15) = 25, which the README already flags (E9).

## W3 — release integrity

- `SHA256SUMS`: 79 entries, all OK. It covers every file except itself.
- README file list (§7) matches the folder: certificate ×3, src ×6, verify_logs pp/pm/mp, referee REPORT + 11 scripts + 16 logs,
  u7_rate.py + .log.
- The reproduce command works as written. The checker uses only the standard library and needs the two binaries. tree.py and
  quot.py need python-sat and numpy (lemmaS_check.py also needs python-sat). tree.py takes H.bin optionally ('-'), so the search
  runs without it.
- The referee scripts hard-code `/home/claude/review42/...`. They are documentation of the review and are not runnable as
  shipped (E15).
- No keys, tokens or personal paths. The only absolute paths are cloud-container paths, in mp/*.out and the referee scripts.
  Largest file: pp.jsonl.gz, 3.1 MB. Folder: 6.3 MB.
- Problems: E2 (dangling `referee/REPORT-writeup.md`), E3 (witnesses), E11 (timing).

## Findings and exact fixes

**E1 (moderate) — front page: closed form attached to the wrong threshold; optimality unqualified.**
"is at most (3/20)V² + V/20 + 17/5, better than the constant 23/140 … from V = 23 on" reads as if the closed form beats Theorem
37.1 from V = 23. It only does from V = 40 (Q(23) = 83.9 against U7(23) = 76); the V ≥ 23 threshold is U38's. Separately, "so 3/20
is the best that heptagon blocks can give" drops the qualification. Replace the whole entry with:

> **New (2026-12-17, thirty-eighth addendum): heptagon blocks give the constant 3/20.** On a cyclic 4-polytope with V vertices the
> topological degree is at most U38(V) ≤ (3/20)V² + V/20 + 17/5. U38 is below the bound of the thirty-seventh addendum (constant
> 23/140) for every V ≥ 23, and below that of the twenty-seventh (constant 1/6) for every V ≥ 25 (1526 against 1634 and 1649 at
> V = 101). In the span-1 relaxation a heptagon gains on average at most 3/2 per column, on windows of every length
> (2L(k) ≤ 3k + 5). To prove it, the heptagon sign patterns of one half are split into 18,788 cubes, each with an integer
> potential, and every cube is checked by SAT with a DRAT proof checked by drat-trim. A mirror lemma covers the other half, and
> one of its quarters also has a direct certificate. The rate 3/2 is optimal for this relaxation, so 3/20 is the best constant
> that heptagon blocks with span-1 window bounds can give. Cold-reviewed; write-up reviewed. No novelty is claimed. See
> [n4-heptagon-rate/](n4-heptagon-rate/README.md).

**E2 (moderate) — §8 and the status line point to `referee/REPORT-writeup.md`, which is not in the folder.**
Fix: copy this file to `n4-heptagon-rate/referee/REPORT-writeup.md`. Then, after all README edits, regenerate the checksums
from inside the folder:
`find . -type f ! -name SHA256SUMS | sort | xargs sha256sum > SHA256SUMS`, then check with `sha256sum -c SHA256SUMS`. Put the
same review in the status line (E14).

**E3 (moderate) — §5's witnesses are not shipped.** §5 cites `referee/logs/c4_cycles.log`, which only summarizes. The two windows
(sign maps) exist only in the referee's working folder: `cycle_k2_T3_s1.json`, 2.7 KB; `cycle_k4_T6_s5.json`, 4.4 KB. I re-checked
both (W1). Fix: ship them as `referee/cycles/cycle_k2_T3_s1.json` and `referee/cycles/cycle_k4_T6_s5.json`. In §5 replace
"(`referee/logs/c4_cycles.log`; all GP relations re-checked)" with:

> (the sign maps are in `referee/cycles/`; format: k, gains, heptagon mask, χ on sorted 4-subsets with points 0–6 = heptagon and
> 7, …, 7 + k = column points. Checked in `referee/logs/c4_cycles.log`, and again in the write-up review with separate code: all
> 2,520 and 5,040 GP relations hold, the gains are as stated, and the last state equals the first)

Add `cycles/` to the §7 referee bullet.

**E4 (minor) — soundness paragraph does not restrict H to the covered half.** "Take a span-1 window with heptagon H … H lies in
exactly one leaf" is false for H in the uncovered quarter. Replace the first two sentences of "Soundness" with:

> **Soundness (Theorem 38.1 from the leaves).** Take a span-1 window with heptagon H and column points c₀, …, c_k. By Lemma S
> below we may assume χ(0,2,3,4) = + on H; then H lies in exactly one leaf of pp or pm (the two files partition that half; §3).

**E5 (minor) — the stated reason for "valid and closed under splitting" does not follow; the u7_rate.py comment is false.**
In §1, replace "⌊(3k + 5)/2⌋ is never below a value of Proposition 37.4, so G = min(G₃₇, ⌊(3k + 5)/2⌋) is a valid bound and is
closed under splitting." with:

> G = min(G₃₇, ⌊(3k + 5)/2⌋) is a valid bound, being the minimum of two valid bounds. It is also closed under splitting:
> 2G(a) ≥ 3a + 3 for every a, so any split costs at least (3k + 6)/2 > G(k). (As a consistency check, ⌊(3k + 5)/2⌋ is never
> below a value of Proposition 37.4, which are attained.)

In u7_rate.py, replace the comment "(a split a + b costs at least floor((3a+5)/2) + floor((3b+5)/2) >= floor((3k+5)/2))" with
"(2*g38(a) >= 3a + 3 for every a, so a split a + b costs >= (3k+6)/2 > floor((3k+5)/2))". Optionally add
`assert min(2 * g38(k) - 3 * k for k in range(1, 3001)) == 3`. The log is unchanged.

**E6 (minor) — "for every V" claims checked only to 20,000.** In the first §1 bullet, replace "U38(V) < U7(V) (Theorem 37.1)
for every V ≥ 23, and U38(V) ≤ U7(V) for every V ≥ 7 (checked V = 7..20,000);" with:

> U38(V) ≤ U7(V) (Theorem 37.1) for every V ≥ 7, since G ≤ G₃₇; and U38(V) < U7(V) for every V ≥ 23, because the t = 0 block has
> k = V − 8 ≥ 15 and G(k) < G₃₇(k) for every k ≥ 15 (checked to k = 5000; beyond k = 400 G₃₇ grows by 23 per 14);

**E7 (minor) — undefined notation and file format.**
(a) Q(V) is used in §1 but never defined. Change the end of the h(B) sentence to "U38(V) ≤ Q(V) := h((V − 4)/5) = (3/20)V² +
V/20 + 17/5".
(b) In Theorem 38.2, "G₃₇" becomes "G₃₇ (Addendum 37's G, the subadditive closure of Proposition 37.4)".
(c) In §1, after "sign maps": "χ".
(d) Change the §3 table header "depth" to "depth (cube length, incl. the 2 root signs)".
(e) In §7, replace "(gzipped JSON lines; header: rate P/Q = 3/2, FSLIST, root cube; one leaf per line with its cube, level,
potential and number of GP heptagons)" with:

> (gzipped JSON lines; header: P = 3, Q = 2, FSLIST (5 levels; level 0, 10 triples, is unused and is also the header's `FS`;
> levels 1–4 are FS11, FS13, FS19, FS35), root cube; one leaf per line: `cube` (signed variable numbers of the 4-subsets of
> 0..8 in lexicographic order, 1-based), `fs` (level index), `phi` ([class bitmask, value] pairs), `nH` (number of GP heptagons))

**E8 (minor) — §6 Remark 1 overstates what the proof uses.** Replace "Lemma S; and the three leaf files." with "Lemma S; and the
two leaf files pp and pm (mp is a redundant direct check of one quarter of the other half)."

**E9 (minor) — L(13) and L(15).** Replace "With Addendum 37's lower-bound models L(13) ≥ 22 and L(15) ≥ 25 (not re-checked here),
it gives **L(13) = 22 and L(15) = 25**." with:

> With the lower bounds L(13) ≥ 22 and L(15) ≥ 25 stated in Addendum 37, §3–4 (not re-checked in batch 42 or here), it gives
> L(13) = 22 and L(15) = 25.

Remove the bold. I could not confirm from A37's README that the k = 13 and 15 models are shipped there; its §8 lists models "at
the values" of the table only.

**E10 (minor) — Lemma S wording.**
(a) "Mirror" clashes with A37's "the mirror" (negating χ for −Σε), which the proof of 38.2 also invokes. Rename the lemma
"**Lemma S (reversal symmetry).**" and make §6 Remark 1 read "… the splitting lemma and the mirror (negating χ); Lemma S; …".
(b) Replace "(each column keeps its sink and its sign; the replacements of entries 2 and 3 swap roles)" with "(column q becomes
column k + 1 − q with the same sinks and signs; the replacements of entries 2 and 3 swap roles)".
(c) Replace "without the negation the gain identity fails in 24 of 24 windows" with "without the negation, 0 of 69 sampled
windows pass, and the column-gain identity fails in all 24 with non-zero gain".

**E11 (minor) — check time.** "about 20 core-minutes per quarter" is right for pm and mp but not for pp. The author's pp logs
sum to 3,023 s ≈ 50 min; my pm run took 17 core-min and mp 18, with a competing job. Replace the parenthesis with:

> (batches of 20; about 50 core-minutes for pp and 10–30 for pm or mp; the optional arguments FIRST LAST check a range of
> leaves, so a file can be split into chunks; proofs are deleted after checking; set PYTHONDONTWRITEBYTECODE=1 to keep src/
> clean)

**E12 (minor) — two batch-42 findings are not yet reflected** (§8 says the fixes were applied). Add to the end of the
"Checker" paragraph:

> The checker imports `col9.py` from the search code. The referee's independent encoder (§4) covers this. The checker reads the
> class lists from the header; any list gives a sound certificate, because a class only has to be a function of the column
> point's state.

**E13 (minor) — "at most 3/2 per column".** A single column can gain 3 (cycle (3, 0)). In the title, change "a heptagon gains at
most 3/2 per column" to "a heptagon gains on average at most 3/2 per column". Also consider adding after Theorem 38.1: "The
constant 5 is attained: 2·L(9) = 3·9 + 5 and 2·L(11) = 3·11 + 5 (Addendum 37's models)." This is from batch 42 §C1 and the
record's checks.

**E14 (minor) — status line, A37 style.** Replace the status block with:

> **Status:** cold-reviewed. The mathematics was reviewed in batch 42 (CONFIRMED; no critical or moderate error; wording fixes
> applied), the write-up in batch 44 (CONFIRMED WITH FIXES, applied). The referees' reports, scripts and logs are in
> [referee/](referee/).

Replace the batch number with the project's own numbering if it differs. Make §8's last sentence: "The write-up review (batch
44, `referee/REPORT-writeup.md`) re-checked every number of this README, re-ran the checker on pm and mp (249/249 and 239/239,
identical CNFs and proof sizes), checked the partitions independently and re-checked the two §5 windows."

**E15 (info) — referee folder housekeeping.** In the §7 referee bullet, add:

> The scripts keep the referee's working paths and are not runnable as shipped. The report also cites working files that are
> not included (per-chunk logs `c3a/`, `c3b/results.jsonl`, the `c3c/` chain outputs, `rate_ref_dump.c`, `run_c3a.sh`,
> `c3b_ctrl_unsat_detail.log`, `c7_threshold_theirs.log`); their summaries are in `referee/logs/`. In `c4_checker_rates.log`,
> "partition FAILED" is expected (single-leaf test files).

`find_cycle_k2.log` begins with a stray Lemma S line, left over from an import; this is harmless.

**E16 (info) — §5 "going further".** The cycles are span-1 windows only. Replace "(more polygons per block, or the whole polygon
at once)" with "(stronger window relations than span-1, such as all-GP windows or realizability; more polygons per block; or the
whole polygon at once). Whether all-GP windows also have rate 3/2 is not known."

**E17 (info, not a README defect).** A job verifying `leaves_3_2_mm.jsonl` (16,222 leaves, the fourth quarter) was running in
this container during the review. I did not start it and did not touch it. If it completes and is shipped before publication,
these must be updated: §3 ("has no direct certificate in this release"), the front page ("one of its quarters"), and E8.

## Plain-language summary

Every number in the new README and the front-page entry is right. I recomputed them, re-ran the bound script (identical
output) and decompressed and recounted the three certificate files. I re-ran the certificate checker on the pm quarter exactly
as the README says: all 249 batches were proved and the proofs verified. Every proof was bit-for-bit the same size as in the
author's run. I did the same on the mp quarter (239/239). I also checked the partitions with my own code, and the two
"3/2 forever" example windows. The mathematics holds as written.

What needs fixing before publication:
- The front page attaches "from V = 23 on" to the formula, which only wins from V = 40; it is the exact bound U38 that wins from
  23.
- The front page drops "with span-1 window bounds" from the optimality claim.
- The README links to this write-up report, which must be added, and the checksums regenerated.
- The two example windows behind the optimality claim should be shipped.

The rest is minor wording.
