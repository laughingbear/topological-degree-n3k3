# Batch 27 cold review: referee report (2026-12-15)

Package: `/home/claude/review27/` (CLAIMS.md, `code/`, `logs/`, `batch26/`, `records/`). All referee work is in
`/home/claude/review27/referee/`: own code in `own/`, a path-identical copy of the package code in `theircode/` (copied
from `code/`; sha256 of `p461.py` = f92a0921…57b3, as in `logs/SHA256SUMS`), unpacked archives in `x/`, logs in `logs/`.
Machine: cloud container, 2 cores, 8 GB, pysat 1.9.dev27 (cadical153, glucose4), drat-trim built from
github.com/marijnheule/drat-trim (`/tmp/drat-trim/drat-trim`).

**Access limits.** This session had **no Projects tool**. I could not read the five project docs (P461 record, P457/P459
record, Addendum 35 draft, batch-26 outcome, and the P453 record *with* its new errata block). What I used instead:
CLAIMS.md, the prereg excerpt `logs/prereg11-P457-P461-excerpt.txt` (which contains the P457, P460, P461 result text), the
batch-26 report, and `records/` (P453 without the errata). Consequences: C4 is NOT CHECKED, and the statements of
Theorem 35.1, Lemma 35.5 and Theorem 29.2(d) are taken from CLAIMS.md as given, not read in the Addendum.

**Independence.** `own/myenc.py`, `own/brute.py`, `own/run_own.py` import nothing from the package. The only scripts that
import package code are the comparison scripts (`own/validate_small.py`, `own/cmp_random.py`, `own/check_cnf_equiv.py`)
and the reruns. I did not use the batch-26 referee code. Same model family as the authors: independence of code, not of
authorship.

## 1. Verdicts

| claim | verdict | main evidence (own runs) |
|---|---|---|
| C1 QB0 is a sound sufficient query | **CONFIRMED** | Encoding read line by line (§2); own encoding agrees with brute force at N = 5, 6 and with QB0 on 60 random instances at N = 7–10; N = 10, 12, 14 query UNSAT / control SAT in both encodings; normalisation is a true symmetry (proved, and tested: normalised = unnormalised at N = 5, 6 exhaustively and N = 10, 12, 14 by SAT). |
| C2 N = 16 run | **CONFIRMED** (with minor evidence gaps E2, E3) | CNF rebuilt, sha256 0e24f5a4…a528 equal; clause list identical to `p457.build(16,'QB0',50)`; loader feeds all 3,136,017 clauses; raw logs: masks 0..63 all UNSAT, no SAT; reruns: cubes 55, 63 UNSAT with their code, cubes 0, 55, 63 UNSAT in **own** encoding; glucose4 DRAT of cube 55 **s VERIFIED**. |
| C2(d) N = 16 positive control | **NOT CHECKED** beyond the log line | The model file is on the PC VM, not shipped (E3). Own N = 12, 14 controls SAT. |
| C2(e) / chain to R1\* at k = 7 | **CONFIRMED (arithmetic and logic)**, conditional on the published statements as summarised in CLAIMS | §4. |
| C3 gates | **CONFIRMED** | Raw logs read; reruns here: QB0 N = 10, 12 control SAT / query UNSAT, N = 14 query UNSAT 203.4 s; **N = 12 and N = 14 QB0 DRAT s VERIFIED**. |
| C4 P453 errata | **NOT CHECKED** | Errata block not accessible (no Projects tool; `records/` copy has no errata). Reference reading of batch-26 E1/E2/E4 given in §5 so the author can compare. |

No error that affects the headline result was found. Errors found are minor (E1–E5).

## 2. C1: soundness of QB0, by reading (code/p453lib.py, t2.py, t6.py, p457.py)

1. **GP clauses complete.** `EncP.__init__` takes `gp_relations(range(N+1), 4)`: every 2-subset τ and every 4-subset
   {a<b<c<d} of the rest, terms (τab)(τcd), −(τac)(τbd), +(τad)(τbc), each with `psign` of the unsorted tuple; `_gp`
   forbids, by truth table over the 6 distinct variables, exactly the assignments where the three signed products are
   equal. This is the full set of 3-term GP relations on N + 1 elements, which characterises uniform rank-4 chirotopes.
   No relation is skipped (the `Enc` skip of pure-∞ relations is not used in `EncP`). χ = Y(·,·,·,∞) is the contraction,
   so it is automatically a rank-3 chirotope; conversely every (χ, lifting) is such a Y. Unit `[Y(0,1,2,∞)]` is clause 1
   of the N = 16 CNF (variable 14 = (0,1,2,16)).
2. **Crossing selector.** `cross_lit(a,b,c,d)` with a<b<c<d (guaranteed: `path_terms` is only called on increasing
   label lists) builds L = [χ(bcd), −χ(acd), χ(abd), −χ(abc)]; A ↔ all L true, B ↔ all L false, C ↔ A ∨ B. Exactly the
   CLAIMS definition.
3. **Term sign.** For an increasing path the domino tuple (v[i−1], v[i], v[j−1], v[j]) is already sorted, so the term is
   Y(sorted S)·[cross], with p ↔ C ∧ y and q ↔ C ∧ ¬y; value p − q. This agrees with `p453lib.tau` (psign = +1).
4. **Totalizer bounds.** `sum_ge(terms, k)`: Σ(p − q) ≥ k ⇔ Σp + Σ(1 − q) ≥ k + #terms; lits [p, ¬q], bound
   k + #terms, `CardEnc.atleast`. Right direction, right offset; need ≤ 0 → no clause, need > #lits → empty clause, both
   correct. `path_le(vs, k)` = `sum_ge([(q,p)], −k)`: Σ(q − p) ≥ −k ⇔ Σ(p − q) ≤ k. Correct. No duplicate literals
   (each domino's 4-set is distinct and p ≠ q).
5. **Normalisation χ(0,1,2) = +.** Reorienting ∞ (Y(S) ↦ −Y(S) for S ∋ ∞) is a reorientation, hence maps chirotopes to
   chirotopes; it sends χ to −χ, leaves every Y(S) with ∞ ∉ S unchanged, and flips all four entries of λ, so the
   crossing set is unchanged. Hence X(path) and every sub-path sum are unchanged, constraint (a) and every constraint (b)
   are invariant, and every (χ, X) has a reoriented copy with χ(012) = +. This is a true symmetry of every constraint
   of QB0 (unlike batch-26 E2, where Y → −Y flips the objective). No other normalisation exists in the counted run:
   `sym` and `card` are false in the build JSON and the CNF equals the plain p457 build (§3). The unused `sym` option
   (lex-leader under reversal) was not reviewed.
6. **Lemma clauses (b).** Deleting the adjacent pair {l, l+1} (l = 0..n−1, ends included) leaves n − 1 = 14 labels.
   Relabel them in increasing order: restriction of a chirotope is a chirotope, the crossing test of a 4-set depends only
   on χ on that set and on its order, and the sub-path's domino pairs (q ≥ p + 2 in the sub-path, including the new
   pairs across the gap such as {l−2, l−1} with {l+2, l+3} and {l−1, l+2} with {l+3, l+4}) are exactly the domino pairs
   of the relabelled path 0..13. `path_terms(vs)` generates them from the sub-path list, so the "new" pairs across the
   gap are included and the pairs {l−1, l}, {l+1, l+2} are not. So X(sub-path) is the lifting sum of the restricted pair,
   ≤ Φ_OM(χ|) ≤ B(13) = 36 by Theorem 35.1 (as stated in CLAIMS: for every χ on 14 labels; if it is stated only for
   χ(012) = +, item 5 extends it). Implied, as claimed.
7. **UNSAT ⇒ Φ_OM ≤ B(n) for every χ.** If some χ had a lifting with X(path) ≥ B(n) + 1, reorient ∞ if needed; that Y
   satisfies GP, the unit, (a), and (b) by item 6, so QB0 would be SAT. Correct. The cube split adds only unit clauses on
   6 χ-variables; the 64 masks are all sign patterns, so the cubes partition the space.

## 3. Computations (all logs in `referee/logs/`)

### 3.1 Own encoding and validation
`own/myenc.py`: Y variables on sorted 4-sets of N + 1 elements, own permutation sign (cycle parity), own GP truth-table
clauses, crossing encoded as (A⊕B)∧(B⊕C)∧(C⊕D) on A = χ(bcd), B = χ(acd), C = χ(abd), D = χ(abc), objective written as
2P − C (P = #crossing with Y = +, C = #crossing) with an own weighted sequential counter (a different arithmetic from
QB0's p − q totalizer). Optional normalisation.

| run | result | log |
|---|---|---|
| Brute force (numpy, own), N = 5 | 384 χ (192 with χ(012)=+), 32 rank-4 on labels, 3,840 pairs, Φ_OM max 2 = B(4) | `brute.log`, `brute_N5.json` |
| Brute force, N = 6 | 23,808 χ (11,904 normalised), 3,840 rank-4 on labels, 3,486,720 pairs, Φ_OM max 4 = B(5); histogram {0: 13270, 1: 4706, 2: 4790, 3: 1038, 4: 4}; 26.7 s. Counts = 2× batch-26's normalised counts (11,904; 1,743,360). | same |
| Feasibility table "∃ pair: X(path) ≥ K, max sub-path ≤ b", K = −12..12, b = −4..5, N = 5, 6 | own normalised, own unnormalised and package EncQ (custom bound b): **0 mismatches** in 2 × 250 cells; 404 own SAT models rechecked by direct GP + recount. Normalised table = unnormalised table (symmetry check). | `validate_small.log` |
| Own GP model count, N = 5, unnormalised | 3,840 = brute force | `validate_count.log` |
| Per-χ Φ_OM by own SAT, N = 6, first 400 χ | 0 mismatches with brute force | same |
| Random differential test own vs EncQ, N = 7–10, 60 instances (K = B(n)−2..B(n)+1, lemma bound B(n−2)−2..B(n−2)+1, 0/3/6 random χ units) | **0 mismatches** (20 SAT, 40 UNSAT); 47 s | `cmp_random.log` |

### 3.2 Gates N = 10, 12, 14 (query K = B(n)+1 UNSAT, control K = B(n) SAT), lemma bound B(n−2)

| N | own normalised | own unnormalised | package p457.py (rerun here) |
|---|---|---|---|
| 10 | control SAT (X = 16, maxsub 9, rechecked) 1.2 s; query UNSAT 0.6 s | SAT 0.5 s; UNSAT 0.9 s | control SAT 0.7 s (X = 16); query UNSAT 0.3 s |
| 12 | control SAT (X = 25, maxsub 16) 9.1 s; query UNSAT 12.8 s | SAT 19.9 s; UNSAT 15.7 s | control SAT 6.0 s (X = 25); query UNSAT 17.7 s |
| 14 | control SAT (X = 36, maxsub 25, rechecked) 487.3 s; query UNSAT 232.7 s | query UNSAT 289.1 s | query UNSAT 203.4 s |

Logs: `own_gates_10_12.log`, `own_N14.log`, `own_N14_unnorm.log`, `their_p457_10_12_14.log`.

### 3.3 DRAT (glucose4 with proof, drat-trim) on the package's own CNFs
- QB0 N = 12 (`p461.py build 12 26`, sha256 7a941cbe…3f90, 5,420 vars / 438,917 clauses = P461 build log): UNSAT
  13.6 s, **s VERIFIED** (drat-trim 6.0 s). `drat_N12_their.log`.
- QB0 N = 14 (`p461.py build 14 37`, sha256 07d0e809…e012, 10,773 / 1,273,518 = P461 build log): UNSAT 542.7 s,
  4,647,258 proof lines, **s VERIFIED** (drat-trim 473.0 s). `drat_N14_their.log`. This is the first proof-checked QB0
  query; at N = 14 it re-derives Theorem 35.1's bound given the lemma at N = 12 (not a new result).
- N = 16 cube 55 (package CNF 0e24f5a4… + the 6 cube units, sha256 30324014…ea4a): glucose4 UNSAT 1,194.8 s,
  5,515,881 proof lines, **s VERIFIED** (drat-trim 675.4 s). `drat_N16_cube55_their.log`. First proof-checked N = 16 cube.
DRAT certifies the CNF, not the encoding; the encoding is covered by §2 and §3.1–3.2.

### 3.4 The N = 16 run (C2)
- **Rebuild.** `theircode/p461.py build 16 50 N16q_base`: 18,857 vars, 3,136,017 clauses, 12.7 s; **sha256
  0e24f5a4b55bdc22fe831ae534341dfe3d4d78a1da97335bf3dea5ecc431a528**, equal to the claim (`cnf16_sha.log`, `build16.log`).
  The rebuilt JSON (xv map, cubevars, nv, ncl, K, sym = card = false) equals the shipped Instabox `cnf/N16q_base.json`.
- **Equal to p457.build(16,'QB0',50).** Same sha over the in-memory clause list; 0 empty clauses; max |lit| = 18,857
  (`check_cnf_equiv.log`).
- **Loader.** Re-running the loader's parse (`split()[:-1]`, header skipped) gives 3,136,017 clauses, each equal to the
  built clause, each line ending in 0 (`check_cnf_equiv.log`).
- **Cube literals.** cubevars [27, 39, 118, 130, 573, 585] are the Y variables of (0,1,3,∞), (0,1,4,∞), (0,2,3,∞),
  (0,2,4,∞), (1,2,3,∞), (1,2,4,∞); bit set ⇒ negative literal ⇒ χ(t) = −. 64 masks = all patterns.
- **Raw logs** (`own/check_logs.py` → `check_raw_cube_logs.log`): 65 JSON records in the 4 Instabox and 3 PC slot outputs,
  all tag N16q_base, all `"sat": false`; masks exactly 0..63; only mask 36 has two records (both UNSAT). PC
  `cubes.jsonl` = union of PC slot outputs. Summary json: 65 entries, identical (mask, solve_s, end) set to the raw
  records. Status files: Instabox 40 starts / 40 ends, non-zero rc only for 38, 39 (rc 143 = SIGTERM, duplicates; both
  are UNSAT on the PC); PC 28 starts / 27 ends, the open one is the duplicate of 37 (its UNSAT is only in the prereg
  addendum, not in the shipped raw logs; the counted UNSAT for 37 is Instabox slot 2). Range 422.7–7,082.3 s, total
  178,561.4 s with duplicates, peak 756 MB: as claimed.
- **Reruns here** (package code, streamed loader): cube 55 UNSAT 248.0 s, cube 63 UNSAT 250.8 s
  (`their_cubes_55_63.log`). **Own encoding**: cube 55 UNSAT 594.9 s, cube 63 UNSAT 645.7 s, cube 0 UNSAT 732.2 s
  (`own_N16_cube55.log`, `own_N16_cube63.log`, `own_N16_cube0.log`; own CNF 89,415 vars / 3,143,955 clauses).

## 4. Chain to R1\* at k = 7
N = 2k + 2 = 16, n = 15, B(15) = ⌊14²/4⌋ = 49 = 7² = k²; lemma bound B(13) = ⌊12²/4⌋ = 36. QB0(16) UNSAT ⇒ Φ_OM ≤ 49
for every χ on 16 labels (§2.7) ⇒ by Lemma 35.5 Φ_true ≤ Φ_OM ≤ 49 = k² for every generic planar path with 16 vertices
⇒ by Theorem 29.2(d) R1\* at k = 7. The logic is correct **given** Lemma 35.5, Theorem 29.2(d) and Theorem 35.1 as
CLAIMS.md states them; I could not read them (no Projects tool), so the match of hypotheses (e.g. that Φ_true is defined
over the same 16-label path and the same crossing rule, and the meaning of "V = 17" in C2(e)) is NOT CHECKED. Batch 26
§2.5 reached the same arithmetic for the (V2) route.

## 5. C4 (NOT CHECKED) — reference reading for the author's comparison
I could not see the errata block. For comparison, what a correct statement must say (checked by me against P453 §6,
`records/…` lines 99–115):
- **E1.** From Φ = B(n) + x_R − e_0 − s and s ≥ max(0, x_L + 2 − κ + loss1): at κ = 3, Φ ≤ B(n) + x_R − x_L + 1, so
  Φ = B(n) + 1 is not excluded in **every** cell κ = 3, x_L = x_R = x with **x ≥ 1** (x = 1 is P453's own cell; x ≥ 2 is
  what P453 missed; attained with e_0 = loss1 = 0, s = x − 1), by the left-end mirror too. x = 0 and κ ≤ 2 give Φ ≤ B(n).
  For x ≥ 2, s = x − 1 ≥ 1, so γ_R is **not** extremal and the "glued from two conic members / 1101 exception" argument
  of P453 Gap 1 does not apply. Note the batch-26 report states the family two ways: the verdict table says "for every
  x ≥ 2" (meaning in addition to x = 1), the E1 bullet says "x ≥ 1". An errata that says only "x ≥ 2", or only "a family"
  without the range, is incomplete; the full family is x ≥ 1.
- **E2.** The (EarY)/max-M queries without ∞ in t2e/t2f normalise Y(0,1,2,3) = +, which is not a symmetry (Y → −Y maps
  M → −M, δᶜ → −δᶜ); forced Y(0123) = − gives max M one lower at N = 7, 9, 11, 13; results stand on the referee's
  unnormalised reruns (UNSAT N = 7..15, max M = b(b+1)/2 at N = 7..13).
- **E4.** Attribution: (EarY) = fifth addendum Theorem T statement 1 (proved there for V = 7..13, open for V ≥ 14);
  Prop. F = closed-polygon pair-cost formula; PH7 at the real level follows from Theorem 28.11 (i)+(ii); new are H2,
  H1/H3 at lifting level, the t6 (V2) encoding, and (EarY) at V = 14, 15.

## 6. Errors

- **E1 (minor, wording).** The P461 RESULT's "median 2,338 s" is the median of 65 records (cube 36 counted twice). Over
  the 64 cubes (first record per mask) the median is 2,329.05 s (`check_raw_cube_logs.log`). No effect.
- **E2 (minor, evidence).** "Same sha256 on PC and Instabox" is supported only by the prereg text. The PC's CNF, its
  build JSON (cubevars) and build log are not shipped, and 27 of the 64 counted verdicts (36–63 except 37) come from the
  PC. Risk is low: the build is deterministic, my rebuild reproduces the Instabox JSON and the claimed sha exactly, and
  PC cubes 55 and 63 were rerun here (package code and own encoding) as UNSAT. Ship the PC `build16.log`/JSON for the
  record.
- **E3 (minor, evidence).** The N = 16 positive-control model (`N16p_base_model_-1.json`) is on the PC VM only; C2(d)
  can be checked only from the log line. Not needed for soundness (controls at N = 10, 12, 14 were rerun here in two
  encodings).
- **E4 (minor, citation).** The prereg P457 cites the lemma as "Addendum 35 / Thm 35.3 at N−2 ≤ 14"; CLAIMS cites
  Theorem 35.1 / QB(14). The record should cite one theorem consistently. Not checkable here (Addendum not readable).
- **E5 (minor, certificate).** The counted N = 16 run has no proof files; it rests on cadical153 verdicts. Partially
  mitigated here: QB0 DRAT s VERIFIED at N = 12 and 14, and one N = 16 cube by glucose4 + drat-trim (§3.3). The other
  63 cubes have no certificate; three cubes were re-solved in an independent encoding.

No error of the batch-26 E2 type (a normalisation that is not a symmetry) was found: the only normalisation in the
counted CNF is χ(012) = +, which is a symmetry of every constraint (§2.5), and the normalised/unnormalised verdicts agree
exhaustively at N = 5, 6 and by SAT at N = 10, 12, 14.

## 7. Not checked
- C4 (errata text not accessible).
- The statements and hypotheses of Theorem 35.1, Lemma 35.5, Theorem 29.2(d) (Addendum not accessible); "V = 17".
- C2(d) N = 16 positive-control model (not shipped); own N = 16 control not run (their run took 4,605 s).
- 59 of the 64 N = 16 cubes were not re-solved (reruns: 55, 63 with package code; 0, 55, 63 own encoding).
- The unused `sym` (reversal lex-leader) and `card` options of p461.py, and the P458/P459 analyses.
- The PC duplicate of cube 37 (only in the prereg addendum).
- I did not build CaDiCaL from source for on-disk proofs (that build was blocked by the environment); proofs were made
  with pysat glucose4 in memory.

## 8. Run index (`referee/logs/`)
build16.log, cnf16_sha.log, check_cnf_equiv.log, check_raw_cube_logs.log, brute.log, brute_N5.json, brute_N6.json,
validate_small.log, validate_count.log, cmp_random.log, own_gates_10_12.log, own_N14.log, own_N14_unnorm.log,
own_N16_cube55.log, own_N16_cube63.log, own_N16_cube0.log, their_cubes_55_63.log, their_p457_10_12_14.log, build12.log,
drat_N12_their.log, drat_N14_their.log, drat_N16_cube55_their.log. Wall times are on this 2-core container, usually with
two jobs running.

## Addendum: items 4 and C4 (from `/home/claude/review27/docs/project-excerpts.md`, verbatim excerpts supplied by the author)

### Item 4: the chain — CONFIRMED
- **Lifting sum = X(path) in the encoding.** Addendum 35 §1: lifting sum = Σ X(i−1, i, j−1, j) over the crossing pairs of χ,
  crossing = Cramer vector λ = (det(g_b g_c g_d), −det(g_a g_c g_d), det(g_a g_b g_d), −det(g_a g_b g_c)) of one sign. For a < b < c < d
  the signs of these determinants are χ(bcd), χ(acd), χ(abd), χ(abc), so λ's sign pattern is exactly the one in `cross_lit` and in my
  encoding. On an increasing path (i−1, i, j−1, j) is already sorted, so the term is Y(sorted S) as encoded. Lemma 35.5 step 1 builds
  X with ∞ last, X(a,b,c,∞) = χ(a,b,c): the same convention as QB0's χ = Y(·,·,·,∞). Same quantity.
- **B.** Addendum's B(n) = Σ_{j=3..n} ⌈(j−2)/2⌉ equals CLAIMS' ⌊(n−1)²/4⌋ for n = 3..20 (`logs/B_identity.log`); B(13) = 36,
  B(15) = 49.
- **Lemma clauses at 14 labels.** Theorem 35.1's *statement* is about Φ_true; the statement needed, "Φ_OM ≤ 36 for every uniform rank-3
  chirotope on 14 labels", is step 1 of its proof (QB(14) UNSAT, with §3: "QB(N) UNSAT ⇔ Φ_OM ≤ B(n) for every χ on N labels"; the
  χ(012) = + normalisation is removed there by reorienting ∞). It covers all uniform rank-3 chirotopes, not only realisable ones, which is
  what the lemma clauses need: the restriction of an OM-level χ to 14 labels is a uniform rank-3 chirotope, the restricted Y is a lifting,
  and the sub-path's pairs (relabelled in order) are its crossing pairs (§2.6). So every one of the 15 lemma clauses at N = 16 is implied.
  Recommendation: cite "Theorem 35.1, proof step 1 (QB(14) UNSAT)" rather than Theorem 35.1 alone.
- **k = 7 ⇔ V = 17 ⇔ N = 16.** §1: N = 2k + 2, n = 2k + 1; opening paragraph: V = 2k + 3. k = 7 gives N = 16, n = 15, V = 17,
  k² = 49 = B(15). Lemma 35.5 (every generic planar path: Φ_true ≤ Φ_OM(χ_γ)) and Theorem 29.2(d) (R1\* at k ⇔ Φ_true ≤ k² for every
  generic planar path with N = 2k + 2) then give R1\* at k = 7 from Φ_OM ≤ 49 on 16 labels. Hypotheses match; the Lemma 35.5 proof
  (heights → lifting, terms agree pair by pair) was read and is correct.
- **My E4 (Theorem 35.3 in the P457 prereg).** It matters for the citation only. 35.3 is stated for N ≤ 13, so it does **not** give the
  14-label lemma; the N = 16 lemma clauses must come from QB(14) (Theorem 35.1, proof step 1), which is published with a verified DRAT
  proof. 35.3 does correctly cover the gate runs (N = 12 uses 10 labels, N = 14 uses 12 labels). E4 stays minor: fix the citation in
  P457/P461 to 35.1 (step 1) for N = 16.
- **E2/E3 notes.** Accepted as stated (PC sha printed by tool in an unshipped log; control model not shippable). They remain evidence
  gaps, not errors in the result. The P462 CaDiCaL proofs were not reviewed here.

### C4: the P453 errata block — CONFIRMED WITH FIXES
- **E1: correct.** "κ = 3, x_L = x_R = x, every x ≥ 1; x = 1 is P453's cell, x ≥ 2 the missed ones, γ_R not extremal there" matches
  my derivation (§5) and the batch-26 bullet. Small wording point: these are cells where the algebra does **not exclude** Φ = B + 1,
  not cells where Φ ≤ B is known to fail.
  **Fix C4-a:** the batch-26 *register* (excerpt F) still says "for every x >= 2"; it should say x ≥ 1 like the errata.
- **E2: scope wrong (minor). Fix C4-b.** The errata says the Y(0123) = + normalisation of t2e/t2f affects "the (EarY) and interior-only
  runs". Batch-26 E2 names the closed-polygon queries without ∞: **(EarY) and max M**. The interior-only (V2) runs are driver C of
  `t2.py` (`Enc`, normalisation χ(012) = + only, a true symmetry), not t2e/t2f; batch 26 confirmed them independently (own Direct, UNSAT
  N = 7..10, DRAT at N = 10). So: replace "interior-only" by "max M" (max M at N = 7..13 also stands only on the unnormalised reruns). The
  parenthesis about `t6.py`'s χ(012) = + being a true symmetry is correct.
- **E4: correct, one omission (minor). Fix C4-c.** Batch-26 E4 also says PH7 at the real level follows from Theorem 28.11 (i)+(ii)
  (n4-vertex-calculus); the errata omits that citation. The rest (Theorem T(1), Proposition F, §4 refutations; what is new) matches.
- **Minor list: E6 understated (minor). Fix C4-d.** "Same-minute prereg labels" omits batch-26 E6's main finding: PH8b (`t2f`) was
  launched before its label and this was not disclosed. E3, E5, E7, E8 summaries match.
